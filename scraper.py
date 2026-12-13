# -*- coding: utf-8 -*-
"""
電商標錯價與特價自動追蹤爬蟲（零安裝、零 API Key）
判定方式：同商品專屬 ID（SKU）歷史價格縱向比對，完全不做跨平台橫向比價。
每個商品以「平台名稱_商品專屬ID_規格名稱」為唯一鍵（例如
momo_14137769_單右手把），歷史抓價紀錄保存在 price_history.json，
每輪執行後由 GitHub Actions 寫回並自動 git push；超過 30 天的紀錄自動清除。

抓取規模與節奏（單次執行不超過 2 分鐘）：
- 五大分類共 60 組高頻消費關鍵字全掃，每組抓飛比匯流「前 2 頁」等效切片
  （實測飛比沒有真正的分頁，?page=2 回傳與第 1 頁相同結果；故第 1 頁用
  預設排序、第 2 頁用價格高→低排序 ?sort=rp 取得另一批商品），
  再以 /all/ 匯流頁補齊，每關鍵字原始約 60-90 筆、去重後約 40-60 筆，
  全輪原始掃描約 3,000-5,000 筆。
- 6 路並行、切片之間隨機短延遲 0.3-0.8 秒防封鎖，60 組約 60-90 秒跑完。
- Playwright 無頭瀏覽器直連三大電商特賣頁只在某平台匯流抓到 0 筆時
  才啟動備援（平時不跑，避免拖慢執行時間），結束時印出健康度統計。

冷啟動預覽模式：大部分商品歷史紀錄還不到 3 筆時，除了便宜 30% 以上的
合格特價外，額外從三大電商各挑 20 筆（共 60 筆）最新抓到的熱門商品
放入 data.json，標籤標記「監控中」；商品累積滿 3 筆歷史紀錄後，
下一輪起改以歷史常見價判定，「監控中」自動隱藏，只顯示真正降價 30%+。
"""
import html
import json
import os
import random
import re
import statistics
import time
import urllib.parse
import urllib.request
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timedelta, timezone

CATALOG = {
    "3C家電": ["iPhone", "iPad", "AirPods", "Switch", "PS5", "藍牙耳機", "行動電源", "除濕機", "空氣清淨機", "吹風機", "掃地機器人", "電風扇", "螢幕", "滑鼠", "鍵盤", "SSD"],
    "日用百貨": ["衛生紙", "洗衣精", "洗衣球", "濕紙巾", "牙膏", "洗髮精", "沐浴乳", "垃圾袋", "保溫瓶", "收納箱", "貓砂", "尿布"],
    "美妝保養": ["防曬", "精華液", "化妝水", "面膜", "洗面乳", "卸妝水", "乳液", "護手霜", "口紅", "粉底液"],
    "食品飲料": ["咖啡豆", "濾掛咖啡", "氣泡水", "無糖綠茶", "牛奶", "保久乳", "泡麵", "洋芋片", "堅果", "燕麥片", "蛋白粉", "橄欖油"],
    "服飾鞋包": ["Nike", "Adidas", "New Balance", "運動鞋", "後背包", "行李箱", "襪子", "內褲", "外套", "帽子"],
}
# 每關鍵字抓取切片：第 1 頁（預設排序）、第 2 頁（價格高→低 ?sort=rp）、
# /all/ 匯流補充頁；切片之間隨機短延遲 0.3-0.8 秒防封鎖。
FEEBEE_SLICES = ["", "?sort=rp", "all"]
CONCURRENCY = 6
WATCHING_PER_PLATFORM = 20
# 飛比 provider -> (平台代碼, 顯示名稱)
PLATFORM = {
    "coupang": ("coupang", "酷澎 Coupang"),
    "spstore": ("shopee", "蝦皮 Shopee"),
    "spstorevip": ("shopee", "蝦皮 Shopee"),
    "momoshop": ("momo", "momo 購物網"),
}
PLATFORM_LABEL = {"coupang": "酷澎 Coupang", "shopee": "蝦皮 Shopee", "momo": "momo 購物網"}
BAD = re.compile(r"福利品|二手|展示品|拆封|出清|瑕疵|保護殼|保護貼|手機殼|耳機套|配件|零件|維修|代購|預購|訂金|專用|適用於|空盒|說明書|未上架|任選|多規格|規格可選|贈品|加價購|加購")
HEADERS = {"User-Agent": "Mozilla/5.0 (iPhone; CPU iPhone OS 17_0 like Mac OS X) AppleWebKit/605.1.15", "Accept-Language": "zh-TW,zh;q=0.9"}
NOW = datetime.now(timezone.utc)
HISTORY_FILE = "price_history.json"


def attr(tag, name):
    m = re.search(name + r'="([^"]*)"', tag)
    return html.unescape(m.group(1)) if m else ""


QTY_NUM = {"單": 1, "一": 1, "兩": 2, "二": 2, "雙": 2, "三": 3, "四": 4, "五": 5,
           "六": 6, "七": 7, "八": 8, "九": 9, "十": 10}
QTY_ONE_UNITS = {"入", "支", "顆", "包", "瓶", "罐", "片", "條", "捲", "盒", "隻", "枚"}
QTY_LABEL = {1: "單", 2: "兩", 3: "三", 4: "四", 5: "五", 6: "六", 7: "七", 8: "八", 9: "九", 10: "十"}


def spec_name(title):
    # 規格名稱萃取＋防呆過濾：左右別、入數、配件型態、整組／主機組成規格名稱；
    # 標題混雜不同入數或單品與整組並存時回傳 None 直接排除，
    # 絕不讓不同規格共用同一條歷史價格曲線。
    t = re.sub(r"\s+", "", title)
    parts = []
    pair = bool(re.search(r"左右|一對|成對|雙手把|雙手柄", t))
    t_no_pair = t.replace("左右", "")
    right = bool(re.search(r"單右|右手把|右手柄|右耳", t_no_pair))
    left = bool(re.search(r"單左|左手把|左手柄|左耳", t_no_pair))
    if pair and (re.search(r"單右|單左", t) or (right and left)):
        return None
    if pair:
        parts.append("左右一對")
    elif right:
        parts.append("單右手把" if re.search(r"右手把|右手柄", t_no_pair)
                     else "單右耳" if "右耳" in t_no_pair else "單右")
    elif left:
        parts.append("單左手把" if re.search(r"左手把|左手柄", t_no_pair)
                     else "單左耳" if "左耳" in t_no_pair else "單左")
    accessory = []
    if re.search(r"補充包|補充瓶|補充裝|補充液", t):
        accessory.append("補充包")
    if re.search(r"充電座|充電底座", t):
        accessory.append("充電座")
    elif re.search(r"充電器|充電線", t):
        accessory.append("充電器")
    full_match = re.search(r"主機|整組|全套|整套|套組|整箱", t)
    full = full_match.group(0) if full_match else ""
    if accessory and full:
        return None
    parts.extend(accessory)
    if full:
        parts.append("主機" if full == "主機" else "整組")
    qty_by_unit = {}
    for numeral, unit in re.findall(r"(單|一|兩|二|雙|三|四|五|六|七|八|九|十|\d+)(入|支|顆|個|包|瓶|罐|盒|組|件|條|片|捲|抽|隻|枚)", t):
        n = QTY_NUM.get(numeral) or int(numeral)
        if n == 1 and numeral == "一" and unit not in QTY_ONE_UNITS:
            continue
        qty_by_unit.setdefault(unit, set()).add(n)
    if re.search(r"單賣|單售|單台", t):
        qty_by_unit.setdefault("入", set()).add(1)
    qty_parts = []
    for unit, values in qty_by_unit.items():
        ordered = sorted(values)
        if len(ordered) > 1:
            return None  # 同單位不同數量並存＝規格混雜
        n = ordered[0]
        if len(qty_by_unit) > 1 and n == 1:
            continue
        qty_parts.append(QTY_LABEL.get(n, str(n)) + "入" if unit == "入" else str(n) + unit)
    parts.extend(sorted(qty_parts))
    return "_".join(parts) if parts else "標準規格"


def product_id_from_url(platform, url):
    # 原平台專屬商品 ID（SKU 層級）
    if platform == "coupang":
        m = re.search(r"[?&]itemId=(\d+)", url) or re.search(r"/products/(\d+)", url)
    elif platform == "shopee":
        m = re.search(r"/product/\d+/(\d+)", url) or re.search(r"-i\.\d+\.(\d+)", url)
    else:
        m = re.search(r"/product/(\d+)", url) or re.search(r"[?&]i_code=(\d+)", url)
    return m.group(1) if m else ""


def make_item(platform, product_id, category, keyword, title, price, url, image):
    spec = spec_name(title)
    if not product_id or spec is None or price < 99 or price > 300000 or price == 99999 or BAD.search(title):
        return None
    return {
        "kwIndex": 0, "pos": 0,
        "uniqueKey": platform + "_" + product_id + "_" + spec,
        "platform": platform, "productId": product_id, "specName": spec,
        "category": category, "keyword": keyword, "title": title,
        "price": price, "url": url, "image": image,
    }


def parse_feebee(page, category, keyword):
    items = []
    for m in re.finditer(r'<a [^>]*data-provider="([^"]+)"[^>]*>', page):
        tag, provider = m.group(0), m.group(1)
        if provider not in PLATFORM:
            continue
        platform = PLATFORM[provider][0]
        price, title = attr(tag, "data-price"), attr(tag, "title").strip()
        if not price.isdigit() or not title:
            continue
        link, image = attr(tag, "href"), ""
        compare = attr(tag, "data-compare-found-url")
        if compare:
            qs = urllib.parse.parse_qs(urllib.parse.urlparse(compare).query)
            link = (qs.get("url") or [link])[0]
            image = (qs.get("image") or [""])[0]
        if not image:
            seg = page[m.end():m.end() + 1600]
            img = re.search(r'<img[^>]*src="([^"]+)"', seg)
            image = html.unescape(img.group(1)) if img else ""
        data_id = attr(tag, "data-id")
        pid = data_id.split(":")[-1] if ":" in data_id else ""
        pid = pid or product_id_from_url(platform, link)
        item = make_item(platform, pid, category, keyword, title, int(price), link, image)
        if item:
            items.append(item)
    return items


def fetch_feebee(category, keyword, kw_index):
    # 飛比價格比價匯流：每關鍵字抓前 2 頁等效切片＋/all/ 匯流補充頁，
    # 切片之間隨機短延遲 0.3-0.8 秒；提取原平台專屬 ID 與規格名稱。
    # 回傳 (去重後商品清單, 原始掃描筆數)。
    merged = {}
    raw = 0
    failures = 0
    for slice_ in FEEBEE_SLICES:
        if slice_ != FEEBEE_SLICES[0]:
            time.sleep(random.uniform(0.3, 0.8))
        if slice_ == "all":
            url = "https://feebee.com.tw/all/" + urllib.parse.quote(keyword) + "/"
        else:
            url = "https://feebee.com.tw/s/" + urllib.parse.quote(keyword) + "/" + slice_
        req = urllib.request.Request(url, headers=HEADERS)
        try:
            page = urllib.request.urlopen(req, timeout=15).read().decode("utf-8", "ignore")
        except Exception:
            failures += 1
            continue
        raw += page.count('data-provider="')
        for item in parse_feebee(page, category, keyword):
            if item["uniqueKey"] not in merged:
                item["kwIndex"] = kw_index
                item["pos"] = len(merged)
                merged[item["uniqueKey"]] = item
    if failures == len(FEEBEE_SLICES):
        print("關鍵字抓取失敗：", keyword)
    time.sleep(random.uniform(0.3, 0.8))
    return list(merged.values()), raw


DIRECT_PAGES = {
    # 今日特賣／限時搶購頁＋熱門關鍵字搜尋頁（Playwright 無頭瀏覽器直連）
    "coupang": ["https://www.tw.coupang.com/np/goldbox",
                "https://www.tw.coupang.com/np/search?q=AirPods",
                "https://www.tw.coupang.com/np/search?q=%E8%A1%9B%E7%94%9F%E7%B4%99"],
    "shopee": ["https://shopee.tw/flash_sale",
               "https://shopee.tw/search?keyword=AirPods",
               "https://shopee.tw/search?keyword=%E9%9D%A2%E8%86%9C"],
    "momo": ["https://www.momoshop.com.tw/search/searchShop.jsp?keyword=AirPods",
             "https://www.momoshop.com.tw/search/searchShop.jsp?keyword=%E5%92%96%E5%95%A1%E8%B1%86"],
}
DIRECT_LINK_RE = {
    "coupang": re.compile(r'href="([^"]*/products/\d+[^"]*)"'),
    "shopee": re.compile(r'href="([^"]*/product/\d+/\d+[^"]*)"'),
    "momo": re.compile(r'href="([^"]*(?:/product/\d+|i_code=\d+)[^"]*)"'),
}


def fetch_direct_playwright():
    # 瀏覽器自動化直連三大電商特賣／搜尋頁；被防爬擋下時回傳空清單，
    # 由呼叫端自動切換飛比備援資料源補齊。
    try:
        from playwright.sync_api import sync_playwright
    except Exception:
        print("Playwright 未安裝，跳過直連抓取，改用比價匯流備援")
        return []
    items = []
    try:
        with sync_playwright() as pw:
            browser = pw.chromium.launch(headless=True)
            page = browser.new_page(
                user_agent="Mozilla/5.0 (iPhone; CPU iPhone OS 17_0 like Mac OS X) AppleWebKit/605.1.15",
                locale="zh-TW",
            )
            for platform, urls in DIRECT_PAGES.items():
                got = 0
                for url in urls:
                    try:
                        page.goto(url, timeout=20000, wait_until="domcontentloaded")
                        page.wait_for_timeout(1500)
                        content = page.content()
                    except Exception as e:
                        print("直連失敗", platform, url, type(e).__name__)
                        continue
                    seen = set()
                    for m in DIRECT_LINK_RE[platform].finditer(content):
                        href = html.unescape(m.group(1))
                        pid = product_id_from_url(platform, href)
                        if not pid or pid in seen:
                            continue
                        seg = content[max(0, m.start() - 400):m.start() + 1200]
                        title_m = re.search(r'alt="([^"]{4,120})"', seg) or re.search(r'title="([^"]{4,120})"', seg)
                        price_m = re.search(r"(?:NT\$|\$)\s*([\d,]{3,})", seg)
                        if not title_m or not price_m:
                            continue
                        title = html.unescape(title_m.group(1)).strip()
                        price = int(price_m.group(1).replace(",", ""))
                        full_url = href if href.startswith("http") else urllib.parse.urljoin(url, href)
                        img_m = re.search(r'<img[^>]*src="([^"]+)"', seg)
                        item = make_item(platform, pid, "3C家電", "今日特賣", title, price,
                                         full_url, html.unescape(img_m.group(1)) if img_m else "")
                        if item:
                            seen.add(pid)
                            items.append(item)
                            got += 1
                print("直連抓取", PLATFORM_LABEL[platform], got, "筆")
            browser.close()
    except Exception as e:
        print("Playwright 直連整體失敗，改用比價匯流備援：", type(e).__name__, e)
        return []
    return items


def judge(item, records):
    # 精準折扣與標籤計算：只做同一個 Unique Key 的時間軸縱向比對。
    # records 為該 SKU 過去的抓價紀錄（不含本次），每筆含 t 與 price。
    past30 = [r for r in records if NOW - datetime.fromisoformat(r["t"]) <= timedelta(days=30)]
    past7 = [r for r in records if NOW - datetime.fromisoformat(r["t"]) <= timedelta(days=7)]
    history_count = len(past30) + 1
    history_low = min((r["price"] for r in past30), default=None)
    history_high = max((r["price"] for r in past30), default=None)
    prev_price = records[-1]["price"] if records else None
    price = item["price"]

    def result(ref, pct, tag, basis):
        return {"refPrice": ref, "discountPct": round(pct), "tag": tag, "basis": basis,
                "historyCount": history_count, "historyLow": history_low, "historyHigh": history_high}

    # 疑似標錯價（暴跌型）：比前一次紀錄突然暴跌 50% 以上
    if prev_price and price <= 0.5 * prev_price:
        pct = (1 - price / prev_price) * 100
        return result(prev_price, pct, "疑似標錯價",
                      "基準價：前一次追蹤紀錄 NT$" + format(prev_price, ",") +
                      "，單次暴跌 " + str(round(pct)) + "%（已累積 " + str(history_count) + " 筆追蹤紀錄）")
    # 冷啟動過渡期：歷史少於 3 筆時讀標題標示的原始定價 vs 目前促銷價
    if len(past30) < 3:
        stated = re.search(r"(?:原價|市價|定價)\s*\$?\s*([\d,]{3,})", item["title"])
        if stated:
            stated_price = int(stated.group(1).replace(",", ""))
            if stated_price > 0 and price <= 0.7 * stated_price:
                pct = (1 - price / stated_price) * 100
                tag = "疑似標錯價" if pct >= 70 else "對折破盤" if pct >= 50 else "超值特價"
                return result(stated_price, pct, tag,
                              "首日追蹤特價：原始定價 NT$" + format(stated_price, ",") +
                              "（已累積 " + str(history_count) + " 筆追蹤紀錄，滿 3 筆後改以歷史常見價判定）")
        return None
    common30 = round(statistics.median([r["price"] for r in past30]))
    common7 = round(statistics.median([r["price"] for r in past7])) if past7 else common30
    pct30 = (1 - price / common30) * 100 if common30 else 0
    pct7 = (1 - price / common7) * 100 if common7 else 0
    # 疑似標錯價：比歷史常見價便宜 70% 以上
    if pct30 >= 70:
        return result(common30, pct30, "疑似標錯價",
                      "基準價：近 30 天歷史常見價（已累積 " + str(history_count) + " 筆追蹤紀錄）")
    # 歷史新低：低於近 30 天歷史最低價，且便宜幅度達 30% 以上
    if history_low is not None and price < history_low and pct30 >= 30:
        return result(common30, pct30, "歷史新低",
                      "基準價：近 30 天歷史常見價（已累積 " + str(history_count) +
                      " 筆追蹤紀錄）・低於歷史最低 NT$" + format(history_low, ","))
    # 對折破盤 50-69%／超值特價 30-49%：比近 7 天歷史常見價
    if pct7 >= 30:
        tag = "對折破盤" if pct7 >= 50 else "超值特價"
        return result(common7, pct7, tag,
                      "基準價：近 30 天歷史常見價 NT$" + format(common30, ",") +
                      "（已累積 " + str(history_count) + " 筆追蹤紀錄）・折扣以近 7 天常見價 NT$" +
                      format(common7, ",") + " 計算")
    return None


def pick_watching(items, qualified_keys, prior_counts):
    # 冷啟動預覽：三大電商各挑 20 筆（共 60 筆）最新抓到的熱門商品，
    # 依五大分類輪流挑選（各分類內依關鍵字順序與飛比熱門排序），
    # 確保預覽卡涵蓋所有分類，篩選器每一格都測得到。
    watching = {}
    for platform in ("coupang", "shopee", "momo"):
        candidates = [it for it in items
                      if it["platform"] == platform
                      and it["uniqueKey"] not in qualified_keys
                      and prior_counts.get(it["uniqueKey"], 0) < 3]
        by_category = []
        for category in CATALOG:
            lst = [it for it in candidates if it["category"] == category]
            lst.sort(key=lambda it: (it["pos"], 0 if it["image"] else 1, it["kwIndex"]))
            by_category.append(lst)
        picked = []
        round_no = 0
        while len(picked) < WATCHING_PER_PLATFORM:
            progressed = False
            for lst in by_category:
                if round_no < len(lst):
                    progressed = True
                    picked.append(lst[round_no])
                    if len(picked) >= WATCHING_PER_PLATFORM:
                        break
            if not progressed:
                break
            round_no += 1
        for item in picked:
            prior = prior_counts.get(item["uniqueKey"], 0)
            watching[item["uniqueKey"]] = {
                "id": item["uniqueKey"], "platform": PLATFORM_LABEL[item["platform"]],
                "category": item["category"], "keyword": item["keyword"],
                "title": item["title"], "specName": item["specName"],
                "price": item["price"], "refPrice": item["price"], "discountPct": 0,
                "tag": "監控中",
                "basis": "監控中（冷啟動預覽）：已累積 " + str(prior) +
                         " 筆歷史紀錄（本次為第 " + str(prior + 1) +
                         " 筆），累積滿 3 筆後改以歷史常見價判定折扣並自動隱藏",
                "historyCount": prior + 1, "historyLow": None, "historyHigh": None,
                "url": item["url"], "image": item["image"],
                "discoveredAt": NOW.isoformat(), "lastSeenAt": NOW.isoformat(),
            }
    return watching


def main():
    started = time.time()
    # 載入同 SKU 歷史價格資料庫
    history = {"updatedAt": None, "items": {}}
    if os.path.exists(HISTORY_FILE):
        try:
            history = json.load(open(HISTORY_FILE, encoding="utf-8"))
        except Exception:
            history = {"updatedAt": None, "items": {}}
    items_db = history.get("items", {})

    # 60 組關鍵字全掃：6 路並行，每組抓飛比前 2 頁等效切片＋匯流補充頁，
    # 隨機短延遲 0.3-0.8 秒，約 60-90 秒跑完。
    jobs = [(c, k, i) for i, (c, k) in enumerate(
        (c, k) for c, ks in CATALOG.items() for k in ks)]
    aggregated = []
    raw_scanned = 0
    with ThreadPoolExecutor(CONCURRENCY) as ex:
        for items, raw in ex.map(lambda j: fetch_feebee(*j), jobs):
            aggregated.extend(items)
            raw_scanned += raw

    merged = {}
    for item in aggregated:
        merged.setdefault(item["uniqueKey"], item)
    counts = {"coupang": 0, "shopee": 0, "momo": 0}
    for item in merged.values():
        counts[item["platform"]] += 1

    # 某平台匯流抓到 0 筆時，才啟動 Playwright 直連備援補齊
    # （平時不跑直連，確保單次執行不超過 2 分鐘）。
    if 0 in counts.values():
        for platform in counts:
            if counts[platform] == 0:
                print(PLATFORM_LABEL[platform], "匯流 0 筆，啟動 Playwright 直連備援")
        for item in fetch_direct_playwright():
            if item["uniqueKey"] not in merged:
                merged[item["uniqueKey"]] = item
                counts[item["platform"]] += 1

    deals = {}
    prior_counts = {}
    cutoff30 = NOW - timedelta(days=30)
    for key, item in merged.items():
        entry = items_db.get(key, {"records": []})
        records = [r for r in entry.get("records", [])
                   if datetime.fromisoformat(r["t"]) >= cutoff30]
        prior_counts[key] = len(records)
        verdict = judge(item, records)
        # 寫回歷史庫：append 本次抓價、修剪超過 30 天紀錄、重算統計
        records.append({"t": NOW.isoformat(), "price": item["price"]})
        prices = [r["price"] for r in records]
        items_db[key] = {
            "platform": item["platform"], "productId": item["productId"],
            "specName": item["specName"], "title": item["title"],
            "url": item["url"], "image": item["image"],
            "category": item["category"], "keyword": item["keyword"],
            "records": records,
            "maxPrice": max(prices), "minPrice": min(prices),
            "commonPrice": round(statistics.median(prices)),
            "obsCount": len(records), "lastSeenAt": NOW.isoformat(),
        }
        if verdict:
            deals[key] = {
                "id": key, "platform": PLATFORM_LABEL[item["platform"]],
                "category": item["category"], "keyword": item["keyword"],
                "title": item["title"], "specName": item["specName"],
                "price": item["price"], "url": item["url"], "image": item["image"],
                "discoveredAt": NOW.isoformat(), "lastSeenAt": NOW.isoformat(),
                **verdict,
            }

    # 冷啟動預覽模式：大部分商品歷史紀錄還不到 3 筆時，額外挑 60 筆「監控中」
    immature = sum(1 for n in prior_counts.values() if n < 3)
    cold_start = bool(merged) and immature / len(merged) > 0.5
    watching = pick_watching(list(merged.values()), set(deals), prior_counts) if cold_start else {}
    for key, card in watching.items():
        if key not in deals:
            deals[key] = card

    # 容量控制：30 天未再出現的 SKU 整筆清除，避免 price_history.json 肥大
    items_db = {k: v for k, v in items_db.items()
                if datetime.fromisoformat(v.get("lastSeenAt", NOW.isoformat())) >= cutoff30}

    # 合併舊上榜商品：3 天內發現且本輪未出現的合格特價保留；
    # 舊「監控中」不保留（冷啟動結束或未再被挑中即自動隱藏）。
    old = []
    if os.path.exists("data.json"):
        try:
            old = json.load(open("data.json", encoding="utf-8")).get("deals", [])
        except Exception:
            old = []
    cutoff3 = NOW - timedelta(days=3)
    for d in old:
        try:
            seen = datetime.fromisoformat(d["lastSeenAt"])
        except Exception:
            continue
        if d["id"] in deals:
            deals[d["id"]]["discoveredAt"] = d.get("discoveredAt", deals[d["id"]]["discoveredAt"])
        elif d.get("tag") != "監控中" and d["id"] not in merged and seen >= cutoff3:
            deals[d["id"]] = d

    elapsed = round(time.time() - started)
    history = {"updatedAt": NOW.isoformat(), "items": items_db}
    with open(HISTORY_FILE, "w", encoding="utf-8") as f:
        json.dump(history, f, ensure_ascii=False, indent=1)
    qualified_count = sum(1 for d in deals.values() if d["tag"] != "監控中")
    out = {
        "updatedAt": NOW.isoformat(),
        "health": counts,
        "rawScanned": raw_scanned,
        "scannedUnique": len(merged),
        "elapsedSec": elapsed,
        "coldStart": cold_start,
        "watching": len(watching),
        "historySkus": len(items_db),
        "deals": sorted(deals.values(), key=lambda d: d["discoveredAt"], reverse=True),
    }
    with open("data.json", "w", encoding="utf-8") as f:
        json.dump(out, f, ensure_ascii=False, indent=1)

    # 執行健康度檢查 Log
    print("成功寫入歷史庫：酷澎", counts["coupang"], "筆、蝦皮", counts["shopee"],
          "筆、momo", counts["momo"], "筆")
    print("原始掃描", raw_scanned, "筆，去重後寫入", len(merged),
          "筆；歷史庫共", len(items_db), "個 SKU")
    print("本輪合格特價", qualified_count, "筆；冷啟動預覽",
          "開啟，監控中 " + str(len(watching)) + " 筆" if cold_start else "已結束（監控中自動隱藏）")
    print("執行時間", elapsed, "秒")


if __name__ == "__main__":
    main()
