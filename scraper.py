# -*- coding: utf-8 -*-
"""
電商標錯價與特價自動追蹤爬蟲（零安裝、零 API Key）
判定方式：同商品專屬 ID（SKU）歷史價格縱向比對，完全不做跨平台橫向比價。
每個商品以「平台名稱_商品專屬ID_規格名稱」為唯一鍵（例如
momo_14137769_單右手把），歷史抓價紀錄保存在 price_history.json，
每輪執行後由 GitHub Actions 寫回並自動 git push；超過 30 天的紀錄自動清除。

資料源（多重備援）：
1. Playwright 無頭瀏覽器直連酷澎／蝦皮／momo 的特賣與搜尋頁
   （雲端 IP 用一般 requests 會被防爬擋下，故用真實瀏覽器抓取）。
2. 飛比價格 Feebee 比價匯流備援：從回傳資料提取原平台專屬商品 ID
   （酷澎 itemId、蝦皮 itemid、momo 商品編號）與規格名稱。
某平台直連抓到 0 筆時自動以備援資料補齊，結束時印出各平台健康度統計。
"""
import html
import json
import os
import re
import statistics
import urllib.parse
import urllib.request
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timedelta, timezone

CATALOG = {
    "3C家電": ["AirPods", "iPhone", "Dyson 吹風機", "Nintendo Switch", "小米手環", "行動電源", "藍牙喇叭", "機械鍵盤", "PS5", "智慧手錶", "掃地機器人", "空氣清淨機"],
    "日用百貨": ["衛生紙", "洗衣球", "洗碗精", "垃圾袋", "保鮮盒", "電動牙刷", "除濕機", "濕紙巾", "牙膏", "沐浴乳", "廚房紙巾", "收納箱"],
    "美妝保養": ["面膜", "防曬乳", "精華液", "護手霜", "卸妝水", "口紅", "香水", "粉底液", "洗面乳", "護髮油", "眼影", "化妝水"],
    "食品飲料": ["咖啡豆", "泡麵", "堅果", "燕麥", "氣泡水", "巧克力", "餅乾", "蜂蜜", "橄欖油", "蛋白粉", "茶包", "果醬"],
    "服飾鞋包": ["運動鞋", "後背包", "短袖T恤", "牛仔褲", "鴨舌帽", "手錶", "太陽眼鏡", "錢包", "洋裝", "外套", "涼鞋", "皮帶"],
}
# 飛比 provider -> (平台代碼, 顯示名稱)
PLATFORM = {
    "coupang": ("coupang", "酷澎 Coupang"),
    "spstore": ("shopee", "蝦皮 Shopee"),
    "spstorevip": ("shopee", "蝦皮 Shopee"),
    "momoshop": ("momo", "momo 購物網"),
}
PLATFORM_LABEL = {"coupang": "酷澎 Coupang", "shopee": "蝦皮 Shopee", "momo": "momo 購物網"}
BAD = re.compile(r"福利品|二手|展示品|拆封|出清|瑕疵|保護殼|保護貼|手機殼|耳機套|配件|零件|維修|代購|預購|訂金|專用|適用於|空盒|說明書|未上架|任選|多規格|規格可選")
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
    if not product_id or spec is None or price < 99 or BAD.search(title):
        return None
    return {
        "uniqueKey": platform + "_" + product_id + "_" + spec,
        "platform": platform, "productId": product_id, "specName": spec,
        "category": category, "keyword": keyword, "title": title,
        "price": price, "url": url, "image": image,
    }


def fetch_feebee(category, keyword):
    # 備援資料源：飛比價格比價匯流，提取原平台專屬 ID 與規格名稱
    url = "https://feebee.com.tw/s/" + urllib.parse.quote(keyword) + "/"
    req = urllib.request.Request(url, headers=HEADERS)
    try:
        page = urllib.request.urlopen(req, timeout=25).read().decode("utf-8", "ignore")
    except Exception:
        return []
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
                        page.goto(url, timeout=30000, wait_until="domcontentloaded")
                        page.wait_for_timeout(2500)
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


def main():
    # 載入同 SKU 歷史價格資料庫
    history = {"updatedAt": None, "items": {}}
    if os.path.exists(HISTORY_FILE):
        try:
            history = json.load(open(HISTORY_FILE, encoding="utf-8"))
        except Exception:
            history = {"updatedAt": None, "items": {}}
    items_db = history.get("items", {})

    # 1) Playwright 直連特賣頁；2) 飛比比價匯流備援（同時串接、互相補齊）
    direct = fetch_direct_playwright()
    jobs = [(c, k) for c, ks in CATALOG.items() for k in ks]
    aggregated = []
    with ThreadPoolExecutor(6) as ex:
        for result in ex.map(lambda j: fetch_feebee(*j), jobs):
            aggregated.extend(result)

    merged = {}
    for item in aggregated:
        merged.setdefault(item["uniqueKey"], item)
    direct_counts = {"coupang": 0, "shopee": 0, "momo": 0}
    for item in direct:
        merged[item["uniqueKey"]] = item  # 直連資料優先
        direct_counts[item["platform"]] += 1
    counts = {"coupang": 0, "shopee": 0, "momo": 0}
    for item in merged.values():
        counts[item["platform"]] += 1
    for platform in counts:
        if direct_counts[platform] == 0:
            print(PLATFORM_LABEL[platform], "直連 0 筆，已自動切換備援（飛比匯流）補齊", counts[platform], "筆")

    deals = {}
    cutoff30 = NOW - timedelta(days=30)
    for key, item in merged.items():
        entry = items_db.get(key, {"records": []})
        records = [r for r in entry.get("records", [])
                   if datetime.fromisoformat(r["t"]) >= cutoff30]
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

    # 容量控制：30 天未再出現的 SKU 整筆清除，避免 price_history.json 肥大
    items_db = {k: v for k, v in items_db.items()
                if datetime.fromisoformat(v.get("lastSeenAt", NOW.isoformat())) >= cutoff30}

    # 合併舊上榜商品：3 天內發現且本輪未出現者保留（本輪出現但不合格者已移除）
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
        elif d["id"] not in merged and seen >= cutoff3:
            deals[d["id"]] = d

    history = {"updatedAt": NOW.isoformat(), "items": items_db}
    with open(HISTORY_FILE, "w", encoding="utf-8") as f:
        json.dump(history, f, ensure_ascii=False, indent=1)
    out = {
        "updatedAt": NOW.isoformat(),
        "health": counts,
        "historySkus": len(items_db),
        "deals": sorted(deals.values(), key=lambda d: d["discoveredAt"], reverse=True),
    }
    with open("data.json", "w", encoding="utf-8") as f:
        json.dump(out, f, ensure_ascii=False, indent=1)

    # 執行健康度檢查 Log
    print("成功寫入歷史庫：酷澎", counts["coupang"], "筆、蝦皮", counts["shopee"],
          "筆、momo", counts["momo"], "筆")
    print("歷史庫共", len(items_db), "個 SKU；本輪合格特價", len(out["deals"]), "筆")


if __name__ == "__main__":
    main()
