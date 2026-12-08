from datetime import datetime, timezone, timedelta
import os
import json
import subprocess
import urllib.request
import urllib.parse
import urllib.error
import feedparser

GNEWS_HOST = ".".join(["news", "google", "com"])
GEMINI_HOST = ".".join(["generativelanguage", "googleapis", "com"])
MC_SITE = "site:" + ".".join(["moneycontrol", "com"])

GOOGLE_NEWS_QUERIES = {
    "Moneycontrol Deals & Stocks": f"{MC_SITE} (deal OR order OR acquires OR stake OR block deal OR shares) when:1d",
    "Indian Stock Order Wins": "(bagged order OR wins order OR contract worth OR MoU OR LOA) (NSE OR BSE OR India stock) when:1d",
    "Indian M&A & Bulk Deals": "(block deal OR bulk deal OR acquisition OR demerger OR buyback OR QIP OR preferential) India stock when:1d",
    "Pharma & Regulatory Alerts": "(USFDA OR SEBI OR penalty OR approval OR raid OR fine) India stock when:1d",
    "Brokerage Calls & Results": "(upgrade OR downgrade OR target price OR Q3 OR Q4 OR profit jumps OR profit drops) NSE stock when:1d",
    "PSU Defence & Infra Deals": "(HAL OR BEL OR RVNL OR IRCTC OR NBCC OR BHEL OR NTPC) (order OR deal OR MoU) when:1d",
    "Global Catalysts": "(Nvidia OR crude oil OR Fed OR US tariff OR China) India stocks when:1d",
}

def build_gnews_url(query):
    params = urllib.parse.urlencode({
        "q": query,
        "hl": "en-IN",
        "gl": "IN",
        "ceid": "IN:en",
    })
    return f"https://{GNEWS_HOST}/rss/search?{params}"

def fetch_rss(url):
    cmd = [
        "curl", "-sL", "--max-time", "15",
        "-H", "User-Agent: Mozilla/5.0 (Linux; Android 14) AppleWebKit/537.36 Chrome/131.0.0.0 Mobile Safari/537.36",
        url
    ]
    raw_xml = subprocess.check_output(cmd)
    return feedparser.parse(raw_xml)

def fetch_headlines(max_items=85):
    news, seen = [], set()
    for label, query in GOOGLE_NEWS_QUERIES.items():
        url = build_gnews_url(query)
        try:
            feed = fetch_rss(url)
            for entry in feed.entries[:15]:
                title = entry.get("title", "").strip()
                if title and title not in seen:
                    seen.add(title)
                    pub = entry.get("published_parsed")
                    if pub:
                        dt_utc = datetime(*pub[:6], tzinfo=timezone.utc)
                        dt_ist = dt_utc.astimezone(timezone(timedelta(hours=5, minutes=30)))
                        pub_str = dt_ist.strftime("%d %b, %I:%M %p IST")
                    else:
                        pub_str = entry.get("published", "Recent")[:22]
                    news.append(f"[{label} | {pub_str}] {title}")
        except Exception as e:
            print(f"[!] Skipped {label}: {e}")
    return news[:max_items]

def get_candidate_models(api_key):
    """Returns all active text-capable Gemini models ordered by speed (Flash first)."""
    list_url = f"https://{GEMINI_HOST}/v1beta/models?key={urllib.parse.quote(api_key)}"
    req = urllib.request.Request(list_url)
    with urllib.request.urlopen(req, timeout=15) as resp:
        models_data = json.loads(resp.read().decode("utf-8"))

    excluded = ("image", "audio", "tts", "embedding", "aqa", "imagen", "veo")
    valid = [
        m["name"] for m in models_data.get("models", [])
        if "generateContent" in m.get("supportedGenerationMethods", [])
        and not any(x in m["name"].lower() for x in excluded)
    ]
    flash_models = sorted([m for m in valid if "flash" in m.lower()], key=lambda x: ("lite" not in x, "latest" in x))
    other_models = [m for m in valid if "flash" not in m.lower()]
    return flash_models + other_models

def classify_with_gemini(articles):
    api_key = os.environ.get("GEMINI_API_KEY", "").strip()
    if not api_key:
        raise ValueError("GEMINI_API_KEY is not set. Run: export GEMINI_API_KEY='AIzaSy...'")

    candidates = get_candidate_models(api_key)
    prompt = (
        "You are an Indian equity intraday momentum analyst tracking NSE/BSE stocks. "
        "Analyze ALL headlines below and extract EVERY distinct Indian listed company (large-cap, mid-cap, and small-cap) involved in deals, order wins, bulk/block deals, M&A, brokerage calls, earnings surprises, "
        "regulatory actions, or global catalysts that will move specific Indian listed companies today. "
        "If a global headline (e.g., Nvidia, crude oil, US tariffs) impacts specific Indian listed stocks, map it to those stocks. "
        "Return a valid JSON array of objects with keys: "
        '"company_name", "nse_ticker", "source", "news_date", "deal_summary", "sentiment" ("Positive", "Negative", or "Neutral"), '
        '"momentum_score" (integer 1-10), and "reason".\n\nHeadlines:\n' + "\n".join(articles)
    )

    payload = json.dumps({
        "contents": [{"parts": [{"text": prompt}]}],
        "generationConfig": {"responseMimeType": "application/json", "temperature": 0.1}
    }).encode("utf-8")

    for model_name in candidates:
        api_url = f"https://{GEMINI_HOST}/v1beta/{model_name}:generateContent?key={urllib.parse.quote(api_key)}"
        req = urllib.request.Request(api_url, data=payload, headers={"Content-Type": "application/json"})
        try:
            with urllib.request.urlopen(req, timeout=45) as resp:
                print(f"Classified using: {model_name}\n")
                data = json.loads(resp.read().decode("utf-8"))
                text = data["candidates"][0]["content"]["parts"][0]["text"]
                return json.loads(text)
        except Exception as e:
            print(f"[!] {model_name} skipped ({type(e).__name__}), trying next model...")
            continue

    raise RuntimeError("All candidate Gemini models are temporarily busy. Try again in a minute.")

if __name__ == "__main__":
    print("Fetching Moneycontrol, Indian & Global feeds...")
    items = fetch_headlines()
    print(f"Collected {len(items)} headlines.")
    if not items:
        print("No headlines collected. Check internet connection.")
        exit(0)

    print("Classifying intraday momentum with Gemini...")
    signals = classify_with_gemini(items)
    positives = sorted([s for s in signals if s.get("sentiment", "").upper() == "POSITIVE"], key=lambda x: x.get("momentum_score", 0), reverse=True)
    negatives = sorted([s for s in signals if s.get("sentiment", "").upper() == "NEGATIVE"], key=lambda x: x.get("momentum_score", 0), reverse=True)

    print("=== [+] POSITIVE MOMENTUM NEWS ===")
    for s in positives:
        print(f"[+] {s.get('company_name')} ({s.get('nse_ticker')}) | Score: {s.get('momentum_score')}/10 [{s.get('source')}]")
        print(f"    Date:   {s.get('news_date', 'N/A')}")
        print(f"    Deal:   {s.get('deal_summary')}")
        print(f"    Reason: {s.get('reason')}\n")

    print("=== [-] NEGATIVE MOMENTUM NEWS ===")
    for s in negatives:
        print(f"[-] {s.get('company_name')} ({s.get('nse_ticker')}) | Score: {s.get('momentum_score')}/10 [{s.get('source')}]")
        print(f"    Date:   {s.get('news_date', 'N/A')}")
        print(f"    Deal:   {s.get('deal_summary')}")
        print(f"    Reason: {s.get('reason')}\n")

def get_intraday_signals(min_score=7):
    """Returns (formatted_report_text, actionable_watchlist) for mis.py."""
    items = fetch_headlines()
    if not items:
        return "No deal-related headlines found.", []

    signals = classify_with_gemini(items)

    positives = sorted(
        [s for s in signals if s.get("sentiment", "").upper() == "POSITIVE"],
        key=lambda x: x.get("momentum_score", 0),
        reverse=True,
    )
    negatives = sorted(
        [s for s in signals if s.get("sentiment", "").upper() == "NEGATIVE"],
        key=lambda x: x.get("momentum_score", 0),
        reverse=True,
    )

    lines = ["=== [+] POSITIVE MOMENTUM NEWS ===\n"]
    for s in positives:
        lines.append(f"[+] {s.get('company_name')} ({s.get('nse_ticker')}) | Score: {s.get('momentum_score')}/10 [{s.get('source')}]")
        lines.append(f"    Date:   {s.get('news_date', 'N/A')}")
        lines.append(f"    Deal:   {s.get('deal_summary')}")
        lines.append(f"    Reason: {s.get('reason')}\n")

    lines.append("=== [-] NEGATIVE MOMENTUM NEWS ===\n")
    for s in negatives:
        lines.append(f"[-] {s.get('company_name')} ({s.get('nse_ticker')}) | Score: {s.get('momentum_score')}/10 [{s.get('source')}]")
        lines.append(f"    Date:   {s.get('news_date', 'N/A')}")
        lines.append(f"    Deal:   {s.get('deal_summary')}")
        lines.append(f"    Reason: {s.get('reason')}\n")

    watchlist = []
    for s in positives + negatives:
        ticker = s.get("nse_ticker", "").strip().upper()
        score = int(s.get("momentum_score", 0))
        sentiment = s.get("sentiment", "").strip().upper()
        if ticker and ticker != "UNKNOWN" and score >= min_score:
            watchlist.append({
                "symbol": f"{ticker}-EQ",
                "raw_ticker": ticker,
                "company": s.get("company_name"),
                "bias": "BUY" if sentiment == "POSITIVE" else "SELL",
                "score": score,
                "news_date": s.get("news_date", ""),
                "catalyst": s.get("deal_summary"),
            })

    return "\n".join(lines), watchlist
