#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
market_risk_monitor.py
Canlı + son 7 günlük grafikler üzerinde son 24 saatin piyasa ve jeopolitik risk
analizini üreten tek parça Python izleme ve analiz motoru.

Kapsam:
- Varlıklar: XAUUSD (Ons Altın), GRAM_24K, GRAM_22K, XAGUSD (Ons Gümüş),
  GRAM_GUMUS, USDTRY, EURTRY, GBPTRY, CNYTRY (+ öncü proxy: Binance PAXGUSDT)
- Kaynaklar: Binance, TCMB (XML + opsiyonel EVDS 3 anahtarı), Harem Altın
  (opsiyonel lisanslı API), Fed, BoE, CBR, PBoC, ülke içi güvenilir kaynaklar,
  BBC, TRT, Al Jazeera, Fox, CNN, CNBC ve ilgili devlet TV/resmi ajansları
- Kategoriler: BORSA, SAVAS, NOTA_DIPLOMATIK, NOTA_KREDI, ENFLASYON, MAKRO_ETKI

Gereksinim: Python 3.10+ (Opsiyonel ama önerilen: `pip install httpx`)
"""

from __future__ import annotations

import argparse
import asyncio
import functools
import html
import json
import logging
import math
import os
import re
import sqlite3
import statistics
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from collections import Counter
from dataclasses import dataclass, field
from datetime import datetime, timedelta, timezone
from email.utils import parsedate_to_datetime
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Dict, List, Literal, Optional, Sequence, Tuple
import hashlib
from bisect import bisect_right

try:
    import httpx  # type: ignore
    HAS_HTTPX = True
except ImportError:
    httpx = None
    HAS_HTTPX = False


# =============================================================================
# 1. YAPILANDIRMA VE SABİTLER
# =============================================================================

TROY_OUNCE_GRAMS = 31.1034768
TR_TZ = timezone(timedelta(hours=3), name="TRT")

Category = Literal[
    "BORSA",
    "SAVAS",
    "NOTA_DIPLOMATIK",
    "NOTA_KREDI",
    "ENFLASYON",
    "MAKRO_ETKI",
]

Direction = Literal["UP", "DOWN", "MIXED"]

ASSET_LABELS: Dict[str, str] = {
    "GRAM_24K": "24 Ayar Gram Altın (TL)",
    "GRAM_22K": "22 Ayar Gram Altın (TL)",
    "XAUUSD": "Ons Altın (USD)",
    "XAGUSD": "Ons Gümüş (USD)",
    "GRAM_GUMUS": "Gram Gümüş (TL)",
    "USDTRY": "Dolar / TL",
    "EURTRY": "Euro / TL",
    "GBPTRY": "İngiliz Sterlini / TL",
    "CNYTRY": "Çin Yuanı / TL",
}

ASSET_ORDER: List[str] = [
    "GRAM_24K",
    "GRAM_22K",
    "XAUUSD",
    "XAGUSD",
    "GRAM_GUMUS",
    "USDTRY",
    "EURTRY",
    "GBPTRY",
    "CNYTRY",
]

SENSITIVITY: Dict[str, Dict[Category, float]] = {
    "XAUUSD":     {"SAVAS": 1.00, "NOTA_DIPLOMATIK": 0.40, "NOTA_KREDI": 0.15, "ENFLASYON": 0.70, "BORSA": 0.65, "MAKRO_ETKI": 0.95},
    "GRAM_24K":   {"SAVAS": 1.15, "NOTA_DIPLOMATIK": 0.55, "NOTA_KREDI": 0.65, "ENFLASYON": 0.80, "BORSA": 0.60, "MAKRO_ETKI": 0.90},
    "GRAM_22K":   {"SAVAS": 1.15, "NOTA_DIPLOMATIK": 0.55, "NOTA_KREDI": 0.65, "ENFLASYON": 0.80, "BORSA": 0.60, "MAKRO_ETKI": 0.90},
    "XAGUSD":     {"SAVAS": 0.85, "NOTA_DIPLOMATIK": 0.30, "NOTA_KREDI": 0.10, "ENFLASYON": 0.65, "BORSA": 0.85, "MAKRO_ETKI": 0.80},
    "GRAM_GUMUS": {"SAVAS": 0.95, "NOTA_DIPLOMATIK": 0.45, "NOTA_KREDI": 0.55, "ENFLASYON": 0.75, "BORSA": 0.85, "MAKRO_ETKI": 0.85},
    "USDTRY":     {"SAVAS": 0.85, "NOTA_DIPLOMATIK": 0.70, "NOTA_KREDI": 0.95, "ENFLASYON": 0.90, "BORSA": 0.60, "MAKRO_ETKI": 1.00},
    "EURTRY":     {"SAVAS": 0.60, "NOTA_DIPLOMATIK": 0.60, "NOTA_KREDI": 0.80, "ENFLASYON": 0.75, "BORSA": 0.45, "MAKRO_ETKI": 0.95},
    "GBPTRY":     {"SAVAS": 0.55, "NOTA_DIPLOMATIK": 0.50, "NOTA_KREDI": 0.75, "ENFLASYON": 0.75, "BORSA": 0.50, "MAKRO_ETKI": 0.95},
    "CNYTRY":     {"SAVAS": 0.45, "NOTA_DIPLOMATIK": 0.50, "NOTA_KREDI": 0.55, "ENFLASYON": 0.60, "BORSA": 0.65, "MAKRO_ETKI": 0.95},
}

ASSET_COUNTRY_MAP: Dict[str, set[str]] = {
    "USDTRY": {"US", "TR"},
    "EURTRY": {"EU", "TR"},
    "GBPTRY": {"UK", "TR"},
    "CNYTRY": {"CN", "TR"},
    "GRAM_24K": {"TR", "US", "CN", "RU"},
    "GRAM_22K": {"TR", "US", "CN", "RU"},
    "GRAM_GUMUS": {"TR", "US", "CN", "RU"},
    "XAUUSD": {"US", "CN", "RU", "UK"},
    "XAGUSD": {"US", "CN", "RU"},
}

SOURCE_TRUST: Dict[str, float] = {
    "CENTRAL_BANK_OFFICIAL": 1.00,  # Fed, TCMB, BoE, CBR, PBoC
    "TIER1_WIRE_DOMESTIC":   0.90,  # BLS, BEA, ONS, NBS, Caixin, Reuters, AP, Interfax
    "MARKET_DATA_FEED":      0.88,  # Binance, Bloomberg HT, Harem Altın, Bigpara
    "GLOBAL_MEDIA":          0.80,  # BBC, Al Jazeera, CNBC, Fox, CNN
    "STATE_TV_AGENCY":       0.65,  # TRT, CGTN, RT, TASS, RIA, Xinhua, VOA/PBS
}

DEFAULT_UA = (
    "Mozilla/5.0 (compatible; MarketRiskMonitor/1.0; "
    "+https://example.local/risk-monitor)"
)


# =============================================================================
# 2. VERİ MODELLERİ
# =============================================================================

@dataclass(frozen=True)
class FeedConfig:
    name: str
    url: str
    source_type: str      # SOURCE_TRUST anahtarı
    source_block: str     # "OFFICIAL" | "WESTERN" | "TR_MENA" | "RU_CN"
    default_country: str  # "TR" | "US" | "CN" | "RU" | "UK" | "EU" | "GLOBAL"
    lang: str = "en"
    note: str = ""


@dataclass
class PriceBar:
    ts: datetime
    open: float
    high: float
    low: float
    close: float
    source: str = ""


@dataclass
class RawNewsItem:
    ts: datetime
    title: str
    summary: str
    url: str
    feed: FeedConfig


@dataclass
class NewsEvent:
    cluster_id: str
    first_ts: datetime
    last_ts: datetime
    category: Category
    direction: Direction
    severity: float
    countries: List[str]
    source_blocks: List[str]
    source_types: List[str]
    sources: List[str]
    headline: str
    urls: List[str] = field(default_factory=list)
    unverified_bias: bool = False
    lexical_vec: Dict[str, float] = field(default_factory=dict, repr=False)


# =============================================================================
# 3. KAYNAK LİSTESİ (MERKEZ BANKALARI, MEDYA, DEVLET TV, PİYASA HABERLERİ)
# =============================================================================

def _gnews_rss(query: str, hl: str = "en-US", gl: str = "US", ceid: str = "US:en") -> str:
    """Açık/güncel RSS sağlamayan kaynaklar için Google News RSS sorgu filtresi."""
    q = urllib.parse.quote(query)
    return f"https://news.google.com/rss/search?q={q}&hl={hl}&gl={gl}&ceid={ceid}"


def build_default_feeds() -> List[FeedConfig]:
    """
    Not: Bazı yayın kuruluşlarının RSS uç noktaları zamanla taşınabilir veya
    bölgesel kısıtlama uygulayabilir; erişilemeyen beslemeler akışı durdurmaz,
    dashboard üzerinde kaynak sağlığı bölümünde raporlanır.
    """
    return [
        # --- Resmi Merkez Bankaları ---
        FeedConfig(
            name="Fed_FOMC",
            url="https://www.federalreserve.gov/feeds/press_monetary.xml",
            source_type="CENTRAL_BANK_OFFICIAL",
            source_block="OFFICIAL",
            default_country="US",
            lang="en",
        ),
        FeedConfig(
            name="BoE_News",
            url="https://www.bankofengland.co.uk/rss/news",
            source_type="CENTRAL_BANK_OFFICIAL",
            source_block="OFFICIAL",
            default_country="UK",
            lang="en",
        ),
        FeedConfig(
            name="BoE_Publications",
            url="https://www.bankofengland.co.uk/rss/publications",
            source_type="CENTRAL_BANK_OFFICIAL",
            source_block="OFFICIAL",
            default_country="UK",
            lang="en",
        ),
        FeedConfig(
            name="CBR_RU_Press",
            url="https://www.cbr.ru/rss/RssPress",
            source_type="CENTRAL_BANK_OFFICIAL",
            source_block="OFFICIAL",
            default_country="RU",
            lang="ru",
            note="Rusça akış İngilizce sürümden önce düşer.",
        ),
        FeedConfig(
            name="CBR_EN_News",
            url="https://www.cbr.ru/rss/EngRssNews",
            source_type="CENTRAL_BANK_OFFICIAL",
            source_block="OFFICIAL",
            default_country="RU",
            lang="en",
        ),
        FeedConfig(
            name="CBR_EN_Press",
            url="https://www.cbr.ru/rss/EngRssPress",
            source_type="CENTRAL_BANK_OFFICIAL",
            source_block="OFFICIAL",
            default_country="RU",
            lang="en",
        ),
        FeedConfig(
            name="TCMB_Proxy_TR",
            url=_gnews_rss('(site:tcmb.gov.tr OR "TCMB" OR "PPK" OR "faiz kararı") when:2d', "tr", "TR", "TR:tr"),
            source_type="CENTRAL_BANK_OFFICIAL",
            source_block="OFFICIAL",
            default_country="TR",
            lang="tr",
            note="Resmi duyurular için opsiyonel doğrudan sayfa/EVDS 3 eklenebilir.",
        ),
        FeedConfig(
            name="PBoC_China_Watch",
            url=_gnews_rss('(site:pbc.gov.cn OR "PBOC" OR "People\'s Bank of China" OR "中国人民银行") when:2d', "en-US", "US", "US:en"),
            source_type="CENTRAL_BANK_OFFICIAL",
            source_block="OFFICIAL",
            default_country="CN",
            lang="zh",
            note="PBoC sabit açık RSS sunmadığından haber/watcher filtresi kullanılır.",
        ),
        # --- Ülke İçi Güvenilir Kaynaklar (ABD / Çin / Rusya / İngiltere / TR) ---
        FeedConfig(
            name="US_BLS_BEA_Reuters",
            url=_gnews_rss('(site:bls.gov OR site:bea.gov OR site:reuters.com) (CPI OR PPI OR PCE OR inflation OR Fed OR tariff OR stocks) when:2d'),
            source_type="TIER1_WIRE_DOMESTIC",
            source_block="WESTERN",
            default_country="US",
        ),
        FeedConfig(
            name="CN_NBS_Caixin",
            url=_gnews_rss('(site:caixinglobal.com OR site:stats.gov.cn OR "Caixin" OR "NBS China") (inflation OR CPI OR yuan OR stimulus OR tariff OR PBOC) when:2d'),
            source_type="TIER1_WIRE_DOMESTIC",
            source_block="RU_CN",
            default_country="CN",
        ),
        FeedConfig(
            name="RU_Interfax_Kommersant",
            url=_gnews_rss('(site:interfax.ru OR site:kommersant.ru) (инфляция OR ЦБ OR санкции OR рубль OR ставка OR война) when:2d', "ru", "RU", "RU:ru"),
            source_type="TIER1_WIRE_DOMESTIC",
            source_block="RU_CN",
            default_country="RU",
            lang="ru",
        ),
        FeedConfig(
            name="UK_ONS_FT",
            url=_gnews_rss('(site:ons.gov.uk OR site:ft.com) (UK inflation OR Bank of England OR gilt OR sterling OR FTSE) when:2d', "en-GB", "GB", "GB:en"),
            source_type="TIER1_WIRE_DOMESTIC",
            source_block="WESTERN",
            default_country="UK",
        ),
        # --- TR Piyasa Medyası (Bloomberg HT, Bigpara, Harem Altın haberleri) ---
        FeedConfig(
            name="TR_Market_Media",
            url=_gnews_rss('(site:bloomberght.com OR site:bigpara.hurriyet.com.tr OR "Harem Altın") (altın OR döviz OR dolar OR enflasyon OR BIST OR nota OR savaş) when:2d', "tr", "TR", "TR:tr"),
            source_type="MARKET_DATA_FEED",
            source_block="TR_MENA",
            default_country="TR",
            lang="tr",
        ),
        # --- Küresel Haber Ağları ---
        FeedConfig(
            name="BBC_World",
            url="https://feeds.bbci.co.uk/news/world/rss.xml",
            source_type="GLOBAL_MEDIA",
            source_block="WESTERN",
            default_country="UK",
        ),
        FeedConfig(
            name="Al_Jazeera",
            url="https://www.aljazeera.com/xml/rss/all.xml",
            source_type="GLOBAL_MEDIA",
            source_block="TR_MENA",
            default_country="GLOBAL",
        ),
        FeedConfig(
            name="CNN_Filter",
            url=_gnews_rss('site:cnn.com (war OR inflation OR stocks OR Fed OR tariff OR sanctions OR downgrade OR embassy) when:2d'),
            source_type="GLOBAL_MEDIA",
            source_block="WESTERN",
            default_country="US",
            note="Klasik rss.cnn.com güncellenmeyi durdurduğu için Google News filtresi.",
        ),
        FeedConfig(
            name="Fox_Filter",
            url=_gnews_rss('site:foxnews.com (war OR inflation OR stocks OR Fed OR tariff OR sanctions OR downgrade) when:2d'),
            source_type="GLOBAL_MEDIA",
            source_block="WESTERN",
            default_country="US",
        ),
        FeedConfig(
            name="CNBC_Filter",
            url=_gnews_rss('site:cnbc.com (Fed OR inflation OR stocks OR gold OR oil OR tariff OR yields OR China) when:2d'),
            source_type="GLOBAL_MEDIA",
            source_block="WESTERN",
            default_country="US",
        ),
        # --- Devlet TV ve Resmi Ajanslar ---
        FeedConfig(
            name="TRT_Haber",
            url="https://www.trthaber.com/sondakika.rss",
            source_type="STATE_TV_AGENCY",
            source_block="TR_MENA",
            default_country="TR",
            lang="tr",
        ),
        FeedConfig(
            name="CGTN_World",
            url="https://www.cgtn.com/subscribe/rss/section/world.xml",
            source_type="STATE_TV_AGENCY",
            source_block="RU_CN",
            default_country="CN",
        ),
        FeedConfig(
            name="CGTN_Business",
            url="https://www.cgtn.com/subscribe/rss/section/business.xml",
            source_type="STATE_TV_AGENCY",
            source_block="RU_CN",
            default_country="CN",
        ),
        FeedConfig(
            name="TASS_RU",
            url="https://tass.ru/rss/v2.xml",
            source_type="STATE_TV_AGENCY",
            source_block="RU_CN",
            default_country="RU",
            lang="ru",
        ),
        FeedConfig(
            name="TASS_EN",
            url="https://tass.com/rss/v2.xml",
            source_type="STATE_TV_AGENCY",
            source_block="RU_CN",
            default_country="RU",
        ),
        FeedConfig(
            name="RT_World",
            url="https://www.rt.com/rss/",
            source_type="STATE_TV_AGENCY",
            source_block="RU_CN",
            default_country="RU",
        ),
        FeedConfig(
            name="RIA_RU",
            url="https://ria.ru/export/rss2/index.xml",
            source_type="STATE_TV_AGENCY",
            source_block="RU_CN",
            default_country="RU",
            lang="ru",
        ),
        FeedConfig(
            name="US_VOA_PBS",
            url=_gnews_rss('(site:voanews.com OR site:pbs.org) (war OR sanctions OR diplomat OR inflation OR Fed OR China OR Russia) when:2d'),
            source_type="STATE_TV_AGENCY",
            source_block="WESTERN",
            default_country="US",
        ),
    ]


# =============================================================================
# 4. SQLITE VERİTABANI KATMANI
# =============================================================================

class RiskStorage:
    def __init__(self, db_path: Path) -> None:
        self.db_path = db_path
        self.conn = sqlite3.connect(str(db_path))
        self.conn.row_factory = sqlite3.Row
        self._init_schema()

    def _init_schema(self) -> None:
        self.conn.executescript(
            """
            CREATE TABLE IF NOT EXISTS price_bars (
                asset TEXT NOT NULL,
                ts INTEGER NOT NULL,
                open REAL NOT NULL,
                high REAL NOT NULL,
                low REAL NOT NULL,
                close REAL NOT NULL,
                source TEXT NOT NULL,
                PRIMARY KEY (asset, ts)
            );
            CREATE INDEX IF NOT EXISTS idx_bars_asset_ts ON price_bars(asset, ts);

            CREATE TABLE IF NOT EXISTS news_events (
                cluster_id TEXT PRIMARY KEY,
                first_ts INTEGER NOT NULL,
                last_ts INTEGER NOT NULL,
                category TEXT NOT NULL,
                direction TEXT NOT NULL,
                severity REAL NOT NULL,
                countries_json TEXT NOT NULL,
                blocks_json TEXT NOT NULL,
                types_json TEXT NOT NULL,
                sources_json TEXT NOT NULL,
                headline TEXT NOT NULL,
                urls_json TEXT NOT NULL,
                unverified_bias INTEGER NOT NULL,
                vec_json TEXT NOT NULL
            );
            CREATE INDEX IF NOT EXISTS idx_news_last_ts ON news_events(last_ts);

            CREATE TABLE IF NOT EXISTS feed_cache (
                name TEXT PRIMARY KEY,
                etag TEXT,
                last_modified TEXT,
                status TEXT NOT NULL,
                last_checked INTEGER NOT NULL,
                item_count INTEGER NOT NULL DEFAULT 0
            );

            CREATE TABLE IF NOT EXISTS risk_snapshots (
                asset TEXT NOT NULL,
                ts INTEGER NOT NULL,
                risk_score REAL NOT NULL,
                level TEXT NOT NULL,
                tech_score REAL NOT NULL,
                event_score REAL NOT NULL,
                div_score REAL NOT NULL,
                metrics_json TEXT NOT NULL,
                PRIMARY KEY (asset, ts)
            );
            """
        )
        self.conn.commit()

    def upsert_bars(self, asset: str, bars: Sequence[PriceBar]) -> None:
        rows = [
            (asset, int(b.ts.timestamp()), b.open, b.high, b.low, b.close, b.source)
            for b in bars
        ]
        if not rows:
            return
        self.conn.executemany(
            """
            INSERT OR REPLACE INTO price_bars (asset, ts, open, high, low, close, source)
            VALUES (?, ?, ?, ?, ?, ?, ?)
            """,
            rows,
        )
        self.conn.commit()

    def load_bars_since(self, asset: str, since_ts: datetime) -> List[PriceBar]:
        cur = self.conn.execute(
            """
            SELECT ts, open, high, low, close, source
            FROM price_bars
            WHERE asset = ? AND ts >= ?
            ORDER BY ts ASC
            """,
            (asset, int(since_ts.timestamp())),
        )
        return [
            PriceBar(
                ts=datetime.fromtimestamp(r["ts"], tz=timezone.utc),
                open=r["open"],
                high=r["high"],
                low=r["low"],
                close=r["close"],
                source=r["source"],
            )
            for r in cur.fetchall()
        ]

    def load_feed_cache(self, name: str) -> Tuple[Optional[str], Optional[str]]:
        row = self.conn.execute(
            "SELECT etag, last_modified FROM feed_cache WHERE name = ?",
            (name,),
        ).fetchone()
        if not row:
            return None, None
        return row["etag"], row["last_modified"]

    def save_feed_cache(
        self,
        name: str,
        etag: Optional[str],
        last_modified: Optional[str],
        status: str,
        item_count: int,
    ) -> None:
        self.conn.execute(
            """
            INSERT OR REPLACE INTO feed_cache
                (name, etag, last_modified, status, last_checked, item_count)
            VALUES (?, ?, ?, ?, ?, ?)
            """,
            (name, etag, last_modified, status, int(time.time()), item_count),
        )
        self.conn.commit()

    def load_feed_health(self) -> List[dict]:
        rows = self.conn.execute(
            "SELECT name, status, last_checked, item_count FROM feed_cache ORDER BY name ASC"
        ).fetchall()
        return [dict(r) for r in rows]

    def load_events_since(self, since_ts: datetime) -> List[NewsEvent]:
        rows = self.conn.execute(
            "SELECT * FROM news_events WHERE last_ts >= ? ORDER BY last_ts DESC",
            (int(since_ts.timestamp()),),
        ).fetchall()
        out: List[NewsEvent] = []
        for r in rows:
            out.append(
                NewsEvent(
                    cluster_id=r["cluster_id"],
                    first_ts=datetime.fromtimestamp(r["first_ts"], tz=timezone.utc),
                    last_ts=datetime.fromtimestamp(r["last_ts"], tz=timezone.utc),
                    category=r["category"],
                    direction=r["direction"],
                    severity=r["severity"],
                    countries=json.loads(r["countries_json"]),
                    source_blocks=json.loads(r["blocks_json"]),
                    source_types=json.loads(r["types_json"]),
                    sources=json.loads(r["sources_json"]),
                    headline=r["headline"],
                    urls=json.loads(r["urls_json"]),
                    unverified_bias=bool(r["unverified_bias"]),
                    lexical_vec=json.loads(r["vec_json"]),
                )
            )
        return out

    def save_events(self, events: Sequence[NewsEvent]) -> None:
        rows = [
            (
                ev.cluster_id,
                int(ev.first_ts.timestamp()),
                int(ev.last_ts.timestamp()),
                ev.category,
                ev.direction,
                ev.severity,
                json.dumps(ev.countries, ensure_ascii=False),
                json.dumps(ev.source_blocks, ensure_ascii=False),
                json.dumps(ev.source_types, ensure_ascii=False),
                json.dumps(ev.sources, ensure_ascii=False),
                ev.headline,
                json.dumps(ev.urls, ensure_ascii=False),
                int(ev.unverified_bias),
                json.dumps(ev.lexical_vec, ensure_ascii=False),
            )
            for ev in events
        ]
        if not rows:
            return
        self.conn.executemany(
            """
            INSERT OR REPLACE INTO news_events (
                cluster_id, first_ts, last_ts, category, direction, severity,
                countries_json, blocks_json, types_json, sources_json,
                headline, urls_json, unverified_bias, vec_json
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            """,
            rows,
        )
        self.conn.commit()

    def save_snapshot(self, asset: str, ts: datetime, result: dict) -> None:
        comp = result["components"]
        self.conn.execute(
            """
            INSERT OR REPLACE INTO risk_snapshots
                (asset, ts, risk_score, level, tech_score, event_score, div_score, metrics_json)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?)
            """,
            (
                asset,
                int(ts.timestamp()),
                result["risk_score"],
                result["level"],
                comp["technical"],
                comp["news_event"],
                comp["spread_divergence"],
                json.dumps(result["metrics"], ensure_ascii=False),
            ),
        )
        self.conn.commit()

    def prune_old(self, keep_days: int = 14) -> None:
        cutoff = int((datetime.now(timezone.utc) - timedelta(days=keep_days)).timestamp())
        self.conn.execute("DELETE FROM price_bars WHERE ts < ?", (cutoff,))
        self.conn.execute("DELETE FROM news_events WHERE last_ts < ?", (cutoff,))
        self.conn.execute("DELETE FROM risk_snapshots WHERE ts < ?", (cutoff,))
        self.conn.commit()

    def close(self) -> None:
        self.conn.close()


# =============================================================================
# 5. HTTP YARDIMCISI (HTTPX + STDLIB URLLIB GERİ DÖNÜŞÜ)
# =============================================================================

@dataclass
class HttpResp:
    status: int
    content: bytes
    headers: Dict[str, str]


class AsyncHttpFetcher:
    def __init__(self, timeout_sec: float = 12.0, concurrency: int = 8) -> None:
        self.timeout_sec = timeout_sec
        self.sem = asyncio.Semaphore(concurrency)
        self._client = None

    async def __aenter__(self) -> "AsyncHttpFetcher":
        if HAS_HTTPX:
            self._client = httpx.AsyncClient(
                timeout=self.timeout_sec,
                follow_redirects=True,
                headers={"User-Agent": DEFAULT_UA},
            )
        return self

    async def __aexit__(self, exc_type, exc, tb) -> None:
        if self._client is not None:
            await self._client.aclose()

    def _urllib_get(self, url: str, headers: Dict[str, str]) -> HttpResp:
        req = urllib.request.Request(url, headers={"User-Agent": DEFAULT_UA, **headers})
        try:
            with urllib.request.urlopen(req, timeout=self.timeout_sec) as resp:
                hdrs = {k.lower(): v for k, v in resp.headers.items()}
                return HttpResp(status=resp.status, content=resp.read(), headers=hdrs)
        except urllib.error.HTTPError as e:
            hdrs = {k.lower(): v for k, v in (e.headers.items() if e.headers else [])}
            return HttpResp(status=e.code, content=e.read() or b"", headers=hdrs)

    async def get(self, url: str, headers: Optional[Dict[str, str]] = None) -> HttpResp:
        req_headers = headers or {}
        async with self.sem:
            if self._client is not None:
                resp = await self._client.get(url, headers=req_headers)
                hdrs = {k.lower(): v for k, v in resp.headers.items()}
                return HttpResp(status=resp.status_code, content=resp.content, headers=hdrs)
            return await asyncio.to_thread(self._urllib_get, url, req_headers)


def decode_bytes(raw: bytes, content_type: str = "") -> str:
    candidates: List[str] = []
    m_ct = re.search(r"charset=([a-zA-Z0-9_\-]+)", content_type, flags=re.IGNORECASE)
    if m_ct:
        candidates.append(m_ct.group(1))
    m_xml = re.search(rb'encoding=["\']([a-zA-Z0-9_\-]+)["\']', raw[:256], flags=re.IGNORECASE)
    if m_xml:
        candidates.append(m_xml.group(1).decode("ascii", errors="ignore"))
    candidates.extend(["utf-8", "windows-1251", "iso-8859-9"])
    for enc in candidates:
        try:
            return raw.decode(enc)
        except (UnicodeDecodeError, LookupError):
            continue
    return raw.decode("utf-8", errors="replace")


# =============================================================================
# 6. PİYASA VERİSİ TOPLAYICILAR (BİNANCE, TCMB, SPOT/YAHOO, HAREM API)
# =============================================================================

async def fetch_binance_klines(
    fetcher: AsyncHttpFetcher,
    symbol: str = "PAXGUSDT",
    interval: str = "1h",
    limit: int = 168,
    futures: bool = False,
) -> List[PriceBar]:
    base = "https://fapi.binance.com/fapi/v1/klines" if futures else "https://api.binance.com/api/v3/klines"
    url = f"{base}?symbol={symbol}&interval={interval}&limit={limit}"
    source_tag = f"Binance_{'FUT' if futures else 'SPOT'}_{symbol}"
    try:
        resp = await fetcher.get(url)
        if resp.status != 200:
            logging.warning("%s HTTP %s", source_tag, resp.status)
            return []
        data = json.loads(resp.content.decode("utf-8"))
        bars: List[PriceBar] = []
        for row in data:
            ts = datetime.fromtimestamp(int(row[0]) / 1000.0, tz=timezone.utc)
            bars.append(
                PriceBar(
                    ts=ts,
                    open=float(row[1]),
                    high=float(row[2]),
                    low=float(row[3]),
                    close=float(row[4]),
                    source=source_tag,
                )
            )
        return bars
    except Exception as exc:
        logging.warning("%s hata: %s", source_tag, exc)
        return []


async def fetch_yahoo_7d_bars(
    fetcher: AsyncHttpFetcher,
    symbols: Sequence[str],
    source_label: str,
) -> List[PriceBar]:
    for sym in symbols:
        enc_sym = urllib.parse.quote(sym)
        url = f"https://query1.finance.yahoo.com/v8/finance/chart/{enc_sym}?range=7d&interval=1h"
        try:
            resp = await fetcher.get(url)
            if resp.status != 200:
                continue
            payload = json.loads(resp.content.decode("utf-8"))
            results = payload.get("chart", {}).get("result") or []
            if not results:
                continue
            res0 = results[0]
            timestamps = res0.get("timestamp") or []
            quote = (res0.get("indicators", {}).get("quote") or [{}])[0]
            opens = quote.get("open") or []
            highs = quote.get("high") or []
            lows = quote.get("low") or []
            closes = quote.get("close") or []
            bars: List[PriceBar] = []
            for ts_i, o, h, l, c in zip(timestamps, opens, highs, lows, closes):
                if None in (ts_i, o, h, l, c):
                    continue
                if c <= 0:
                    continue
                bars.append(
                    PriceBar(
                        ts=datetime.fromtimestamp(int(ts_i), tz=timezone.utc),
                        open=float(o),
                        high=float(max(o, h, l, c)),
                        low=float(min(o, h, l, c)),
                        close=float(c),
                        source=f"{source_label}:{sym}",
                    )
                )
            if bars:
                return bars
        except Exception as exc:
            logging.warning("Yahoo %s hata: %s", sym, exc)
    return []


async def fetch_tcmb_today_fx(fetcher: AsyncHttpFetcher) -> Dict[str, float]:
    """TCMB günlük gösterge satış kurlarını çeker (USD, EUR, GBP, CNY)."""
    url = "https://www.tcmb.gov.tr/kurlar/today.xml"
    rates: Dict[str, float] = {}
    try:
        resp = await fetcher.get(url)
        if resp.status != 200:
            logging.warning("TCMB today.xml HTTP %s", resp.status)
            return rates
        xml_text = decode_bytes(resp.content, resp.headers.get("content-type", ""))
        root = ET.fromstring(re.sub(r"[\x00-\x08\x0b\x0c\x0e-\x1f]", "", xml_text))
        wanted = {"USD", "EUR", "GBP", "CNY"}
        for cur in root.findall(".//Currency"):
            code = cur.attrib.get("Kod", "").upper()
            if code not in wanted:
                continue
            unit_txt = (cur.findtext("Unit") or "1").strip()
            sell_txt = (cur.findtext("ForexSelling") or "").strip().replace(",", ".")
            if not sell_txt:
                sell_txt = (cur.findtext("BanknoteSelling") or "").strip().replace(",", ".")
            if sell_txt:
                unit = float(unit_txt) if unit_txt else 1.0
                rates[f"{code}TRY"] = float(sell_txt) / max(unit, 1.0)
    except Exception as exc:
        logging.warning("TCMB XML hata: %s", exc)
    return rates


async def fetch_optional_harem_physical_gram(fetcher: AsyncHttpFetcher) -> Optional[float]:
    """
    Lisanslı ticari altın veri sağlayıcısı (ör. Harem Altın API) için ortam değişkeni kancası.
    HAREM_API_URL döndürdüğü JSON içinde `gram_24k_ask` / `ask` / `satis` alanını okur.
    """
    api_url = os.getenv("HAREM_API_URL", "").strip()
    if not api_url:
        return None
    headers: Dict[str, str] = {}
    api_key = os.getenv("HAREM_API_KEY", "").strip()
    if api_key:
        headers["Authorization"] = f"Bearer {api_key}"
    try:
        resp = await fetcher.get(api_url, headers=headers)
        if resp.status != 200:
            logging.warning("HAREM_API_URL HTTP %s", resp.status)
            return None
        data = json.loads(resp.content.decode("utf-8"))
        for key in ("gram_24k_ask", "ALTIN", "ask", "satis"):
            val = data.get(key)
            if isinstance(val, (int, float)) and val > 0:
                return float(val)
            if isinstance(val, dict):
                for sub in ("satis", "ask", "sell"):
                    sv = val.get(sub)
                    if sv is not None:
                        return float(str(sv).replace(",", "."))
    except Exception as exc:
        logging.warning("Harem API hata: %s", exc)
    return None


def derive_gram_gold(
    xau_usd: float,
    usd_try: float,
    physical_spread_pct: float = 0.0,
    labor_premium_22k_pct: float = 0.0,
) -> Tuple[float, float]:
    """Ons Altın ve USD/TRY üzerinden 24 ve 22 ayar gram altın değerini hesaplar."""
    base_24k = (xau_usd * usd_try) / TROY_OUNCE_GRAMS
    gram_24k = base_24k * (1.0 + physical_spread_pct)
    gram_22k = gram_24k * 0.916 * (1.0 + labor_premium_22k_pct)
    return gram_24k, gram_22k


def _asof_bar(sorted_bars: Sequence[PriceBar], ts_list: Sequence[float], target_ts: datetime) -> Optional[PriceBar]:
    if not sorted_bars:
        return None
    idx = bisect_right(ts_list, target_ts.timestamp()) - 1
    return sorted_bars[max(0, idx)]


def derive_cross_bars(
    metal_bars: Sequence[PriceBar],
    usdtry_bars: Sequence[PriceBar],
    divisor: float,
    multiplier: float,
    source_tag: str,
) -> List[PriceBar]:
    if not metal_bars or not usdtry_bars:
        return []
    fx_sorted = sorted(usdtry_bars, key=lambda b: b.ts)
    fx_ts = [b.ts.timestamp() for b in fx_sorted]
    out: List[PriceBar] = []
    for mb in sorted(metal_bars, key=lambda b: b.ts):
        fb = _asof_bar(fx_sorted, fx_ts, mb.ts)
        if fb is None:
            continue
        o = (mb.open * fb.open / divisor) * multiplier
        c = (mb.close * fb.close / divisor) * multiplier
        h = (mb.high * fb.high / divisor) * multiplier
        l = (mb.low * fb.low / divisor) * multiplier
        out.append(
            PriceBar(
                ts=mb.ts,
                open=o,
                high=max(o, h, l, c),
                low=min(o, h, l, c),
                close=c,
                source=source_tag,
            )
        )
    return out


# =============================================================================
# 7. HABER TOPLAMA, SINIFLANDIRMA, TEKİLLEŞTİRME VE YANLILIK ANALİZİ
# =============================================================================

_TAG_RE = re.compile(r"<[^>]+>")
_WS_RE = re.compile(r"\s+")


def clean_text(raw: str) -> str:
    txt = html.unescape(raw or "")
    txt = _TAG_RE.sub(" ", txt)
    return _WS_RE.sub(" ", txt).strip()


def parse_pub_date(raw_date: str, fallback: datetime) -> datetime:
    if not raw_date:
        return fallback
    txt = raw_date.strip()
    try:
        dt = parsedate_to_datetime(txt)
        return dt.astimezone(timezone.utc) if dt.tzinfo else dt.replace(tzinfo=timezone.utc)
    except Exception:
        pass
    try:
        iso = txt.replace("Z", "+00:00")
        dt = datetime.fromisoformat(iso)
        return dt.astimezone(timezone.utc) if dt.tzinfo else dt.replace(tzinfo=timezone.utc)
    except Exception:
        return fallback


def parse_feed_xml(xml_bytes: bytes, content_type: str, feed: FeedConfig) -> List[RawNewsItem]:
    now = datetime.now(timezone.utc)
    text = decode_bytes(xml_bytes, content_type)
    text = re.sub(r"[\x00-\x08\x0b\x0c\x0e-\x1f]", "", text)
    try:
        root = ET.fromstring(text)
    except ET.ParseError as exc:
        logging.warning("RSS parse hatası (%s): %s", feed.name, exc)
        return []

    items: List[RawNewsItem] = []

    def _find_text(el: ET.Element, tags: Sequence[str]) -> str:
        for tag in tags:
            found = el.find(f".//{{*}}{tag}")
            if found is not None and found.text:
                return found.text
        return ""

    # RSS 2.0 / 1.0 <item>
    rss_items = root.findall(".//{*}item")
    for el in rss_items:
        title = clean_text(_find_text(el, ("title",)))
        summary = clean_text(_find_text(el, ("description", "summary", "encoded")))
        link = _find_text(el, ("link",)).strip()
        date_str = _find_text(el, ("pubDate", "date", "updated", "published"))
        if title:
            items.append(RawNewsItem(parse_pub_date(date_str, now), title, summary[:400], link, feed))

    # Atom <entry>
    if not items:
        for el in root.findall(".//{*}entry"):
            title = clean_text(_find_text(el, ("title",)))
            summary = clean_text(_find_text(el, ("summary", "content")))
            link = ""
            for link_el in el.findall(".//{*}link"):
                href = link_el.attrib.get("href", "").strip()
                if href:
                    link = href
                    break
            date_str = _find_text(el, ("published", "updated", "date"))
            if title:
                items.append(RawNewsItem(parse_pub_date(date_str, now), title, summary[:400], link, feed))

    return items


async def fetch_single_feed(
    fetcher: AsyncHttpFetcher,
    storage: RiskStorage,
    feed: FeedConfig,
) -> List[RawNewsItem]:
    etag, last_mod = storage.load_feed_cache(feed.name)
    hdrs: Dict[str, str] = {}
    if etag:
        hdrs["If-None-Match"] = etag
    if last_mod:
        hdrs["If-Modified-Since"] = last_mod
    try:
        resp = await fetcher.get(feed.url, headers=hdrs)
        if resp.status == 304:
            storage.save_feed_cache(feed.name, etag, last_mod, "304_NOT_MODIFIED", 0)
            return []
        if resp.status != 200:
            storage.save_feed_cache(feed.name, etag, last_mod, f"HTTP_{resp.status}", 0)
            return []
        parsed = parse_feed_xml(resp.content, resp.headers.get("content-type", ""), feed)
        storage.save_feed_cache(
            feed.name,
            resp.headers.get("etag", etag),
            resp.headers.get("last-modified", last_mod),
            "OK",
            len(parsed),
        )
        return parsed
    except Exception as exc:
        logging.warning("Feed %s hata: %s", feed.name, exc)
        storage.save_feed_cache(feed.name, etag, last_mod, "ERROR", 0)
        return []


def _norm_lower(text: str) -> str:
    # Türkçe İ/I küçültme uyumunu korurken diğer dilleri bozma
    return text.replace("İ", "i").lower()


# (ASCII/kelime bazlı regex kuralları, alt-dize/çok dilli ifadeler)
CATEGORY_PATTERNS: Dict[Category, Tuple[Tuple[str, ...], Tuple[str, ...]]] = {
    "SAVAS": (
        (r"\bwar\b", r"\bstrike(s)?\b", r"\bmissile(s)?\b", r"\bdrone(s)?\b", r"\bsanction(s)?\b", r"\bembargo\b", r"\bblockade\b", r"\battack(s)?\b", r"\binvasion\b"),
        ("savaş", "çatışma", "füze", "iha", "saldırı", "ambargo", "yaptırım", "boğaz kapat", "seferberlik", "askerî", "война", "удар", "ракет", "санкци", "атак", "战争", "袭击", "导弹", "制裁", "冲突"),
    ),
    "NOTA_DIPLOMATIK": (
        (r"\bdiplomatic note\b", r"\bprotest note\b", r"\bsummons ambassador\b", r"\bformal protest\b", r"\bpersona non grata\b", r"\bnota\b"),
        ("diplomatik nota", "protesto notası", "büyükelçi çağır", "büyükelçiyi çağırdı", "nota verdi", "нота протеста", "посла вызвали", "外交照会", "召见大使", "抗议照会"),
    ),
    "NOTA_KREDI": (
        (r"\bdowngrade(d|s)?\b", r"\bcredit watch\b", r"\boutlook negative\b", r"\bmoody's\b", r"\bfitch\b", r"\bs&p\b", r"\bcredit rating\b"),
        ("kredi notu", "not indirimi", "görünüm negatif", "kredi derecelendirme", "кредитный рейтинг", "понизил рейтинг", "下调评级", "主权信用"),
    ),
    "ENFLASYON": (
        (r"\bcpi\b", r"\bppi\b", r"\bpce\b", r"\binflation\b", r"\bstagflation\b", r"\bconsumer price\b"),
        ("enflasyon", "tüfe", "üfe", "çekirdek enflasyon", "инфляци", "ипц", "потребительские цены", "通胀", "物价", "消费者价格"),
    ),
    "BORSA": (
        (r"\bbist\b", r"\bs&p 500\b", r"\bnasdaq\b", r"\bftse\b", r"\bcsi 300\b", r"\bmoex\b", r"\bcircuit breaker\b", r"\bsell-off\b", r"\bstock crash\b", r"\bequity plunge\b", r"\bwall street\b"),
        ("borsa", "devre kesici", "sert satış", "çöküş", "hisse senedi", "bist 100", "бирж", "обвал акций", "股市", "熔断", "暴跌"),
    ),
    "MAKRO_ETKI": (
        (r"\bfomc\b", r"\bfed\b", r"\bboe\b", r"\bcbr\b", r"\bpboc\b", r"\brrr\b", r"\btariff(s)?\b", r"\brate hike\b", r"\brate cut\b", r"\binterest rate\b", r"\bhawkish\b", r"\bdovish\b", r"\bswap\b"),
        ("faiz kararı", "politika faizi", "merkez bankası", "tcmb", "ppk", "gümrük tarife", "zorunlu karşılık", "rezerv", "ключевая ставка", "центробанк", "пошлин", "降息", "加息", "央行", "关税", "降准"),
    ),
}

URGENCY_TERMS = (
    "acil", "son dakika", "sürpriz", "devre kesici", "şok", "kriz", "tırman",
    "breaking", "urgent", "emergency", "surprise", "surge", "plunge", "crash", "escalat",
    "экстренн", "срочно", "обвал", "кризис", "紧急", "暴跌", "突发", "升级",
)

COUNTRY_KEYWORDS: Dict[str, Tuple[str, ...]] = {
    "TR": ("türkiye", "turkey", "ankara", "tcmb", "ppk", "bist", "lira", "tl ", "эрдоган", "турци", "土耳其"),
    "US": ("u.s.", "united states", "abd ", "washington", "federal reserve", "fomc", "powell", "trump", "bls", "wall street", "сша", "фрс", "美国", "美联储"),
    "CN": ("china", "çin", "beijing", "pboc", "yuan", "rmb", "cnh", "cny", "caixin", "кита", "юань", "中国", "人民银行", "人民币"),
    "RU": ("russia", "rusya", "moscow", "kremlin", "cbr", "ruble", "moex", "росси", "цб рф", "рубл", "俄罗斯", "卢布"),
    "UK": ("uk ", "britain", "england", "london", "ingiltere", "boe", "bank of england", "sterling", "gilt", "ftse", "великобритан", "英国", "英镑"),
    "EU": ("eurozone", "ecb", "european union", "avrupa", "euro", "brussels", "ес ", "евро", "欧元区", "欧洲央行"),
}


def classify_item(item: RawNewsItem) -> Optional[Tuple[Category, Direction, float, List[str]]]:
    text = _norm_lower(f"{item.title} {item.summary}")
    scores: Dict[Category, int] = {}

    for cat, (regexes, substrings) in CATEGORY_PATTERNS.items():
        hits = 0
        for pat in regexes:
            if re.search(pat, text, flags=re.IGNORECASE):
                hits += 1
        for sub in substrings:
            if sub in text:
                hits += 1
        if hits > 0:
            scores[cat] = hits

    if not scores:
        # Resmi merkez bankası basın duyuruları her zaman MAKRO_ETKI olarak alınır
        if item.feed.source_type == "CENTRAL_BANK_OFFICIAL":
            scores["MAKRO_ETKI"] = 1
        else:
            return None

    best_cat: Category = max(scores.items(), key=lambda kv: (kv[1], 1 if kv[0] in ("SAVAS", "NOTA_KREDI") else 0))[0]
    hit_count = scores[best_cat]
    urgency_hits = sum(1 for u in URGENCY_TERMS if u in text)

    base_sev = {
        "SAVAS": 0.62,
        "NOTA_KREDI": 0.60,
        "MAKRO_ETKI": 0.50,
        "ENFLASYON": 0.48,
        "BORSA": 0.46,
        "NOTA_DIPLOMATIK": 0.44,
    }[best_cat]
    severity = max(0.20, min(1.00, base_sev + 0.08 * min(hit_count - 1, 3) + 0.08 * min(urgency_hits, 2)))

    if best_cat in ("SAVAS", "NOTA_DIPLOMATIK", "NOTA_KREDI"):
        direction: Direction = "UP"  # Güvenli liman / FX baskısı varsayılanı
    elif best_cat == "ENFLASYON":
        direction = "UP" if any(w in text for w in ("rise", "surge", "higher", "hot", "yüksel", "beklenti üstü", "рост", "上涨")) else "MIXED"
    elif best_cat == "BORSA":
        direction = "DOWN" if any(w in text for w in ("crash", "plunge", "sell-off", "fall", "drop", "satış", "düşüş", "çöküş", "обвал", "暴跌")) else "MIXED"
    else:
        direction = "MIXED"

    countries = [c for c, kws in COUNTRY_KEYWORDS.items() if any(k in text for k in kws)]
    if not countries and item.feed.default_country != "GLOBAL":
        countries = [item.feed.default_country]
    if not countries:
        countries = ["GLOBAL"]

    return best_cat, direction, round(severity, 3), countries


def build_lexical_vector(text: str) -> Dict[str, float]:
    """Düşük bağımlılıklı tekilleştirme için kelime + karakter 3-gram TF vektörü."""
    cleaned = re.sub(r"[^\w\u4e00-\u9fff\u0400-\u04ff]+", " ", _norm_lower(text)).strip()
    if not cleaned:
        return {}
    tokens = cleaned.split()
    feats: Counter[str] = Counter(f"w:{t}" for t in tokens if len(t) >= 3)
    compact = cleaned.replace(" ", "")
    for i in range(max(0, len(compact) - 2)):
        feats[f"c:{compact[i:i+3]}"] += 1
    top = feats.most_common(60)
    norm = math.sqrt(sum(v * v for _, v in top))
    if norm == 0:
        return {}
    return {k: round(v / norm, 4) for k, v in top}


def cosine_sim(v1: Dict[str, float], v2: Dict[str, float]) -> float:
    if not v1 or not v2:
        return 0.0
    if len(v1) > len(v2):
        v1, v2 = v2, v1
    return sum(val * v2.get(k, 0.0) for k, val in v1.items())


def is_unverified_single_state_media(source_blocks: Sequence[str], source_types: Sequence[str]) -> bool:
    return len(set(source_blocks)) == 1 and set(source_types) == {"STATE_TV_AGENCY"}


def cluster_news_events(
    raw_items: Sequence[RawNewsItem],
    existing_events: List[NewsEvent],
    window_minutes: int = 30,
    sim_threshold: float = 0.45,  # Yoğun embedding kullanırsanız 0.85 yapın
) -> List[NewsEvent]:
    clusters = list(existing_events)
    now = datetime.now(timezone.utc)
    cutoff = now - timedelta(hours=36)

    for item in sorted(raw_items, key=lambda x: x.ts):
        if item.ts < cutoff or item.ts > now + timedelta(minutes=10):
            continue
        classified = classify_item(item)
        if classified is None:
            continue
        cat, direction, severity, countries = classified
        vec = build_lexical_vector(item.title)

        matched: Optional[NewsEvent] = None
        best_sim = 0.0
        for ev in clusters:
            if ev.category != cat:
                continue
            dt_min = abs((item.ts - ev.last_ts).total_seconds()) / 60.0
            if dt_min > window_minutes:
                continue
            # URL birebir aynıysa doğrudan aynı olay say
            if item.url and item.url in ev.urls:
                matched = ev
                best_sim = 1.0
                break
            sim = cosine_sim(vec, ev.lexical_vec)
            if sim >= sim_threshold and sim > best_sim:
                best_sim = sim
                matched = ev

        if matched is not None:
            if item.feed.name not in matched.sources:
                matched.sources.append(item.feed.name)
            if item.feed.source_block not in matched.source_blocks:
                matched.source_blocks.append(item.feed.source_block)
            if item.feed.source_type not in matched.source_types:
                matched.source_types.append(item.feed.source_type)
            if item.url and item.url not in matched.urls:
                matched.urls.append(item.url)
            for c in countries:
                if c not in matched.countries:
                    matched.countries.append(c)
            matched.first_ts = min(matched.first_ts, item.ts)
            matched.last_ts = max(matched.last_ts, item.ts)
            matched.severity = max(matched.severity, severity)
            matched.unverified_bias = is_unverified_single_state_media(
                matched.source_blocks, matched.source_types
            )
        else:
            cid_seed = f"{cat}|{int(item.ts.timestamp())}|{item.title[:80]}"
            cid = hashlib.sha1(cid_seed.encode("utf-8")).hexdigest()[:12]
            blocks = [item.feed.source_block]
            types = [item.feed.source_type]
            clusters.append(
                NewsEvent(
                    cluster_id=cid,
                    first_ts=item.ts,
                    last_ts=item.ts,
                    category=cat,
                    direction=direction,
                    severity=severity,
                    countries=countries,
                    source_blocks=blocks,
                    source_types=types,
                    sources=[item.feed.name],
                    headline=item.title,
                    urls=[item.url] if item.url else [],
                    unverified_bias=is_unverified_single_state_media(blocks, types),
                    lexical_vec=vec,
                )
            )
    return clusters


# =============================================================================
# 8. RİSK SKORU MOTORU (SON 24 SAAT / 7 GÜNLÜK REFERANS)
# =============================================================================

def compute_confirmation_factor(event: NewsEvent) -> float:
    base_trust = max((SOURCE_TRUST.get(t, 0.5) for t in event.source_types), default=0.5)
    if "CENTRAL_BANK_OFFICIAL" in event.source_types:
        return 1.20
    unique_blocks = len(set(event.source_blocks))
    if event.unverified_bias:
        return base_trust * 0.85
    if unique_blocks >= 2:
        return min(1.25, base_trust * (1.0 + 0.15 * (unique_blocks - 1)))
    return base_trust


def compute_technical_risk(bars_7d: Sequence[PriceBar]) -> Tuple[float, dict]:
    if len(bars_7d) < 2:
        last_close = bars_7d[-1].close if bars_7d else 0.0
        return 0.0, {
            "last_price": round(last_close, 4),
            "chg_24h_pct": 0.0,
            "chg_7d_pct": 0.0,
            "atr_ratio": 1.0,
            "z_score_7d": 0.0,
            "swing_24h_pct": 0.0,
        }

    now = bars_7d[-1].ts
    bars_24h = [b for b in bars_7d if b.ts >= now - timedelta(hours=24)] or list(bars_7d[-24:])
    closes_7d = [b.close for b in bars_7d]
    mu_7d = statistics.mean(closes_7d)
    sd_7d = max(statistics.pstdev(closes_7d), 1e-9)

    ranges_7d = [(b.high - b.low) / max(b.close, 1e-9) for b in bars_7d]
    ranges_24h = [(b.high - b.low) / max(b.close, 1e-9) for b in bars_24h]
    atr_ratio = statistics.mean(ranges_24h) / max(statistics.mean(ranges_7d), 1e-9)

    last_close = bars_7d[-1].close
    z_score = abs(last_close - mu_7d) / sd_7d
    low_24h = min(b.low for b in bars_24h)
    high_24h = max(b.high for b in bars_24h)
    swing_24h = (high_24h - low_24h) / max(low_24h, 1e-9)

    ref_24h = bars_24h[0].open or bars_24h[0].close
    ref_7d = bars_7d[0].open or bars_7d[0].close
    chg_24h_pct = ((last_close - ref_24h) / max(ref_24h, 1e-9)) * 100.0
    chg_7d_pct = ((last_close - ref_7d) / max(ref_7d, 1e-9)) * 100.0

    raw = (
        0.45 * max(0.0, atr_ratio - 0.8)
        + 0.35 * max(0.0, z_score - 0.5) * 0.5
        + 0.20 * (swing_24h / 0.02)
    )
    tech_score = max(0.0, min(1.0, math.tanh(raw / 1.4)))

    return tech_score, {
        "last_price": round(last_close, 4),
        "chg_24h_pct": round(chg_24h_pct, 2),
        "chg_7d_pct": round(chg_7d_pct, 2),
        "atr_ratio": round(atr_ratio, 2),
        "z_score_7d": round(z_score, 2),
        "swing_24h_pct": round(swing_24h * 100.0, 2),
    }


def compute_event_risk(
    asset: str,
    events: Sequence[NewsEvent],
    now: datetime,
    half_life_hours: float = 6.0,
    k: float = 0.7,
) -> Tuple[float, List[dict]]:
    lam = math.log(2.0) / half_life_hours
    impact_sum = 0.0
    drivers: List[dict] = []
    relevant_countries = ASSET_COUNTRY_MAP.get(asset, set())

    for ev in events:
        age_hours = (now - ev.last_ts).total_seconds() / 3600.0
        if age_hours < -0.5 or age_hours > 24.0:
            continue
        age_hours = max(0.0, age_hours)
        sens = SENSITIVITY[asset][ev.category]
        conf = compute_confirmation_factor(ev)
        country_boost = 1.35 if (set(ev.countries) & relevant_countries) else 0.85
        decay = math.exp(-lam * age_hours)
        contribution = ev.severity * conf * sens * country_boost * decay
        impact_sum += contribution
        drivers.append({
            "cluster_id": ev.cluster_id,
            "ts": ev.last_ts.isoformat(),
            "headline": ev.headline,
            "category": ev.category,
            "contribution": round(contribution, 3),
            "age_h": round(age_hours, 1),
            "unverified_bias": ev.unverified_bias,
            "url": ev.urls[0] if ev.urls else "",
        })

    event_score = 1.0 - math.exp(-k * impact_sum)
    drivers.sort(key=lambda d: d["contribution"], reverse=True)
    return event_score, drivers[:3]


def compute_binance_spot_spread_z(
    paxg_bars: Sequence[PriceBar],
    xau_bars: Sequence[PriceBar],
) -> Tuple[float, Optional[float]]:
    if not paxg_bars or not xau_bars:
        return 0.0, None
    xau_sorted = sorted(xau_bars, key=lambda b: b.ts)
    xau_ts = [b.ts.timestamp() for b in xau_sorted]
    spreads: List[float] = []
    for pb in sorted(paxg_bars, key=lambda b: b.ts):
        xb = _asof_bar(xau_sorted, xau_ts, pb.ts)
        if xb is None or xb.close <= 0:
            continue
        spreads.append(((pb.close - xb.close) / xb.close) * 100.0)
    if len(spreads) < 12:
        return 0.0, spreads[-1] if spreads else None
    latest = spreads[-1]
    base = spreads[:-1]
    mu = statistics.mean(base)
    sd = max(statistics.pstdev(base), 0.05)
    return abs(latest - mu) / sd, round(latest, 3)


def calculate_asset_risk(
    asset: str,
    bars_7d: Sequence[PriceBar],
    events_24h: Sequence[NewsEvent],
    now: datetime,
    spread_z_score: float = 0.0,
    data_status: str = "OK",
) -> dict:
    tech, metrics = compute_technical_risk(bars_7d)
    ev_risk, top_drivers = compute_event_risk(asset, events_24h, now)
    div_risk = max(0.0, min(1.0, math.tanh(max(0.0, spread_z_score) / 2.5)))

    score = round(100.0 * (0.45 * tech + 0.40 * ev_risk + 0.15 * div_risk), 1)
    score = max(0.0, min(100.0, score))
    level = (
        "KRİTİK" if score >= 75
        else "YÜKSEK" if score >= 55
        else "İZLE" if score >= 30
        else "DÜŞÜK"
    )
    return {
        "asset": asset,
        "label": ASSET_LABELS[asset],
        "data_status": data_status,
        "risk_score": score,
        "level": level,
        "components": {
            "technical": round(tech * 100.0, 1),
            "news_event": round(ev_risk * 100.0, 1),
            "spread_divergence": round(div_risk * 100.0, 1),
        },
        "metrics": metrics,
        "top_24h_drivers": top_drivers,
    }


# =============================================================================
# 9. ETKİLEŞİMLİ HTML DASHBOARD (CANLI + 7G GRAFİK + 24S RİSK PİNLERİ)
# =============================================================================

def _safe_url(url: str) -> str:
    return url if url.startswith(("http://", "https://")) else "#"


def _render_svg_chart(
    bars: Sequence[PriceBar],
    drivers: Sequence[dict],
    accent_color: str,
) -> str:
    w, h = 420, 128
    pad_l, pad_r, pad_t, pad_b = 10, 10, 16, 18
    if len(bars) < 2:
        return (
            f'<svg viewBox="0 0 {w} {h}" class="chart-svg">'
            f'<text x="{w/2}" y="{h/2}" text-anchor="middle" fill="#8b949e" font-size="12">'
            'Yeterli 7 günlük fiyat verisi alınamadı</text></svg>'
        )

    ts_vals = [b.ts.timestamp() for b in bars]
    t_min, t_max = min(ts_vals), max(ts_vals)
    t_span = max(t_max - t_min, 1.0)

    closes = [b.close for b in bars]
    p_min, p_max = min(closes), max(closes)
    if abs(p_max - p_min) < 1e-9:
        p_min *= 0.999
        p_max *= 1.001
    p_pad = (p_max - p_min) * 0.08
    p_lo, p_hi = p_min - p_pad, p_max + p_pad
    p_span = max(p_hi - p_lo, 1e-9)

    def x_of(t: float) -> float:
        return pad_l + ((t - t_min) / t_span) * (w - pad_l - pad_r)

    def y_of(p: float) -> float:
        return pad_t + (1.0 - (p - p_lo) / p_span) * (h - pad_t - pad_b)

    # Son 24 saatlik vurgu alanı
    x_24 = x_of(max(t_min, t_max - 86400.0))
    w_24 = max(0.0, (w - pad_r) - x_24)

    # 7 günlük ortalama çizgisi
    mu = statistics.mean(closes)
    y_mu = y_of(mu)

    pts = " ".join(f"{x_of(b.ts.timestamp()):.1f},{y_of(b.close):.1f}" for b in bars)
    area_pts = (
        f"{x_of(ts_vals[0]):.1f},{h - pad_b} "
        + pts
        + f" {x_of(ts_vals[-1]):.1f},{h - pad_b}"
    )

    pins_svg: List[str] = []
    for drv in drivers:
        try:
            dt = datetime.fromisoformat(drv["ts"])
            t_ev = dt.timestamp()
        except Exception:
            continue
        if t_ev < t_min or t_ev > t_max:
            continue
        xp = x_of(t_ev)
        pin_color = "#f85149" if drv["category"] in ("SAVAS", "NOTA_KREDI") else "#d29922"
        tip = html.escape(f"[{drv['category']}] {drv['headline']} (katkı: {drv['contribution']})")
        pins_svg.append(
            f'<g><title>{tip}</title>'
            f'<line x1="{xp:.1f}" y1="{pad_t}" x2="{xp:.1f}" y2="{h - pad_b}" '
            f'stroke="{pin_color}" stroke-width="1" stroke-dasharray="2,2" opacity="0.75"/>'
            f'<circle cx="{xp:.1f}" cy="{pad_t - 4}" r="4" fill="{pin_color}" stroke="#0d1117" stroke-width="1"/></g>'
        )

    return f"""
    <svg viewBox="0 0 {w} {h}" class="chart-svg" role="img">
      <rect x="{x_24:.1f}" y="{pad_t}" width="{w_24:.1f}" height="{h - pad_t - pad_b}" fill="rgba(248,81,73,0.10)"/>
      <line x1="{pad_l}" y1="{y_mu:.1f}" x2="{w - pad_r}" y2="{y_mu:.1f}" stroke="#484f58" stroke-width="1" stroke-dasharray="4,4"/>
      <polygon points="{area_pts}" fill="{accent_color}" opacity="0.14"/>
      <polyline fill="none" stroke="{accent_color}" stroke-width="2" points="{pts}"/>
      {''.join(pins_svg)}
      <text x="{pad_l}" y="{h - 4}" fill="#8b949e" font-size="9">7G Başlangıç</text>
      <text x="{x_24 + 2:.1f}" y="{h - 4}" fill="#f85149" font-size="9">Son 24S</text>
      <text x="{w - pad_r}" y="{h - 4}" text-anchor="end" fill="#8b949e" font-size="9">Canlı</text>
    </svg>
    """


def render_dashboard_html(
    report: dict,
    bars_by_asset: Dict[str, List[PriceBar]],
    auto_refresh_sec: int,
) -> str:
    level_colors = {
        "KRİTİK": "#f85149",
        "YÜKSEK": "#db6d28",
        "İZLE": "#d29922",
        "DÜŞÜK": "#3fb950",
    }

    cards_html: List[str] = []
    for item in report["assets"]:
        asset = item["asset"]
        lvl_col = level_colors.get(item["level"], "#8b949e")
        chg24 = item["metrics"]["chg_24h_pct"]
        chg7d = item["metrics"]["chg_7d_pct"]
        line_col = "#3fb950" if chg24 >= 0 else "#f85149"
        svg = _render_svg_chart(bars_by_asset.get(asset, []), item["top_24h_drivers"], line_col)
        price = item["metrics"]["last_price"]
        unit = "TL" if ("TRY" in asset or "GRAM" in asset) else "USD"
        comp = item["components"]

        drv_lines = "".join(
            f'<li><span class="cat">{html.escape(d["category"])}</span> '
            f'<a href="{html.escape(_safe_url(d["url"]))}" target="_blank" rel="noopener">'
            f'{html.escape(d["headline"][:95])}</a></li>'
            for d in item["top_24h_drivers"]
        ) or '<li class="muted">Son 24 saatte anlamlı haber tetikleyicisi yok.</li>'

        cards_html.append(f"""
        <section class="card">
          <div class="card-head">
            <div>
              <h3>{html.escape(item["label"])}</h3>
              <div class="price">{price:,.2f} <span>{unit}</span></div>
              <div class="deltas">
                <span class="{'pos' if chg24 >= 0 else 'neg'}">24S: {chg24:+.2f}%</span>
                <span class="{'pos' if chg7d >= 0 else 'neg'}">7G: {chg7d:+.2f}%</span>
                <span class="status-tag">{html.escape(item["data_status"])}</span>
              </div>
            </div>
            <div class="badge" style="border-color:{lvl_col};color:{lvl_col}">
              <div class="score">{item["risk_score"]:.1f}</div>
              <div class="lvl">{html.escape(item["level"])}</div>
            </div>
          </div>
          {svg}
          <div class="bars">
            <div>Teknik <span>{comp["technical"]:.0f}</span><div class="bar"><i style="width:{comp['technical']}%;background:#58a6ff"></i></div></div>
            <div>Haber <span>{comp["news_event"]:.0f}</span><div class="bar"><i style="width:{comp['news_event']}%;background:#db6d28"></i></div></div>
            <div>Makas <span>{comp["spread_divergence"]:.0f}</span><div class="bar"><i style="width:{comp['spread_divergence']}%;background:#a371f7"></i></div></div>
          </div>
          <ul class="drivers">{drv_lines}</ul>
        </section>
        """)

    news_rows: List[str] = []
    for ev in report["events_24h"][:40]:
        dt_tr = datetime.fromisoformat(ev["last_ts"]).astimezone(TR_TZ).strftime("%d.%m %H:%M")
        bias_badge = (
            '<span class="pill warn">TEYİTSİZ / TEK DEVLET MEDYASI</span>'
            if ev["unverified_bias"]
            else '<span class="pill ok">RESMİ</span>'
            if "CENTRAL_BANK_OFFICIAL" in ev["source_types"]
            else '<span class="pill info">ÇOKLU/STANDART</span>'
        )
        link = _safe_url(ev["urls"][0]) if ev["urls"] else "#"
        news_rows.append(
            f"<tr>"
            f"<td>{html.escape(dt_tr)}</td>"
            f"<td><span class='cat'>{html.escape(ev['category'])}</span></td>"
            f"<td>{ev['severity']:.2f}</td>"
            f"<td>{bias_badge}</td>"
            f"<td>{html.escape(', '.join(ev['countries']))}</td>"
            f"<td>{html.escape(', '.join(ev['sources'][:4]))}</td>"
            f"<td><a href='{html.escape(link)}' target='_blank' rel='noopener'>{html.escape(ev['headline'])}</a></td>"
            f"</tr>"
        )

    feed_badges = " ".join(
        f'<span class="feed-pill {"ok" if f["status"] in ("OK", "304_NOT_MODIFIED") else "bad"}">'
        f'{html.escape(f["name"])}: {html.escape(f["status"])}</span>'
        for f in report["feed_health"]
    )

    meta_refresh = (
        f'<meta http-equiv="refresh" content="{auto_refresh_sec}">'
        if auto_refresh_sec > 0
        else ""
    )
    meta = report["meta"]
    return f"""<!DOCTYPE html>
<html lang="tr">
<head>
<meta charset="utf-8">
{meta_refresh}
<title>Canlı Piyasa ve Jeopolitik Risk Paneli</title>
<style>
  body {{ margin:0; font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, sans-serif; background:#0d1117; color:#c9d1d9; padding:18px; }}
  h1, h2, h3 {{ margin:0; }}
  a {{ color:#58a6ff; text-decoration:none; }} a:hover {{ text-decoration:underline; }}
  .topbar {{ display:flex; flex-wrap:wrap; justify-content:space-between; align-items:center; gap:12px; border-bottom:1px solid #30363d; padding-bottom:12px; margin-bottom:16px; }}
  .meta-line {{ font-size:13px; color:#8b949e; margin-top:4px; }}
  .grid {{ display:grid; grid-template-columns:repeat(auto-fill, minmax(360px, 1fr)); gap:14px; margin-bottom:20px; }}
  .card {{ background:#161b22; border:1px solid #30363d; border-radius:10px; padding:14px; }}
  .card-head {{ display:flex; justify-content:space-between; gap:10px; margin-bottom:8px; }}
  .card h3 {{ font-size:15px; color:#f0f6fc; }}
  .price {{ font-size:22px; font-weight:700; color:#f0f6fc; margin:2px 0; }} .price span {{ font-size:12px; color:#8b949e; }}
  .deltas {{ display:flex; gap:8px; font-size:12px; align-items:center; flex-wrap:wrap; }}
  .pos {{ color:#3fb950; }} .neg {{ color:#f85149; }}
  .status-tag {{ background:#21262d; padding:1px 6px; border-radius:4px; color:#8b949e; font-size:11px; }}
  .badge {{ border:2px solid; border-radius:8px; padding:4px 10px; text-align:center; min-width:64px; height:fit-content; }}
  .badge .score {{ font-size:20px; font-weight:700; line-height:1.1; }} .badge .lvl {{ font-size:10px; letter-spacing:.5px; }}
  .chart-svg {{ width:100%; height:auto; background:#0d1117; border:1px solid #21262d; border-radius:6px; margin:6px 0; }}
  .bars {{ display:grid; grid-template-columns:repeat(3,1fr); gap:8px; font-size:11px; color:#8b949e; margin:6px 0; }}
  .bars span {{ float:right; color:#c9d1d9; }}
  .bar {{ height:5px; background:#21262d; border-radius:3px; overflow:hidden; margin-top:3px; }} .bar i {{ display:block; height:100%; }}
  .drivers {{ list-style:none; margin:8px 0 0; padding:0; font-size:12px; line-height:1.4; }}
  .drivers li {{ padding:3px 0; border-top:1px solid #21262d; }}
  .muted {{ color:#8b949e; }}
  .cat {{ font-size:10px; background:#30363d; color:#f0f6fc; padding:2px 5px; border-radius:4px; white-space:nowrap; }}
  .panel {{ background:#161b22; border:1px solid #30363d; border-radius:10px; padding:14px; margin-bottom:16px; overflow-x:auto; }}
  table {{ width:100%; border-collapse:collapse; font-size:12px; }}
  th, td {{ text-align:left; padding:7px 8px; border-bottom:1px solid #21262d; vertical-align:top; }}
  th {{ color:#8b949e; font-weight:600; }}
  .pill {{ font-size:10px; padding:2px 6px; border-radius:10px; white-space:nowrap; }}
  .pill.warn {{ background:rgba(248,81,73,0.18); color:#ff7b72; }}
  .pill.ok {{ background:rgba(63,185,80,0.18); color:#56d364; }}
  .pill.info {{ background:rgba(88,166,255,0.16); color:#79c0ff; }}
  .feed-pill {{ display:inline-block; margin:2px; padding:2px 6px; border-radius:4px; font-size:10px; border:1px solid #30363d; }}
  .feed-pill.ok {{ color:#56d364; }} .feed-pill.bad {{ color:#ff7b72; }}
</style>
</head>
<body>
  <div class="topbar">
    <div>
      <h1>Canlı &amp; 7 Günlük Piyasa / Jeopolitik Risk Analiz Paneli</h1>
      <div class="meta-line">
        Güncelleme (TR): {html.escape(meta["generated_at_tr"])} |
        Hafta sonu proxy: {"AKTİF (Binance PAXGUSDT)" if meta["weekend_proxy_mode"] else "Pasif"} |
        Binance–Spot makası: {html.escape(str(meta["binance_spot_spread_pct"]))}% |
        Fiziki Harem API farkı: {html.escape(str(meta["physical_spread_pct"]))}%
      </div>
    </div>
  </div>
  <div class="grid">{''.join(cards_html)}</div>
  <div class="panel">
    <h2 style="font-size:16px;margin-bottom:10px;">Son 24 Saatin Tekilleştirilmiş Haber ve Risk Olayları ({len(report["events_24h"])})</h2>
    <table>
      <thead><tr><th>Saat (TR)</th><th>Kategori</th><th>Şiddet</th><th>Teyit / Yanlılık</th><th>Ülkeler</th><th>Kaynaklar</th><th>Başlık</th></tr></thead>
      <tbody>{''.join(news_rows) or '<tr><td colspan="7" class="muted">Son 24 saatte eşleşen olay bulunamadı.</td></tr>'}</tbody>
    </table>
  </div>
  <div class="panel">
    <h2 style="font-size:14px;margin-bottom:8px;">Kaynak Sağlık Durumu</h2>
    <div>{feed_badges}</div>
  </div>
</body>
</html>"""


# =============================================================================
# 10. ANA DÖNGÜ (ORCHESTRATOR)
# =============================================================================

async def run_cycle(
    fetcher: AsyncHttpFetcher,
    storage: RiskStorage,
    feeds: Sequence[FeedConfig],
    out_dir: Path,
    auto_refresh_sec: int,
) -> dict:
    now = datetime.now(timezone.utc)
    since_7d = now - timedelta(days=7)
    since_36h = now - timedelta(hours=36)

    # 1) Fiyat kaynaklarını paralel topla
    paxg_task = fetch_binance_klines(fetcher, "PAXGUSDT", "1h", 168, futures=False)
    xau_task = fetch_yahoo_7d_bars(fetcher, ("XAUUSD=X", "GC=F"), "SPOT_XAU")
    xag_task = fetch_yahoo_7d_bars(fetcher, ("XAGUSD=X", "SI=F"), "SPOT_XAG")
    usd_task = fetch_yahoo_7d_bars(fetcher, ("USDTRY=X",), "FX")
    eur_task = fetch_yahoo_7d_bars(fetcher, ("EURTRY=X",), "FX")
    gbp_task = fetch_yahoo_7d_bars(fetcher, ("GBPTRY=X",), "FX")
    cny_task = fetch_yahoo_7d_bars(fetcher, ("CNYTRY=X",), "FX")
    tcmb_task = fetch_tcmb_today_fx(fetcher)
    harem_task = fetch_optional_harem_physical_gram(fetcher)

    feed_tasks = [fetch_single_feed(fetcher, storage, f) for f in feeds]

    results = await asyncio.gather(
        paxg_task, xau_task, xag_task, usd_task, eur_task, gbp_task, cny_task,
        tcmb_task, harem_task, *feed_tasks,
    )
    paxg_bars, xau_bars, xag_bars, usd_bars, eur_bars, gbp_bars, cny_bars = results[:7]
    tcmb_rates: Dict[str, float] = results[7]
    harem_gram_24k: Optional[float] = results[8]
    all_raw_news: List[RawNewsItem] = [item for sub in results[9:] for item in sub]

    # DB'ye taze barları kaydet, eski verilerle tamamla (ör. geçici kesinti koruması)
    fetched_map = {
        "PAXGUSDT": paxg_bars,
        "XAUUSD": xau_bars,
        "XAGUSD": xag_bars,
        "USDTRY": usd_bars,
        "EURTRY": eur_bars,
        "GBPTRY": gbp_bars,
        "CNYTRY": cny_bars,
    }
    bars_by_asset: Dict[str, List[PriceBar]] = {}
    for asset, bars in fetched_map.items():
        if bars:
            storage.upsert_bars(asset, bars)
        bars_by_asset[asset] = storage.load_bars_since(asset, since_7d)

    # TCMB günlük kuru varsa ve FX serisi eksikse son nokta olarak ekle
    for pair in ("USDTRY", "EURTRY", "GBPTRY", "CNYTRY"):
        rate = tcmb_rates.get(pair)
        if rate and not bars_by_asset[pair]:
            fallback_bar = PriceBar(ts=now, open=rate, high=rate, low=rate, close=rate, source="TCMB_DAILY")
            storage.upsert_bars(pair, [fallback_bar])
            bars_by_asset[pair] = [fallback_bar]

    # Hafta sonu / kapalı piyasa kontrolü: USDTRY eskiyken Binance PAXG tazeyse proxy devrede
    paxg_all = bars_by_asset["PAXGUSDT"]
    xau_all = bars_by_asset["XAUUSD"]
    usd_all = bars_by_asset["USDTRY"]

    weekend_proxy_mode = False
    if usd_all and paxg_all:
        fx_age_h = (now - usd_all[-1].ts).total_seconds() / 3600.0
        paxg_age_h = (now - paxg_all[-1].ts).total_seconds() / 3600.0
        if fx_age_h > 3.0 and paxg_age_h < 2.0:
            weekend_proxy_mode = True

    # Ons Altın için birincil spot, yoksa/hafta sonuysa PAXGUSDT proxy
    gold_source_bars = paxg_all if (weekend_proxy_mode or not xau_all) else xau_all
    gold_status = "BINANCE_PROXY" if (weekend_proxy_mode or not xau_all) else "SPOT"
    if not xau_all and paxg_all:
        bars_by_asset["XAUUSD"] = paxg_all

    # 22/24 Ayar Gram Altın ve Gram Gümüş türetimi
    default_phys_spread = float(os.getenv("PHYSICAL_SPREAD_PCT", "0.0"))
    labor_22k_pct = float(os.getenv("LABOR_PREMIUM_22K_PCT", "0.0"))

    base_24_bars = derive_cross_bars(
        gold_source_bars, usd_all, TROY_OUNCE_GRAMS, 1.0 + default_phys_spread, "DERIVED_24K"
    )
    physical_spread_pct: Optional[float] = None
    physical_spread_z = 0.0
    if harem_gram_24k and base_24_bars:
        screen_24k = base_24_bars[-1].close
        physical_spread_pct = round(((harem_gram_24k - screen_24k) / max(screen_24k, 1e-9)) * 100.0, 2)
        physical_spread_z = abs(physical_spread_pct) / 1.5  # %1.5 üzeri fiziki prim -> anlamlı sapma

    bars_by_asset["GRAM_24K"] = base_24_bars
    bars_by_asset["GRAM_22K"] = derive_cross_bars(
        gold_source_bars,
        usd_all,
        TROY_OUNCE_GRAMS,
        (1.0 + default_phys_spread) * 0.916 * (1.0 + labor_22k_pct),
        "DERIVED_22K",
    )
    bars_by_asset["GRAM_GUMUS"] = derive_cross_bars(
        bars_by_asset["XAGUSD"], usd_all, TROY_OUNCE_GRAMS, 1.0, "DERIVED_AG"
    )

    # 2) Binance–Spot ayrışma Z-skoru
    paxg_spot_z, paxg_spot_spread_pct = compute_binance_spot_spread_z(paxg_all, xau_all)

    # 3) Haber tekilleştirme ve 24 saatlik olay listesi
    existing_events = storage.load_events_since(since_36h)
    merged_events = cluster_news_events(all_raw_news, existing_events)
    storage.save_events(merged_events)
    events_24h = [e for e in merged_events if (now - e.last_ts).total_seconds() <= 86400]
    events_24h.sort(key=lambda e: (e.last_ts, e.severity), reverse=True)

    # 4) Her varlık için 0-100 risk skoru
    asset_reports: List[dict] = []
    for asset in ASSET_ORDER:
        bars = bars_by_asset.get(asset, [])
        if asset in ("GRAM_24K", "GRAM_22K"):
            sp_z = max(paxg_spot_z, physical_spread_z)
            st = "PROXY+TÜREV" if weekend_proxy_mode else ("HAREM+TÜREV" if harem_gram_24k else "TÜREV")
        elif asset == "XAUUSD":
            sp_z = paxg_spot_z
            st = gold_status
        elif asset == "GRAM_GUMUS":
            sp_z = 0.0
            st = "TÜREV" if bars else "VERİ_YOK"
        else:
            sp_z = 0.0
            st = bars[-1].source.split(":")[0] if bars else "VERİ_YOK"

        res = calculate_asset_risk(asset, bars, events_24h, now, spread_z_score=sp_z, data_status=st)
        storage.save_snapshot(asset, now, res)
        asset_reports.append(res)

    storage.prune_old(keep_days=14)

    report = {
        "meta": {
            "generated_at_utc": now.isoformat(),
            "generated_at_tr": now.astimezone(TR_TZ).strftime("%d.%m.%Y %H:%M:%S"),
            "weekend_proxy_mode": weekend_proxy_mode,
            "binance_spot_spread_pct": paxg_spot_spread_pct if paxg_spot_spread_pct is not None else "n/a",
            "physical_spread_pct": physical_spread_pct if physical_spread_pct is not None else "n/a",
            "tcmb_today_fx": tcmb_rates,
            "new_raw_items": len(all_raw_news),
            "events_24h_count": len(events_24h),
            "http_engine": "httpx" if HAS_HTTPX else "urllib",
        },
        "assets": asset_reports,
        "events_24h": [
            {
                "cluster_id": e.cluster_id,
                "last_ts": e.last_ts.isoformat(),
                "category": e.category,
                "direction": e.direction,
                "severity": e.severity,
                "countries": e.countries,
                "source_blocks": e.source_blocks,
                "source_types": e.source_types,
                "sources": e.sources,
                "headline": e.headline,
                "urls": e.urls,
                "unverified_bias": e.unverified_bias,
            }
            for e in events_24h
        ],
        "feed_health": storage.load_feed_health(),
    }

    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "risk_report.json").write_text(
        json.dumps(report, ensure_ascii=False, indent=2), encoding="utf-8"
    )
    (out_dir / "dashboard.html").write_text(
        render_dashboard_html(report, bars_by_asset, auto_refresh_sec=auto_refresh_sec),
        encoding="utf-8",
    )
    return report


def print_console_summary(report: dict) -> None:
    meta = report["meta"]
    print(f"\n=== PİYASA & JEOPOLİTİK RİSK RAPORU | {meta['generated_at_tr']} (TRT) ===")
    print(
        f"Motor: {meta['http_engine']} | Hafta Sonu Proxy: {meta['weekend_proxy_mode']} | "
        f"24S Olay Kümesi: {meta['events_24h_count']} | Yeni Ham Haber: {meta['new_raw_items']}"
    )
    print(f"{'VARLIK':<12} {'FİYAT':>12} {'24S %':>8} {'7G %':>8} {'SKOR':>7} {'SEVİYE':<8} {'DURUM'}")
    print("-" * 76)
    for a in report["assets"]:
        m = a["metrics"]
        print(
            f"{a['asset']:<12} {m['last_price']:>12,.2f} {m['chg_24h_pct']:>+7.2f}% "
            f"{m['chg_7d_pct']:>+7.2f}% {a['risk_score']:>7.1f} {a['level']:<8} {a['data_status']}"
        )
    alerts = [a for a in report["assets"] if a["risk_score"] >= 55.0]
    if alerts:
        print("\n[UYARI] Yüksek/Kritik riskte varlıklar:", ", ".join(f"{a['asset']} ({a['risk_score']})" for a in alerts))


def start_local_server(out_dir: Path, port: int) -> ThreadingHTTPServer:
    handler = functools.partial(SimpleHTTPRequestHandler, directory=str(out_dir))
    server = ThreadingHTTPServer(("127.0.0.1", port), handler)
    t = threading.Thread(target=server.serve_forever, daemon=True)
    t.start()
    logging.info("Dashboard yayında: http://127.0.0.1:%d/dashboard.html", port)
    return server


async def main_async(args: argparse.Namespace) -> None:
    out_dir = Path(args.out)
    storage = RiskStorage(Path(args.db))
    feeds = build_default_feeds()
    server: Optional[ThreadingHTTPServer] = None

    if args.serve > 0:
        out_dir.mkdir(parents=True, exist_ok=True)
        server = start_local_server(out_dir, args.serve)

    try:
        async with AsyncHttpFetcher(timeout_sec=12.0, concurrency=8) as fetcher:
            while True:
                report = await run_cycle(
                    fetcher=fetcher,
                    storage=storage,
                    feeds=feeds,
                    out_dir=out_dir,
                    auto_refresh_sec=0 if args.once else args.interval,
                )
                print_console_summary(report)
                logging.info("Çıktılar güncellendi: %s / risk_report.json", out_dir / "dashboard.html")
                if args.once:
                    break
                await asyncio.sleep(args.interval)
    finally:
        if server is not None:
            server.shutdown()
        storage.close()


def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser(description="Canlı & 7G Piyasa ve Jeopolitik Risk Analiz Motoru")
    p.add_argument("--once", action="store_true", help="Tek döngü çalıştır ve çık")
    p.add_argument("--interval", type=int, default=180, help="Yenileme periyodu (saniye, varsayılan: 180)")
    p.add_argument("--db", default="market_risk.db", help="SQLite veritabanı yolu")
    p.add_argument("--out", default="risk_output", help="HTML/JSON çıktı klasörü")
    p.add_argument("--serve", type=int, default=0, help="Yerel web sunucu portu (ör. 8080)")
    p.add_argument("--verbose", action="store_true", help="Ayrıntılı log göster")
    return p.parse_args()


if __name__ == "__main__":
    opts = parse_args()
    logging.basicConfig(
        level=logging.INFO if opts.verbose else logging.WARNING,
        format="%(asctime)s [%(levelname)s] %(message)s",
    )
    try:
        asyncio.run(main_async(opts))
    except KeyboardInterrupt:
        print("\nİzleme kullanıcı tarafından durduruldu.")
