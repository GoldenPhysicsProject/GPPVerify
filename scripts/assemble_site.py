#!/usr/bin/env python3
"""Assemble the site served at lean.goldenphysics.org.

Layout:
  /                 index.html, the plain-language landing page (gated by check_landing_claims.py)
  /status.json      live counts from the Lean tree (landing_status.py)
  /blueprint/...    the leanblueprint output (blueprint/src/web)
  /<page>.html      redirect stubs for every blueprint page that used to live at the root,
                    so links from before the move (sect0003.html, dep_graph_document.html, ...)
                    keep working

Usage: python3 scripts/assemble_site.py OUTDIR
"""

from __future__ import annotations

import datetime
import html
import shutil
import subprocess
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
WEB = REPO / "blueprint" / "src" / "web"

# Same GoatCounter account as goldenphysics.org, with every lean-site path
# prefixed /lean so the subdomain is distinguishable in the Pages list
# instead of merging into the main site's identical paths.
GOATCOUNTER = """<script>
window.goatcounter = {path: function() { return '/lean' + location.pathname; }};
</script>
<script data-goatcounter="https://goldenphysics.goatcounter.com/count"
        async src="//gc.zgo.at/count.js"></script>
"""

STUB = """<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8">
<title>Moved to the blueprint</title>
<link rel="canonical" href="/blueprint/{page}">
<meta http-equiv="refresh" content="0; url=/blueprint/{page}">
<script>location.replace('/blueprint/{page}' + location.hash);</script>
</head><body style="background:#050505;color:#e4e1d8;font-family:sans-serif">
<p>This page moved to <a style="color:#d4af37" href="/blueprint/{page}">/blueprint/{page}</a>.</p>
</body></html>
"""


def main() -> int:
    if len(sys.argv) != 2:
        print(__doc__)
        return 2
    out = Path(sys.argv[1])
    if not WEB.is_dir():
        print(f"blueprint output not found at {WEB}; run `leanblueprint web` first")
        return 1
    if out.exists():
        shutil.rmtree(out)
    shutil.copytree(WEB, out / "blueprint")
    (out / "blueprint" / "CNAME").unlink(missing_ok=True)
    for page in (out / "blueprint").rglob("*.html"):
        text = page.read_text(encoding="utf-8")
        if "goldenphysics.goatcounter.com" in text:
            continue
        if "</body>" in text:
            text = text.replace("</body>", GOATCOUNTER + "</body>", 1)
        else:
            text += GOATCOUNTER
        page.write_text(text, encoding="utf-8")
    shutil.copy2(REPO / "index.html", out / "index.html")
    # Crawler/LLM discovery files. These existed in the repo but were never
    # copied into the assembled site, so robots.txt, sitemap.xml and llms.txt
    # all 404'd live (found 2026-12-28). Copy robots/llms verbatim and
    # generate the sitemap from the pages actually assembled, so it can
    # never drift from the deployed site.
    for name in ("robots.txt", "llms.txt"):
        shutil.copy2(REPO / name, out / name)
    today = datetime.date.today().isoformat()
    urls = [("https://lean.goldenphysics.org/", "1.0"),
            ("https://lean.goldenphysics.org/blueprint/", "0.9")]
    for page in sorted((out / "blueprint").rglob("*.html")):
        rel = page.relative_to(out).as_posix()
        if rel == "blueprint/index.html":
            continue
        urls.append((f"https://lean.goldenphysics.org/{rel}", "0.6"))
    lines = ['<?xml version="1.0" encoding="UTF-8"?>',
             '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">']
    for loc, prio in urls:
        lines += ["  <url>", f"    <loc>{html.escape(loc)}</loc>",
                  f"    <lastmod>{today}</lastmod>",
                  f"    <priority>{prio}</priority>", "  </url>"]
    lines.append("</urlset>")
    (out / "sitemap.xml").write_text("\n".join(lines) + "\n", encoding="utf-8")
    subprocess.run([sys.executable, str(REPO / "scripts" / "landing_status.py"),
                    str(out / "status.json")], check=True)
    stubs = 0
    for page in sorted(WEB.glob("*.html")):
        if page.name == "index.html":
            continue
        (out / page.name).write_text(STUB.format(page=html.escape(page.name)), encoding="utf-8")
        stubs += 1
    (out / "CNAME").write_text("lean.goldenphysics.org\n", encoding="utf-8")
    print(f"assembled {out}: landing page, blueprint/, status.json, robots.txt, llms.txt, sitemap.xml ({len(urls)} urls), {stubs} redirect stubs")
    return 0


if __name__ == "__main__":
    sys.exit(main())
