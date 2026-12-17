"""Check the public Hexagon catalog. Run from the repository root, dry by default."""

import argparse
import json
import os
import re
import subprocess
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import urlencode
from urllib.request import Request, urlopen


REPO = "guyz/papers"
RELEASE = f"repos/{REPO}/releases"
FILES = ("README.md", "2026/mpc/README.md")
AUTHOR = "Guy Zyskind"
ORCID = "0000-0001-6656-6312"
SITE = "https://hexagonmath.org"
ROW = re.compile(
    r"^\| \[([^]\n]+)\]\(https://github\.com/guyz/papers/tree/main/2026/mpc/[-a-z0-9]+\)"
    r" \| [^|\n]+ \| [^|\n]+ \| (?P<cell>[^|\n]+) \|(?=\r?$)", re.MULTILINE
)


def fetch(url):
    request = Request(url, headers={"User-Agent": f"MPC-paper-index/1.0 (https://github.com/{REPO})"})
    with urlopen(request, timeout=25) as response:
        if response.status != 200 or response.url != url:
            raise ValueError(f"Unexpected response for {url}")
        return response.read().decode("utf-8")


def works():
    params = {"author": AUTHOR, "limit": 50}
    while True:
        page = json.loads(fetch(f"{SITE}/api/v1/works?" + urlencode(params)))
        yield from page["works"]
        if not page["page"]["has_more"]:
            return
        params["cursor"] = page["page"]["next_cursor"]


class Citation(HTMLParser):
    def __init__(self):
        super().__init__()
        self.titles = set()
        self.authors = set()

    def handle_starttag(self, tag, attrs):
        if tag == "meta":
            meta = dict(attrs)
            if meta.get("name") == "citation_title":
                self.titles.add(meta.get("content"))
            if meta.get("name") == "citation_author":
                self.authors.add(meta.get("content"))


def verified_links(wanted):
    links = {}
    for work in works():
        title = work["title"]
        if title not in wanted or work["status"] != "published" or not work.get("publishedAt"):
            continue
        if not any(a.get("orcid") == ORCID for a in work["authors"]):
            continue
        identifier = f"{work['identifier']}v{work['versionNumber']}"
        if not re.fullmatch(r"[0-9]{4}\.[0-9]{5,}v[1-9][0-9]*", identifier):
            raise ValueError(f"Unexpected public identifier for {title}")
        url = f"{SITE}/{identifier}"
        citation = Citation()
        citation.feed(fetch(url))
        if citation.titles != {title} or AUTHOR not in citation.authors:
            raise ValueError(f"Public page does not match {title}")
        link = f"[{identifier}]({url})"
        if links.setdefault(title, link) != link:
            raise ValueError(f"Ambiguous public records for {title}")
        print(f"Verified {title} — {url}")
    return links


def cells(text):
    return {m[1]: m["cell"] for m in ROW.finditer(text)}


def complete(pages, titles):
    tables = [cells(text) for text in pages.values()]
    for title in titles:
        values = {table[title] for table in tables}
        if len(values) != 1 or not re.fullmatch(
            r"\[([0-9]{4}\.[0-9]{5,}v[1-9][0-9]*)\]\(https://hexagonmath\.org/\1\)", values.pop()
        ):
            return False
    return True


def update(text, links):
    def replace(match):
        if match[1] not in links or match["cell"] not in ("—", "Under review"):
            return match[0]
        return match[0][:match.start("cell") - match.start()] + links[match[1]] + " |"

    return ROW.sub(replace, text)


def release():
    return json.loads(subprocess.check_output(["gh", "api", f"{RELEASE}/tags/mpc-v1"]))


def main(apply):
    original = release()
    pages = {name: Path(name).read_text() for name in FILES}
    pages["release"] = original["body"]
    # Limit changes to the ten papers in this release, even if the index grows.
    titles = set(cells(pages["release"]))
    if len(titles) != 10 or any(not titles.issubset(cells(text)) for text in pages.values()):
        raise ValueError("Expected the ten MPC release titles in all three tables")
    wanted = {title for text in pages.values() for title, cell in cells(text).items()
              if title in titles and cell in ("—", "Under review")}
    links = verified_links(wanted) if wanted else {}
    updated = {name: update(text, links) for name, text in pages.items()}
    changed = [name for name in pages if pages[name] != updated[name]]
    print(f"{len(wanted)} papers awaiting links, {len(links)} newly verified. "
          f"Changes: {', '.join(changed) or 'none'}")
    if not apply:
        return

    files = [name for name in FILES if name in changed]
    if files:
        for name in files:
            Path(name).write_text(updated[name])
        subprocess.run(["git", "diff", "--check", "--", *files], check=True)
        subprocess.run([
            "git", "-c", "user.name=github-actions[bot]",
            "-c", "user.email=41898282+github-actions[bot]@users.noreply.github.com",
            "commit", "-m", "Link newly published MPC papers on Hexagon", "--", *files
        ], check=True)
        subprocess.run(["git", "push", "origin", "HEAD:main"], check=True)

    # A failed release update can be retried without another README commit.
    if "release" in changed:
        if release()["body"] != original["body"]:
            raise RuntimeError("Release notes changed during this run. Retry on the next check.")
        subprocess.run(
            ["gh", "api", "--method", "PATCH", f"{RELEASE}/{original['id']}", "--input", "-", "--silent"],
            input=json.dumps({"body": updated["release"]}), text=True, check=True
        )
        if release()["body"] != updated["release"]:
            raise RuntimeError("Release notes did not match the intended update")

    if complete(updated, titles):
        with open(os.environ["GITHUB_OUTPUT"], "a") as output:
            print("complete=true", file=output)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--apply", action="store_true", help="Push changed rows and edit the release")
    main(parser.parse_args().apply)
