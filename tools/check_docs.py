"""Check repository Markdown links and fenced Lym excerpts marked with source=."""

import re
import subprocess
from functools import cache
from pathlib import Path
from urllib.parse import unquote, urlsplit


ROOT = Path(__file__).resolve().parents[1]
FENCE = re.compile(r"^ {0,3}(`{3,}|~{3,})(.*)$")
LINK = re.compile(r'\[([^]\n]*)\]\((?:<([^>\n]+)>|([^\s)]+))(?:\s+"([^"]*)")?\)')
HEADING = re.compile(r"^ {0,3}#{1,6}\s+(.+?)\s*#*\s*$")


def markdown(path):
    """Yield prose lines and explicitly sourced examples, skipping other fenced code."""
    marker = source = ""
    for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        fence = FENCE.match(line)
        if marker:
            if fence and fence[1].startswith(marker) and not fence[2].strip():
                if source:
                    yield start, source, "\n".join(example)
                marker = source = ""
            elif source:
                example.append(line)
        elif fence:
            marker = fence[1]
            annotation = re.fullmatch(r"lym\s+source=(.+)", fence[2].strip())
            if annotation:
                start, source, example = number, annotation[1], []
        else:
            yield number, "", line
    if source:
        raise ValueError(f"{path}:{start}: unclosed example from {source}")


@cache
def anchors(path):
    found = set()
    for _, source, line in markdown(path):
        if source:
            continue
        found.update(re.findall(r'<a\s+(?:id|name)="([^"]+)"', line))
        heading = HEADING.match(line)
        if heading:
            title = LINK.sub(r"\1", heading[1]).strip().lower()
            stem = re.sub(r"[^\w -]", "", title).replace(" ", "-")
            slug = stem
            suffix = 0
            while slug in found:
                suffix += 1
                slug = f"{stem}-{suffix}"
            found.add(slug)
    return found


def valid_target(path, fragment, title=None):
    if not path.is_relative_to(ROOT) or not path.exists():
        return False
    if not fragment:
        return True
    lines = re.fullmatch(r"L(\d+)(?:-L(\d+))?", fragment)
    if lines and path.is_file():
        content = path.read_bytes().splitlines()
        start = int(lines[1])
        if not 1 <= start <= int(lines[2] or lines[1]) <= len(content):
            return False
        if path.name.endswith("Test.kt"):
            # A line can still exist after the test that it used to identify has moved.
            declaration = re.match(r"\s*(?:@Test\s+)?fun\s+(\w+)\s*\(", content[start - 1].decode("utf-8"))
            return declaration is not None and declaration[1] == title
        return True
    return path.suffix != ".md" or fragment in anchors(path)


def contains_excerpt(path, excerpt):
    if not path.is_relative_to(ROOT) or not path.is_file() or not excerpt.strip():
        return False
    source = path.read_text(encoding="utf-8")
    return f"\n{excerpt}\n" in f"\n{source}\n"


def main():
    listing = subprocess.check_output(
        ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard", "--", "*.md"], cwd=ROOT
    )
    files = [ROOT / entry.decode() for entry in listing.split(b"\0") if entry]
    links = excerpts = 0
    errors = []
    for path in files:
        if not path.is_file():
            continue
        for number, source, content in markdown(path):
            if source:
                target = (path.parent / source).resolve()
                excerpts += 1
                if not contains_excerpt(target, content):
                    errors.append(f"{path.relative_to(ROOT)}:{number}: excerpt differs from {source}")
                continue
            for link in LINK.finditer(content):
                address = link[2] or link[3]
                url = urlsplit(address)
                if url.scheme or url.netloc:
                    continue
                target = (path.parent / unquote(url.path)).resolve() if url.path else path
                links += 1
                if not valid_target(target, unquote(url.fragment), link[4]):
                    errors.append(f"{path.relative_to(ROOT)}:{number}: broken link {link[0]}")
    for error in errors:
        print(error)
    print(f"{links} local links, {excerpts} source excerpts, {len(errors)} errors")
    return bool(errors)


if __name__ == "__main__":
    raise SystemExit(main())
