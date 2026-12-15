"""Source links and pinned Mathlib statements for Compare cards."""

from collections import defaultdict
import html
import json
from pathlib import Path
import re
from urllib.parse import quote


# These are top-level commands in the book's section and shared source files.
DECLARATION = re.compile(r"^(?:@\[[^\]]+\]\s*)?(?:(?:noncomputable|protected)\s+)*"
                         r"(?:theorem|lemma|def|abbrev|structure|class)\s+([\w.'₀-₉]+)")


def source_page(path, relative, output):
    """Publish a line-addressable copy of this checkout, including proof bodies."""
    title = html.escape(relative.as_posix())
    lines = [f'<span id="L{i}">{html.escape(line)}</span>' for i, line in
             enumerate(path.read_text(encoding="utf-8").splitlines(), 1)]
    page = output / "lean-source" / (relative.as_posix() + ".html")
    page.parent.mkdir(parents=True, exist_ok=True)
    page.write_text('<!doctype html><html lang="en"><meta charset="utf-8">'
                    '<meta name="viewport" content="width=device-width, initial-scale=1">'
                    f'<title>{title}</title><style>body{{margin:1.5rem;color:#203028}}'
                    'h1{font:1rem system-ui;overflow-wrap:anywhere}pre{line-height:1.55}'
                    'span:target{background:#fff1ac;outline:2px solid #fff1ac}</style>'
                    f'<h1>{title}</h1><pre>' + '\n'.join(lines) + '</pre></html>', encoding="utf-8")


def reference_links(root, chapters, output=None):
    rows = [row for chapter in chapters.values() for row in chapter["comparisons"]
            if row.get("referenceNotes")]
    if not rows:
        return
    library = defaultdict(set)
    local = defaultdict(dict)
    shared = root / "lean/TraceFormulas"
    files = list(shared.rglob("*.lean"))
    files += [root / row["leanSource"].removeprefix("sources/") for chapter in chapters.values()
              for row in chapter["comparisons"] if row["leanSource"]]
    pages = {}
    for path in files:
        relative = path.relative_to(root)
        if not path.resolve().is_relative_to(root):
            raise ValueError(f"Lean source outside the project: {relative}")
        href = "lean-source/" + quote(relative.as_posix()) + ".html"
        pages[href] = (path, relative)
        namespace = ""
        for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            if line.startswith("namespace "):
                namespace = line.split()[1]
            match = DECLARATION.match(line)
            if match:
                name = match[1]
                link = f"{href}#L{number}"
                local["sources/" + relative.as_posix()][name] = link
                full_name = (namespace + "." + name) if namespace else name
                parts = full_name.split(".")
                for i in range(len(parts)):
                    library[".".join(parts[i:])].add(link)

    catalog_path = root / "scripts/mathlib-sources.json"
    mathlib = {}
    mathlib_statements = {}
    if catalog_path.exists():
        catalog = json.loads(catalog_path.read_text(encoding="utf-8"))
        lock = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
        revision = next(p["rev"] for p in lock["packages"] if p["name"] == "mathlib")
        if revision != catalog["revision"]:
            raise ValueError("Refresh scripts/mathlib-sources.json for the locked Mathlib revision")
        prefix = f"https://github.com/leanprover-community/mathlib4/blob/{revision}/"
        mathlib = {name: prefix + location for name, location in catalog["declarations"].items()}
        mathlib_statements = catalog.get("statements", {})
        if mathlib_statements.keys() != mathlib.keys() or not all(
            isinstance(signature, str) and signature.strip() for signature in mathlib_statements.values()
        ):
            raise ValueError("Refresh the pinned signatures with scripts/export_mathlib_statements.py")

    published = set()
    for row in rows:
        links = {}
        statements = {}
        for label, note in row["referenceNotes"].items():
            tokens = re.findall(r"`([^`]+)`", note)
            for token in tokens:
                # A note can quote an expression such as 'Measure ℝ'.
                name = token.split()[0] if token.strip() else ""
                target = local[row["leanSource"]].get(name)
                if not target and name in mathlib:
                    target = mathlib[name]
                    statements[token] = {"name": name, "signature": mathlib_statements[name]}
                if not target and len(library[name]) == 1:
                    target = next(iter(library[name]))
                if target:
                    links[token] = target
                    page = target.partition("#")[0]
                    if output is not None and page in pages and page not in published:
                        source_page(*pages[page], output)
                        published.add(page)
            if not any(token in links for token in tokens):
                raise ValueError(f"{row['sectionId']}: {label} needs a resolvable Lean declaration in its reference note")
        row["referenceLinks"] = links
        if statements:
            row["mathlibStatements"] = statements
