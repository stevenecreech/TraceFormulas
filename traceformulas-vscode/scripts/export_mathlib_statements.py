"""Refresh the Compare signatures using the book's pinned Lean and Mathlib."""

import argparse
import json
from pathlib import Path
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
CATALOG = ROOT / "scripts/mathlib-sources.json"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Check the saved signatures")
    args = parser.parse_args()
    catalog = json.loads(CATALOG.read_text(encoding="utf-8"))
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    package = next(package for package in manifest["packages"] if package["name"] == "mathlib")
    checkout = ROOT / manifest["packagesDir"] / "mathlib"
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=checkout, text=True).strip()
    changes = subprocess.check_output(["git", "status", "--porcelain", "--untracked-files=no"],
                                      cwd=checkout, text=True)
    if revision != package["rev"] or revision != catalog["revision"] or changes:
        parser.error("Use the clean Mathlib checkout pinned in lake-manifest.json")

    declarations = catalog["declarations"]
    modules = sorted({location.split("#", 1)[0].removesuffix(".lean").replace("/", ".")
                      for location in declarations.values()})
    subprocess.run(["lake", "build", *(f"+{module}" for module in modules)], cwd=ROOT, check=True)
    commands = [f"import {module}" for module in modules]
    commands.append("open MeasureTheory MeasureTheory.Measure")
    checks = {line: name for line, name in enumerate(declarations, len(commands) + 1)}
    commands.extend(f"#check {name}" for name in checks.values())

    with tempfile.TemporaryDirectory() as directory:
        source = Path(directory) / "MathlibStatements.lean"
        source.write_text("\n".join(commands) + "\n", encoding="utf-8")
        result = subprocess.run(["lake", "env", "lean", "--json", str(source)], cwd=ROOT,
                                text=True, stdout=subprocess.PIPE, check=False)
    diagnostics = [json.loads(line) for line in result.stdout.splitlines()]
    if result.returncode:
        errors = [message["data"] for message in diagnostics if message["severity"] == "error"]
        parser.exit(result.returncode, "\n".join(errors) + "\n")
    statements = {}
    for message in diagnostics:
        number = message.get("pos", {}).get("line")
        if message["severity"] == "information" and number in checks:
            statements[checks[number]] = message["data"]
    if statements.keys() != declarations.keys():
        parser.error(f"Missing Lean output for {', '.join(declarations.keys() - statements.keys())}")

    if args.check:
        if statements != catalog.get("statements"):
            parser.error("The saved statements differ from Lean's output")
    else:
        catalog["statements"] = {name: statements[name] for name in declarations}
        CATALOG.write_text(json.dumps(catalog, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
