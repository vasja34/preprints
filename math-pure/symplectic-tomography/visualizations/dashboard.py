"""Bundle the offline reader into a single HTML file. No third-party packages."""

import argparse
import base64
import hashlib
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "visualizations"


def digest(source: str) -> str:
    hashed = hashlib.sha256(source.encode("utf-8")).digest()
    return "'sha256-" + base64.b64encode(hashed).decode("ascii") + "'"


def bundle() -> bytes:
    template, css, data, js = (
        (SOURCE / file).read_text(encoding="utf-8")
        for file in ("reader.html.in", "reader.css", "tables.js", "reader.js")
    )
    # Two exact laws, sampled only for the graph and decimal readouts.
    # A slider step is eight samples, so each reading occurs at a plotted knot.
    profiles = [[round(math.erfc((i / 32) / math.sqrt(2 * e)) / 2, 12)
                 for i in range(-96, 97)] for e in (1, 2)]
    data += "const rankCurves = " + json.dumps(profiles, separators=(",", ":")) + ";\n"
    full_list = json.loads((ROOT/"tests/data/designs.json").read_text())["4"]
    seeds = full_list[:7]
    data += "const seeds = " + json.dumps(seeds, separators=(",", ":")) + ";\n"
    css += (SOURCE / "navigation.css").read_text(encoding="utf-8")
    js += (SOURCE / "navigation.js").read_text(encoding="utf-8")
    replacements = {
        "STYLE_HASH": digest(css),
        "SCRIPT_HASHES": digest(data) + " " + digest(js),
        "READER_CSS": css,
        "READER_DATA": data,
        "READER_JS": js,
    }
    for key, value in replacements.items():
        if template.count(key) != 1:
            raise ValueError(f"Expected a single insertion point for {key}")
        template = template.replace(key, value)
    return template.encode("utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="replace dashboard.html")
    file = ROOT / "dashboard.html"
    contents = bundle()
    if parser.parse_args().write:
        staged = file.with_suffix(".html.new")
        with staged.open("xb") as output:
            output.write(contents)
        staged.replace(file)
    if contents != file.read_bytes():
        raise SystemExit("The dashboard differs from its source. Rebuild with --write.")
    print("Verified dashboard.html", hashlib.sha256(contents).hexdigest())
