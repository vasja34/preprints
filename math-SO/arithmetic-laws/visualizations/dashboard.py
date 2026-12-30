"""Bundle the offline reader into a single HTML file. No third-party packages."""

import argparse
import base64
import hashlib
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
    css += (SOURCE / "navigation.css").read_text(encoding="utf-8")
    js += (SOURCE / "navigation.js").read_text(encoding="utf-8")
    drawing = (SOURCE / "boards.svg").read_text(encoding="utf-8").strip()
    # Stack the same two translated groups on a narrow screen. The individual
    # marks and captions retain the coordinates in the standalone drawing.
    stack = (
        drawing.replace('0 0 520 232', '0 0 260 464')
        .replace('width="520" height="232"', 'width="260" height="464"')
        .replace('translate(405 111)', 'translate(145 343)')
        .replace('betLabel', 'smallLabel').replace('betDesc', 'smallDesc')
        .replace("Left, indigo", "Above, indigo").replace("Right, plum", "Below, plum")
    )
    if 'translate(145 343)' not in stack:
        raise ValueError("Check the narrow comparison")
    replacements = {
        "STYLE_HASH": digest(css),
        "SCRIPT_HASHES": digest(data) + " " + digest(js),
        "READER_CSS": css,
        "BOARD_PAIR": drawing,
        "BOARD_STACK": stack,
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
