# Publishing the archive

Every push to `main` rebuilds [the archive](https://vasja34.github.io/preprints/) through [GitHub Actions](https://github.com/vasja34/preprints/actions/workflows/pages.yml). The build reads the manuscript directories directly. Editing the root catalogue is optional for Pages.

Add `math-AREA/slug/slug.pdf` using the existing article layout. Keep the path stable after publication. The generator reads the title, author line (separated by ` & `) and keywords from PDF metadata, the preprint date from the first-page footer and the abstract between ABSTRACT and Contents. Check the rendered mathematics against the PDF, especially fractions, stacked indices and radicals. The original PDF is served unchanged beside the HTML page.

The generator links `slug-companion.pdf` and `src/lean/results.csv` when present. A BibTeX entry in the project README provides a downloadable citation. To supply a registered DOI or override a field, add a UTF-8 `site.json` beside the PDF. All fields are optional for standard papers. Use plain text for the abstract. For a different layout, provide the abstract and date explicitly.

```json
{
  "title": "Example title",
  "authors": ["Example Author"],
  "date": "2026-12-29",
  "keywords": "geometry, reconstruction",
  "abstract": "Replace with the complete abstract."
}
```

Use the optional `doi` key for the paper's own bare DOI. Never copy identifiers from its references. The site does not register DOIs.

Run from the repository root in a Python 3.12 virtual environment.

```bash
python -m pip install -r publishing/requirements.txt
out=$(mktemp -d)
python publishing/build.py "$out"
python publishing/check.py "$out"
python -m http.server --bind 127.0.0.1 --directory "$out"
```

After deployment from the same commit, run `python publishing/check.py "$out" --live` to compare public responses with the local build. A failed build leaves the previous deployment online. GitHub Pages serves the site under the project prefix. Update BASE in build.py before changing the public domain or repository name.
