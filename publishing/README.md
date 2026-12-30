# Publishing the archive

Every push to `main` rebuilds [the archive](https://vasja34.github.io/preprints/) through [GitHub Actions](https://github.com/vasja34/preprints/actions/workflows/pages.yml). The build reads the manuscript directories directly. Editing the root catalogue is optional for Pages.

Add `math-AREA/slug/slug.pdf` using the existing article layout. Keep the path stable after publication. The generator reads the title, author line (separated by ` & `) and keywords from PDF metadata, the preprint date from the first-page footer and the abstract between ABSTRACT and Contents. Check the rendered mathematics against the PDF, especially fractions, stacked indices and radicals. The original PDF is served unchanged beside the HTML page.

The catalogue and the article page link directly to the main PDF, optional `slug-companion.pdf` and optional self-contained `dashboard.html`. The five reading-only projects in `READING_ONLY` publish PDFs only. The main paper remains the sole `citation_pdf_url`. Dashboard links to source files open on GitHub. The article page also links to `src/lean/results.csv` when present. A BibTeX entry in the project README provides a downloadable citation. To supply a registered DOI or override a field, add a UTF-8 `site.json` beside the PDF. All fields are optional for standard papers. Use plain text for the abstract. For a different layout, provide the abstract and date explicitly.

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

## Reader navigation

On desktop, normal catalogue clicks open articles, PDFs and dashboards in one named reader tab. Selecting the same resource focuses it without reloading. Switching resources replaces the current view. Use Ctrl+Click or Cmd+Click to keep an experiment open for comparison. External web links open independently. Touch devices and windows up to 760 CSS pixels wide use native navigation. Downloads and modified clicks retain browser defaults.

## Linking a Zenodo release

After publishing a version on Zenodo, copy its **version DOI** into the paper's `site.json`. [Example for Common Factors](../math-pure/common-factors/site.json). Use the record containing this PDF, not the DOI for all versions. Check the deposited PDF against the local file. To pin the link to that exact file, set `doi_pdf_sha256` to the first column of `sha256sum slug.pdf`. The build omits a pinned DOI if the PDF changes and logs a warning. When replacing the PDF, update the hash only after checking the new Zenodo record.

The build adds the Zenodo record link to the catalogue and article, sets `citation_doi`, and includes the DOI in the displayed and downloadable BibTeX from the project README. The [CSV index](https://vasja34.github.io/preprints/zenodo.csv) lists linked versions. A new paper without a DOI still appears on the site.

## Local preview

Run from the repository root in a Python 3.12 virtual environment.

```bash
python -m pip install -r publishing/requirements.txt
out=$(mktemp -d)
python publishing/build.py "$out"
python publishing/check.py "$out"
python -m http.server --bind 127.0.0.1 --directory "$out"
```

After deployment from the same commit, run `python publishing/check.py "$out" --live` to compare public responses with the local build. A failed build leaves the previous deployment online. GitHub Pages serves the site under the project prefix. Update BASE in build.py before changing the public domain or repository name.
