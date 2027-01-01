# Publishing the archive

Every GitHub README links to the website. In an article directory, use the exact article URL in all nested READMEs, including source, test and visualization instructions. Put the link below the heading, for example `**Website** <https://vasja34.github.io/preprints/math-SO/hidden-laws/>`. Repository-wide READMEs link to [the archive homepage](https://vasja34.github.io/preprints/). The Pages check verifies clickable Markdown links and ignores examples inside code blocks.

Every push to `main` rebuilds [the archive](https://vasja34.github.io/preprints/) through [GitHub Actions](https://github.com/vasja34/preprints/actions/workflows/pages.yml). The build reads the manuscript directories directly. Editing the root catalogue is optional for Pages.

Add `math-AREA/slug/slug.pdf` using the existing article layout. Keep the path stable after publication. The generator reads the title, author line (separated by ` & `) and keywords from PDF metadata, the preprint date from the first-page footer and the abstract between ABSTRACT and Contents. Check the rendered mathematics against the PDF, especially fractions, stacked indices and radicals. The original PDF is served unchanged beside the HTML page.

The catalogue and the article page link directly to the main PDF, optional `slug-companion.pdf` and optional self-contained `dashboard.html`. When a paper includes `visualizations/companion-with-guide.pdf`, Pages keeps that path and links the guided edition from the catalogue, the article and the dashboard. The file adds one introductory page to the original companion. The main paper remains the sole `citation_pdf_url`. Dashboard links to source files open on GitHub. The article page also links to `src/lean/results.csv` when present. A BibTeX entry in the project README provides a downloadable citation. To supply a registered DOI or override a field, add a UTF-8 `site.json` beside the PDF. All fields are optional for standard papers. Use plain text for the abstract. For a different layout, provide the abstract and date explicitly.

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

## Subject classification

Choose the primary subject by the main result and its intended audience. Use the [arXiv taxonomy](https://arxiv.org/category_taxonomy) and the [supported Hexagon labels](subjects.json). These editorial categories are independent of the folder and imply no submission to arXiv. Check each MSC code against [MSC2020](https://msc2020.org/).

Put this block immediately before the citation in each article README. Keep the heading, punctuation and backticks. Replace the example with the actual classification.

```markdown
## Subject classification

- **Primary Subject** `math.RA` — Rings and Algebras
- **Secondary Subjects** `math.LO` — Logic · `cs.CC` — Computational Complexity
- **[MSC2020](https://msc2020.org/)** Primary `20M14` · Secondary `08A30`, `68Q17`
```

The site reads this block at build time. Use one primary subject, relevant secondary subjects and unique MSC codes in the order printed on page one. For historical PDFs with several primary codes or no labels, the first printed code is the catalogue primary and the rest are secondary. Preserve archived PDFs.

The dropdown groups only subjects with primary matches. Text search includes secondary subjects, every MSC code, titles, keywords and the original collection. To link a subject from the repository README, use [math.RA](https://vasja34.github.io/preprints/?subject=math.RA#archive). A new primary subject from the supported list appears automatically with its count.

[msc2020.txt](msc2020.txt) contains the sorted five-character identifiers from the [MSC2020 table](https://msc2020.org/MSC_2020.csv), published by Mathematical Reviews and zbMATH under [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/). The local list contains only identifiers. Keep the list and subject labels in sync with the publication template.

## Reader navigation

On desktop, normal catalogue clicks open articles, PDFs and dashboards in one named reader tab. Selecting the same resource focuses it without reloading. Switching resources replaces the current view. Use Ctrl+Click or Cmd+Click to keep an experiment open for comparison. External web links open independently. Touch devices and windows up to 760 CSS pixels wide use native navigation. Downloads and modified clicks retain browser defaults.

## Links after References

Finish both PDFs with two left-aligned rows below References. Print each full URL as a clickable link. Align the two addresses in the second column.

| Label | Visible URL and destination |
| --- | --- |
| **GitHub** | `https://github.com/vasja34/preprints/tree/main/<area>/<slug>` |
| **Website** | `https://vasja34.github.io/preprints/<area>/<slug>/` |

Use the exact case of the directory, including `math-SO`. Generate both URLs before publication. The Pages check verifies the printed URLs, their order and their clickable destinations on the last page.

## Linking a Zenodo release

Use the [Zenodo publication workflow](ZENODO.md) to upload two approved PDFs and return the verified DOI to GitHub. The [default preview](ZENODO.md#main-paper-preview) always opens the Main Paper. The companion remains available in Files. Private sources stay local. For a new or revised paper, the [default release](ZENODO.md#default-release-workflow) reserves a DOI before file upload, verifies the public record and downloads, then updates the catalogue README, article README, BibTeX and `site.json`. A push to `main` deploys GitHub Pages. Sandbox uses separate credentials and cannot change the live catalogue. New automated deposits pin both PDFs using `doi_pdf_sha256` and `doi_companion_sha256`. The site withholds the DOI when either file changes.

The publisher fills [two Zenodo fields](ZENODO.md#article-links) for each article. **Repository URL** points to its GitHub directory. **References** includes the article page on this site.

For manual linking, update the Zenodo column of the catalogue and the article README’s DOI link and BibTeX field as well as the file pins below.

After publishing a version on Zenodo, copy its **version DOI** into the paper's `site.json`. [Example for Common Factors](../math-pure/common-factors/site.json). Use the record containing this PDF, not the DOI for all versions. Check the deposited PDF against the local file. To pin the link to that exact file, set `doi_pdf_sha256` to the first column of `sha256sum slug.pdf`. The build omits a pinned DOI if the PDF changes and logs a warning. When replacing the PDF, update the hash only after checking the new Zenodo record.

For the existing deposits, [linked-pdfs.json](linked-pdfs.json) records the original byte length and the full SHA-256 of each reviewed reading copy. These copies add project links and use indigo accents in links and diagrams. Paper, body text and equations retain their original colors. The original bytes must still be present as a prefix matching the deposit hash in `site.json`. Both checks must pass for a modified copy to retain its DOI. Its article page explains the difference. New PDFs should include the links before deposit and use the ordinary exact hash. Remove the old entry when replacing a deposit.

The build adds the Zenodo record link to the catalogue and article, sets `citation_doi`, and includes the DOI in the displayed and downloadable BibTeX from the project README. A new paper without a DOI still appears on the site.

The [Zenodo CSV index](https://vasja34.github.io/preprints/zenodo.csv) uses semicolons so commas in titles stay in one cell in LibreOffice Calc. If you select import options manually, choose UTF-8, only **Semicolon** as the separator and `"` as the string delimiter. Scripts that expect commas can use the [comma-separated index](https://vasja34.github.io/preprints/zenodo-comma.csv). Both files list the same linked versions in the same order with the columns `Title`, `Zenodo`, `DOI` and `Article`.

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

For a browser regression, run `python publishing/test_filters.py http://127.0.0.1:8000/` in a second terminal with Playwright and Chromium installed. It compares the visible articles with the classification in each README.
