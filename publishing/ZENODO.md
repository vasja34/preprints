# Publish a preprint on Zenodo

Run from the root of the local preprints checkout. Upload two ready-to-publish PDFs per record. **Main Paper** is always the default preview. **Illustrated Companion** remains available in Files. Source files and private preparation materials stay local. Only a verified production DOI can be returned to GitHub. Pushing the DOI change triggers the normal Pages workflow.

## Default release workflow

```mermaid
flowchart TD
    A[Upload Main Paper and Illustrated Companion PDFs] --> B[Save the description and metadata]
    B --> C[Select Main Paper for Preview]
    C --> G[Verify preview, reserved DOI, links and PDF checksums]
    G --> H[Publish on Zenodo]
    H --> H1[Read back the record, check DOI and download both PDFs]
    H1 --> I[Update GitHub READMEs, BibTeX and site.json]
    I --> J[Build and deploy GitHub Pages from main]
```

The uploader opens the Zenodo draft and reserves its version DOI before transferring the PDF bytes. For an authorized production release, `create` and `version` with `--production --publish` run this sequence by default. Each article needs its usual Website line, BibTeX entry and a catalogue row ending in `| — |` or the previous Zenodo link. The publisher checks those templates before publishing. The publication step is permanent. A draft alone never changes GitHub.

### Main Paper preview

Select `<slug>.pdf` in the **Preview** column under **Files**. Leave `<slug>-companion.pdf` unchecked. [Zenodo’s default ordering](https://help.zenodo.org/docs/deposit/manage-files/#set-the-default-preview) can put the companion first. The publisher explicitly sets `files.default_preview` on new drafts, metadata edits and new versions. It reads the selection back before publication and verifies it again on the public record. Open the public record and check the initial PDF viewer as well. A preview correction keeps the same DOI and files.

## Install and protect credentials

```bash
python3 -m venv "$HOME/.local/share/absolute-shtuka/zenodo"
py="$HOME/.local/share/absolute-shtuka/zenodo/bin/python"
"$py" -m pip install -r publishing/zenodo-requirements.txt
git check-ignore .env
```

Use a private `.env` in the repository root with mode 600, or set the equivalent environment variables. Use the [Sandbox token page](https://sandbox.zenodo.org/account/settings/applications/tokens/new/) and a separate [production token](https://zenodo.org/account/settings/applications/tokens/new/). Select `deposit:write` and `deposit:actions`. Store one key per line.

```dotenv
ZENODO_SANDBOX_TOKEN=
ZENODO_ACCESS_TOKEN=
```

The default host uses only the Sandbox key. Keep tokens out of commands, issues, logs and Git. The client targets two fixed HTTPS hosts and never follows a credential-bearing redirect. The public Pages build needs neither key.

## Prepare and preview

For a new or revised paper, finish the scientific checks first. Put the approved reader package in `math-AREA/slug/` on GitHub. The publication command expects this reviewed snapshot in a synchronized local checkout. Keep private sources outside the public tree. Use the accepted print directory to verify the two PDF hashes and obtain the matching abstracts locally. Only the two PDFs are attached to Zenodo.

```bash
article=math-pure/common-factors
print=/path/to/approved/print
"$py" -B publishing/zenodo.py plan "$article" --print "$print"
```

The offline plan shows the selected `default_preview`, metadata and the two PDF hashes. If a local rebuild is needed before publication, `--prep DIR` can prepare a private print from trusted sources and reports its directory on stderr. Use `--skill DIR` for another installation.

The private `abstracts.sha256` receipt covers both PDFs and the exact `tex/*.abs` files CAS wrote and read. For the historical linked reading copies the publisher also checks that each contains the original bytes and only the expected article links were appended to the extracted text. By default it deposits the PDFs in the checkout. Use `--original` to test the matching archival pair.

Check both abstracts, the two article URLs, credit, classification, publication date, license and file hashes. New records use the archive's creator and ORCID, publication type Preprint and CC BY 4.0. Production plans use `--production` to show the final title. Sandbox titles carry a test prefix.

The description accepts paragraphs, emphasis, lists, web links, code and tables. The renderer protects inline and display formulas before parsing Markdown, escapes HTML and emits the [Zenodo HTML subset](https://developers.zenodo.org/#representation). Use standard MathJax commands. Check unusual macros in the preview. No Markdown abstract files are generated or uploaded. Optional `--note 'Markdown text'` adds a paragraph after the abstracts.

### Article links

Check these two fields in the plan, saved draft and published record. Both addresses use the case-sensitive article path.

| Zenodo field | Deposit API field | Example for Common Factors |
| --- | --- | --- |
| **Repository URL** | `metadata.custom["code:codeRepository"]` | <https://github.com/vasja34/preprints/tree/main/math-pure/common-factors> |
| **References** | `metadata.references` | <https://vasja34.github.io/preprints/math-pure/common-factors/> |

An edit or new version preserves other references and custom fields. It adds the article page once and removes the two related identifiers generated by the previous publisher. Description contains the two abstracts and any optional note.

## Sandbox

The following trial publishes two **test** versions of Common Factors and edits the first description between uploads. It needs the original print and the current linked PDFs. It verifies the DOI family, unchanged edit DOI and downloaded bytes. Running the same completed trial again verifies the last record. It never writes site metadata or pushes Git.

```bash
"$py" -B publishing/test_zenodo.py
"$py" -B publishing/sandbox_trial.py --print "$print" --publish-test-records
```

For other articles use the individual actions below. The first command prepares a draft. Review it in [Sandbox uploads](https://sandbox.zenodo.org/me/uploads). Repeat the same command with `--publish` to submit it. With an existing record start from `edit` or `version`.

```bash
"$py" -B publishing/zenodo.py create "$article" --print "$print"
"$py" -B publishing/zenodo.py create "$article" --print "$print" --publish
"$py" -B publishing/zenodo.py edit "$article" --print "$print" --note 'Revised description.' --publish
"$py" -B publishing/zenodo.py verify "$article" --print "$print" --note 'Revised description.'
```

| Action | When to use | Result |
|---|---|---|
| `plan` | Before contacting Zenodo | Main Paper preview, local description, links and PDF hashes |
| `create` | First deposit only | New record with a reserved DOI until published |
| `edit` | Same files | Update the title and description, merge subjects and article links, retain the existing DOI |
| `version` | Changed files | Create a linked draft, replace only changed files and verify a distinct version DOI under the same concept |
| `verify` | After publication | Read back the Main Paper preview, metadata, DOI and both PDF downloads |

Use the published **version record number** with `--record NUMBER` for an existing record without local state. Give the same note on retries and verification. Existing unrelated metadata is retained. Review any manually written description before replacing it. Zenodo manages the DOIs.

## Authorized production release

Use this only for a separately authorized publication. The script checks the GitHub remote, current branch, remote HEAD and a clean article directory. The other production actions use the same flags as Sandbox. For an existing article it uses the verified record journal or the version DOI in `site.json`.

```bash
# Example for a revised paper already committed to main, with a new approved print.
"$py" -B publishing/zenodo.py version "$article" --print "$print" --production
# Review the draft before publishing.
"$py" -B publishing/zenodo.py version "$article" --print "$print" --production --publish
```

Use `create` in place of `version` for a new article. Use `edit` for a metadata correction with identical deposited PDFs. A metadata edit of a historical deposit can use the original print while GitHub continues to serve the reviewed linked copies. Leave the existing DOI pins intact for that case.

After publication the public version DOI must match its reservation. The public preview must open the Main Paper. Both downloads must match the approved PDFs by SHA-256. The publisher writes the Zenodo link in the catalogue README, the DOI link and BibTeX field in the article README, and the version DOI and two hashes in `site.json`. It preserves other metadata. It builds and checks the site locally, commits only these three files and pushes `main` without force. The [Pages workflow](https://github.com/vasja34/preprints/actions/workflows/pages.yml) then deploys the site. Verify the successful run at the pushed commit and open the live article page, `citation.bib` and [CSV index](https://vasja34.github.io/preprints/zenodo.csv).

Use `--write-site` alone for local review without pushing. Add `--push` to push those changes. Use `--defer-site` to publish multiple records before a combined GitHub update. The Sandbox, `--original`, metadata-only edits and verification never trigger an automatic push.

## Recover

The local journal lives inside the Git directory under `zenodo/<environment>/<article>/`. The integration trial has its own `zenodo/sandbox-trial/` journal. A lock serializes operations. No token is recorded. Preserve the journal across retries.

- If an upload fails, repeat the exact command. The publisher checks the saved draft and skips matching files.
- If submission times out, the publisher checks the public record before any further submission. Inspect **My uploads** for unresolved drafts. A pending request with an unknown result blocks automatic duplication. Reconcile that state with the account before archiving the journal.
- If publication succeeded and the site update is missing, use `verify --production --write-site` with the same article, print and note on a clean checkout. Add `--push` only when authorized.
- If Git failed after the DOI commit, retry the normal Git push. Do not create another deposit. On HTTP 403 check the host, token scopes and account access. On HTTP 429 wait for the service limit to reset.
