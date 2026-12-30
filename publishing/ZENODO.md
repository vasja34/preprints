# Publish a preprint on Zenodo

Run from the root of the local preprints checkout. GitHub holds the reviewed reader PDFs. The private `omega-publication` preparation supplies their verified LaTeX abstracts. One preprint record contains the main PDF and its illustrated companion. Only a verified production DOI can be returned to GitHub. Pushing the DOI change triggers the normal Pages workflow.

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

For a new or revised paper, finish the scientific checks first. Put the approved reader package in `math-AREA/slug/` on GitHub. The publication command expects this reviewed snapshot in a synchronized local checkout. Keep private sources outside the public tree. Use the current skill to print an approved local preparation or reuse its accepted print.

```bash
article=math-pure/common-factors
prep="$HOME/Documents/ChatGPT/absolute-shtuka/planning/41-preparation-v1/draft/planning/41-preparation"
"$py" -B publishing/zenodo.py plan "$article" --prep "$prep"
```

The offline plan prints the cache directory on stderr and JSON on stdout. Set `print` to the directory shown after **Print**. Pass `--skill DIR` for another installation. Use only trusted TeX preparations.

```bash
print=/path/to/approved/print
"$py" -B publishing/zenodo.py plan "$article" --print "$print"
```

The private `abstracts.sha256` receipt covers both PDFs and the exact `tex/*.abs` files CAS wrote and read. For the historical linked reading copies the publisher also checks that each contains the original bytes and only the expected article links were appended to the extracted text. By default it deposits the PDFs in the checkout. Use `--original` to test the matching archival pair.

Check both abstracts, the two article URLs, credit, classification, publication date, license and file hashes. New records use the archive's creator and ORCID, publication type Preprint and CC BY 4.0. Production plans use `--production` to show the final title. Sandbox titles carry a test prefix.

The description accepts paragraphs, emphasis, lists, web links, code and tables. The renderer protects inline and display formulas before parsing Markdown, escapes HTML and emits the [Zenodo HTML subset](https://developers.zenodo.org/#representation). Use standard MathJax commands. Check unusual macros in the preview. No Markdown abstract files are generated or uploaded. Optional `--note 'Markdown text'` adds a paragraph after the abstracts. The GitHub directory and article page are also structured related identifiers.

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
| `plan` | Before contacting Zenodo | Local description, links and file hashes |
| `create` | First deposit only | New record with a reserved DOI until published |
| `edit` | Same files | Update the title and description, merge subjects and article links, retain the existing DOI |
| `version` | Changed files | Create a linked draft, replace only changed files and verify a distinct version DOI under the same concept |
| `verify` | After publication | Read back metadata, DOI and both PDF downloads |

Use the published **version record number** with `--record NUMBER` for an existing record without local state. Give the same note on retries and verification. Existing unrelated metadata is retained. Review any manually written description before replacing it. Zenodo manages the DOIs.

## Authorized production release

Use this only for a separately authorized publication. The script checks the GitHub remote, current branch, remote HEAD and a clean article directory. The other production actions use the same flags as Sandbox. For an existing article it uses the verified record journal or the version DOI in `site.json`.

```bash
# Example for a revised paper already committed to main, with a new approved print.
"$py" -B publishing/zenodo.py version "$article" --print "$print" --production
# Review the draft before publishing.
"$py" -B publishing/zenodo.py version "$article" --print "$print" --production --publish --write-site --push
```

Use `create` in place of `version` for a new article. Use `edit` for a metadata correction with identical deposited PDFs. A metadata edit of a historical deposit can use the original print while GitHub continues to serve the reviewed linked copies. Leave the existing DOI pins intact for that case.

`--write-site` requires the two downloaded production files to match the checkout byte for byte. It preserves other `site.json` fields, stores the version DOI and both SHA-256 hashes, then builds and checks the site. `--push` commits only that file and pushes main without force. Without `--push` the local change is available for review. The existing builder adds the DOI to the article, catalogue, metadata, BibTeX and CSV. Check [Pages deployment](https://github.com/vasja34/preprints/actions/workflows/pages.yml) after the push.

## Recover

The local journal lives inside the Git directory under `zenodo/<environment>/<article>/`. The integration trial has its own `zenodo/sandbox-trial/` journal. A lock serializes operations. No token is recorded. Preserve the journal across retries.

- If an upload fails, repeat the exact command. The publisher checks the saved draft and skips matching files.
- If submission times out, the publisher checks the public record before any further submission. Inspect **My uploads** for unresolved drafts. A pending request with an unknown result blocks automatic duplication. Reconcile that state with the account before archiving the journal.
- If publication succeeded and the site update is missing, use `verify --production --write-site` with the same article, print and note on a clean checkout. Add `--push` only when authorized.
- If Git failed after the DOI commit, retry the normal Git push. Do not create another deposit. On HTTP 403 check the host, token scopes and account access. On HTTP 429 wait for the service limit to reset.
