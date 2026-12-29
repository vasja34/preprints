#!/usr/bin/env bash
# Reproduce the calculations and formal results locally.
set -Eeuo pipefail
umask 077
root=$(cd -- "$(dirname -- "$0")/.." && pwd -P)
mode=all
offline=0
for arg in "$@"; do
    case "$arg" in
        --quick|--lean)
            [[ $mode == all ]] || { echo "Choose --quick or --lean." >&2; exit 2; }
            mode=${arg#--} ;;
        --offline) offline=1 ;;
        -h|--help)
            printf '%s\n' 'Usage: bash src/verify_results.sh [--quick | --lean] [--offline]' \
              'Default runs calculations, browser tests and fresh Lean checks.' \
              '  --quick    Check examples, dashboard and proof sources without compiling Lean.' \
              '  --lean     Build and verify the Lean results only.' \
              '  --offline  Require installed tools and cached dependencies.' \
              'All verification runs print and save formal-verification.txt.' \
              'See tests/README.md for prerequisites and outputs.'
            exit 0 ;;
        *) echo "Unknown option $arg. See --help." >&2; exit 2 ;;
    esac
done
export XDG_CACHE_HOME="${XDG_CACHE_HOME:-$HOME/.cache}"
[[ $XDG_CACHE_HOME == /* ]] || { echo "Use an absolute XDG_CACHE_HOME." >&2; exit 2; }
cache=$XDG_CACHE_HOME/absolute-shtuka
runs=$cache/flag-resolution/runs
for path in "$runs" "$cache"; do
    if [[ "$(realpath -m -- "$path")/" == "$root/"* ]]; then
        echo "Choose output and cache directories outside the source tree." >&2
        exit 2
    fi
done
mkdir -p -- "$runs" "$cache"
out=$(mktemp -d "$(cd -- "$runs" && pwd -P)/$(date -u +%Y%m%dT%H%M%SZ)-XXXXXXXX")
printf 'Run directory: %s\n' "$out"
printf 'stage\tstatus\tseconds\texit\tsha256\trun\n' > "$out/stages.tsv"
finish() {
    local rc=$1 report_code report="$out/formal-verification.txt" expected prior=0
    trap - EXIT INT TERM
    set +e
    if [[ -e "$report" ]]; then
        prior=1
        mv -- "$report" "$out/prior-report.txt"
        printf '%s\n' 'Unexpected pre-existing report in a fresh run.' > "$out/report-errors.log"
        report_code=1
    else
        python3 -IB "$root/src/formal_report.py" "$out" "$mode" "$rc" \
            >"$out/report-output.log" 2>"$out/report-errors.log"
        report_code=$?
    fi
    expected='FORMAL VERIFICATION PASSED'
    if [[ $mode == quick ]]; then expected='FORMAL VERIFICATION SKIPPED (--quick)'; fi
    if (( rc || report_code )); then expected='FORMAL VERIFICATION FAILED'; fi
    if (( prior )) || [[ ! -s "$report" ]] ||
       ! cmp -s "$report" "$out/report-output.log" ||
       ! grep -Fxq "Article $(basename "$root") | Run $(basename "$out") | Mode $mode" "$report" ||
       [[ $(tail -n 1 "$report") != "$expected" ]]; then
        {
            printf 'FORMAL VERIFICATION REPORT\nArticle %s | Run %s | Mode %s\n' \
                "$(basename "$root")" "$(basename "$out")" "$mode"
            printf 'Evidence directory: %s\n' "$out"
            printf 'Recorded driver stages (unreconciled)\n'
            cat "$out/stages.tsv"
            printf '[FAIL] Reporter failed or produced inconsistent output, exit %s, driver exit %s | report-errors.log, stages.tsv\n' "$report_code" "$rc"
            tail -n 3 "$out/report-errors.log"
            printf '[SKIP] Evidence reconciliation stopped on reporter failure\nFORMAL VERIFICATION FAILED\n'
        } > "$out/fallback.txt"
        mv -- "$out/fallback.txt" "$report"
        report_code=1
    fi
    cat "$report"
    printf 'Formal report: %s\n' "$report"
    if (( rc )); then exit "$rc"; fi
    if (( report_code )); then exit "$report_code"; fi
    printf 'Requested checks passed. Report: %s/stages.tsv\n' "$out"
}
trap 'finish "$?"' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

mkdir -- "$out/tmp"
export TMPDIR="$out/tmp" TMP="$out/tmp" TEMP="$out/tmp" SHTUKA_RUN="$out"
unset PYTEST_ADDOPTS PYTEST_PLUGINS PYTEST_CURRENT_TEST
export PYTHONDONTWRITEBYTECODE=1 PYTEST_DISABLE_PLUGIN_AUTOLOAD=1 TZ=UTC LC_ALL=C.UTF-8
export CARGO_TARGET_DIR="$out/cargo" SHTUKA_OFFLINE="$offline" LAKE_ARTIFACT_CACHE=false
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-5}"
if (( offline )); then export LAKE_NO_CACHE=true; fi
if [[ $mode != quick && -n ${SHTUKA_PACKAGES:-} ]]; then
    SHTUKA_PACKAGES=$(realpath -m -- "$SHTUKA_PACKAGES")
    export SHTUKA_PACKAGES
fi
py=${SHTUKA_PYTHON:-}
if (( offline )) && [[ -z "$py" ]]; then py=$(command -v python3); fi
if [[ -x "$py" && "$py" != /* ]]; then py="$PWD/$py"; fi
cd -- "$root"

run_stage() {
    local name=$1 start=$SECONDS code=0 status=PASS digest
    shift
    printf '[%s UTC] %s\n' "$(date -u +%T)" "$name"
    printf '%s\n' "$name" > "$out/in-progress"
    "$@" >"$out/$name.log" 2>&1 || code=$?
    if (( code == 0 )) && [[ $name != sources && $name != proofs ]]; then
        python3 -IB src/formal_report.py --reader-output "$out" "$name" >>"$out/$name.log" 2>&1 || code=$?
    fi
    if (( code )); then status=FAIL; fi
    digest=$(sha256sum < "$out/$name.log")
    printf '%s\t%s\t%d\t%d\t%.64s\t%s\n' "$name" "$status" "$((SECONDS-start))" "$code" "$digest" "$(basename "$out")" >>"$out/stages.tsv"
    : > "$out/in-progress"
    if (( code )); then
        tail -n 15 "$out/$name.log" >&2
        printf 'Stopped. See %s/%s.log\n' "$out" "$name" >&2
        exit "$code"
    fi
    tail -n 2 "$out/$name.log"
}

prepare_python() {
    if [[ ! -x "$py" ]]; then
        if (( offline )) || [[ -n ${SHTUKA_PYTHON:-} ]]; then
            echo "Missing test Python $py" >&2; return 1
        fi
        python3 -m venv "$out/venv" || return
        py="$out/venv/bin/python"
        "$py" -m pip install --disable-pip-version-check -r tests/requirements.txt || return
    fi
    "$py" -IB - <<'PY' || return
from importlib.metadata import version
from pathlib import Path
for row in Path("tests/requirements.txt").read_text().splitlines():
    name, wanted = row.split("==")
    found = version(name)
    if found != wanted:
        raise SystemExit(f"{name} requires {wanted}, found {found}")
    print(name, found)
PY
    if [[ -z ${CHROMIUM:-} ]] && ! command -v chromium >/dev/null && (( !offline )); then
        PLAYWRIGHT_BROWSERS_PATH="$out/browsers"
        export PLAYWRIGHT_BROWSERS_PATH
        "$py" -m playwright install chromium || return
    fi
}

rust_checks() (
    cd src/rust &&
    cargo fmt --check &&
    cargo clippy --release --locked --offline --all-targets --all-features -- -D warnings &&
    cargo build --locked --offline --release &&
    cargo test --locked --offline --release --workspace &&
    RUSTDOCFLAGS="-D warnings" cargo doc --release --locked --offline --no-deps
)

reader_tests() {
    "$py" -IBm pytest -c tests/pytest.ini --rootdir="$root" \
        --basetemp="$out/test-work" -p no:cacheprovider -q --tb=short --junitxml="$out/tests.xml" tests || return
    local value
    value=$(sha256sum < "$out/tests.xml") || return
    printf 'tests.xml %.64s\n' "$value"
}

if [[ $mode != lean ]]; then
    run_stage sources python3 -IB tests/lean/verify.py --sources "$out"
    run_stage python prepare_python
    run_stage dashboard python3 -IB visualizations/dashboard.py
    run_stage rust rust_checks
    run_stage reference python3 -IB src/python/reference.py --compare "$CARGO_TARGET_DIR/release"
    run_stage tests reader_tests
fi
if [[ $mode != quick ]]; then
    printf 'Clean Lean build and two fresh kernel replays. Follow %s/proofs.log\n' "$out"
    run_stage proofs python3 -IBu tests/lean/check.py "$out" "$cache"
fi
