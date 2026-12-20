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
            printf '%s\n' 'Usage: bash src/build_and_publish.sh [--quick | --lean] [--offline]' \
              'Default runs calculations, browser tests and fresh Lean checks.' \
              '  --quick    Check examples, dashboard and proof sources without compiling Lean.' \
              '  --lean     Build and verify the Lean results only.' \
              '  --offline  Require installed tools and cached dependencies.' \
              'See tests/README.md for prerequisites and outputs.'
            exit 0 ;;
        *) echo "Unknown option $arg. See --help." >&2; exit 2 ;;
    esac
done
runs=${SHTUKA_OUTPUT:-${XDG_STATE_HOME:-$HOME/.local/state}/absolute-shtuka}
cache=${XDG_CACHE_HOME:-$HOME/.cache}/absolute-shtuka
for path in "$runs" "$cache"; do
    if [[ "$(realpath -m -- "$path")/" == "$root/"* ]]; then
        echo "Choose output and cache directories outside the source tree." >&2
        exit 2
    fi
done
mkdir -p -- "$runs" "$cache"
out=$(mktemp -d "$(cd -- "$runs" && pwd -P)/$(date -u +%Y%m%dT%H%M%SZ)-XXXXXXXX")
printf 'Run directory: %s\n' "$out"
printf 'stage\tstatus\tseconds\n' > "$out/stages.tsv"
unset PYTEST_ADDOPTS PYTEST_PLUGINS PYTEST_CURRENT_TEST
export PYTHONDONTWRITEBYTECODE=1 PYTEST_DISABLE_PLUGIN_AUTOLOAD=1 TZ=UTC LC_ALL=C.UTF-8
export CARGO_TARGET_DIR="$out/cargo" SHTUKA_OFFLINE="$offline" LAKE_ARTIFACT_CACHE=false
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-5}"
if (( offline )); then export LAKE_NO_CACHE=true; fi
if [[ $mode != quick && -n ${SHTUKA_PACKAGES:-} ]]; then
    SHTUKA_PACKAGES=$(realpath -e -- "$SHTUKA_PACKAGES")
    export SHTUKA_PACKAGES
fi
py=${SHTUKA_PYTHON:-}
if [[ -x "$py" && "$py" != /* ]]; then py="$PWD/$py"; fi
cd -- "$root"

run_stage() {
    local name=$1 start=$SECONDS code
    shift
    printf '[%s UTC] %s\n' "$(date -u +%T)" "$name"
    if "$@" >"$out/$name.log" 2>&1; then
        printf '%s\tPASS\t%d\n' "$name" "$((SECONDS-start))" >>"$out/stages.tsv"
        tail -n 2 "$out/$name.log"
    else
        code=$?
        printf '%s\tFAIL\t%d\n' "$name" "$((SECONDS-start))" >>"$out/stages.tsv"
        tail -n 15 "$out/$name.log" >&2
        printf 'Stopped. See %s/%s.log\n' "$out" "$name" >&2
        exit "$code"
    fi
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
    cargo clippy --locked --offline --all-targets --all-features -- -D warnings &&
    cargo build --locked --offline --release &&
    cargo test --locked --offline --release --workspace &&
    RUSTDOCFLAGS="-D warnings" cargo doc --locked --offline --no-deps
)

if [[ $mode != lean ]]; then
    run_stage sources python3 -IB tests/lean/verify.py --sources
    run_stage python prepare_python
    run_stage dashboard python3 -IB visualizations/dashboard.py
    run_stage rust rust_checks
    run_stage finite python3 -IB src/cpp-reference/finite/reproduce.py
    run_stage periods python3 -IB src/cpp-reference/periods/reproduce.py
    run_stage tables python3 -IB src/python/reference.py
    run_stage tests "$py" -IBm pytest -c tests/pytest.ini --rootdir="$root" \
        -p no:cacheprovider -q --tb=short --junitxml="$out/tests.xml" tests
fi
if [[ $mode != quick ]]; then
    printf 'Clean Lean build and two fresh kernel replays. Follow %s/proofs.log\n' "$out"
    run_stage proofs python3 -IBu tests/lean/check.py "$out" "$cache"
else
    echo "Quick checks only. Lean compilation and kernel replays skipped."
fi
printf 'Checks passed. Report: %s/stages.tsv\n' "$out"
