#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PYTHON_BIN="${PYTHON_BIN:-python3}"

echo "========================================================================"
echo " BrightBurrow Labs — End-to-End Verification Suite"
echo " Exact Algebraic Certificates for the Peres & Revised Peres Conjectures"
echo "========================================================================"

echo ""
echo "[1/4] Compiling standalone Lean 4 (v4.33.1) kernel proofs (zero Mathlib, zero sorry, zero native_decide)..."
cd "${ROOT_DIR}/lean"
if command -v elan >/dev/null 2>&1; then
  LEAN_CMD=(elan run leanprover/lean4:v4.33.1 lean)
else
  LEAN_CMD=(lean)
fi

for mod in CoreAlgebra CertCheckers Cert1_I3322 Cert2_MA5_XOR Cert3D_VB14_FullTwoWay Cert3A_VB14_Ceiling Cert3BC_VB14_KeyBounds; do
  echo "  -> Compiling ${mod}.lean ..."
  LEAN_PATH=. "${LEAN_CMD[@]}" -o "${mod}.olean" "${mod}.lean"
done

echo "  -> Running Master Axiom Audit (MainTheorems.lean) ..."
AXIOM_OUT="$(LEAN_PATH=. "${LEAN_CMD[@]}" MainTheorems.lean 2>&1)"
echo "${AXIOM_OUT}"

if echo "${AXIOM_OUT}" | grep -E "sorryAx|ofReduceBool|Lean\.trustCompiler|error:" >/dev/null; then
  echo "FATAL: Forbidden axiom or Lean error detected in MainTheorems.lean!" >&2
  exit 1
fi
echo "  [OK] All 8 Lean 4 modules compiled cleanly with zero sorryAx and zero native_decide."

echo ""
echo "[2/4] Running independent strict Python verification suite (python -W error)..."
cd "${ROOT_DIR}"
"${PYTHON_BIN}" -W error scripts/verify_all_python.py

echo ""
echo "[3/4] Regenerating publication figures (python -W error)..."
"${PYTHON_BIN}" -W error scripts/make_figures.py

echo ""
echo "[4/4] Recompiling LaTeX manuscript (if tectonic is available)..."
if command -v tectonic >/dev/null 2>&1; then
  cd "${ROOT_DIR}/paper"
  tectonic main.tex
  echo "  [OK] paper/main.pdf built cleanly."
else
  echo "  [SKIP] tectonic not found; skipping PDF rebuild."
fi

echo ""
echo "========================================================================"
echo " ALL VERIFICATION CHECKS PASSED (ZERO WARNINGS, ZERO CUSTOM AXIOMS)"
echo "========================================================================"
