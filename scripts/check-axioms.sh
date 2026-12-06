#!/usr/bin/env bash
set -euo pipefail

tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cat > "$tmp/AxiomCheck.lean" <<'LEAN'
import NonlinearCZ
#print axioms NonlinearCZ.conditionalQuadratic33
#print axioms NonlinearCZ.weakChainRuleVectorInput
LEAN
output=$(lake env lean "$tmp/AxiomCheck.lean")
printf '%s\n' "$output"
for theorem in conditionalQuadratic33 weakChainRuleVectorInput; do
  line=$(printf '%s\n' "$output" | grep -F "'NonlinearCZ.$theorem' depends on axioms: [")
  if ! [[ "$line" =~ ^.*\[([a-zA-Z.]+)(,\ [a-zA-Z.]+)*\]$ ]]; then
    echo "Unexpected axiom output for $theorem" >&2
    exit 1
  fi
  axioms=${line#*[}
  axioms=${axioms%]}
  IFS=',' read -r -a items <<< "$axioms"
  for axiom in "${items[@]}"; do
    case "${axiom# }" in
      propext|Classical.choice|Quot.sound) ;;
      *) echo "Unexpected axiom for $theorem: $axiom" >&2; exit 1 ;;
    esac
  done
done
