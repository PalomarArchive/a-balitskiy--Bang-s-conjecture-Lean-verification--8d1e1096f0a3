# Contributing to the affine plank formalization

Keep the advertised theorem explicit in `Challenge.lean` and `Solution.lean`. The challenge imports Mathlib alone. The proof belongs in `BangByIntegration/Proof.lean` and the solution imports it through `BangByIntegration.lean`. Never import the challenge into a proof module. The only intentional placeholder is the challenge proof.

Use the Lean module system in every Lean file. Keep sources below 10,000 lines and keep `Challenge.lean` within 1,000 lines and 100 KiB. Run `python3 scripts/check-lean-sources.py` to check these constraints.

When changing the proof or statement, check the manuscript correspondence in the README, the independent cover statement in `Audit.lean`, the declaration list in `comparator.json` and the provenance in `formalization.yaml`. For a toolchain update, synchronize the root and documentation projects and commit both manifests.

Run the checks in the README, including the sandboxed Comparator check on Linux. Regenerate the local verification record when the source changes. Keep generated dependencies, object files and exports out of the repository.
