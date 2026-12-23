# Palomar verification scripts

`check-lean-sources.py`, `validate-formalization.rb` and `verify-comparator.sh` are
copied from the Palomar starter repository
[PalomarRegistry/PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate)
(Apache-2.0). The only change is that the two that locate the repository root look two
directories up, since they live in `.github/scripts/`. `.github/workflows/palomar.yml` runs them, so CI checks this project
the way the registry does: Lean source rules, metadata, and `lake comparator` (which
needs Linux with `bwrap`), which checks that `Solution.lean` proves exactly the
statements of `Challenge.lean`.

`scripts/check-challenge.sh` is ours: a fast local stand-in for the Comparator comparison
that also runs on macOS. After `lake build Challenge Solution` it checks, in a few
seconds, that every project constant the compared theorems depend on has the same
type and value in `Challenge` and `Solution`. The sandboxed Comparator run on
GitHub Actions remains the authoritative check.
