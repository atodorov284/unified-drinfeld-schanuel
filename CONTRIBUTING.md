# Contributing to UnifiedDrinfeldSchanuel

Thank you for your interest in this formalization.

* **Issues.** Please report suspected mismatches between the Lean statements and the
  mathematical claims, build problems, or bibliographic errors through the issue tracker.
* **Pull requests.** Changes must keep `lake build` green with `warningAsError = true`.
  They must introduce no `sorry` and no axioms beyond `propext`, `Classical.choice`
  and `Quot.sound`; check with `lake env lean scripts/PrintAxioms.lean`. They must
  also keep every file in the Lean module system.
* **Statements.** Please do not change the statements of the main theorems or the
  definitions they depend on without discussion in an issue first.
