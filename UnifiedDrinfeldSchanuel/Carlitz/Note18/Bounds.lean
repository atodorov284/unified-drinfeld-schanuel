module

public import UnifiedDrinfeldSchanuel.Carlitz.Note18.TheoremT11

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # Bounded approximants (E8)

`ApproxBounded F`: for every `KernelRel` and every `d`, the twisted approximants `X_{i,r}` and
the Frobenius powers `x_i^{q^r}`, `r ≤ d`, are bounded by one `θ^Y`, `Y ≥ 0`, for all large `n`.
This follows from the convergence `X_{i,r} → x_i^{q^r}` (E3, `KernelRel.approxConv`).
-/

namespace Carlitz

open Filter WithZero

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- **E8.** -/
theorem approxBounded_holds : ApproxBounded F := by
  intro R d
  obtain ⟨C₁, hC₁⟩ := exists_eventually_w_le_all (F := F)
    (f := fun (x : Fin (d + 1) × Fin R.t) n => R.approx x.1.val n x.2)
    (fun x => eventually_w_le_exp_of_tendsto (KernelRel.approxConv R x.1.val x.2))
  obtain ⟨C₂, hC₂⟩ := exists_eventually_w_le_all (F := F)
    (f := fun (x : Fin (d + 1) × Fin R.t) (_ : ℕ) => R.x x.2 ^ (q F ^ x.1.val))
    (fun x => eventually_w_le_exp_of_tendsto (tendsto_const_nhds (x := R.x x.2 ^ (q F ^ x.1.val))))
  refine ⟨max 0 (max C₁ C₂), le_max_left _ _, ?_⟩
  filter_upwards [hC₁, hC₂] with n h1 h2 r hr i
  refine ⟨(h1 (⟨r, Nat.lt_succ_of_le hr⟩, i)).trans ?_, (h2 (⟨r, Nat.lt_succ_of_le hr⟩, i)).trans ?_⟩
  · rw [exp_le_exp]; exact (le_max_left _ _).trans (le_max_right _ _)
  · rw [exp_le_exp]; exact (le_max_right _ _).trans (le_max_right _ _)

end

end Carlitz
