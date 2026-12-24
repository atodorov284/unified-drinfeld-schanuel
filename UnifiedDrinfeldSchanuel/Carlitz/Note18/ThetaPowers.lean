module

public import UnifiedDrinfeldSchanuel.Carlitz.Note18.PeriodMatrix

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # `θ^s`, `s < m`, are independent over `m`-th powers in `K_∞`

If `∑_{s < m} θ^s Y_s^m = 0` in `K_∞ = F((1/θ))`, then every `Y_s = 0`
(`eq_zero_of_sum_theta_mul_pow`). The nonzero terms have valuations `s + m v(Y_s)`, which
are pairwise distinct (they differ mod `m`), so the largest one dominates the sum.

With `m = p^b` this replaces the `p^b`-th roots of [P, (4.3)] (which [P] takes in `k`,
although `k` is not perfect): it shows that the high-weight coefficient (4.3) cannot vanish
eventually under condition (2) (R5c).
-/

namespace Carlitz

open WithZero
open MonoidWithZeroHom.ValueGroup₀

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

omit [Fintype F] in
theorem theta_ne_zero : (theta : KInf F) ≠ 0 := by
  intro h
  have := w_theta (F := F)
  rw [h, map_zero] at this
  exact exp_ne_zero this.symm

omit [Fintype F] in
/-- **Independence of `θ^s` over `m`-th powers.** -/
theorem eq_zero_of_sum_theta_mul_pow {m : ℕ} (Y : Fin m → KInf F)
    (h : ∑ s : Fin m, (theta : KInf F) ^ (s : ℕ) * Y s ^ m = 0) (s : Fin m) : Y s = 0 := by
  classical
  by_contra hne
  have hm : m ≠ 0 := (Fin.pos s).ne'
  set S := Finset.univ.filter (fun s : Fin m => Y s ≠ 0)
  have hS : S.Nonempty := ⟨s, by simp [S, hne]⟩
  let val : Fin m → ℤ := fun s => (s : ℤ) + m * (w (Y s)).log
  obtain ⟨j, hjS, hjmax⟩ := S.exists_max_image val hS
  have hYj : Y j ≠ 0 := (Finset.mem_filter.mp hjS).2
  have hw : ∀ s, Y s ≠ 0 → w ((theta : KInf F) ^ (s : ℕ) * Y s ^ m) = exp (val s) := by
    intro s hs
    have hY : w (Y s) = exp (w (Y s)).log := (exp_log ((map_ne_zero w).mpr hs)).symm
    rw [map_mul, map_pow, map_pow, w_theta, hY, ← exp_nsmul, ← exp_nsmul, ← exp_add]
    congr 1
    simp only [val, nsmul_eq_mul, mul_one]
  have hj0 : w ((theta : KInf F) ^ (j : ℕ) * Y j ^ m) ≠ 0 := by
    rw [hw j hYj]; exact exp_ne_zero
  have hdom : ∀ i ∈ Finset.univ \ {j}, w ((theta : KInf F) ^ (i : ℕ) * Y i ^ m) <
      w ((theta : KInf F) ^ (j : ℕ) * Y j ^ m) := by
    intro i hi
    have hij : i ≠ j := by simpa using hi
    by_cases hYi : Y i = 0
    · rw [hYi, zero_pow hm, mul_zero, map_zero]
      exact zero_lt_iff.mpr hj0
    · rw [hw i hYi, hw j hYj, exp_lt_exp]
      have hle : val i ≤ val j := hjmax i (by simp [S, hYi])
      refine lt_of_le_of_ne hle fun heq => hij ?_
      have hmod := congrArg (· % (m : ℤ)) heq
      simp only [val, Int.add_mul_emod_self_left] at hmod
      rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i.isLt),
        Int.emod_eq_of_lt (by positivity) (by exact_mod_cast j.isLt)] at hmod
      exact Fin.ext (by exact_mod_cast hmod)
  have hsum := congrArg w h
  rw [map_zero, Valuation.map_sum_eq_of_lt w (Finset.mem_univ j) hdom] at hsum
  exact hj0 hsum

end

end Carlitz
