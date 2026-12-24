module

public import UnifiedDrinfeldSchanuel.Carlitz.Foundations.ExponentialTail

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # The surviving coefficient controls valuation

This is the valuation comparison in Note 15, §8. The auxiliary matrix
supplies exact zeros at the initial indices and a nonzero limiting
coefficient at the first surviving index.
-/

namespace Carlitz

open Filter Topology WithZero
open MonoidWithZeroHom.ValueGroup₀

noncomputable section

variable {F : Type*} [Field F]

private theorem w_u_pow (j : ℕ) :
    w ((u : KInf F) ^ j) = exp (-(j : ℤ)) := by
  rw [map_pow, w_u, ← exp_nsmul]
  simp

/-- If the coefficient growth is at most linear in the index, then the
first surviving term fixes the valuation for all sufficiently large scales. -/
theorem eventually_w_period_series {a : ℕ → ℕ → KInf F} {result : ℕ → KInf F}
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {ν : ℕ} {c : KInf F} (hc : c ≠ 0)
    (hfirst : Tendsto (fun n => a n ν) atTop (𝓝 c))
    (hzero : ∀ᶠ n in atTop, ∀ l < ν, a n l = 0)
    {C D : ℤ} (hbound : ∀ᶠ n in atTop, ∀ l, w (a n l) ≤ exp (C + D * l))
    (hs : ∀ᶠ n in atTop, HasSum (fun l : ℕ => a n l * (u : KInf F) ^ (M n * l)) (result n)) :
    ∀ᶠ n in atTop, w (result n) = exp ((w c).log - (M n * ν : ℕ)) := by
  have hc' : w c ≠ 0 := (_root_.map_ne_zero w).mpr hc
  have hfirst' : ∀ᶠ n in atTop, w (a n ν) = w c :=
    hfirst.eventually (Valued.locally_const hc')
  let B := max D (C + D * (ν + 1) - (w c).log + 1)
  have hB : ∀ᶠ n in atTop, B.toNat ≤ M n := (tendsto_atTop.mp hM) B.toNat
  filter_upwards [hzero, hbound, hs, hfirst', hB] with n hnzero hnbound hns hnfirst hnB
  have hBM : B ≤ (M n : ℤ) := by omega
  have hDM : D ≤ (M n : ℤ) := (le_max_left _ _).trans hBM
  have hgap : C + D * (ν + 1) - (M n : ℤ) < (w c).log := by
    have hh := (le_max_right D (C + D * (ν + 1) - (w c).log + 1)).trans hBM
    omega
  let f (l : ℕ) := a n l * (u : KInf F) ^ (M n * l)
  have hfn : HasSum f (result n) := hns
  have hsumzero : ∑ l ∈ Finset.range ν, f l = 0 := by
    apply Finset.sum_eq_zero
    intro l hl
    simp [f, hnzero l (Finset.mem_range.mp hl)]
  have hhead : HasSum (fun j : ℕ => f (j + ν)) (result n) := by
    simpa only [hsumzero, sub_zero] using (hasSum_nat_add_iff' ν).mpr hfn
  have htail : HasSum (fun j : ℕ => f (j + (ν + 1))) (result n - f ν) := by
    have h := (hasSum_nat_add_iff' 1).mpr hhead
    simpa only [Finset.sum_range_one, zero_add, Nat.add_assoc, Nat.add_comm 1 ν] using h
  have hsmall : w (result n - f ν) ≤
      exp (C + D * (ν + 1) - (M n : ℤ) * (ν + 1)) := by
    apply w_le_of_hasSum htail
    intro j
    let l := j + (ν + 1)
    change w (f l) ≤ _
    dsimp only [f]
    rw [map_mul, w_u_pow]
    refine (mul_le_mul_left (hnbound l) _).trans ?_
    rw [← exp_add, exp_le_exp]
    push_cast
    have hl : (ν : ℤ) + 1 ≤ l := by dsimp [l]; omega
    nlinarith only [mul_nonneg (sub_nonneg.mpr hDM) (sub_nonneg.mpr hl)]
  have hleading : w (f ν) = exp ((w c).log - (M n * ν : ℕ)) := by
    dsimp only [f]
    rw [map_mul, hnfirst, w_u_pow]
    conv_lhs => rw [← exp_log hc', ← exp_add]
    rw [sub_eq_add_neg]
  have hstrict : w (result n - f ν) < w (f ν) := by
    rw [hleading]
    refine hsmall.trans_lt (exp_lt_exp.mpr ?_)
    push_cast
    nlinarith only [hgap]
  calc
    w (result n) = w ((result n - f ν) + f ν) := by rw [sub_add_cancel]
    _ = w (f ν) := w.map_add_eq_of_lt_right hstrict
    _ = _ := hleading

end
end Carlitz
