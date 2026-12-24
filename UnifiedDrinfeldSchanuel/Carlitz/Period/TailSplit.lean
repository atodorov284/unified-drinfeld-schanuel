module

public import UnifiedDrinfeldSchanuel.Carlitz.Period.FirstSurvivor
public import UnifiedDrinfeldSchanuel.Carlitz.Period.Product
public import UnifiedDrinfeldSchanuel.Carlitz.Foundations.ExponentialTail

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # Evaluation of the aligned period tail

The suffix starts at the index immediately following the prefix. Its
Frobenius twist is obtained by evaluating the finite formal product
at `U = θ ^ (q ^ r)` and `t = u ^ (q ^ (n + r + 1))`.
-/

namespace Carlitz

open Polynomial WithZero Filter Topology
open MonoidWithZeroHom.ValueGroup₀

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- Evaluation of the coefficient polynomials after the `r`th Frobenius twist. -/
def periodCoeffMap (r : ℕ) : A F →+* KInf F :=
  ((tailFrobenius r).comp polynomialMap).toRingHom

/-- Value of the tail indeterminate after alignment. -/
def periodTailArgument (n r : ℕ) : KInf F :=
  u ^ (q F ^ (n + r + 1))

private theorem periodTailFactor (n r i : ℕ) :
    (1 - (u : KInf F) ^ (q F ^ (n + i + 1) - 1)) ^ (q F ^ r) =
      1 - periodCoeffMap r X * periodTailArgument n r ^ (q F ^ i) := by
  have hu : (u : KInf F) ≠ 0 := by
    intro hz
    have h := w_u (F := F)
    rw [hz, map_zero] at h
    exact exp_ne_zero h.symm
  have hq : 1 < q F := Fintype.one_lt_card
  have hle : q F ^ r ≤ q F ^ (n + i + 1) * q F ^ r := by
    simpa only [one_mul] using Nat.mul_le_mul_right (q F ^ r)
      (Nat.one_le_pow _ _ (by omega : 0 < q F))
  have hpower : q F ^ (n + i + 1) * q F ^ r = q F ^ (n + r + 1) * q F ^ i := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [← tailFrobenius_apply, map_sub, map_one, tailFrobenius_apply, ← pow_mul,
    Nat.sub_mul, one_mul, pow_sub₀ _ hu hle, hpower, pow_mul]
  simp [periodCoeffMap, periodTailArgument, polynomialMap, theta, tailFrobenius_apply,
    mul_comm]

/-- Exact finite version of the aligned period-tail identity. -/
theorem Hpartial_add_pow_eq_periodTrunc (n r N b : ℕ) :
    ((Hpartial (F := F) (n + N)) ^ (q F ^ r)) ^ b =
      ((Hpartial (F := F) n) ^ (q F ^ r)) ^ b *
        (periodTrunc F N b).eval₂ (periodCoeffMap r) (periodTailArgument n r) := by
  have hsplit : Hpartial (F := F) (n + N) =
      Hpartial n * ∏ i ∈ Finset.range N, (1 - (u : KInf F) ^ (q F ^ (n + i + 1) - 1)) := by
    simp only [Hpartial, Finset.prod_range_add]
  rw [hsplit, mul_pow, mul_pow, periodTrunc, eval₂_pow]
  congr 1
  congr 1
  rw [← Finset.prod_pow, ← coe_eval₂RingHom, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [periodTailFactor, coe_eval₂RingHom]
  simp only [eval₂_sub, eval₂_one, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X]

private theorem w_aligned_period_monomial_le (n r l : ℕ) {P : A F}
    (hP : P.natDegree ≤ l) :
    w (periodCoeffMap (F := F) r P * periodTailArgument n r ^ l) ≤ exp (-(l : ℤ)) := by
  by_cases hp : P = 0
  · simp [hp]
  have hq : 1 < q F := Fintype.one_lt_card
  have hpow : q F ^ r < q F ^ (n + r + 1) :=
    pow_right_strictMono₀ hq (by omega)
  change w ((tailFrobenius r (polynomialMap P)) * ((u : KInf F) ^ (q F ^ (n + r + 1))) ^ l) ≤ _
  rw [tailFrobenius_apply, map_mul, map_pow, w_polynomial hp, map_pow, map_pow, w_u,
    ← exp_nsmul, ← exp_nsmul, ← exp_nsmul, ← exp_add, exp_le_exp]
  simp only [nsmul_eq_mul, ← Int.natCast_mul, mul_neg, mul_one]
  have hb : q F ^ r * P.natDegree + l ≤ l * q F ^ (n + r + 1) := by
    calc
      _ ≤ q F ^ r * l + l := Nat.add_le_add_right (Nat.mul_le_mul_left _ hP) _
      _ = l * (q F ^ r + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hpow
  have hb' : (q F ^ r : ℕ) * (P.natDegree : ℤ) + l ≤ (l : ℤ) * (q F ^ (n + r + 1) : ℕ) := by
    exact_mod_cast hb
  push_cast
  push_cast at hb'
  nlinarith only [hb']

/-- The stable coefficients sum to the limit of the specialized finite suffixes. -/
theorem tendsto_periodTrunc_eval (n r b : ℕ) :
    Tendsto (fun N => (periodTrunc F N b).eval₂ (periodCoeffMap r) (periodTailArgument n r))
      atTop (𝓝 (∑' l : ℕ, periodCoeffMap r (periodCoeff F b l) * periodTailArgument n r ^ l)) := by
  let f (l : ℕ) : KInf F :=
    periodCoeffMap r (periodCoeff F b l) * periodTailArgument n r ^ l
  let g (N l : ℕ) : KInf F :=
    periodCoeffMap r ((periodTrunc F N b).coeff l) * periodTailArgument n r ^ l
  have hf (l : ℕ) : w (f l) ≤ exp (-(l : ℤ)) :=
    w_aligned_period_monomial_le n r l (periodCoeff_natDegree_le_index b l)
  have hg (N l : ℕ) : w (g N l) ≤ exp (-(l : ℤ)) :=
    w_aligned_period_monomial_le n r l (periodTrunc_coeff_natDegree_le_index N b l)
  let : NonarchimedeanAddGroup (KInf F) := laurent_nonarchimedean
  have hfSum : HasSum f (∑' l, f l) :=
    (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      (by simpa [Nat.cofinite_eq_atTop] using tendsto_zero_of_w_le_neg_index hf)).hasSum
  have hgSum (N : ℕ) : HasSum (g N)
      ((periodTrunc F N b).eval₂ (periodCoeffMap r) (periodTailArgument n r)) := by
    rw [eval₂_eq_sum, Polynomial.sum_def]
    apply hasSum_sum_of_ne_finset_zero
    intro l hl
    have hzero := notMem_support_iff.mp hl
    simp [g, hzero]
  have hsmall (N : ℕ) : w ((periodTrunc F N b).eval₂ (periodCoeffMap r) (periodTailArgument n r) -
      ∑' l, f l) ≤ exp (-(N : ℤ)) := by
    apply w_le_of_hasSum ((hgSum N).sub hfSum)
    intro l
    by_cases h : l < q F ^ N
    · have hgl : g N l = f l := by dsimp [g, f]; rw [periodCoeff_eq_of_lt N b l h]
      simp [hgl]
    · have hq : 1 < q F := Fintype.one_lt_card
      have hNl : N ≤ l := (Nat.lt_pow_self hq).le.trans (Nat.le_of_not_gt h)
      have hExp : exp (-(l : ℤ)) ≤ exp (-(N : ℤ)) :=
        exp_le_exp.mpr (by exact_mod_cast neg_le_neg (Int.ofNat_le.mpr hNl))
      exact w.map_sub_le ((hg N l).trans hExp) ((hf l).trans hExp)
  have hlim := (tendsto_zero_of_w_le_neg_index hsmall).add
    (tendsto_const_nhds (x := ∑' l, f l) (f := atTop))
  simpa [f] using hlim

/-- Note 15, equation (6), written with prefix length `n` and Frobenius
offset `r`. In particular `n = m - r` gives the common tail scale. -/
theorem H_pow_eq_aligned_period_tail (n r b : ℕ) :
    ((H (F := F)) ^ (q F ^ r)) ^ b =
      ((Hpartial (F := F) n) ^ (q F ^ r)) ^ b *
        ∑' l : ℕ, periodCoeffMap r (periodCoeff F b l) * periodTailArgument n r ^ l := by
  have hleft := (((tendsto_Hpartial (F := F)).comp (tendsto_add_atTop_nat n)).pow (q F ^ r)).pow b
  have hright := (tendsto_periodTrunc_eval (F := F) n r b).const_mul
    (((Hpartial (F := F) n) ^ (q F ^ r)) ^ b)
  refine tendsto_nhds_unique ?_ hright
  simpa only [Function.comp_def, Nat.add_comm _ n, Hpartial_add_pow_eq_periodTrunc] using hleft

end
end Carlitz
