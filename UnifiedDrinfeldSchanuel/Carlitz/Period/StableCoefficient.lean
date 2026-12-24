module

public import UnifiedDrinfeldSchanuel.Carlitz.Foundations.Factorial
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-!
# Stable period coefficients for the truncated reciprocal-period product

Note 15, §5.  For a finite field `F` with `q = Carlitz.q F`, define the finite
truncation

`P_{N,b}(U,t) = (∏ j < N, (1 - U t^{q^j}))^b ∈ F[U][t]`.

Adjoining factors indexed `k ≥ N` multiplies `∏ j < N, (1 - U t^{q^j})` by a
polynomial congruent to `1` modulo `t^{q^N}` (every adjoined factor has
`t`-order `q^k ≥ q^N`), and `(1 + t^{q^N} R)^b ≡ 1 (mod t^{q^N})`.  Hence the
coefficient of `t^l` is independent of `N` for `l < q^N`.  This needs no
characteristic hypothesis.  `N = 0` and `b = 0` are included.
-/

namespace Carlitz

open Polynomial BigOperators

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- `P_{N,b}(U,t) = (∏ j < N, (1 - U t^{q^j}))^b` in `F[U][t]`. -/
def periodTrunc (F : Type*) [Field F] [Fintype F] (N b : ℕ) : Polynomial (Polynomial F) :=
  (∏ j ∈ Finset.range N, (1 - C X * X ^ (q F ^ j))) ^ b

/-- In any commutative ring, `(1 + x)^b = 1 + x * s` for some `s`. -/
lemma one_add_pow_exists {R : Type*} [CommRing R] (x : R) (b : ℕ) :
    ∃ s, (1 + x) ^ b = 1 + x * s := by
  induction b with
  | zero => exact ⟨0, by simp⟩
  | succ b ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨1 + s + s * x, ?_⟩
    rw [pow_succ, hs]
    ring

/-- In any commutative ring, a finite product of factors `1 + x * g k` has the
form `1 + x * r`. -/
lemma prod_one_add_mul_exists {R : Type*} [CommRing R] {ι : Type*}
    (x : R) (s : Finset ι) (g : ι → R) :
    ∃ r, (∏ k ∈ s, (1 + x * g k)) = 1 + x * r := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨g a + r + x * g a * r, ?_⟩
    rw [Finset.prod_insert ha, hr]
    ring

/-- The period factor `1 - U t^{q^k}` has `t`-order `q^k`: it equals
`1 + t^{q^k} * (-U)`. -/
lemma periodFactor_eq_one_add (k : ℕ) :
    (1 - C X * X ^ (q F ^ k) : Polynomial (Polynomial F)) =
      1 + X ^ (q F ^ k) * (-C (X : Polynomial F) : Polynomial (Polynomial F)) := by
  ring

/-- The product of adjoined factors indexed `N ≤ k < N'` is congruent to `1`
modulo `t^{q^N}`. -/
lemma prod_adjoined (N N' : ℕ) (_hN : N ≤ N') :
    ∃ R : Polynomial (Polynomial F),
      (∏ k ∈ Finset.Ico N N', (1 - C X * X ^ (q F ^ k) : Polynomial (Polynomial F))) =
        1 + X ^ (q F ^ N) * R := by
  have hq : 1 < q F := Fintype.one_lt_card
  -- rewrite each adjoined factor as `1 + t^{q^N} * g k`
  have key : ∀ k ∈ Finset.Ico N N',
      (1 - C X * X ^ (q F ^ k) : Polynomial (Polynomial F)) =
        1 + X ^ (q F ^ N) * (X ^ (q F ^ k - q F ^ N) * (-C (X : Polynomial F))) := by
    intro k hk
    have hNk : N ≤ k := (Finset.mem_Ico.mp hk).1
    have hpow : q F ^ N ≤ q F ^ k := Nat.pow_le_pow_right (by omega) hNk
    rw [periodFactor_eq_one_add]
    congr 1
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hpow]
  rw [Finset.prod_congr rfl key]
  exact prod_one_add_mul_exists _ _ _

/-- Stability of the coefficients of `P_{N,b}`: for `N ≤ N'` and `l < q^N`,
`[t^l] P_{N',b} = [t^l] P_{N,b}`.  Includes `N = 0` and `b = 0`. -/
theorem periodTrunc_coeff_stable (N N' b l : ℕ) (hN : N ≤ N') (hl : l < q F ^ N) :
    (periodTrunc F N' b).coeff l = (periodTrunc F N b).coeff l := by
  classical
  -- split `range N'` into `range N ∪ Ico N N'`
  have hsplit : Finset.range N' = Finset.range N ∪ Finset.Ico N N' := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
      Finset.Ico_union_Ico_eq_Ico (Nat.zero_le N) hN]
  have hd : Disjoint (Finset.range N) (Finset.Ico N N') := by
    rw [Finset.range_eq_Ico]
    exact Finset.Ico_disjoint_Ico_consecutive 0 N N'
  have hprod : (∏ j ∈ Finset.range N', (1 - C X * X ^ (q F ^ j) : Polynomial (Polynomial F))) =
      (∏ j ∈ Finset.range N, (1 - C X * X ^ (q F ^ j))) *
        (∏ k ∈ Finset.Ico N N', (1 - C X * X ^ (q F ^ k))) := by
    rw [hsplit, Finset.prod_union hd]
  -- product of adjoined factors ≡ 1 (mod t^{q^N})
  obtain ⟨R, hR⟩ := prod_adjoined (F := F) N N' hN
  -- (1 + t^{q^N} R)^b ≡ 1 (mod t^{q^N})
  obtain ⟨S, hS⟩ := one_add_pow_exists (X ^ (q F ^ N) * R) b
  -- P_{N',b} - P_{N,b} is a multiple of t^{q^N}
  have hdvd : X ^ (q F ^ N) ∣ periodTrunc F N' b - periodTrunc F N b := by
    unfold periodTrunc
    rw [hprod, hR, mul_pow, hS]
    refine ⟨(∏ j ∈ Finset.range N, (1 - C X * X ^ (q F ^ j) : Polynomial (Polynomial F))) ^ b *
      R * S, ?_⟩
    ring
  have hzero := (Polynomial.X_pow_dvd_iff.mp hdvd) l hl
  rw [Polynomial.coeff_sub] at hzero
  exact sub_eq_zero.mp hzero

end

end Carlitz
