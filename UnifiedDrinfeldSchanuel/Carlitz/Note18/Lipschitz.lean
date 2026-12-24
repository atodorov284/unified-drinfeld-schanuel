module

public import UnifiedDrinfeldSchanuel.Carlitz.Note18.PeriodRel

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # Ultrametric Lipschitz bounds for polynomial expressions

In `KInf F`, if all inputs are bounded by `exp Y` (`Y ≥ 0`) and differ by at most `exp δ`,
then products and polynomial values differ by at most `exp (K + N Y + δ)`, with `K` and `N`
depending only on the polynomial. Used to bound the products of exponential errors that do
not cancel ([P, §5.3], types one and two).
-/

namespace Carlitz

open Polynomial Filter Topology WithZero
open MonoidWithZeroHom.ValueGroup₀

noncomputable section

variable {F : Type*} [Field F]

omit [Field F] in
theorem exp_mul_exp_le' {a b c : ℤ} (h : a + b ≤ c) :
    (exp a : WithZero (Multiplicative ℤ)) * exp b ≤ exp c := by
  rw [← exp_add, exp_le_exp]; exact h

omit [Field F] in
private theorem exp_mul_exp_le {a b c : ℤ} (h : a + b ≤ c) :
    (exp a : WithZero (Multiplicative ℤ)) * exp b ≤ exp c := by
  rw [← exp_add, exp_le_exp]; exact h

/-- Products: `w(∏ a - ∏ b) ≤ exp (|s| Y + δ)`. -/
theorem w_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → KInf F) {Y δ : ℤ} (hY : 0 ≤ Y)
    (ha : ∀ i ∈ s, w (a i) ≤ exp Y) (hb : ∀ i ∈ s, w (b i) ≤ exp Y)
    (hab : ∀ i ∈ s, w (a i - b i) ≤ exp δ) :
    w (∏ i ∈ s, a i - ∏ i ∈ s, b i) ≤ exp (s.card * Y + δ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, sub_self, map_zero]
    exact zero_le
  | insert j s hj ih =>
    have ha' := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hb' := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have hab' := fun i hi => hab i (Finset.mem_insert_of_mem hi)
    have hbs : w (∏ i ∈ s, b i) ≤ exp (s.card * Y) := by
      rw [map_prod]
      calc ∏ i ∈ s, w (b i) ≤ ∏ _i ∈ s, (exp Y : WithZero (Multiplicative ℤ)) :=
            Finset.prod_le_prod fun i hi => hb' i hi
        _ = exp (s.card * Y) := by
            rw [Finset.prod_const, ← exp_nsmul, nsmul_eq_mul]
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hsplit : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i := by ring
    rw [hsplit]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      refine (mul_le_mul' (ha j (Finset.mem_insert_self j s)) (ih ha' hb' hab')).trans
        (exp_mul_exp_le ?_)
      push_cast
      linarith
    · rw [map_mul]
      refine (mul_le_mul' (hab j (Finset.mem_insert_self j s)) hbs).trans (exp_mul_exp_le ?_)
      push_cast
      nlinarith

theorem w_prod_le {ι : Type*} (s : Finset ι) (a : ι → KInf F) {Y : ℤ}
    (ha : ∀ i ∈ s, w (a i) ≤ exp Y) : w (∏ i ∈ s, a i) ≤ exp (s.card * Y) := by
  rw [map_prod]
  calc ∏ i ∈ s, w (a i) ≤ ∏ _i ∈ s, (exp Y : WithZero (Multiplicative ℤ)) :=
        Finset.prod_le_prod fun i hi => ha i hi
    _ = exp (s.card * Y) := by rw [Finset.prod_const, ← exp_nsmul, nsmul_eq_mul]

/-- Powers: `w(a^k - b^k) ≤ exp (k Y + δ)`. -/
theorem w_pow_sub_pow_le (a b : KInf F) (k : ℕ) {Y δ : ℤ} (hY : 0 ≤ Y) (ha : w a ≤ exp Y)
    (hb : w b ≤ exp Y) (hab : w (a - b) ≤ exp δ) :
    w (a ^ k - b ^ k) ≤ exp (k * Y + δ) := by
  have h := w_prod_sub_prod_le (Finset.range k) (fun _ => a) (fun _ => b) hY (fun _ _ => ha)
    (fun _ _ => hb) (fun _ _ => hab)
  simpa [Finset.prod_const, Finset.card_range] using h

namespace KernelRel

variable [Fintype F] (R : KernelRel F)

/-- Lipschitz bound for twisted polynomial evaluation: if the inputs are bounded by `exp Y`
(`Y ≥ 0`) and differ by at most `exp δ`, then the values differ by at most
`exp (K + (t + 1) N Y + δ)`, where `exp K` bounds the twisted coefficients and `N` the total
degree. -/
theorem w_evalTw_sub_le (r : ℕ) (p : MvPolynomial (Fin R.t) (A F)) {N : ℕ}
    (hN : p.totalDegree ≤ N) {K Y δ : ℤ} (hY : 0 ≤ Y)
    (hK : ∀ m ∈ p.support, w (twHom r (p.coeff m)) ≤ exp K)
    (y z : Fin R.t → KInf F) (hy : ∀ i, w (y i) ≤ exp Y) (hz : ∀ i, w (z i) ≤ exp Y)
    (hyz : ∀ i, w (y i - z i) ≤ exp δ) :
    w (R.evalTw r y p - R.evalTw r z p) ≤ exp (K + ((R.t + 1) * N : ℕ) * Y + δ) := by
  classical
  rw [evalTw, evalTw, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, ← Finset.sum_sub_distrib]
  apply w.map_sum_le
  intro m hm
  have hmdeg : ∀ i, m i ≤ N := fun i =>
    (Finsupp.le_degree i m).trans ((MvPolynomial.le_totalDegree hm).trans hN)
  rw [← mul_sub, map_mul]
  have hpow (i : Fin R.t) : w (y i ^ m i) ≤ exp (N * Y) := by
    rw [map_pow]
    calc w (y i) ^ m i ≤ (exp Y) ^ m i := pow_le_pow_left₀ zero_le (hy i) _
      _ = exp (m i * Y) := by rw [← exp_nsmul, nsmul_eq_mul]
      _ ≤ exp (N * Y) := exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (by exact_mod_cast hmdeg i) hY)
  have hpowz (i : Fin R.t) : w (z i ^ m i) ≤ exp (N * Y) := by
    rw [map_pow]
    calc w (z i) ^ m i ≤ (exp Y) ^ m i := pow_le_pow_left₀ zero_le (hz i) _
      _ = exp (m i * Y) := by rw [← exp_nsmul, nsmul_eq_mul]
      _ ≤ exp (N * Y) := exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (by exact_mod_cast hmdeg i) hY)
  have hdiff (i : Fin R.t) : w (y i ^ m i - z i ^ m i) ≤ exp (N * Y + δ) :=
    (w_pow_sub_pow_le (y i) (z i) (m i) hY (hy i) (hz i) (hyz i)).trans
      (exp_le_exp.mpr (by
        have := mul_le_mul_of_nonneg_right (show ((m i : ℕ) : ℤ) ≤ N by exact_mod_cast hmdeg i) hY
        linarith))
  have hNY : 0 ≤ (N : ℤ) * Y := mul_nonneg (by positivity) hY
  have hprod := w_prod_sub_prod_le m.support (fun i => y i ^ m i) (fun i => z i ^ m i) hNY
    (fun i _ => hpow i) (fun i _ => hpowz i) (fun i _ => hdiff i)
  have hcard : (m.support.card : ℤ) ≤ R.t := by
    have := Finset.card_le_univ m.support
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  refine (mul_le_mul' (hK m hm) hprod).trans (exp_mul_exp_le' ?_)
  push_cast
  nlinarith

end KernelRel

end

end Carlitz
