module

public import UnifiedDrinfeldSchanuel.MixedRank.Defs
public import UnifiedDrinfeldSchanuel.MixedRank.Hasse
public import UnifiedDrinfeldSchanuel.Carlitz.Foundations.Factorial
public import UnifiedDrinfeldSchanuel.Carlitz.Defs

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Rank Carlitz factorials `D_{r,a}` (leaf statements P1f–P1g)
-/

namespace CarlitzAxSchanuelB

open Polynomial
open scoped PowerSeries

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- A rank Frobenius exponent is a prime power for the characteristic of the finite field. -/
private theorem qRank_eq_charPow (r : ℕ) :
    ∃ d : ℕ, Nat.Prime (ringChar Fq) ∧
      qRank (Fq := Fq) r = ringChar Fq ^ d := by
  let p := ringChar Fq
  obtain ⟨d, hp, hcard⟩ := FiniteField.card Fq p
  refine ⟨d * r, hp, ?_⟩
  change (Fintype.card Fq) ^ r = (ringChar Fq) ^ (d * r)
  rw [hcard, pow_mul]

/-- In `Fq[X]`, raising a difference to `q_r` is additive by Frobenius. -/
private theorem sub_pow_qRank (r : ℕ) (A B : Fq[X]) :
    (A - B) ^ qRank (Fq := Fq) r = A ^ qRank (Fq := Fq) r - B ^ qRank (Fq := Fq) r := by
  obtain ⟨d, hp, hq⟩ := qRank_eq_charPow (Fq := Fq) r
  let p := ringChar Fq
  letI : Fact p.Prime := ⟨hp⟩
  haveI : CharP Fq[X] p := by infer_instance
  rw [hq, sub_pow_char_pow]

/-- Frobenius shifts the exponents in the factors defining a rank factorial. -/
private theorem Drank_factor_shift (r N i : ℕ) :
    ((Polynomial.X : Fq[X]) ^ (qRank (Fq := Fq) r ^ N) -
        (Polynomial.X : Fq[X]) ^ (qRank (Fq := Fq) r ^ i)) ^
        qRank (Fq := Fq) r =
      (Polynomial.X : Fq[X]) ^ (qRank (Fq := Fq) r ^ (N + 1)) -
        (Polynomial.X : Fq[X]) ^ (qRank (Fq := Fq) r ^ (i + 1)) := by
  rw [sub_pow_qRank, ← pow_mul, ← pow_mul, pow_succ, pow_succ]

/-- `X^n - X^m` is nonzero for `m < n`. -/
private lemma X_pow_sub_X_pow_ne_zero_of_lt {m n : ℕ} (hmn : m < n) :
    (Polynomial.X ^ n - Polynomial.X ^ m : Fq[X]) ≠ 0 := by
  have hd : 0 < n - m := by omega
  have hfac : (Polynomial.X ^ n - Polynomial.X ^ m : Fq[X]) =
      Polynomial.X ^ m * (Polynomial.X ^ (n - m) - 1) := by
    conv_lhs => rw [show n = m + (n - m) by omega]
    rw [pow_add]
    ring
  rw [hfac]
  refine mul_ne_zero (pow_ne_zero m Polynomial.X_ne_zero) ?_
  simpa using Polynomial.X_pow_sub_C_ne_zero (R := Fq) hd (1 : Fq)

/-- `X^m - X^n` is nonzero for `m ≠ n`. -/
private lemma X_pow_sub_X_pow_ne_zero {m n : ℕ} (hmn : m ≠ n) :
    (Polynomial.X ^ m - Polynomial.X ^ n : Fq[X]) ≠ 0 := by
  rcases lt_or_gt_of_ne hmn with h | h
  · rw [show (Polynomial.X ^ m - Polynomial.X ^ n : Fq[X]) =
        -(Polynomial.X ^ n - Polynomial.X ^ m) by ring]
    exact neg_ne_zero.mpr (X_pow_sub_X_pow_ne_zero_of_lt h)
  · exact X_pow_sub_X_pow_ne_zero_of_lt h

/-- **P1f.** Product formula for `Drank r a`. -/
theorem Drank_eq_prod (r a : ℕ) :
    Drank (Fq := Fq) r a =
      ∏ i ∈ Finset.range a,
        (Polynomial.X ^ (qRank (Fq := Fq) r ^ a) -
          Polynomial.X ^ (qRank (Fq := Fq) r ^ i)) := by
  induction a with
  | zero => simp [Drank]
  | succ a ih =>
    let q := qRank (Fq := Fq) r
    have hrec : Drank (Fq := Fq) r (a + 1) =
        (Polynomial.X ^ (q ^ (a + 1)) - Polynomial.X) * (Drank (Fq := Fq) r a) ^ q := rfl
    rw [hrec, ih, ← Finset.prod_pow]
    have hshift :
        (∏ i ∈ Finset.range a,
            ((Polynomial.X : Fq[X]) ^ (q ^ a) -
              (Polynomial.X : Fq[X]) ^ (q ^ i)) ^ q) =
          ∏ i ∈ Finset.range a,
            ((Polynomial.X : Fq[X]) ^ (q ^ (a + 1)) -
              (Polynomial.X : Fq[X]) ^ (q ^ (i + 1))) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      simpa [q] using Drank_factor_shift r a i
    rw [hshift, Finset.prod_range_succ']
    simp [q]
    ring

/-- **P1f.** Nonzero. -/
theorem Drank_ne_zero (r : ℕ) (hr : 0 < r) (a : ℕ) : Drank (Fq := Fq) r a ≠ 0 := by
  rw [Drank_eq_prod]
  rw [Finset.prod_ne_zero_iff]
  intro i hi
  have hi' : i < a := Finset.mem_range.mp hi
  have hq2 : 1 < qRank (Fq := Fq) r := by
    have hcard : 1 < Fintype.card Fq := Fintype.one_lt_card
    calc 1 < Fintype.card Fq := hcard
      _ = Fintype.card Fq ^ 1 := (pow_one _).symm
      _ ≤ Fintype.card Fq ^ r := Nat.pow_le_pow_right (by omega) hr
      _ = qRank (Fq := Fq) r := rfl
  exact X_pow_sub_X_pow_ne_zero (Fq := Fq)
    (ne_of_lt (Nat.pow_lt_pow_right hq2 hi')).symm

/-- **P1f.** Degree `a · q_r^a`. -/
theorem Drank_natDegree (r : ℕ) (hr : 0 < r) (a : ℕ) :
    (Drank (Fq := Fq) r a).natDegree = a * qRank (Fq := Fq) r ^ a := by
  induction a with
  | zero => simp [Drank]
  | succ a ih =>
    let q := qRank (Fq := Fq) r
    have hq2 : 1 < q := by
      have hcard : 1 < Fintype.card Fq := Fintype.one_lt_card
      calc 1 < Fintype.card Fq := hcard
        _ = Fintype.card Fq ^ 1 := (pow_one _).symm
        _ ≤ Fintype.card Fq ^ r := Nat.pow_le_pow_right (by omega) hr
        _ = q := rfl
    have hpow2 : 1 < q ^ (a + 1) := by
      calc 1 < q := hq2
        _ = q ^ 1 := (pow_one _).symm
        _ ≤ q ^ (a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hrec : Drank (Fq := Fq) r (a + 1) =
        (Polynomial.X ^ (q ^ (a + 1)) - Polynomial.X) * (Drank (Fq := Fq) r a) ^ q := rfl
    rw [hrec]
    have hfac_ne : (Polynomial.X ^ (q ^ (a + 1)) - Polynomial.X : Fq[X]) ≠ 0 :=
      Polynomial.X_pow_sub_X_ne_zero hpow2
    have hpow_ne : (Drank (Fq := Fq) r a) ^ q ≠ 0 :=
      pow_ne_zero q (Drank_ne_zero r hr a)
    rw [Polynomial.natDegree_mul hfac_ne hpow_ne,
      Polynomial.natDegree_X_pow_sub_X hpow2, Polynomial.natDegree_pow, ih]
    rw [pow_succ]
    ring

/-- **P1f.** For `r = 1`, `Drank 1 a` is the Phase A Carlitz factorial `Carlitz.D`. -/
theorem Drank_one_eq (a : ℕ) :
    Drank (Fq := Fq) 1 a = Carlitz.D (Fq := Fq) a := by
  induction a with
  | zero => simp [Drank, Carlitz.D_zero]
  | succ a ih =>
    let q := qRank (Fq := Fq) 1
    have hrec : Drank (Fq := Fq) 1 (a + 1) =
        (Polynomial.X ^ (q ^ (a + 1)) - Polynomial.X) * (Drank (Fq := Fq) 1 a) ^ q := rfl
    have hq : q = Carlitz.q Fq := by
      simp [q, qRank, Carlitz.q]
    have hbracket : Carlitz.bracket (Fq := Fq) (a + 1) =
        Polynomial.X ^ (q ^ (a + 1)) - Polynomial.X := by
      rw [hq]
      simp [Carlitz.bracket, Carlitz.q]
    rw [hrec, ih, Carlitz.D_succ, hbracket, hq]

/-- **P1g.** Splitting a rank factorial at an index `N`: the complementary factors are those
with exponents `j < a`. -/
theorem Drank_add_factor (r N a : ℕ) :
    Drank (Fq := Fq) r (N + a) =
      (Drank (Fq := Fq) r N) ^ (qRank (Fq := Fq) r ^ a) *
        ∏ j ∈ Finset.range a,
          (Polynomial.X ^ (qRank (Fq := Fq) r ^ (N + a)) -
            Polynomial.X ^ (qRank (Fq := Fq) r ^ j)) := by
  induction a with
  | zero => simp [Drank]
  | succ a ih =>
      let q : ℕ := qRank (Fq := Fq) r
      have hrec : Drank (Fq := Fq) r (N + (a + 1)) =
          (Polynomial.X ^ (q ^ (N + a + 1)) - Polynomial.X) *
            (Drank (Fq := Fq) r (N + a)) ^ q := by
        rw [show N + (a + 1) = N + a + 1 by omega]
        rfl
      rw [hrec, ih, mul_pow, ← Finset.prod_pow]
      have hshift :
          (∏ j ∈ Finset.range a,
              ((Polynomial.X : Fq[X]) ^ (q ^ (N + a)) -
                (Polynomial.X : Fq[X]) ^ (q ^ j)) ^ q) =
            ∏ j ∈ Finset.range a,
              ((Polynomial.X : Fq[X]) ^ (q ^ (N + a + 1)) -
                (Polynomial.X : Fq[X]) ^ (q ^ (j + 1))) := by
        apply Finset.prod_congr rfl
        intro j hj
        simpa [q] using Drank_factor_shift r (N + a) j
      rw [hshift, ← pow_mul]
      have hqpow : qRank (Fq := Fq) r ^ a * q = qRank (Fq := Fq) r ^ (a + 1) := by
        change qRank (Fq := Fq) r ^ a * qRank (Fq := Fq) r = _
        rw [pow_succ]
      rw [hqpow, Finset.prod_range_succ']
      simp only [q]
      ring

/-- **P1g.** Evaluating the complementary product at `Tpow (r*(N+a))`? The product above has
`X^{q_r^{N+a}} − X^{q_r^j}`; when `N` and `a` are the split of a total degree this is the
`K_rank` factor. -/
theorem Drank_add_factor_at_Tpow (r N a : ℕ) :
    Drank (Fq := Fq) r (N + a) =
      (Drank (Fq := Fq) r N) ^ (qRank (Fq := Fq) r ^ a) *
        ∏ j ∈ Finset.range a,
          (Polynomial.X ^ (qRank (Fq := Fq) r ^ (N + a)) -
            Polynomial.X ^ (qRank (Fq := Fq) r ^ j)) :=
  Drank_add_factor r N a

/-- **P1h.** Value of `expRankCoeff` on `q_r^a` (requires `0 < r` for uniqueness). -/
theorem expRankCoeff_eq_of_pow (r : ℕ) (hr : 0 < r) (j a : ℕ) :
    expRankCoeff (Fq := Fq) r j (qRank (Fq := Fq) r ^ a) =
      hasseDerivRat (Fq := Fq) j (DrankRat (Fq := Fq) r a)⁻¹ := by
  classical
  have hq : 2 ≤ qRank (Fq := Fq) r := by
    dsimp [qRank]
    have hcard : 1 < Fintype.card Fq ^ r :=
      one_lt_pow₀ Fintype.one_lt_card (Nat.ne_of_gt hr)
    omega
  have hpow : ∃ b : ℕ, qRank (Fq := Fq) r ^ a = qRank (Fq := Fq) r ^ b := ⟨a, rfl⟩
  have hfind : Nat.find hpow = a := by
    apply Nat.pow_right_injective hq
    exact (Nat.find_spec hpow).symm
  simp [expRankCoeff, hpow, hfind]

/-- **P1h.** `expRankCoeff` vanishes off the `q_r`-powers. -/
theorem expRankCoeff_eq_zero_of_not_pow (r j m : ℕ)
    (h : ¬ ∃ a : ℕ, m = qRank (Fq := Fq) r ^ a) :
    expRankCoeff (Fq := Fq) r j m = 0 := by
  simp [expRankCoeff, h]

/-- **P1h.** Specialization `r = 1`, `j = 0` recovers the Phase A exponential coefficients. -/
theorem expRankCoeff_one_zero_eq_expCoeff (m : ℕ) :
    expRankCoeff (Fq := Fq) 1 0 m = CarlitzAxSchanuel.expCoeff Fq m := by
  classical
  by_cases h : ∃ a : ℕ, m = Fintype.card Fq ^ a
  · have hpow : m = qRank (Fq := Fq) 1 ^ Nat.find h := by
      simpa [qRank] using Nat.find_spec h
    unfold CarlitzAxSchanuel.expCoeff
    rw [dif_pos h]
    calc
      expRankCoeff (Fq := Fq) 1 0 m =
          expRankCoeff (Fq := Fq) 1 0 (qRank (Fq := Fq) 1 ^ Nat.find h) :=
        congrArg (expRankCoeff (Fq := Fq) 1 0) hpow
      _ = hasseDerivRat (Fq := Fq) 0 (DrankRat (Fq := Fq) 1 (Nat.find h))⁻¹ :=
        expRankCoeff_eq_of_pow 1 (by omega) 0 (Nat.find h)
    simp [hasseDerivRat_zero, DrankRat, CarlitzAxSchanuel.Dk, Drank_one_eq]
  · have hnot : ¬ ∃ a : ℕ, m = qRank (Fq := Fq) 1 ^ a := by
      simpa [qRank] using h
    rw [expRankCoeff_eq_zero_of_not_pow 1 0 m hnot]
    simp [CarlitzAxSchanuel.expCoeff, h]

/-- **P1h.** Coefficient formula for the rank exponential operator. -/
theorem expRankOp_coeff (C : Type*) [Field C] [Algebra (RatFunc Fq) C] (p r j t : ℕ) :
    (expRankOp (Fq := Fq) C p r j).coeff t =
      algebraMap (RatFunc Fq) C (expRankCoeff (Fq := Fq) r j (p ^ t)) := rfl

/-- **P1h.** Coefficients of `expRankSeries` are the prescribed rank exponential coefficients. -/
theorem expRankSeries_coeff (r j m : ℕ) :
    (expRankSeries (Fq := Fq) r j).coeff m = expRankCoeff (Fq := Fq) r j m := by
  simp [expRankSeries]

/-- **P1h.** Each skew-operator coefficient is the image of the corresponding
`expRankSeries` coefficient at exponent `p^t`. -/
theorem expRankOp_coeff_eq_expRankSeries (C : Type*) [Field C] [Algebra (RatFunc Fq) C]
    (p r j t : ℕ) :
    (expRankOp (Fq := Fq) C p r j).coeff t =
      algebraMap (RatFunc Fq) C ((expRankSeries (Fq := Fq) r j).coeff (p ^ t)) := by
  rw [expRankOp_coeff, expRankSeries_coeff]

/-- **P1k.** Constant term of `expRankOp r 0` is `1`. -/
theorem expRankOp_zero_coeff_zero (C : Type*) [Field C] [Algebra (RatFunc Fq) C]
    (p r : ℕ) :
    (expRankOp (Fq := Fq) C p r 0).coeff 0 = 1 := by
  change algebraMap (RatFunc Fq) C (expRankCoeff (Fq := Fq) r 0 (p ^ 0)) = 1
  rw [pow_zero]
  unfold expRankCoeff
  have h : ∃ a : ℕ, 1 = qRank (Fq := Fq) r ^ a := ⟨0, by simp⟩
  rw [dif_pos h]
  have hfind : Nat.find h = 0 := (Nat.find_eq_zero h).mpr (by simp)
  rw [hfind]
  change algebraMap (RatFunc Fq) C (hasseDerivRat (Fq := Fq) 0 (DrankRat (Fq := Fq) r 0)⁻¹) = 1
  rw [hasseDerivRat_zero]
  simp [DrankRat, Drank]

/-- **P1k.** Constant term of `expRankOp r j` for `j > 0` is `0`. -/
theorem expRankOp_pos_coeff_zero (C : Type*) [Field C] [Algebra (RatFunc Fq) C]
    (p r j : ℕ) (hj : 0 < j) :
    (expRankOp (Fq := Fq) C p r j).coeff 0 = 0 := by
  change algebraMap (RatFunc Fq) C (expRankCoeff (Fq := Fq) r j (p ^ 0)) = 0
  rw [pow_zero]
  unfold expRankCoeff
  have h : ∃ a : ℕ, 1 = qRank (Fq := Fq) r ^ a := ⟨0, by simp⟩
  rw [dif_pos h]
  have hfind : Nat.find h = 0 := (Nat.find_eq_zero h).mpr (by simp)
  rw [hfind]
  change algebraMap (RatFunc Fq) C (hasseDerivRat (Fq := Fq) j (DrankRat (Fq := Fq) r 0)⁻¹) = 0
  rw [show DrankRat (Fq := Fq) r 0 = 1 by simp [DrankRat, Drank]]
  rw [inv_one, hasseDerivRat_one_of_pos hj, map_zero]

end CarlitzAxSchanuelB
