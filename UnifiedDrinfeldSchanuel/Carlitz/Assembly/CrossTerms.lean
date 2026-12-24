module

public import UnifiedDrinfeldSchanuel.Carlitz.Assembly.Auxiliary

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # The exponential part and all cross terms (Note 15, §8)

Split each aligned exponential error at factorial index `n + g` and each
period tail at the first surviving index `ν`. The product of the early error
with the low tail cancels exactly against the exponential rows. The early
error times the high tail, and the late error times the whole tail, are
smaller than `θ^{-νM}` by a factor tending to zero.
-/

namespace Carlitz

open Polynomial Filter Topology WithZero
open MonoidWithZeroHom.ValueGroup₀

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- The late factorial terms beat the period scale, since `q^g > ν`. -/
theorem eventually_late_gap (D0 g ν K : ℕ) (hg : ν + 1 ≤ q F ^ g) :
    ∀ᶠ n in atTop, ν * scale F n + K < (n + g + 1 - D0) * q F ^ (n + g + 1) := by
  filter_upwards [eventually_ge_atTop (D0 * (ν + 1) + K + 1)] with n hn
  have hq : 1 ≤ q F := Fintype.card_pos
  have hs := (scale_bounds' (F := F) (n := n) (by omega)).2
  have hD0 : D0 ≤ D0 * (ν + 1) := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + D0 := ⟨n - D0, by omega⟩
  have hm : ν * D0 + K + 1 ≤ m := by nlinarith
  set P := q F ^ (m + D0)
  have hP : 1 ≤ P := Nat.one_le_pow _ _ hq
  have hPq : 1 ≤ P * q F := Nat.mul_le_mul hP hq
  have h1 : m + D0 + g + 1 - D0 = m + g + 1 := by omega
  have hpow : q F ^ (m + D0 + g + 1) = P * q F ^ g * q F := by
    rw [pow_succ, pow_add]
  rw [h1, hpow]
  calc
    ν * scale F (m + D0) + K ≤ ν * (q F * ((m + D0) * P)) + K :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ hs) _
    _ < m * (ν + 1) * (P * q F) := by
      have e1 : ν * (q F * ((m + D0) * P)) = ν * m * (P * q F) + ν * D0 * (P * q F) := by ring
      have e2 : m * (ν + 1) * (P * q F) = ν * m * (P * q F) + m * (P * q F) := by ring
      rw [e1, e2]
      have : (ν * D0 + K + 1) * (P * q F) ≤ m * (P * q F) := Nat.mul_le_mul_right _ hm
      have : K + 1 ≤ (K + 1) * (P * q F) := by nlinarith
      nlinarith
    _ ≤ (m + g + 1) * (P * q F ^ g * q F) := by
      have : m * (ν + 1) ≤ (m + g + 1) * q F ^ g :=
        Nat.mul_le_mul (by omega) hg
      calc
        m * (ν + 1) * (P * q F) ≤ (m + g + 1) * q F ^ g * (P * q F) :=
          Nat.mul_le_mul_right _ this
        _ = _ := by ring

/-- The first factorial terms grow without bound. -/
theorem eventually_early_gap (D0 K : ℕ) :
    ∀ᶠ n in atTop, K < (n + 1 - D0) * q F ^ (n + 1) := by
  filter_upwards [eventually_ge_atTop (D0 + K)] with n hn
  have hq : 1 ≤ q F ^ (n + 1) := Nat.one_le_pow _ _ Fintype.card_pos
  calc
    K < n + 1 - D0 := by omega
    _ ≤ (n + 1 - D0) * q F ^ (n + 1) := Nat.le_mul_of_pos_right _ hq

namespace AffineData

variable (R : AffineData F)

/-- The exponential error at factorial indices `n < h ≤ n + g`. -/
def errEarly (g b r n : ℕ) : KInf F := ∑ i : Fin g, R.errTerm b r (n + i.val + 1)

/-- The exponential error at factorial indices `h > n + g`. -/
def errLate (g b r n : ℕ) : KInf F := ∑' i, R.errTerm b r (n + 1 + (i + g))

theorem hasSum_errLate (g b r n : ℕ) (hn : r + R.J ≤ n) :
    HasSum (fun i => R.errTerm b r (n + 1 + (i + g))) (R.errLate g b r n) :=
  ((summable_nat_add_iff g).mpr (R.hasSum_errTerm b r n hn).summable).hasSum

theorem err_split (g b r n : ℕ) (hn : r + R.J ≤ n) :
    R.value b ^ (q F ^ r) - R.approx b r n = R.errEarly g b r n + R.errLate g b r n := by
  have hs := R.hasSum_errTerm b r n hn
  have h2 := hs.summable.sum_add_tsum_nat_add g
  rw [hs.tsum_eq] at h2
  rw [← h2]
  congr 1
  rw [errEarly, ← Fin.sum_univ_eq_sum_range (fun i => R.errTerm b r (n + 1 + i)) g]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_right_comm]

/-- The scalar factor of one early cross term. -/
def crossFactor (n M : ℕ) (x : ℕ × ℕ × ℕ) : KInf F :=
  polynomialMap (Tpow F (n + x.1 + 1)) ^ x.2.2 * (u : KInf F) ^ (M * x.2.1) /
    polynomialMap (D (Fq := F) (n + x.1 + 1))

theorem early_low_expand (g ν b r n : ℕ) :
    R.errEarly g b r n * prefixPow n r ^ b * (∑ l ∈ Finset.range ν, periodTerm b r n l) =
      ∑ i : Fin g, ∑ l ∈ Finset.range ν, ∑ t ∈ Finset.range (R.J + 1),
        crossFactor (F := F) n (scale F n) (i.val, l, t) *
          (polynomialMap ((K F r).eval (Tpow F (n + i.val + 1))) *
            (prefixPow n r ^ b * periodCoeffMap r ((R.kernelPoly b).coeff t * periodCoeff F b l))) := by
  rw [errEarly, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [errTerm_eq, kernelPoly_eval₂_eq_sum, Finset.mul_sum, Finset.mul_sum]
  simp only [Finset.sum_div, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro t _
  simp only [crossFactor, periodTerm, map_mul]
  ring

/-- Move the outermost of four finite sums to the inside. -/
theorem sum_comm_four {α β γ δ M : Type*} [AddCommMonoid M] (sa : Finset α) (sb : Finset β)
    (sc : Finset γ) (sd : Finset δ) (f : α → β → γ → δ → M) :
    ∑ a ∈ sa, ∑ b ∈ sb, ∑ c ∈ sc, ∑ d ∈ sd, f a b c d =
      ∑ b ∈ sb, ∑ c ∈ sc, ∑ d ∈ sd, ∑ a ∈ sa, f a b c d := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_comm]

/-- The early-error, low-tail cross terms cancel exactly. -/
theorem early_low_eq_zero (L ν g n : ℕ)
    (hlowI : ∀ l < ν, ∀ b ∈ R.I, (periodCoeff F b l).natDegree ≤ L) :
    ∑ r : Fin (R.dim L g + 1), R.coeffVec L ν g n r *
      ∑ b ∈ R.I, R.errEarly g b r.val n * prefixPow n r.val ^ b *
        (∑ l ∈ Finset.range ν, periodTerm b r.val n l) = 0 := by
  have hr (r : Fin (R.dim L g + 1)) :
      R.coeffVec L ν g n r * ∑ b ∈ R.I, R.errEarly g b r.val n * prefixPow n r.val ^ b *
        (∑ l ∈ Finset.range ν, periodTerm b r.val n l) =
      ∑ i : Fin g, ∑ l ∈ Finset.range ν, ∑ t ∈ Finset.range (R.J + 1),
        crossFactor (F := F) n (scale F n) (i.val, l, t) *
          (R.coeffVec L ν g n r *
            (polynomialMap ((K F r.val).eval (Tpow F (n + i.val + 1))) *
              ∑ b ∈ R.I, prefixPow n r.val ^ b *
                periodCoeffMap r.val ((R.kernelPoly b).coeff t * periodCoeff F b l))) := by
    simp only [early_low_expand]
    rw [sum_comm_four, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  simp only [hr]
  rw [sum_comm_four]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro l hl
  apply Finset.sum_eq_zero
  intro t ht
  rw [← Finset.mul_sum, R.sum_coeffVec_exp_eq_zero L ν g l t n i
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)) (hlowI l (Finset.mem_range.mp hl)), mul_zero]

/-- A uniform degree bound for the coefficients `s_{b,j}`. -/
def coeffDegBound : ℕ :=
  ∑ b ∈ R.I, ∑ j ∈ Finset.range (R.J + 1), (R.s b j).natDegree

omit [Fintype F] in
theorem natDegree_s_le (b : ℕ) (hb : b ∈ R.I) (j : ℕ) (hj : j ≤ R.J) :
    (R.s b j).natDegree ≤ R.coeffDegBound := by
  refine le_trans ?_ (Finset.single_le_sum (f := fun b => ∑ j ∈ Finset.range (R.J + 1),
    (R.s b j).natDegree) (fun _ _ => Nat.zero_le _) hb)
  exact Finset.single_le_sum (f := fun j => (R.s b j).natDegree) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

/-- One aligned error summand at index `h ≥ d + J`. -/
theorem w_errTerm_le' (d b r h : ℕ) (hb : b ∈ R.I) (hr : r ≤ d) (hh : d + R.J ≤ h) :
    w (R.errTerm b r h) ≤ exp (((q F ^ d * R.coeffDegBound : ℕ) : ℤ) -
      ((h - (d + R.J)) * q F ^ h : ℕ)) := by
  have hq : 0 < q F := Fintype.card_pos
  refine (R.w_errTerm_le b r h R.coeffDegBound (R.natDegree_s_le b hb) (by omega)).trans
    (exp_le_exp.mpr ?_)
  have h1 : q F ^ r * R.coeffDegBound ≤ q F ^ d * R.coeffDegBound :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq hr)
  have h2 : (r + R.J) * q F ^ h ≤ (d + R.J) * q F ^ h := Nat.mul_le_mul_right _ (by omega)
  have h3 : (h - (d + R.J)) * q F ^ h + (d + R.J) * q F ^ h = h * q F ^ h := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hh]
  have key : q F ^ r * R.coeffDegBound + (r + R.J) * q F ^ h + (h - (d + R.J)) * q F ^ h ≤
      q F ^ d * R.coeffDegBound + h * q F ^ h := by omega
  have key' := (Nat.cast_le (α := ℤ)).mpr key
  push_cast at key' ⊢
  linarith

theorem gap_mono (D h n : ℕ) (hnh : n ≤ h) :
    (n - D) * q F ^ n ≤ (h - D) * q F ^ h :=
  Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right Fintype.card_pos hnh)

theorem w_errEarly_le (g d b r n : ℕ) (hb : b ∈ R.I) (hr : r ≤ d) (hn : d + R.J ≤ n) :
    w (R.errEarly g b r n) ≤ exp (((q F ^ d * R.coeffDegBound : ℕ) : ℤ) -
      ((n + 1 - (d + R.J)) * q F ^ (n + 1) : ℕ)) := by
  apply w.map_sum_le
  intro i _
  refine (R.w_errTerm_le' d b r _ hb hr (by omega)).trans (exp_le_exp.mpr ?_)
  have := gap_mono (F := F) (d + R.J) (n + i.val + 1) (n + 1) (by omega)
  omega

theorem w_errLate_le (g d b r n : ℕ) (hb : b ∈ R.I) (hr : r ≤ d) (hn : d + R.J ≤ n) :
    w (R.errLate g b r n) ≤ exp (((q F ^ d * R.coeffDegBound : ℕ) : ℤ) -
      ((n + g + 1 - (d + R.J)) * q F ^ (n + g + 1) : ℕ)) := by
  apply w_le_of_hasSum (R.hasSum_errLate g b r n (by omega))
  intro i
  refine (R.w_errTerm_le' d b r _ hb hr (by omega)).trans (exp_le_exp.mpr ?_)
  have := gap_mono (F := F) (d + R.J) (n + 1 + (i + g)) (n + g + 1) (by omega)
  omega

theorem w_periodTail_le_one (b r n : ℕ) (hr : r ≤ scaleIndex F n) :
    w (periodTail (F := F) b r n) ≤ 1 := by
  rw [periodTail_split b r n 0 hr]
  apply w.map_add_le (w_periodTail_low_le b r n 0 hr)
  refine (w_periodTail_high_le b r n 0 hr).trans ?_
  rw [← exp_zero, exp_le_exp]
  omega

/-- The exponential part is negligible against `θ^{-νM}`. -/
theorem eventually_w_auxExp_lt (L ν g : ℕ) (hg : ν + 1 ≤ q F ^ g)
    (hlowI : ∀ l < ν, ∀ b ∈ R.I, (periodCoeff F b l).natDegree ≤ L) (cl : ℤ) :
    ∀ᶠ n in atTop, w (R.auxExp L ν g n) < exp (cl - (scale F n * ν : ℕ)) := by
  classical
  obtain ⟨Cc, hCc⟩ := exists_eventually_w_le_all (F := F)
    (fun r : Fin (R.dim L g + 1) => R.coeffVec_bounded L ν g r)
  set d := R.dim L g
  set qd := q F ^ d * R.coeffDegBound
  set D := d + R.J
  have hb1 := eventually_early_gap (F := F) D (Cc + qd + ν * q F ^ d - cl).toNat
  have hb2 := eventually_late_gap (F := F) D g ν (Cc + qd - cl).toNat hg
  filter_upwards [hCc, eventually_ge_atTop D, hb1, hb2] with n hc hn h1 h2
  have hrn (r : Fin (d + 1)) : r.val ≤ scaleIndex F n := by
    have := r.isLt; simp only [scaleIndex]; omega
  set E1 := (n + 1 - D) * q F ^ (n + 1)
  set E2 := (n + g + 1 - D) * q F ^ (n + g + 1)
  set B := max (Cc + qd - E1 - ν * scale F n + ν * q F ^ d) (Cc + qd - E2)
  have hsplit : R.auxExp L ν g n =
      (∑ r : Fin (d + 1), R.coeffVec L ν g n r *
        ∑ b ∈ R.I, R.errEarly g b r.val n * prefixPow n r.val ^ b *
          (∑ l ∈ Finset.range ν, periodTerm b r.val n l)) +
      ∑ r : Fin (d + 1), ∑ b ∈ R.I,
        (R.coeffVec L ν g n r * (R.errEarly g b r.val n * prefixPow n r.val ^ b *
            (∑' i, periodTerm b r.val n (i + ν))) +
          R.coeffVec L ν g n r * (R.errLate g b r.val n * prefixPow n r.val ^ b *
            periodTail b r.val n)) := by
    rw [auxExp, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    rw [R.err_split g b r.val n (by have := r.isLt; omega),
      periodTail_split b r.val n ν (hrn r)]
    ring
  rw [hsplit, R.early_low_eq_zero L ν g n hlowI, zero_add]
  refine lt_of_le_of_lt (b := exp B) ?_ ?_
  · apply w.map_sum_le
    intro r _
    apply w.map_sum_le
    intro b hb
    apply w.map_add_le
    · refine le_trans ?_ (exp_le_exp.mpr (le_max_left _ _))
      rw [map_mul, map_mul, map_mul, map_pow, w_prefixPow, one_pow, mul_one]
      have hhigh := w_periodTail_high_le b r.val n ν (hrn r)
      have hge := scale_ge (F := F) n r.val (hrn r)
      have hqr : q F ^ r.val ≤ q F ^ d :=
        Nat.pow_le_pow_right Fintype.card_pos (Nat.lt_succ_iff.mp r.isLt)
      calc
        _ ≤ exp Cc * (exp ((qd : ℤ) - E1) *
            exp (-((ν * (scale F n - q F ^ r.val) : ℕ) : ℤ))) :=
          mul_le_mul' (hc r) (mul_le_mul' (R.w_errEarly_le g d b r.val n hb
            (Nat.lt_succ_iff.mp r.isLt) hn) hhigh)
        _ ≤ _ := by
          rw [← exp_add, ← exp_add, exp_le_exp]
          have t := (Nat.cast_le (α := ℤ)).mpr (Nat.mul_le_mul_left ν hqr)
          have e : ν * (scale F n - q F ^ r.val) + ν * q F ^ r.val = ν * scale F n := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
          have e' := congrArg (Nat.cast (R := ℤ)) e
          push_cast at t e' ⊢
          linarith
    · refine le_trans ?_ (exp_le_exp.mpr (le_max_right _ _))
      rw [map_mul, map_mul, map_mul, map_pow, w_prefixPow, one_pow, mul_one]
      calc
        _ ≤ exp Cc * (exp ((qd : ℤ) - E2) * 1) :=
          mul_le_mul' (hc r) (mul_le_mul' (R.w_errLate_le g d b r.val n hb
            (Nat.lt_succ_iff.mp r.isLt) hn) (w_periodTail_le_one b r.val n (hrn r)))
        _ = _ := by rw [mul_one, ← exp_add]; ring_nf
  · rw [exp_lt_exp]
    have k1 := Int.self_le_toNat (Cc + qd + ν * q F ^ d - cl)
    have k2 := Int.self_le_toNat (Cc + qd - cl)
    have h1' := (Nat.cast_lt (α := ℤ)).mpr h1
    have h2' := (Nat.cast_lt (α := ℤ)).mpr h2
    apply max_lt
    · push_cast at h1' k1 ⊢
      linarith
    · push_cast at h2' k2 ⊢
      linarith

end AffineData

end

end Carlitz
