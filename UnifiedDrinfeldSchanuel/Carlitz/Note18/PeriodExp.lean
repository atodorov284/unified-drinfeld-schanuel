module

public import UnifiedDrinfeldSchanuel.Carlitz.Note18.PeriodCancel
public import UnifiedDrinfeldSchanuel.Carlitz.Note18.Lipschitz
public import UnifiedDrinfeldSchanuel.Carlitz.Assembly.CrossTerms

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # The exponential part of the auxiliary value ([P, §5.3], last two paragraphs)

With `late = x^{q^r} - X_r - early`, the exponential part splits as

`U_exp = (early × low tail) + (early × high tail) + (late × whole tail)`

(`auxExp_split`). The first piece is annihilated by `early_low_eq_zero`. The other two are
bounded by the Lipschitz estimate `w_evalTw_sub_le`, the period tail bounds of
`Assembly/PeriodSide`, and the error sizes (E4′, here as hypotheses).
-/

namespace Carlitz

open Polynomial Filter Topology WithZero
open MonoidWithZeroHom.ValueGroup₀

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

namespace KernelRel

variable (R : KernelRel F) (L ν D g : ℕ) (Γ : Finset ℕ) (B T : ℕ)

/-- The late error `x_i^{q^r} - X_{i,r} - early`. -/
def late (n g r : ℕ) (i : Fin R.t) : KInf F :=
  R.x i ^ (q F ^ r) - R.approx r n i - R.early n g r i

/-- The early piece `P_b^{(r)}(X_r + E_r) - P_b^{(r)}(X_r)`. -/
def dEarly (n r b : ℕ) : KInf F :=
  R.evalTw r (fun i => R.approx r n i + R.early n g r i) (R.P.coeff b) -
    R.evalTw r (R.approx r n) (R.P.coeff b)

/-- The late piece `P_b^{(r)}(x^{q^r}) - P_b^{(r)}(X_r + E_r)`. -/
def dLate (n r b : ℕ) : KInf F :=
  R.evalTw r (fun i => R.x i ^ (q F ^ r)) (R.P.coeff b) -
    R.evalTw r (fun i => R.approx r n i + R.early n g r i) (R.P.coeff b)

/-- The early × low piece (annihilated by `early_low_eq_zero`). -/
def expLow (n : ℕ) : KInf F :=
  ∑ r : Fin (R.dim L D Γ B T + 1), R.cof L ν D g Γ B T n r *
    (R.colMul D g n r.val * ∑ b ∈ R.P.support, R.dEarly g n r.val b * prefixPow n r.val ^ b *
      ∑ l ∈ Finset.range ν, periodTerm b r.val n l)

/-- The early × high and late × whole pieces. -/
def expRest (n : ℕ) : KInf F :=
  ∑ r : Fin (R.dim L D Γ B T + 1), ∑ b ∈ R.P.support,
    (R.cof L ν D g Γ B T n r * (R.colMul D g n r.val * R.dEarly g n r.val b *
        prefixPow n r.val ^ b * ∑' i, periodTerm b r.val n (i + ν)) +
      R.cof L ν D g Γ B T n r * (R.colMul D g n r.val * R.dLate g n r.val b *
        prefixPow n r.val ^ b * periodTail b r.val n))

/-- `U_exp = expLow + expRest`. -/
theorem auxExp_split (n : ℕ) (hn : R.dim L D Γ B T ≤ n) :
    R.auxExp L ν D g Γ B T n = R.expLow L ν D g Γ B T n + R.expRest L ν D g Γ B T n := by
  rw [auxExp, expLow, expRest, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  have hr : r.val ≤ scaleIndex F n := by
    have := r.isLt
    simp only [scaleIndex]
    omega
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  have hsplit : R.evalTw r.val (fun i => R.x i ^ (q F ^ r.val)) (R.P.coeff b) - R.pval r.val n b =
      R.dEarly g n r.val b + R.dLate g n r.val b := by
    simp only [dEarly, dLate, pval]
    ring
  have htail := periodTail_split (F := F) b r.val n ν hr
  calc R.cof L ν D g Γ B T n r * (R.colMul D g n r.val *
        (R.evalTw r.val (fun i => R.x i ^ (q F ^ r.val)) (R.P.coeff b) - R.pval r.val n b) *
        prefixPow n r.val ^ b * periodTail b r.val n)
      = R.cof L ν D g Γ B T n r * (R.colMul D g n r.val * R.dEarly g n r.val b *
          prefixPow n r.val ^ b * periodTail b r.val n) +
        R.cof L ν D g Γ B T n r * (R.colMul D g n r.val * R.dLate g n r.val b *
          prefixPow n r.val ^ b * periodTail b r.val n) := by rw [hsplit]; ring
    _ = _ := by rw [htail]; ring

variable {R L ν D g Γ B T}

/-- The early × high and late pieces are negligible against `θ^{-νM}`, given bounds on
the cofactors, the column multipliers and the two error pieces. -/
theorem eventually_w_expRest_lt (hg : ν + 1 ≤ q F ^ g) {Cc Cm E₀ : ℤ} {c₀ : ℕ}
    (hcof : ∀ᶠ n in atTop, ∀ r, w (R.cof L ν D g Γ B T n r) ≤ exp Cc)
    (hcol : ∀ᶠ n in atTop, ∀ r : Fin (R.dim L D Γ B T + 1), w (R.colMul D g n r.val) ≤ exp Cm)
    (hdE : ∀ᶠ n in atTop, ∀ r : Fin (R.dim L D Γ B T + 1), ∀ b ∈ R.P.support,
      w (R.dEarly g n r.val b) ≤ exp (E₀ - ((n + 1 - c₀) * q F ^ (n + 1) : ℕ)))
    (hdL : ∀ᶠ n in atTop, ∀ r : Fin (R.dim L D Γ B T + 1), ∀ b ∈ R.P.support,
      w (R.dLate g n r.val b) ≤ exp (E₀ - ((n + g + 1 - c₀) * q F ^ (n + g + 1) : ℕ)))
    (cl : ℤ) :
    ∀ᶠ n in atTop, w (R.expRest L ν D g Γ B T n) < exp (cl - (scale F n * ν : ℕ)) := by
  classical
  set d := R.dim L D Γ B T
  have hb1 := eventually_early_gap (F := F) c₀ (Cc + Cm + E₀ + ν * q F ^ d - cl).toNat
  have hb2 := eventually_late_gap (F := F) c₀ g ν (Cc + Cm + E₀ - cl).toNat hg
  filter_upwards [hcof, hcol, hdE, hdL, eventually_ge_atTop d, hb1, hb2] with
    n hc hm hE hL hn h1 h2
  have hrn (r : Fin (d + 1)) : r.val ≤ scaleIndex F n := by
    have := r.isLt; simp only [scaleIndex]; omega
  set E1 := (n + 1 - c₀) * q F ^ (n + 1)
  set E2 := (n + g + 1 - c₀) * q F ^ (n + g + 1)
  set Bd := max (Cc + Cm + E₀ - E1 - ν * scale F n + ν * q F ^ d) (Cc + Cm + E₀ - E2)
  refine lt_of_le_of_lt (b := exp Bd) ?_ ?_
  · apply w.map_sum_le
    intro r _
    apply w.map_sum_le
    intro b hb
    apply w.map_add_le
    · refine le_trans ?_ (exp_le_exp.mpr (le_max_left _ _))
      rw [map_mul, map_mul, map_mul, map_mul, map_pow, w_prefixPow, one_pow, mul_one]
      have hhigh := w_periodTail_high_le (F := F) b r.val n ν (hrn r)
      have hge := scale_ge (F := F) n r.val (hrn r)
      have hqr : q F ^ r.val ≤ q F ^ d :=
        Nat.pow_le_pow_right Fintype.card_pos (Nat.lt_succ_iff.mp r.isLt)
      calc _ ≤ exp Cc * (exp Cm * exp (E₀ - E1) *
            exp (-((ν * (scale F n - q F ^ r.val) : ℕ) : ℤ))) :=
            mul_le_mul' (hc r) (mul_le_mul' (mul_le_mul' (hm r) (hE r b hb)) hhigh)
        _ ≤ _ := by
          rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp]
          have t := (Nat.cast_le (α := ℤ)).mpr (Nat.mul_le_mul_left ν hqr)
          have e : ν * (scale F n - q F ^ r.val) + ν * q F ^ r.val = ν * scale F n := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
          have e' := congrArg (Nat.cast (R := ℤ)) e
          push_cast at t e' ⊢
          linarith
    · refine le_trans ?_ (exp_le_exp.mpr (le_max_right _ _))
      rw [map_mul, map_mul, map_mul, map_mul, map_pow, w_prefixPow, one_pow, mul_one]
      calc _ ≤ exp Cc * (exp Cm * exp (E₀ - E2) * 1) :=
            mul_le_mul' (hc r) (mul_le_mul' (mul_le_mul' (hm r) (hL r b hb))
              (AffineData.w_periodTail_le_one b r.val n (hrn r)))
        _ = _ := by rw [mul_one, ← exp_add, ← exp_add]; ring_nf
  · rw [exp_lt_exp]
    have k1 := Int.self_le_toNat (Cc + Cm + E₀ + ν * q F ^ d - cl)
    have k2 := Int.self_le_toNat (Cc + Cm + E₀ - cl)
    have h1' := (Nat.cast_lt (α := ℤ)).mpr h1
    have h2' := (Nat.cast_lt (α := ℤ)).mpr h2
    apply max_lt
    · push_cast at h1' k1 ⊢
      linarith
    · push_cast at h2' k2 ⊢
      linarith

variable (R)

/-- Twisted coefficients are bounded in every column `r ≤ d`: `w(c^{q^r}) ≤ exp(cdeg · q^d)`. -/
theorem w_twHom_le {d r : ℕ} (hr : r ≤ d) {c : A F} {cdeg : ℕ} (hc : c.natDegree ≤ cdeg) :
    w (twHom r c) ≤ exp ((cdeg * q F ^ d : ℕ) : ℤ) := by
  by_cases h0 : c = 0
  · rw [h0, map_zero, map_zero]; exact zero_le
  rw [twHom_apply, map_pow, w_polynomial h0, ← exp_nsmul, exp_le_exp, nsmul_eq_mul]
  have h1 : c.natDegree * q F ^ r ≤ cdeg * q F ^ d :=
    Nat.mul_le_mul hc (Nat.pow_le_pow_right Fintype.card_pos hr)
  push_cast
  have := (Nat.cast_le (α := ℤ)).mpr h1
  push_cast at this
  linarith [mul_comm ((q F : ℤ) ^ r) (c.natDegree : ℤ)]

/-- Size of the early piece, from the Lipschitz bound. -/
theorem w_dEarly_le {d n r b N cdeg : ℕ} (hr : r ≤ d) (hN : (R.P.coeff b).totalDegree ≤ N)
    (hcdeg : ∀ m, ((R.P.coeff b).coeff m).natDegree ≤ cdeg) {Y δ : ℤ} (hY : 0 ≤ Y) (hδ : δ ≤ Y)
    (hX : ∀ i, w (R.approx r n i) ≤ exp Y) (he : ∀ i, w (R.early n g r i) ≤ exp δ) :
    w (R.dEarly g n r b) ≤
      exp (((cdeg * q F ^ d : ℕ) : ℤ) + ((R.t + 1) * N : ℕ) * Y + δ) := by
  have hXe (i : Fin R.t) : w (R.approx r n i + R.early n g r i) ≤ exp Y :=
    (w.map_add _ _).trans (max_le (hX i) ((he i).trans (exp_le_exp.mpr hδ)))
  have h := R.w_evalTw_sub_le r (R.P.coeff b) hN hY
    (fun m _ => w_twHom_le hr (hcdeg m)) _ _ hXe hX (fun i => by
      rw [add_sub_cancel_left]; exact he i)
  exact h

/-- Size of the late piece, from the Lipschitz bound. -/
theorem w_dLate_le {d n r b N cdeg : ℕ} (hr : r ≤ d) (hN : (R.P.coeff b).totalDegree ≤ N)
    (hcdeg : ∀ m, ((R.P.coeff b).coeff m).natDegree ≤ cdeg) {Y δ δ' : ℤ} (hY : 0 ≤ Y)
    (hδ : δ ≤ Y) (hx : ∀ i, w (R.x i ^ (q F ^ r)) ≤ exp Y)
    (hX : ∀ i, w (R.approx r n i) ≤ exp Y) (he : ∀ i, w (R.early n g r i) ≤ exp δ)
    (hl : ∀ i, w (R.late n g r i) ≤ exp δ') :
    w (R.dLate g n r b) ≤
      exp (((cdeg * q F ^ d : ℕ) : ℤ) + ((R.t + 1) * N : ℕ) * Y + δ') := by
  have hXe (i : Fin R.t) : w (R.approx r n i + R.early n g r i) ≤ exp Y :=
    (w.map_add _ _).trans (max_le (hX i) ((he i).trans (exp_le_exp.mpr hδ)))
  exact R.w_evalTw_sub_le r (R.P.coeff b) hN hY (fun m _ => w_twHom_le hr (hcdeg m)) _ _ hx hXe
    (fun i => by
      have : R.x i ^ (q F ^ r) - (R.approx r n i + R.early n g r i) = R.late n g r i := by
        simp only [late]; ring
      rw [this]; exact hl i)

variable {R}

/-- The early × low piece is the quantity annihilated by `early_low_eq_zero`. -/
theorem expLow_eq_zero (n : ℕ) {T₃ H : ℕ}
    (hPdeg : ∀ b, (R.P.coeff b).totalDegree ≤ D) (hB : R.P.natDegree ≤ B)
    (hlow : ∀ l < ν, ∀ b ∈ R.P.support, (periodCoeff F b l).natDegree ≤ L)
    (hT : T₃ + L ≤ T)
    (hkt : ∀ (b : ℕ) (a : R.LowMono D), IsKT n (R.dim L D (wts F D g) B T) D T₃ H
      (D * q F ^ g) (Qtot R.Q n g) (fun r => MvPolynomial.eval₂ (twistCoeff r)
        (fun i => errPoly (R.N i) R.Q n g r) (R.transCoeff (R.P.coeff b) fun i => (a.1 i : ℕ)))) :
    R.expLow L ν D g (wts F D g) B T n = 0 :=
  R.early_low_eq_zero L ν D g B T n hPdeg hB hlow hT hkt

/-- **[P, (5.21)]:** the auxiliary value has exactly the valuation of its first surviving
period term, `w(z_n) = |c| θ^{-νM}`, for all large `n`. -/
theorem eventually_w_aux (hrel : R.relValue R.x H = 0) {lc : ℤ}
    (hPer : ∀ᶠ n in atTop, w (R.auxPer L ν D g Γ B T n) = exp (lc - (scale F n * ν : ℕ)))
    (hLow : ∀ᶠ n in atTop, R.expLow L ν D g Γ B T n = 0)
    (hRest : ∀ᶠ n in atTop, w (R.expRest L ν D g Γ B T n) < exp (lc - (scale F n * ν : ℕ))) :
    ∀ᶠ n in atTop, w (R.aux L ν D g Γ B T n) = exp (lc - (scale F n * ν : ℕ)) := by
  filter_upwards [hPer, hLow, hRest, eventually_ge_atTop (R.dim L D Γ B T)] with n hP hL hR hn
  rw [R.aux_eq L ν D g Γ B T hrel n hn, R.auxExp_split L ν D g Γ B T n hn, hL, zero_add]
  rw [Valuation.map_add_eq_of_lt_left w (hP ▸ hR), hP]

end KernelRel

end

end Carlitz
