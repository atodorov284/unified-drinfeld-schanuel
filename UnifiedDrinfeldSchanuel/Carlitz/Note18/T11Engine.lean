module

public import UnifiedDrinfeldSchanuel.Carlitz.Note18.T11Denom
public import UnifiedDrinfeldSchanuel.Carlitz.Note18.PeriodEngine

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # The Theorem 1.1 engine (`α = 1`, [P, §4.2–4.4])

Assembles the matrix (`T11Matrix`), the cancellation and decomposition (`T11Aux`), the
remainder bounds (`T11Rest`) and the denominators (`T11Denom`) into `false_of_engine_T11`.
The analytic inputs not yet formalized are hypotheses, as in `PeriodEngine.false_of_engine`.
-/

namespace Carlitz

open Polynomial Filter Topology WithZero
open MonoidWithZeroHom.ValueGroup₀

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

omit [Fintype F] in
/-- **Ultrametric domination**: if `|p| = θ^{lc}`, `θ^{-A} ≤ |κ| ≤ θ^B` and `|ρ| ≤ θ^{R}` with
`R < lc - A`, then `κ p + ρ ≠ 0` and `|κ p + ρ| ≤ θ^{lc + B}`. -/
theorem w_dominant {κ p ρ : KInf F} {lc A B Rr : ℤ} (hp : w p = exp lc)
    (hκl : exp (-A) ≤ w κ) (hκu : w κ ≤ exp B) (hρ : w ρ ≤ exp Rr) (hlt : Rr < lc - A) :
    κ * p + ρ ≠ 0 ∧ w (κ * p + ρ) ≤ exp (lc + B) := by
  have hlow : exp (lc - A) ≤ w (κ * p) := by
    rw [map_mul, hp, sub_eq_add_neg, add_comm, exp_add]
    gcongr
  have hlt' : w ρ < w (κ * p) :=
    lt_of_le_of_lt hρ (lt_of_lt_of_le (exp_lt_exp.mpr hlt) hlow)
  have heq : w (κ * p + ρ) = w (κ * p) := Valuation.map_add_eq_of_lt_left w hlt'
  refine ⟨fun h0 => ?_, ?_⟩
  · have h00 : w (κ * p) = 0 := by rw [← heq, h0, map_zero]
    exact exp_ne_zero (le_zero_iff.mp (h00 ▸ hlow))
  · rw [heq, map_mul, hp, add_comm, exp_add]
    gcongr

namespace KernelRel

variable (R : KernelRel F) {Γ : Finset ℕ} {D T : ℕ}

/-- **Upper bound on the surviving coefficient**: `|κ_y| ≤ θ^{H - W n q^n}`. -/
theorem w_t11Coef_le (g n : ℕ) (Φ : R.LowMono D → ℕ → Polynomial (A F))
    (bd : R.LowMono D → ℕ → A F) (y : R.T11Row Γ D T) {H : ℕ}
    (hb : bd y.2.1 y.1.1 ≠ 0) (hH : CoeffDegLE H (Φ y.2.1 y.1.1)) :
    w (R.t11Coef g n Φ bd y) ≤ exp ((H : ℤ) - ((y.1.1 * (n * q F ^ n) : ℕ) : ℤ)) := by
  have hD := D_ne_zero (Fq := F) one_lt_card_field n
  have hs : w (s0 (F := F) n) = exp (-((n * q F ^ n : ℕ) : ℤ)) := by
    rw [s0, map_inv₀, w_polynomial hD, D_natDegree, exp_neg]
  have hu : w ((u : KInf F) ^ R.lam D g n) ≤ 1 := by
    rw [map_pow, w_u]
    exact pow_le_one₀ zero_le (by rw [← exp_zero, exp_le_exp]; norm_num)
  have hbd : 1 ≤ w (polynomialMap (F := F) (bd y.2.1 y.1.1)) := by
    rw [w_polynomial hb, ← exp_zero, exp_le_exp]; positivity
  have hfrac : w (polynomialMap ((Φ y.2.1 y.1.1).coeff y.2.2) /
      polynomialMap (bd y.2.1 y.1.1)) ≤ exp (H : ℤ) := by
    rw [map_div₀]
    exact (div_le_of_le_mul₀ zero_le zero_le (le_mul_of_one_le_right zero_le hbd)).trans
      (AffineData.w_polynomialMap_le (hH _))
  rw [t11Coef, map_mul, map_mul, map_pow (w) (s0 n), hs, ← exp_nsmul, sub_eq_add_neg, exp_add]
  calc w ((u : KInf F) ^ R.lam D g n) * exp (y.1.1 • -((n * q F ^ n : ℕ) : ℤ)) *
        w (polynomialMap ((Φ y.2.1 y.1.1).coeff y.2.2) / polynomialMap (bd y.2.1 y.1.1))
      ≤ 1 * exp (y.1.1 • -((n * q F ^ n : ℕ) : ℤ)) * exp (H : ℤ) := by gcongr
    _ = exp (H : ℤ) * exp (-((y.1.1 * (n * q F ^ n) : ℕ) : ℤ)) := by
        rw [one_mul, mul_comm, nsmul_eq_mul]
        congr 2
        push_cast
        ring

/-- Monomials of degree `< D` in values of size `≤ θ^Y`, `Y ≥ 0`, have size `≤ θ^{D Y}`. -/
theorem w_mono_le {D : ℕ} (a : R.LowMono D) {y : Fin R.t → KInf F} {Y : ℤ} (hY : 0 ≤ Y)
    (hy : ∀ i, w (y i) ≤ exp Y) : w (R.mono a y) ≤ exp ((D : ℤ) * Y) := by
  rw [mono, map_prod]
  calc ∏ i, w (y i ^ (a.1 i : ℕ)) ≤ ∏ i, exp Y ^ (a.1 i : ℕ) :=
        Finset.prod_le_prod fun i _ => by
          rw [map_pow]; exact pow_le_pow_left₀ zero_le (hy i) _
    _ = exp ((∑ i, (a.1 i : ℕ) : ℕ) * Y) := by
        rw [Finset.prod_pow_eq_pow_sum, ← exp_nsmul, nsmul_eq_mul]
    _ ≤ exp ((D : ℤ) * Y) := by
        rw [exp_le_exp]
        have : ((∑ i, (a.1 i : ℕ) : ℕ) : ℤ) ≤ D := by exact_mod_cast a.2.le
        exact mul_le_mul_of_nonneg_right this hY

end KernelRel

/-- From the normalization `θ^{-q^n W r} K_{W,r}(n) → 1`: eventually `|K_{W,r}(n)| = θ^{q^n W r}`. -/
theorem eventually_w_Kcan (W r : ℕ) :
    ∀ᶠ n in atTop, w (polynomialMap (Kcan (F := F) r n W)) = exp ((q F ^ n * (W * r) : ℕ) : ℤ) := by
  have h1 : w (1 : KInf F) ≠ 0 := by simp
  filter_upwards [(tendsto_normalized_Kcan (F := F) W r).eventually (Valued.locally_const h1)]
    with n hn
  rw [map_mul, map_pow, w_u, map_one] at hn
  have hne : exp (-1 : ℤ) ^ (q F ^ n * (W * r)) ≠ 0 := pow_ne_zero _ (exp_ne_zero)
  rw [← exp_nsmul] at hn hne
  have := eq_inv_of_mul_eq_one_right hn
  rw [this, ← exp_neg, nsmul_eq_mul]
  ring_nf

/-- The domination inequality of the engine, in integers. -/
theorem t11_arith_dom (Kc lc lam K1 c0 Ws G2 cU n Q : ℤ) (hQ : 1 ≤ Q) (hlam : lam ≤ G2 * Q)
    (hN : (Kc.toNat : ℤ) + K1 + c0 * (Ws + 1) + G2 + cU + 1 ≤ n) :
    Kc - |lc| + (K1 + c0 * (Ws + 1)) * Q - (Ws + 1) * (n * Q) <
      lc - (lam + Ws * (n * Q) + cU * Q) := by
  have h1 : ((Kc.toNat : ℤ) + K1 + c0 * (Ws + 1) + G2 + cU + 1) * Q ≤ n * Q :=
    mul_le_mul_of_nonneg_right hN (by linarith)
  have h2 : Kc ≤ (Kc.toNat : ℤ) := Int.self_le_toNat Kc
  have h3 : (Kc.toNat : ℤ) ≤ (Kc.toNat : ℤ) * Q :=
    le_mul_of_one_le_right (by positivity) hQ
  have h4 : -|lc| ≤ lc := neg_abs_le lc
  nlinarith

/-- The final size bound of the engine, in integers. -/
theorem t11_arith_final (lc cU Ws n Q : ℤ) (hQ : 1 ≤ Q) :
    lc + (cU * Q - Ws * (n * Q)) ≤ (cU + lc.toNat + lc.natAbs) * Q - Ws * (n * Q) := by
  have h1 : lc ≤ (lc.natAbs : ℤ) := Int.le_natAbs
  have h2 : (lc.natAbs : ℤ) ≤ (lc.natAbs : ℤ) * Q := le_mul_of_one_le_right (by positivity) hQ
  have h3 : (0 : ℤ) ≤ (lc.toNat : ℤ) * Q := by positivity
  nlinarith

namespace KernelRel

variable {R : KernelRel F} {D T : ℕ}

/-- **The Theorem 1.1 engine, `α = 1`** ([P, §4.2–4.4]). A relation `P₀(x) = 0` (with
`R.P = C P₀`) is impossible under: the coefficient (4.3) nonvanishing infinitely often
(`hsurv`, R5c), the size condition `W* > D m_g` (`hbig`, R7e), the independence `hmon` (R7f),
and the analytic inputs `hCm` (from E2), `hXb` (E8), `hEarly`, `hLate` (E4′), `hQ0`. -/
theorem false_of_engine_T11 {g Ws cdeg cbN : ℕ} {a₀ : R.LowMono D}
    (hrel : R.evalTw 0 R.x (R.P.coeff 0) = 0)
    (hPdeg : ∀ b, (R.P.coeff b).totalDegree ≤ D)
    (hcdeg : ∀ b m, ((R.P.coeff b).coeff m).natDegree ≤ cdeg)
    (hcbN : ∀ i, coeffBound (R.N i) ≤ cbN)
    (hT : expDeg F D g cdeg cbN (coeffBound R.Q) ≤ T)
    (hWs : Ws ∈ wts F D g) (hWsq : Ws < q F ^ (g + 1))
    (hbig : D * (R.t11Dim (lowWts F D g Ws) D T + 1) < Ws)
    (hmon : LinearIndependent F (fun y : R.LowMono D × Fin (T + 1) =>
      R.mono y.1 R.x * polynomialMap (X ^ (y.2 : ℕ))))
    (hsurv : ∃ᶠ n in atTop, R.t11G (R.P.coeff 0) n g 0 a₀ Ws ≠ 0)
    (hQ0 : ∀ᶠ n in atTop, Qtw (Qtot R.Q n g) 0 ≠ 0)
    (hCm : ∀ r, ∃ C : ℤ, ∀ᶠ n in atTop, w (R.colMul D g n r) ≤ exp C)
    {Y : ℤ} (hY : 0 ≤ Y)
    (hXb : ∀ᶠ n in atTop, ∀ r ≤ R.t11Dim (lowWts F D g Ws) D T, ∀ i,
      w (R.approx r n i) ≤ exp Y ∧ w (R.x i ^ (q F ^ r)) ≤ exp Y)
    {c₀ : ℕ}
    (hEarly : ∀ᶠ n in atTop, ∀ r ≤ R.t11Dim (lowWts F D g Ws) D T, ∀ i,
      w (R.early n g r i) ≤ exp (-(((n + 1 - c₀) * q F ^ (n + 1) : ℕ) : ℤ)))
    (hLate : ∀ᶠ n in atTop, ∀ r ≤ R.t11Dim (lowWts F D g Ws) D T, ∀ i,
      w (R.late n g r i) ≤ exp (-(((n + g + 1 - c₀) * q F ^ (n + g + 1) : ℕ) : ℤ))) :
    False := by
  classical
  set Γs := lowWts F D g Ws with hΓs
  set d := R.t11Dim Γs D T with hd
  set M := D * q F ^ g
  -- Lemma 3.2, uniformly, and the expansion data for each `n`
  obtain ⟨cU, hU⟩ := R.exists_uniform_expansion' D g d hPdeg hcdeg hcbN
  have hdat : ∀ n, ∃ (Φ : R.LowMono D → ℕ → Polynomial (A F)) (bd : R.LowMono D → ℕ → A F),
      R.h₀ + d ≤ n → ∀ a W, W ≤ M → bd a W ≠ 0 ∧ (bd a W).natDegree ≤ cU * q F ^ n ∧
        (Φ a W).natDegree ≤ T ∧ CoeffDegLE (cU * q F ^ n) (Φ a W) ∧
        ∀ r ≤ d, Qtw (Qtot R.Q n g) r ^ D * R.t11G (R.P.coeff 0) n g r a W =
          polynomialMap (Kcan r n W) * (polynomialMap (twEval r (Φ a W)) /
            polynomialMap (bd a W)) := by
    intro n
    by_cases hn : R.h₀ + d ≤ n
    · obtain ⟨Φ, bd, h⟩ := R.exists_t11Data (R.P.coeff 0) (n := n) (g := g) (d := d) (T₃ := T)
        (H := cU * q F ^ n) (M := M) (fun a => (hU n hn 0 a).mono hT le_rfl le_rfl)
      exact ⟨Φ, bd, fun _ => h⟩
    · exact ⟨fun _ _ => 0, fun _ _ => 0, fun h => absurd h hn⟩
  choose Φ bd hΦ using hdat
  have hWsM : Ws ≤ M := le_of_mem_wts hWs
  -- a surviving index `μ₀` along a subsequence
  have hfreqμ : ∃ᶠ n in atTop, ∃ μ : Fin (T + 1), (Φ n a₀ Ws).coeff μ ≠ 0 := by
    refine (hsurv.and_eventually (hQ0.and (eventually_ge_atTop (R.h₀ + d)))).mono ?_
    rintro n ⟨hG, hQ, hn⟩
    obtain ⟨-, -, hdeg, -, hrel'⟩ := hΦ n hn a₀ Ws hWsM
    exact exists_coeff_ne_zero_of_t11G hdeg (hrel' 0 (Nat.zero_le _)) hG hQ
  obtain ⟨μ₀, hμ₀⟩ : ∃ μ₀ : Fin (T + 1), ∃ᶠ n in atTop, (Φ n a₀ Ws).coeff μ₀ ≠ 0 := by
    by_contra hcon
    have hall : ∀ᶠ n in atTop, ∀ μ : Fin (T + 1), (Φ n a₀ Ws).coeff μ = 0 :=
      Filter.eventually_all.mpr fun μ => by
        have := not_exists.mp hcon μ
        rw [Filter.not_frequently] at this
        exact this.mono fun n hn => not_not.mp hn
    exact hfreqμ (hall.mono fun n hn ⟨μ, hμ⟩ => hμ (hn μ))
  have hWsΓ : Ws ∈ Γs := by simp [hΓs, lowWts, hWs]
  let y₀ : R.T11Row Γs D T := (⟨Ws, hWsΓ⟩, a₀, μ₀)
  -- Lemma 3.1 for the matrix (4.4)
  obtain ⟨⟨c, hc, hlim⟩, hcofb⟩ := t11_cancellation y₀
    (fun W _ r => tendsto_normalized_Kcan W r) (approxConv R) hmon
  obtain ⟨Cc, hCc⟩ := exists_eventually_w_le_all (F := F) hcofb
  obtain ⟨Cm, hCm'⟩ := exists_eventually_w_le_all (F := F)
    (f := fun (r : Fin (d + 1)) n => R.colMul D g n r.val) (fun r => hCm r.val)
  have hc' : w c ≠ 0 := (_root_.map_ne_zero w).mpr hc
  set lc : ℤ := (w c).log
  have hpair : ∀ᶠ n in atTop, w (∑ r : Fin (d + 1), t11Entry n y₀ r.val * t11Cof y₀ n r) =
      exp lc := by
    filter_upwards [hlim.eventually (Valued.locally_const hc')] with n hn
    rw [hn, exp_log hc']
  have hKs : ∀ᶠ n in atTop, ∀ W : Fin (M + 1), ∀ r : Fin (d + 1),
      w (polynomialMap (Kcan (F := F) r.val n W.val)) =
        exp ((q F ^ n * (W.val * r.val) : ℕ) : ℤ) :=
    Filter.eventually_all.mpr fun W => Filter.eventually_all.mpr fun r =>
      eventually_w_Kcan W.val r.val
  -- the constants
  set G2 : ℕ := D * R.Q.natDegree * (g * q F ^ g)
  set K1 : ℕ := M * d + cU + T * q F ^ d
  set E0 : ℤ := ((cdeg * q F ^ d : ℕ) : ℤ) + ((R.t + 1) * D : ℕ) * Y
  set Kc : ℤ := Cc + |Cm| + E0 + (D : ℤ) * Y + |lc|
  set N0 : ℕ := Kc.toNat + K1 + c₀ * (Ws + 1) + G2 + cU + 1
  have hmain : ∃ᶠ n in atTop, R.t11Aux g Ws y₀ n ≠ 0 ∧
      w (R.t11Aux g Ws y₀ n) ≤
        exp ((((cU + lc.toNat + lc.natAbs) * q F ^ n : ℕ) : ℤ) - ((Ws * (n * q F ^ n) : ℕ) : ℤ)) := by
    refine (hμ₀.and_eventually ((eventually_ge_atTop (max (R.h₀ + d) (max c₀ N0))).and
      (hCc.and (hCm'.and (hpair.and (hKs.and (hXb.and (hEarly.and hLate)))))))).mono ?_
    rintro n ⟨hμ, hn, hnCc, hnCm, hnp, hnK, hnX, hnE, hnL⟩
    have hn0 : R.h₀ + d ≤ n := le_of_max_le_left hn
    have hnc : c₀ ≤ n := le_of_max_le_left (le_of_max_le_right hn)
    have hnN : N0 ≤ n := le_of_max_le_right (le_of_max_le_right hn)
    set Qn := q F ^ n
    have hQ1 : 1 ≤ Qn := Nat.one_le_pow _ _ Fintype.card_pos
    obtain ⟨hb0, hbd0, hdeg0, hH0, -⟩ := hΦ n hn0 a₀ Ws hWsM
    -- the decomposition
    have hdec := R.t11Aux_eq g Ws n y₀ (hPdeg 0) (Φ n) (bd n)
      (fun a W hW => (hΦ n hn0 a W ((le_of_mem_wts (Finset.mem_filter.mp hW).1))).2.2.1)
      (fun a W hW r hr => (hΦ n hn0 a W ((le_of_mem_wts (Finset.mem_filter.mp hW).1))).2.2.2.2 r hr)
    -- the surviving coefficient
    have hκl : exp (-((R.lam D g n + Ws * (n * Qn) + cU * Qn : ℕ) : ℤ)) ≤
        w (R.t11Coef g n (Φ n) (bd n) y₀) := R.w_t11Coef_ge g n (Φ n) (bd n) y₀ hb0 hbd0 hμ
    have hκu : w (R.t11Coef g n (Φ n) (bd n) y₀) ≤
        exp (((cU * Qn : ℕ) : ℤ) - ((Ws * (n * Qn) : ℕ) : ℤ)) :=
      R.w_t11Coef_le g n (Φ n) (bd n) y₀ hb0 hH0
    -- the remainder
    set Rr : ℤ := Kc - |lc| + (((K1 + c₀ * (Ws + 1)) * Qn : ℕ) : ℤ) - (((Ws + 1) * (n * Qn) : ℕ) : ℤ)
    have hrest : w (∑ r : Fin (d + 1), t11Cof y₀ n r *
        (R.t11EarlyHigh D g Ws n r.val + R.colMul D g n r.val * R.dLate g n r.val 0)) ≤ exp Rr := by
      apply Valuation.map_sum_le
      intro r _
      have hr : r.val ≤ d := Nat.lt_succ_iff.mp r.isLt
      -- early-high
      have hG : ∀ a : R.LowMono D, ∀ W ∈ (wts F D g).filter (fun W => ¬ W ≤ Ws),
          w (R.colMul D g n r.val * R.t11G (R.P.coeff 0) n g r.val a W) ≤
            exp (((K1 * Qn : ℕ) : ℤ)) := by
        intro a W hW
        have hWM : W ≤ M := le_of_mem_wts (Finset.mem_filter.mp hW).1
        obtain ⟨hb, -, hdeg, hH, hexp⟩ := hΦ n hn0 a W hWM
        refine (R.w_colMul_t11G_le hb hdeg hH (hexp r.val hr)
          (le_of_eq (hnK ⟨W, Nat.lt_succ_of_le hWM⟩ r))).trans ?_
        rw [exp_le_exp]
        have h1 : Qn * (W * r.val) ≤ M * d * Qn := by
          calc Qn * (W * r.val) ≤ Qn * (M * d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hWM hr)
            _ = M * d * Qn := by ring
        have h2 : T * q F ^ r.val ≤ T * q F ^ d * Qn :=
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Fintype.card_pos hr)).trans
            (Nat.le_mul_of_pos_right _ hQ1)
        have h3 : (K1 * Qn : ℕ) = M * d * Qn + cU * Qn + T * q F ^ d * Qn := by
          simp only [K1]; ring
        have : Qn * (W * r.val) + (cU * Qn + T * q F ^ r.val) ≤ K1 * Qn := by
          rw [h3]; omega
        exact_mod_cast this
      have hXm : ∀ a : R.LowMono D, w (R.mono a (R.approx r.val n)) ≤ exp ((D : ℤ) * Y) :=
        fun a => R.w_mono_le a hY fun i => (hnX r.val hr i).1
      have hEH := R.w_t11EarlyHigh_le hG hXm
      -- late
      have hδ : (-(((n + 1 - c₀) * q F ^ (n + 1) : ℕ) : ℤ)) ≤ Y := by
        have : (0 : ℤ) ≤ (((n + 1 - c₀) * q F ^ (n + 1) : ℕ) : ℤ) := by positivity
        linarith
      have hDL := R.w_dLate_le (d := d) hr (hPdeg 0) (hcdeg 0) hY hδ
        (fun i => (hnX r.val hr i).2) (fun i => (hnX r.val hr i).1) (hnE r.val hr) (hnL r.val hr)
      have hLt : w (R.colMul D g n r.val * R.dLate g n r.val 0) ≤
          exp (Cm + (E0 + -(((n + g + 1 - c₀) * q F ^ (n + g + 1) : ℕ) : ℤ))) := by
        rw [map_mul, exp_add]
        exact mul_le_mul' (hnCm r) (by simpa [E0] using hDL)
      -- both pieces are at most `θ^{Rr - Cc}`
      have hq1 : (Ws + 1) * Qn ≤ q F ^ (n + g + 1) := by
        rw [show n + g + 1 = (g + 1) + n by ring, pow_add]
        exact Nat.mul_le_mul_right _ hWsq
      have hlate_le : (Ws + 1) * (n * Qn) ≤
          (n + g + 1 - c₀) * q F ^ (n + g + 1) + c₀ * (Ws + 1) * Qn := by
        have e1 : (Ws + 1) * (n * Qn) = (n - c₀) * ((Ws + 1) * Qn) + c₀ * (Ws + 1) * Qn := by
          rw [show (Ws + 1) * (n * Qn) = n * ((Ws + 1) * Qn) by ring]
          rw [show c₀ * (Ws + 1) * Qn = c₀ * ((Ws + 1) * Qn) by ring, ← Nat.add_mul,
            Nat.sub_add_cancel hnc]
        rw [e1]
        exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) hq1) _
      have hE0 : (0 : ℤ) ≤ E0 :=
        add_nonneg (by positivity) (mul_nonneg (by positivity) hY)
      have hlate' := (Nat.cast_le (α := ℤ)).mpr hlate_le
      push_cast at hlate'
      have hsum : w (R.t11EarlyHigh D g Ws n r.val + R.colMul D g n r.val * R.dLate g n r.val 0) ≤
          exp (Rr - Cc) := by
        refine (Valuation.map_add w _ _).trans (max_le (hEH.trans ?_) (hLt.trans ?_))
        · rw [exp_le_exp]
          simp only [Rr, Kc]
          push_cast
          have h0 : (0 : ℤ) ≤ (c₀ : ℤ) * ((Ws : ℤ) + 1) * Qn := by positivity
          have e : ((q F : ℕ) : ℤ) ^ n = ((Qn : ℕ) : ℤ) := by simp [Qn]
          simp only [e]
          linarith [abs_nonneg Cm, hE0]
        · rw [exp_le_exp]
          simp only [Rr, Kc]
          push_cast
          have h0 : (0 : ℤ) ≤ (D : ℤ) * Y := mul_nonneg (by positivity) hY
          have h1 : (0 : ℤ) ≤ (K1 : ℤ) * Qn := by positivity
          linarith [le_abs_self Cm]
      rw [map_mul, show Rr = Cc + (Rr - Cc) by ring, exp_add]
      exact mul_le_mul' (hnCc r) hsum
    -- domination
    have hlam : R.lam D g n ≤ G2 * Qn := by
      have hsum : ∑ j ∈ Finset.Icc 1 g, q F ^ (n + j) ≤ g * q F ^ g * q F ^ n := by
        calc ∑ j ∈ Finset.Icc 1 g, q F ^ (n + j) ≤ ∑ _j ∈ Finset.Icc 1 g, q F ^ (n + g) :=
              Finset.sum_le_sum fun j hj => Nat.pow_le_pow_right Fintype.card_pos
                (by have := (Finset.mem_Icc.mp hj).2; omega)
          _ = g * q F ^ g * q F ^ n := by
              rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, pow_add, Nat.add_sub_cancel]
              ring
      calc R.lam D g n ≤ D * R.Q.natDegree * (g * q F ^ g * q F ^ n) := Nat.mul_le_mul_left _ hsum
        _ = G2 * Qn := by simp only [G2, Qn]; ring
    have hdom := w_dominant (κ := R.t11Coef g n (Φ n) (bd n) y₀)
      (p := ∑ r : Fin (d + 1), t11Entry n y₀ r.val * t11Cof y₀ n r) (lc := lc)
      (A := ((R.lam D g n + Ws * (n * Qn) + cU * Qn : ℕ) : ℤ)) hnp hκl hκu hrest (by
        have hlam' : ((R.lam D g n : ℕ) : ℤ) ≤ (G2 : ℤ) * Qn := by exact_mod_cast hlam
        have hN' : ((N0 : ℕ) : ℤ) ≤ n := by exact_mod_cast hnN
        have hQ1' : (1 : ℤ) ≤ Qn := by exact_mod_cast hQ1
        simp only [N0] at hN'
        push_cast at hN'
        have := t11_arith_dom Kc lc (R.lam D g n) K1 c₀ Ws G2 cU n Qn hQ1' hlam' hN'
        simp only [Rr]
        push_cast
        linarith)
    rw [hdec]
    refine ⟨hdom.1, hdom.2.trans ?_⟩
    rw [exp_le_exp]
    have hQ1' : (1 : ℤ) ≤ Qn := by exact_mod_cast hQ1
    have := t11_arith_final lc cU Ws n Qn hQ1'
    push_cast at this ⊢
    linarith
  exact R.false_of_t11 y₀ (hPdeg 0) hrel hbig (cU + lc.toNat + lc.natAbs) hmain

end KernelRel

end

end Carlitz
