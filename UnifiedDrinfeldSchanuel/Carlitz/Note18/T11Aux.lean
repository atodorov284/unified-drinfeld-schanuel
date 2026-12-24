module

public import UnifiedDrinfeldSchanuel.Carlitz.Note18.T11Matrix
public import UnifiedDrinfeldSchanuel.Carlitz.Note18.PeriodExp
public import UnifiedDrinfeldSchanuel.Carlitz.Cancellation.DeterminantDenominator

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # The auxiliary value of [P, §4.3] and its cancellation (Theorem 1.1, `α = 1`)

The relation is `P₀(x) = 0` for `P₀ ∈ A[X₁, …, X_t]` of total degree `≤ D`. With
`S₀ = 1/D_n` and the early error polynomials `E_{r,n}(S)` (`errPoly`), the early part of
`C_r (P₀^{(r)}(X_r + E_r) - P₀^{(r)}(X_r))` is `C_r ∑_a X_r^a ∑_W G_{r,a,W} S₀^W` with
`G_{r,a,W} = [S^W] F_a^{(r)}(E_{r,n}(S))`.

Lemma 3.2 (`exists_uniform_expansion'`) writes
`Q_r^D G_{r,a,W} = K_{W,r}(n) Φ_{a,W}(θ^{q^r}) / b_{a,W}` with `Φ_{a,W} ∈ A[X]` of degree `≤ T`
and `b_{a,W} ∈ A \ {0}` independent of `r` (the hypothesis `hexp` below). Then the weight-`Γ`
part of the early sum is an `r`-independent combination of the rows `(W, a, μ)` of the matrix
(4.4), with coefficients `κ_{(W,a,μ)} = θ^{-Λ_n} S₀^W Φ_{a,W,μ}(θ) / b_{a,W}` (`t11Coef`), so
the cofactor vector of the deleted row `y₀` leaves only `κ_{y₀} ∑_r M_{y₀,r} c'_r`
([P, (4.10)], `sum_cof_t11EarlyLow`).
-/

namespace Carlitz

open Polynomial Filter Topology WithZero
open MonoidWithZeroHom.ValueGroup₀

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

namespace KernelRel

variable (R : KernelRel F) {Γ : Finset ℕ} {D T : ℕ}

/-- `G_{r,a,W} = [S^W] F_a^{(r)}(E_{r,n}(S))`. -/
def t11G (P₀ : MvPolynomial (Fin R.t) (A F)) (n g r : ℕ) (a : R.LowMono D) (W : ℕ) : KInf F :=
  (MvPolynomial.eval₂ (twistCoeff r) (fun i => errPoly (R.N i) R.Q n g r)
    (R.transCoeff P₀ fun i => (a.1 i : ℕ))).coeff W

/-- `S₀ = 1/D_n`. -/
def s0 (n : ℕ) : KInf F := (polynomialMap (Carlitz.D (Fq := F) n))⁻¹

/-- The normalizing exponent `Λ_n = D deg Q ∑_{1 ≤ j ≤ g} q^{n+j}` of `colMul`. -/
def lam (D g n : ℕ) : ℕ := D * R.Q.natDegree * ∑ j ∈ Finset.Icc 1 g, q F ^ (n + j)

/-- The coefficient `κ_{(W,a,μ)} = θ^{-Λ_n} S₀^W Φ_{a,W,μ}(θ) / b_{a,W}` of row `(W, a, μ)`. -/
def t11Coef (g n : ℕ) (Φ : R.LowMono D → ℕ → Polynomial (A F)) (bd : R.LowMono D → ℕ → A F)
    (y : R.T11Row Γ D T) : KInf F :=
  (u : KInf F) ^ R.lam D g n * s0 n ^ y.1.1 *
    (polynomialMap ((Φ y.2.1 y.1.1).coeff y.2.2) / polynomialMap (bd y.2.1 y.1.1))

/-- The weight-`Γ` early part in column `r`: `C_r ∑_a X_r^a ∑_{W ∈ Γ} G_{r,a,W} S₀^W`. -/
def t11EarlyLow (P₀ : MvPolynomial (Fin R.t) (A F)) (Γ : Finset ℕ) (D g n r : ℕ) : KInf F :=
  R.colMul D g n r * ∑ a : R.LowMono D, R.mono a (R.approx r n) *
    ∑ W ∈ Γ, R.t11G P₀ n g r a W * s0 n ^ W

/-- The matrix entries of (4.4), unnormalized. -/
theorem t11Entry_eq (n r : ℕ) (y : R.T11Row Γ D T) :
    t11Entry n y r = polynomialMap (Kcan r n y.1.1) * R.mono y.2.1 (R.approx r n) *
      periodCoeffMap r (X ^ (y.2.2 : ℕ)) := by
  simp only [t11Entry, BlockSystem.entry, t11Block, id, t11Norm]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, theta_pow_mul_u_pow, one_mul]

/-- **[P, (4.10)]**: the cofactor vector of `y₀` annihilates every row of the weight-`Γ` early
part except `y₀` itself. -/
theorem sum_cof_t11EarlyLow (y₀ : R.T11Row Γ D T) (P₀ : MvPolynomial (Fin R.t) (A F))
    (g n : ℕ) (Φ : R.LowMono D → ℕ → Polynomial (A F)) (bd : R.LowMono D → ℕ → A F)
    (hΦ : ∀ a, ∀ W ∈ Γ, (Φ a W).natDegree ≤ T)
    (hexp : ∀ a, ∀ W ∈ Γ, ∀ r ≤ R.t11Dim Γ D T,
      Qtw (Qtot R.Q n g) r ^ D * R.t11G P₀ n g r a W =
        polynomialMap (Kcan r n W) * (polynomialMap (twEval r (Φ a W)) / polynomialMap (bd a W))) :
    ∑ r : Fin (R.t11Dim Γ D T + 1), t11Cof y₀ n r * R.t11EarlyLow P₀ Γ D g n r.val =
      R.t11Coef g n Φ bd y₀ * ∑ r : Fin (R.t11Dim Γ D T + 1), t11Entry n y₀ r.val * t11Cof y₀ n r := by
  classical
  -- normal form of each column
  have hcol : ∀ r : Fin (R.t11Dim Γ D T + 1), R.t11EarlyLow P₀ Γ D g n r.val =
      ∑ y : R.T11Row Γ D T, R.t11Coef g n Φ bd y * t11Entry n y r.val := by
    intro r
    have hr : r.val ≤ R.t11Dim Γ D T := Nat.lt_succ_iff.mp r.isLt
    have hterm : ∀ (W : {W // W ∈ Γ}) (a : R.LowMono D),
        R.colMul D g n r.val * (R.mono a (R.approx r.val n) * (R.t11G P₀ n g r.val a W.1 *
          s0 n ^ W.1)) = ∑ μ : Fin (T + 1), R.t11Coef g n Φ bd (W, a, μ) *
            t11Entry n (W, a, μ) r.val := by
      intro W a
      have key := hexp a W.1 W.2 r.val hr
      rw [polynomialMap_twEval r.val (Φ a W.1) (hΦ a W.1 W.2), Finset.sum_div] at key
      calc R.colMul D g n r.val * (R.mono a (R.approx r.val n) * (R.t11G P₀ n g r.val a W.1 *
            s0 n ^ W.1))
          = (u : KInf F) ^ R.lam D g n * s0 n ^ W.1 * R.mono a (R.approx r.val n) *
              (Qtw (Qtot R.Q n g) r.val ^ D * R.t11G P₀ n g r.val a W.1) := by
            simp only [colMul, lam]; ring
        _ = _ := by
            rw [key, Finset.mul_sum, Finset.mul_sum, Finset.sum_range]
            apply Finset.sum_congr rfl
            intro μ _
            rw [t11Entry_eq]
            simp only [t11Coef]
            ring
    calc R.t11EarlyLow P₀ Γ D g n r.val
        = ∑ a : R.LowMono D, ∑ W : {W // W ∈ Γ}, R.colMul D g n r.val *
            (R.mono a (R.approx r.val n) * (R.t11G P₀ n g r.val a W.1 * s0 n ^ W.1)) := by
          rw [t11EarlyLow, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum, ← Finset.sum_coe_sort Γ, Finset.mul_sum]
      _ = ∑ W : {W // W ∈ Γ}, ∑ a : R.LowMono D, ∑ μ : Fin (T + 1),
            R.t11Coef g n Φ bd (W, a, μ) * t11Entry n (W, a, μ) r.val := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro W _
          apply Finset.sum_congr rfl; intro a _
          exact hterm W a
      _ = _ := by simp only [Fintype.sum_prod_type]
  simp_rw [hcol, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_eq_single y₀]
  · apply Finset.sum_congr rfl
    intro r _
    ring
  · intro y _ hy
    have h := sum_t11Entry_mul_cof y₀ y hy n
    calc ∑ r : Fin (R.t11Dim Γ D T + 1), t11Cof y₀ n r * (R.t11Coef g n Φ bd y * t11Entry n y r.val)
        = R.t11Coef g n Φ bd y * ∑ r : Fin (R.t11Dim Γ D T + 1),
            t11Entry n y r.val * t11Cof y₀ n r := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
      _ = 0 := by rw [h, mul_zero]
  · intro h; exact absurd (Finset.mem_univ y₀) h

/-! ### The expansion data, the surviving coefficient and its size -/

/-- Lemma 3.2 (`IsKT`) supplies the expansion data `(Φ, b)` used in `sum_cof_t11EarlyLow`. -/
theorem exists_t11Data (P₀ : MvPolynomial (Fin R.t) (A F)) {n g d T₃ H M : ℕ}
    (hkt : ∀ a : R.LowMono D, IsKT n d D T₃ H M (Qtot R.Q n g)
      (fun r => MvPolynomial.eval₂ (twistCoeff r) (fun i => errPoly (R.N i) R.Q n g r)
        (R.transCoeff P₀ fun i => (a.1 i : ℕ)))) :
    ∃ (Φ : R.LowMono D → ℕ → Polynomial (A F)) (bd : R.LowMono D → ℕ → A F),
      ∀ a W, W ≤ M → bd a W ≠ 0 ∧ (bd a W).natDegree ≤ H ∧ (Φ a W).natDegree ≤ T₃ ∧
        CoeffDegLE H (Φ a W) ∧ ∀ r ≤ d, Qtw (Qtot R.Q n g) r ^ D * R.t11G P₀ n g r a W =
          polynomialMap (Kcan r n W) * (polynomialMap (twEval r (Φ a W)) /
            polynomialMap (bd a W)) := by
  classical
  have h : ∀ (a : R.LowMono D) (W : ℕ), ∃ (Φ : Polynomial (A F)) (bd : A F), W ≤ M →
      bd ≠ 0 ∧ bd.natDegree ≤ H ∧ Φ.natDegree ≤ T₃ ∧ CoeffDegLE H Φ ∧
        ∀ r ≤ d, Qtw (Qtot R.Q n g) r ^ D * R.t11G P₀ n g r a W =
          polynomialMap (Kcan r n W) * (polynomialMap (twEval r Φ) / polynomialMap bd) := by
    intro a W
    obtain ⟨-, v, hv⟩ := hkt a
    by_cases hW : W ≤ M
    · obtain ⟨hfr, hrel⟩ := hv W hW
      obtain ⟨Φ, b, hb, hbd, hΦd, hΦc, hvr⟩ := hfr
      refine ⟨Φ, b, fun _ => ⟨hb, hbd, hΦd, hΦc, fun r hr => ?_⟩⟩
      rw [← hvr r]
      exact hrel r hr
    · exact ⟨0, 0, fun h => absurd h hW⟩
  choose Φ bd hΦ using h
  exact ⟨Φ, bd, fun a W hW => hΦ a W hW⟩

/-- **[P, (4.3)] ⇒ a surviving index `μ`**: if `G_{0,a,W} ≠ 0` then some coefficient of
`Φ_{a,W}` of index `≤ T` is nonzero. -/
theorem exists_coeff_ne_zero_of_t11G {Qt : Polynomial (A F)} {Φ : Polynomial (A F)} {bd : A F}
    {G : KInf F} {n W : ℕ} (hT : Φ.natDegree ≤ T)
    (h : Qtw Qt 0 ^ D * G = polynomialMap (Kcan 0 n W) * (polynomialMap (twEval 0 Φ) /
      polynomialMap bd))
    (hG : G ≠ 0) (hQ : Qtw Qt 0 ≠ 0) : ∃ μ : Fin (T + 1), Φ.coeff μ ≠ 0 := by
  by_contra hall
  push Not at hall
  have hΦ : Φ = 0 := by
    by_contra hne
    exact (leadingCoeff_ne_zero.mpr hne) (hall ⟨Φ.natDegree, Nat.lt_succ_of_le hT⟩)
  have : Qtw Qt 0 ^ D * G = 0 := by
    rw [h, hΦ]
    simp [twEval]
  exact (mul_ne_zero (pow_ne_zero _ hQ) hG) this

theorem one_lt_card_field : 1 < q F := Fintype.one_lt_card

/-- **The size of the surviving coefficient**: `|κ_y| ≥ θ^{-(Λ_n + W n q^n + H)}` when
`Φ_{a,W,μ} ≠ 0` and `deg b_{a,W} ≤ H`. -/
theorem w_t11Coef_ge (g n : ℕ) (Φ : R.LowMono D → ℕ → Polynomial (A F))
    (bd : R.LowMono D → ℕ → A F) (y : R.T11Row Γ D T) {H : ℕ}
    (hb : bd y.2.1 y.1.1 ≠ 0) (hbd : (bd y.2.1 y.1.1).natDegree ≤ H)
    (hc : (Φ y.2.1 y.1.1).coeff y.2.2 ≠ 0) :
    exp (-((R.lam D g n + y.1.1 * (n * q F ^ n) + H : ℕ) : ℤ)) ≤ w (R.t11Coef g n Φ bd y) := by
  have hD := D_ne_zero (Fq := F) one_lt_card_field n
  have hs : w (s0 (F := F) n) = exp (-((n * q F ^ n : ℕ) : ℤ)) := by
    rw [s0, map_inv₀, w_polynomial hD, D_natDegree, exp_neg]
  have hfr := w_div_polynomial_ge _ _ hc hb
  rw [t11Coef, map_mul, map_mul, map_pow, map_pow, w_u, hs, ← exp_nsmul, ← exp_nsmul]
  calc exp (-((R.lam D g n + y.1.1 * (n * q F ^ n) + H : ℕ) : ℤ))
      ≤ exp (R.lam D g n • (-1 : ℤ)) * exp (y.1.1 • -((n * q F ^ n : ℕ) : ℤ)) *
          exp (-((bd y.2.1 y.1.1).natDegree : ℤ)) := by
        rw [← exp_add, ← exp_add, exp_le_exp, nsmul_eq_mul, nsmul_eq_mul]
        push_cast
        have : ((bd y.2.1 y.1.1).natDegree : ℤ) ≤ H := by exact_mod_cast hbd
        linarith
    _ ≤ _ := by gcongr

/-! ### The decomposition of the auxiliary value ([P, (4.9)–(4.11)])

The relation is `R.P = C P₀`, i.e. `P₀ = R.P.coeff 0`; the pieces `dEarly`, `dLate` of
`PeriodExp` are used with `b = 0`. -/

/-- The early piece as a weight expansion at `S₀ = 1/D_n`. -/
theorem dEarly_eq_sum (g n r b : ℕ) (hPdeg : (R.P.coeff b).totalDegree ≤ D) :
    R.dEarly g n r b = ∑ a : R.LowMono D, R.mono a (R.approx r n) *
      ∑ W ∈ wts F D g, R.t11G (R.P.coeff b) n g r a W * s0 n ^ W := by
  rw [dEarly, R.evalTw_add_sub_trans, R.sum_transIdx_eq_sum_lowMono _ hPdeg
    (fun f G => (∏ i, R.approx r n i ^ f i) * R.evalTw r (R.early n g r) G)
    (fun f => by simp [evalTw])]
  apply Finset.sum_congr rfl
  intro a _
  rw [mono]
  congr 1
  rw [show R.early n g r = fun i => (errPoly (R.N i) R.Q n g r).eval (s0 n) from rfl,
    ← R.eval_eval₂_twistCoeff]
  exact eval_eq_sum_of_suppIn (suppIn_eval₂_errPoly _ _ _ _ _ _ _
    ((R.totalDegree_transCoeff_le _ _).trans hPdeg) (R.constantCoeff_transCoeff _ _)) (s0 n)

variable (F) in
/-- The rows of weight at most `W*`. -/
def lowWts (D g Ws : ℕ) : Finset ℕ := (wts F D g).filter (· ≤ Ws)

/-- The early terms of weight greater than `W*`, in column `r`. -/
def t11EarlyHigh (D g Ws n r : ℕ) : KInf F :=
  R.colMul D g n r * ∑ a : R.LowMono D, R.mono a (R.approx r n) *
    ∑ W ∈ (wts F D g).filter (fun W => ¬ W ≤ Ws), R.t11G (R.P.coeff 0) n g r a W * s0 n ^ W

/-- The auxiliary value `z_n = ∑_r c'_r C_r (P₀^{(r)}(x^{q^r}) - P₀^{(r)}(X_r))` ([P, (4.9)]). -/
def t11Aux (g Ws : ℕ) (y₀ : R.T11Row (lowWts F D g Ws) D T) (n : ℕ) : KInf F :=
  ∑ r : Fin (R.t11Dim (lowWts F D g Ws) D T + 1), t11Cof y₀ n r *
    (R.colMul D g n r.val * (R.evalTw r.val (fun i => R.x i ^ (q F ^ r.val)) (R.P.coeff 0) -
      R.pval r.val n 0))

/-- `z_n` is the surviving term plus the early-high and late remainders. -/
theorem t11Aux_eq (g Ws n : ℕ) (y₀ : R.T11Row (lowWts F D g Ws) D T)
    (hPdeg : (R.P.coeff 0).totalDegree ≤ D)
    (Φ : R.LowMono D → ℕ → Polynomial (A F)) (bd : R.LowMono D → ℕ → A F)
    (hΦ : ∀ a, ∀ W ∈ lowWts F D g Ws, (Φ a W).natDegree ≤ T)
    (hexp : ∀ a, ∀ W ∈ lowWts F D g Ws, ∀ r ≤ R.t11Dim (lowWts F D g Ws) D T,
      Qtw (Qtot R.Q n g) r ^ D * R.t11G (R.P.coeff 0) n g r a W =
        polynomialMap (Kcan r n W) * (polynomialMap (twEval r (Φ a W)) /
          polynomialMap (bd a W))) :
    R.t11Aux g Ws y₀ n =
      R.t11Coef g n Φ bd y₀ * ∑ r : Fin (R.t11Dim (lowWts F D g Ws) D T + 1),
        t11Entry n y₀ r.val * t11Cof y₀ n r +
      ∑ r : Fin (R.t11Dim (lowWts F D g Ws) D T + 1), t11Cof y₀ n r *
        (R.t11EarlyHigh D g Ws n r.val + R.colMul D g n r.val * R.dLate g n r.val 0) := by
  rw [← R.sum_cof_t11EarlyLow y₀ (R.P.coeff 0) g n Φ bd hΦ hexp, ← Finset.sum_add_distrib, t11Aux]
  apply Finset.sum_congr rfl
  intro r _
  rw [← mul_add]
  congr 1
  have hsplit : R.evalTw r.val (fun i => R.x i ^ (q F ^ r.val)) (R.P.coeff 0) - R.pval r.val n 0 =
      R.dEarly g n r.val 0 + R.dLate g n r.val 0 := by
    simp only [dEarly, dLate, pval]
    ring
  rw [hsplit, mul_add, ← add_assoc]
  congr 1
  rw [R.dEarly_eq_sum g n r.val 0 hPdeg, t11EarlyLow, t11EarlyHigh, ← mul_add,
    ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [← mul_add]
  unfold lowWts
  rw [Finset.sum_filter_add_sum_filter_not]

end KernelRel

end

end Carlitz
