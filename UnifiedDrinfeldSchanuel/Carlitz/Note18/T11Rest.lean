module

public import UnifiedDrinfeldSchanuel.Carlitz.Note18.T11Aux
public import UnifiedDrinfeldSchanuel.Carlitz.Assembly.Relation

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # The high-weight remainder of [P, §4.3] (Theorem 1.1, `α = 1`)

Every early term of weight `W > W*` carries `S₀^W = D_n^{-W}`, of size
`θ^{-W n q^n} ≤ θ^{-(W*+1) n q^n}`, while its other factors are `θ^{O(q^n)}`: the column
multiplier times `G_{r,a,W}` equals `θ^{-Λ_n} K_{W,r}(n) Φ_{a,W}(θ^{q^r}) / b_{a,W}` by Lemma 3.2
(`w_colMul_t11G_le`). Hence the early-high remainder is at most `θ^{C - (W*+1) n q^n}`
(`w_t11EarlyHigh_le`).
-/

namespace Carlitz

open Polynomial Filter Topology WithZero
open MonoidWithZeroHom.ValueGroup₀

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- `deg Φ(θ^{q^r}) ≤ H + T q^r` when `deg_U Φ ≤ T` and the coefficients have degree `≤ H`. -/
theorem natDegree_twEval_le (r : ℕ) {Φ : Polynomial (A F)} {T H : ℕ} (hT : Φ.natDegree ≤ T)
    (hH : CoeffDegLE H Φ) : (twEval r Φ).natDegree ≤ H + T * q F ^ r := by
  rw [twEval, eval_eq_sum_range' (Nat.lt_succ_of_le hT)]
  apply natDegree_sum_le_of_forall_le
  intro μ hμ
  refine (natDegree_mul_le).trans (Nat.add_le_add (hH μ) ?_)
  refine (natDegree_pow_le).trans ?_
  rw [natDegree_X_pow]
  exact Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (Finset.mem_range.mp hμ))

namespace KernelRel

variable (R : KernelRel F) {D T : ℕ}

/-- **The size of `C_r G_{r,a,W}`** from the expansion identity of Lemma 3.2. -/
theorem w_colMul_t11G_le {g n r W H : ℕ} {a : R.LowMono D} {Φ : Polynomial (A F)} {bd : A F}
    (hb : bd ≠ 0) (hT : Φ.natDegree ≤ T) (hH : CoeffDegLE H Φ)
    (hexp : Qtw (Qtot R.Q n g) r ^ D * R.t11G (R.P.coeff 0) n g r a W =
      polynomialMap (Kcan r n W) * (polynomialMap (twEval r Φ) / polynomialMap bd))
    {KW : ℤ} (hK : w (polynomialMap (Kcan (F := F) r n W)) ≤ exp KW) :
    w (R.colMul D g n r * R.t11G (R.P.coeff 0) n g r a W) ≤
      exp (KW + ((H + T * q F ^ r : ℕ) : ℤ)) := by
  have hcol : R.colMul D g n r * R.t11G (R.P.coeff 0) n g r a W =
      (u : KInf F) ^ R.lam D g n * (Qtw (Qtot R.Q n g) r ^ D * R.t11G (R.P.coeff 0) n g r a W) := by
    simp only [colMul, lam]; ring
  have hu : w ((u : KInf F) ^ R.lam D g n) ≤ 1 := by
    rw [map_pow, w_u]
    exact pow_le_one₀ zero_le (by rw [← exp_zero, exp_le_exp]; norm_num)
  have hbd : 1 ≤ w (polynomialMap (F := F) bd) := by
    rw [w_polynomial hb, ← exp_zero, exp_le_exp]; positivity
  have htw : w (polynomialMap (twEval r Φ)) ≤ exp ((H + T * q F ^ r : ℕ) : ℤ) :=
    AffineData.w_polynomialMap_le (natDegree_twEval_le r hT hH)
  have hfrac : w (polynomialMap (twEval r Φ) / polynomialMap bd) ≤
      exp ((H + T * q F ^ r : ℕ) : ℤ) := by
    rw [map_div₀]
    exact (div_le_of_le_mul₀ zero_le zero_le (le_mul_of_one_le_right zero_le hbd)).trans htw
  rw [hcol, hexp, map_mul, map_mul, exp_add]
  calc w ((u : KInf F) ^ R.lam D g n) * (w (polynomialMap (Kcan r n W)) *
        w (polynomialMap (twEval r Φ) / polynomialMap bd))
      ≤ 1 * (exp KW * exp ((H + T * q F ^ r : ℕ) : ℤ)) := by gcongr
    _ = _ := one_mul _

/-- **The early-high remainder** ([P, §4.3], last paragraph): given `|C_r G_{r,a,W}| ≤ θ^{Cg}`
and `|X_r^a| ≤ θ^{Cx}`, the terms of weight `> W*` are at most `θ^{Cx + Cg - (W*+1) n q^n}`. -/
theorem w_t11EarlyHigh_le {g Ws n r : ℕ} {Cg Cx : ℤ}
    (hG : ∀ a : R.LowMono D, ∀ W ∈ (wts F D g).filter (fun W => ¬ W ≤ Ws),
      w (R.colMul D g n r * R.t11G (R.P.coeff 0) n g r a W) ≤ exp Cg)
    (hX : ∀ a : R.LowMono D, w (R.mono a (R.approx r n)) ≤ exp Cx) :
    w (R.t11EarlyHigh D g Ws n r) ≤
      exp (Cx + Cg - (((Ws + 1) * (n * q F ^ n) : ℕ) : ℤ)) := by
  have hD := D_ne_zero (Fq := F) one_lt_card_field n
  have hs : w (s0 (F := F) n) = exp (-((n * q F ^ n : ℕ) : ℤ)) := by
    rw [s0, map_inv₀, w_polynomial hD, D_natDegree, exp_neg]
  rw [t11EarlyHigh, Finset.mul_sum]
  apply Valuation.map_sum_le
  intro a _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Valuation.map_sum_le
  intro W hW
  have hWs : Ws + 1 ≤ W := by
    have := (Finset.mem_filter.mp hW).2
    omega
  have hterm : R.colMul D g n r * (R.mono a (R.approx r n) *
      (R.t11G (R.P.coeff 0) n g r a W * s0 n ^ W)) =
      R.mono a (R.approx r n) * (R.colMul D g n r * R.t11G (R.P.coeff 0) n g r a W) *
        s0 n ^ W := by ring
  rw [hterm, map_mul, map_mul, map_pow, hs, ← exp_nsmul]
  calc w (R.mono a (R.approx r n)) * w (R.colMul D g n r * R.t11G (R.P.coeff 0) n g r a W) *
        exp (W • -((n * q F ^ n : ℕ) : ℤ))
      ≤ exp Cx * exp Cg * exp (W • -((n * q F ^ n : ℕ) : ℤ)) := by
        gcongr
        · exact hX a
        · exact hG a W hW
    _ ≤ _ := by
        rw [← exp_add, ← exp_add, exp_le_exp, nsmul_eq_mul]
        have h1 : ((Ws + 1 : ℕ) : ℤ) ≤ W := by exact_mod_cast hWs
        have h2 : (0 : ℤ) ≤ ((n * q F ^ n : ℕ) : ℤ) := by positivity
        push_cast at h1 h2 ⊢
        nlinarith

end KernelRel

end

end Carlitz
