module

public import UnifiedDrinfeldSchanuel.Carlitz.Note18.Expansion
public import UnifiedDrinfeldSchanuel.Carlitz.Note18.Minimality

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # Relations between factorial series values and the period ([P, §5.2], `α = 1`)

The data of the proof of [P, Theorem 1.2] for rational kernels: kernels `N_i/Q` with a
common denominator, the values `x_i = S_1(N_i/Q) ∈ KInf F`, their twisted approximants
`X_{i,r}`, and an integral relation `P = ∑_b P_b(X) Y^b`.

The coefficientwise Frobenius twist of a relation evaluates to the `q^r`-th power of the
relation (`evalTw_twistRel`), so a relation between `x` and `H` gives one between
`x^{q^r}` and `H^{q^r}`, which is then expanded around the approximants.
-/

namespace Carlitz

open Polynomial

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- Kernels `N_i/Q` (`Q(T_h) ≠ 0` for `h ≥ h₀`) and an integral relation `P(X, Y)`. -/
structure KernelRel (F : Type*) [Field F] [Fintype F] where
  t : ℕ
  N : Fin t → Polynomial (A F)
  Q : Polynomial (A F)
  h₀ : ℕ
  hQ : ∀ h ≥ h₀, Q.eval (Tpow F h) ≠ 0
  P : Polynomial (MvPolynomial (Fin t) (A F))

namespace KernelRel

variable (R : KernelRel F)

/-- The factorial series values `x_i = ∑_{h ≥ h₀} N_i(T_h)/(Q(T_h) D_h)`. -/
def x (i : Fin R.t) : KInf F := kernelValue (R.N i) R.Q R.h₀

/-- The twisted approximants `X_{i,r} = (∑_{h₀ ≤ h ≤ n-r} N_i(T_h)/(Q(T_h) D_h))^{q^r}`. -/
def approx (r n : ℕ) (i : Fin R.t) : KInf F :=
  (∑ h ∈ Finset.Ico R.h₀ (n - r + 1), kernelTerm (R.N i) R.Q h) ^ (q F ^ r)

/-- The coefficientwise `r`-th twist of a polynomial over `A`, evaluated in `KInf F`. -/
def twHom (r : ℕ) : A F →+* KInf F :=
  (polynomialMap (F := F)).toRingHom.comp (polyFrobenius (F := F) r).toRingHom

theorem twHom_apply (r : ℕ) (c : A F) : twHom r c = polynomialMap c ^ (q F ^ r) := by
  simp [twHom, polyFrobenius_apply, map_pow]

/-- `p^{(r)}(y)`: the polynomial `p` with twisted coefficients, evaluated at `y`. -/
def evalTw (r : ℕ) (y : Fin R.t → KInf F) (p : MvPolynomial (Fin R.t) (A F)) : KInf F :=
  MvPolynomial.eval₂ (twHom r) y p

/-- `P^{(r)}(y, Y)`, with `Y` given. -/
def evalTwRel (r : ℕ) (y : Fin R.t → KInf F) (Y : KInf F) : KInf F :=
  ∑ b ∈ R.P.support, R.evalTw r y (R.P.coeff b) * Y ^ b

/-- The untwisted value `P(x, H)`. -/
def relValue (y : Fin R.t → KInf F) (Y : KInf F) : KInf F := R.evalTwRel 0 y Y

/-- Twisting commutes with Frobenius: `p^{(r)}(y^{q^r}) = p(y)^{q^r}`. -/
theorem evalTw_pow (r : ℕ) (y : Fin R.t → KInf F) (p : MvPolynomial (Fin R.t) (A F)) :
    R.evalTw r (fun i => y i ^ (q F ^ r)) p = R.evalTw 0 y p ^ (q F ^ r) := by
  have h := MvPolynomial.hom_eval₂ (p := p) (f := twHom 0) (g := y)
    (φ := (tailFrobenius (F := F) r).toRingHom)
  rw [evalTw, evalTw, ← tailFrobenius_apply]
  change _ = (tailFrobenius (F := F) r).toRingHom (MvPolynomial.eval₂ (twHom 0) y p)
  rw [h]
  congr 1
  · refine RingHom.ext fun c => ?_
    simp [twHom_apply, tailFrobenius_apply]
  · funext i
    simp [tailFrobenius_apply]

theorem evalTwRel_pow (r : ℕ) (y : Fin R.t → KInf F) (Y : KInf F) :
    R.evalTwRel r (fun i => y i ^ (q F ^ r)) (Y ^ (q F ^ r)) =
      R.relValue y Y ^ (q F ^ r) := by
  rw [relValue, evalTwRel, evalTwRel]
  conv_rhs => rw [← tailFrobenius_apply, map_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [map_mul, map_pow, tailFrobenius_apply, tailFrobenius_apply, R.evalTw_pow, ← pow_mul]

/-- A relation `P(x, H) = 0` gives `P^{(r)}(x^{q^r}, H^{q^r}) = 0` for every `r`. -/
theorem evalTwRel_eq_zero (hrel : R.relValue R.x H = 0) (r : ℕ) :
    R.evalTwRel r (fun i => R.x i ^ (q F ^ r)) (H ^ (q F ^ r)) = 0 := by
  rw [R.evalTwRel_pow, hrel, zero_pow (pow_ne_zero _ (by
    have : 0 < q F := Fintype.card_pos
    omega))]

/-! ### Expansion around the approximants -/

/-- For `p ∈ A[X₁, …, X_t]`, `p(X + Y) - p(X) = ∑_a X^a F_a(Y)`, with `F_a` the
`X^a`-coefficient of the translated polynomial; here `F_a` is extracted as a polynomial in
`Y` over `A`. This is the decomposition used in [P, (5.19)] and Lemma 4.1. -/
def shiftPoly (p : MvPolynomial (Fin R.t) (A F)) :
    MvPolynomial (Fin R.t) (MvPolynomial (Fin R.t) (A F)) :=
  let ι : A F →+* MvPolynomial (Fin R.t) (A F) := MvPolynomial.C
  let P' : MvPolynomial (Fin R.t) (MvPolynomial (Fin R.t) (A F)) := p.map ι
  MvPolynomial.aeval (R := MvPolynomial (Fin R.t) (A F))
    (fun i => MvPolynomial.C (MvPolynomial.X i) + MvPolynomial.X i) P' - P'

/-- Evaluate an element of `A[Y][X]`: the inner variables `Y` at `δ` with twisted
coefficients, the outer variables `X` at `y`. -/
def dEval (r : ℕ) (y δ : Fin R.t → KInf F) :
    MvPolynomial (Fin R.t) (MvPolynomial (Fin R.t) (A F)) →+* KInf F :=
  MvPolynomial.eval₂Hom (MvPolynomial.eval₂Hom (twHom r) δ) y

/-- The translation identity `p^{(r)}(y + δ) - p^{(r)}(y) = ∑_a y^a F_a^{(r)}(δ)`. -/
theorem evalTw_add_sub (r : ℕ) (y δ : Fin R.t → KInf F) (p : MvPolynomial (Fin R.t) (A F)) :
    R.evalTw r (fun i => y i + δ i) p - R.evalTw r y p =
      ∑ a ∈ (R.shiftPoly p).support,
        R.evalTw r δ ((R.shiftPoly p).coeff a) * ∏ i ∈ a.support, y i ^ a i := by
  classical
  let B := MvPolynomial (Fin R.t) (A F)
  let ι : A F →+* B := MvPolynomial.C
  let P' : MvPolynomial (Fin R.t) B := p.map ι
  let s : Fin R.t → MvPolynomial (Fin R.t) B := fun i => MvPolynomial.C (MvPolynomial.X i) +
    MvPolynomial.X i
  have hin : (MvPolynomial.eval₂Hom (twHom r) δ).comp ι = twHom r := by
    refine RingHom.ext fun c => ?_
    simp [ι]
  have h1 : R.dEval r y δ P' = R.evalTw r y p := by
    simp only [dEval, P', MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map, hin, evalTw]
  have hc : (R.dEval r y δ).comp (algebraMap B (MvPolynomial (Fin R.t) B)) =
      MvPolynomial.eval₂Hom (twHom r) δ := by
    refine RingHom.ext fun c => ?_
    simp [dEval, MvPolynomial.algebraMap_eq]
  have hs : (fun i => R.dEval r y δ (s i)) = fun i => δ i + y i := by
    funext i
    simp [dEval, s]
  have h2 : R.dEval r y δ (MvPolynomial.aeval (R := B) s P') =
      R.evalTw r (fun i => y i + δ i) p := by
    rw [MvPolynomial.aeval_def, MvPolynomial.hom_eval₂ (p := P') (φ := R.dEval r y δ), hc, hs,
      MvPolynomial.eval₂_map, hin, evalTw]
    simp only [add_comm]
  have hshift : R.shiftPoly p = MvPolynomial.aeval (R := B) s P' - P' := rfl
  calc R.evalTw r (fun i => y i + δ i) p - R.evalTw r y p
      = R.dEval r y δ (R.shiftPoly p) := by rw [hshift, map_sub, h2, h1]
    _ = _ := by
      rw [dEval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
      rfl

end KernelRel

end

end Carlitz
