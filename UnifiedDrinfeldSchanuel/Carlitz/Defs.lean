module

public import Mathlib
public import UnifiedDrinfeldSchanuel.Carlitz.Foundations.Factorial

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Carlitz Ax–Schanuel: frozen definitions

Goal document: `goals/carlitz-ax-schanuel/README.md` (step S0, definitions D1–D5).
Do not change anything in this file without a review entry in that document.

Conventions:
* `Fq` is a finite field with `q = Fintype.card Fq` elements, and `k = RatFunc Fq` with θ = `X`.
* `C` is an algebraically closed field with a `k`-algebra structure.
* The formal family is `S = C⟦X₁,…,Xₙ⟧ ⧸ 𝔭` for a prime `𝔭`, with inputs `x i = Xᵢ mod 𝔭`.
* The Carlitz exponential is the formal power series `E(X) = ∑ₐ D_a⁻¹ X^{q^a}` over `k`.
  `E(Xᵢ)` is defined by its coefficients, so no topology or analysis is involved.
-/

namespace CarlitzAxSchanuel

open Classical

variable (Fq : Type*) [Field Fq] [Fintype Fq]

/-- D1. The Carlitz factorial `D_a` as an element of `k = RatFunc Fq`
(`Carlitz.D` is the polynomial version from the verified Carlitz library). -/
noncomputable def Dk (a : ℕ) : RatFunc Fq :=
  algebraMap (Polynomial Fq) (RatFunc Fq) (Carlitz.D (Fq := Fq) a)

/-- D2. The coefficients of the Carlitz exponential: `D_a⁻¹` in degree `q^a`, zero otherwise.
Since `q ≥ 2`, the exponent `a` is unique; `Nat.find` picks it. -/
noncomputable def expCoeff (m : ℕ) : RatFunc Fq :=
  if h : ∃ a : ℕ, m = Fintype.card Fq ^ a then (Dk Fq (Nat.find h))⁻¹ else 0

/-- D2'. The one-variable Carlitz exponential as a formal power series over `k`. -/
noncomputable def carlitzExp : PowerSeries (RatFunc Fq) := PowerSeries.mk (expCoeff Fq)

variable {Fq}
variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

/-- D3. `E(Xᵢ) ∈ C⟦X₁,…,Xₙ⟧`, defined by coefficients: the coefficient of the monomial
`m` is `expCoeff (m i)` when `m` is supported on `{i}`, and zero otherwise. -/
noncomputable def expX {n : ℕ} (i : Fin n) : MvPowerSeries (Fin n) C := fun m =>
  if m = Finsupp.single i (m i) then algebraMap (RatFunc Fq) C (expCoeff Fq (m i)) else 0

variable (Fq) in
/-- D4. The formal family `S = C⟦X⟧ ⧸ 𝔭`. -/
abbrev S {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) C)) := MvPowerSeries (Fin n) C ⧸ 𝔭

/-- The inputs `xᵢ = Xᵢ mod 𝔭`. -/
noncomputable def x {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) C)) (i : Fin n) :
    MvPowerSeries (Fin n) C ⧸ 𝔭 :=
  Ideal.Quotient.mk 𝔭 (MvPowerSeries.X i)

/-- The outputs `E(xᵢ) = E(Xᵢ) mod 𝔭`. -/
noncomputable def Ex {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) C)) (i : Fin n) :
    MvPowerSeries (Fin n) C ⧸ 𝔭 :=
  Ideal.Quotient.mk 𝔭 (expX (Fq := Fq) i)

/-- D5. The graph of the family: inputs on the left, outputs on the right, viewed in
`Frac(S)` (requires `𝔭` prime). -/
noncomputable def graph {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) C)) [𝔭.IsPrime] :
    Fin n ⊕ Fin n → FractionRing (MvPowerSeries (Fin n) C ⧸ 𝔭)
  | Sum.inl i => algebraMap _ _ (x 𝔭 i)
  | Sum.inr i => algebraMap _ _ (Ex (Fq := Fq) 𝔭 i)

end CarlitzAxSchanuel
