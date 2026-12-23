module

public import UnifiedDrinfeldSchanuel.Defs
public import UnifiedDrinfeldSchanuel.Denis.Corollaries
public import UnifiedDrinfeldSchanuel.Denis.Supporting

@[expose] public section

/-!
# Main statements

* `denis_schanuel`: Corollary 2 of the preprint, Denis's conjecture with derivatives.
* `denis_schanuel_conjecture`, `denis_schanuel_derivatives`: Pellarin's Conjectures 2.1 and 2.2,
  the cases `l_i = 1` and `l_i = p`, in the form of transcendence degrees.
* `exists_cinfField`, `carlitzHyperExp_summable`: supporting statements. Fields satisfying
  `CinfField` exist (for instance `C_∞`), so the statements above are not vacuous, and the series
  defining `carlitzHyperExp a u` converges for every `u`, so it is a genuine sum.

The proofs are those of the development (namespace `DenisAxSchanuel`): `denis_schanuel_proof`
in `Denis/Assembly.lean` and the corollaries in `Denis/Corollaries.lean`. The development uses
its own copies of the definitions in `Defs.lean`, with the same bodies. The first section below
identifies the two, and the statements are then transported.
-/

namespace UnifiedDrinfeldSchanuel

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-! ### Identification with the definitions of the development -/

section Bridge

theorem drank_eq_dev (r a : ℕ) :
    Drank (Fq := Fq) r a = CarlitzAxSchanuelB.Drank (Fq := Fq) r a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Drank, CarlitzAxSchanuelB.Drank, ih]
    rfl

theorem drankRat_eq_dev (r a : ℕ) :
    DrankRat (Fq := Fq) r a = CarlitzAxSchanuelB.DrankRat (Fq := Fq) r a := by
  unfold DrankRat CarlitzAxSchanuelB.DrankRat
  rw [drank_eq_dev]

theorem hasseDerivRat_eq_dev (j : ℕ) (c : RatFunc Fq) :
    hasseDerivRat (Fq := Fq) j c = CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) j c :=
  rfl

theorem expRankCoeff_eq_dev (r j m : ℕ) :
    expRankCoeff (Fq := Fq) r j m = CarlitzAxSchanuelB.expRankCoeff (Fq := Fq) r j m := by
  unfold expRankCoeff CarlitzAxSchanuelB.expRankCoeff
  simp only [drankRat_eq_dev, hasseDerivRat_eq_dev]
  rfl

/-- A `C_∞`-like field in the sense of `Defs.lean` is one in the sense of the development. -/
instance (priority := 100) cinfField_dev {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    [h : CinfField Fq K] : DenisAxSchanuel.CinfField Fq K :=
  ⟨h.ultrametric, h.complete, h.algClosed, h.norm_theta, h.norm_const⟩

/-- A `C_∞`-like field in the sense of the development is one in the sense of `Defs.lean`. -/
theorem cinfField_of_dev {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    (h : DenisAxSchanuel.CinfField Fq K) : CinfField Fq K :=
  ⟨h.ultrametric, h.complete, h.algClosed, h.norm_theta, h.norm_const⟩

theorem carlitzHyperExp_eq_dev {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] :
    (carlitzHyperExp (Fq := Fq) : ℕ → K → K) = DenisAxSchanuel.carlitzHyperExp (Fq := Fq) := by
  funext a u
  unfold carlitzHyperExp DenisAxSchanuel.carlitzHyperExp
  simp only [expRankCoeff_eq_dev]

end Bridge

/-! ### Main statements -/

/-- **Denis's conjecture with derivatives** (Corollary 2 of the preprint; Pellarin,
Conjectures 2.1 (`l_i = 1`) and 2.2 (`l_i = p`), and the strengthening for every `N` with
`l_i = N + 1`). If `u_1,…,u_n ∈ K` are linearly independent over `k`, then among the `u_i` and
`e_C^{[a]}(u_i)` (`0 ≤ a < l_i`) there are `l_1 + ⋯ + l_n` elements algebraically independent
over `k`. -/
theorem denis_schanuel {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    (n : ℕ) (u : Fin n → K) (hu : LinearIndependent (RatFunc Fq) u) (l : Fin n → ℕ) :
    ∃ s : Finset (Fin n ⊕ (Σ i : Fin n, Fin (l i))), s.card = ∑ i, l i ∧
      AlgebraicIndependent (RatFunc Fq) (fun j : s => match j.1 with
        | Sum.inl i => u i
        | Sum.inr ⟨i, a⟩ => carlitzHyperExp (Fq := Fq) a.1 (u i)) := by
  rw [carlitzHyperExp_eq_dev]
  exact DenisAxSchanuel.denis_schanuel_proof (Fq := Fq) (K := K) n u hu l

/-- **Denis's analogue of Schanuel's conjecture** (Pellarin, Conjecture 2.1). If
`u_1,…,u_n ∈ K` are linearly independent over `k`, then
`trdeg_k k(u_1,…,u_n, e_C(u_1),…,e_C(u_n)) ≥ n`, where `e_C = carlitzHyperExp 0` is the
Carlitz exponential. -/
theorem denis_schanuel_conjecture {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] (n : ℕ) (u : Fin n → K) (hu : LinearIndependent (RatFunc Fq) u) :
    (n : Cardinal) ≤ Algebra.trdeg (RatFunc Fq)
      (IntermediateField.adjoin (RatFunc Fq)
        (Set.range u ∪ Set.range (fun i => carlitzHyperExp (Fq := Fq) 0 (u i)))) := by
  rw [carlitzHyperExp_eq_dev]
  exact DenisAxSchanuel.denis_schanuel_conjecture (Fq := Fq) (K := K) n u hu

/-- **Denis's conjecture with derivatives** (Pellarin, Conjecture 2.2). If `u_1,…,u_n ∈ K` are
linearly independent over `k` and `p` is the characteristic of `Fq`, then the `u_i` and the
hyperderivatives `e_C^{[a]}(u_i)` with `0 ≤ a < p` generate a field of transcendence degree at
least `p n` over `k`. For `a < p` the hyperderivative `e_C^{[a]}` is `1/a!` times the `a`-th
derivative of `e_C` with respect to `θ`, so this field is the one in Pellarin's statement. -/
theorem denis_schanuel_derivatives {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] (n : ℕ) (u : Fin n → K) (hu : LinearIndependent (RatFunc Fq) u) :
    ((ringChar Fq * n : ℕ) : Cardinal) ≤ Algebra.trdeg (RatFunc Fq)
      (IntermediateField.adjoin (RatFunc Fq)
        (Set.range u ∪ {x | ∃ i, ∃ a < ringChar Fq, x = carlitzHyperExp (Fq := Fq) a (u i)})) := by
  rw [carlitzHyperExp_eq_dev]
  exact DenisAxSchanuel.denis_schanuel_derivatives (Fq := Fq) (K := K) n u hu

/-! ### Supporting statements -/

/-- **Fields of type `C_∞` exist.** For every finite field `Fq` there is a complete, algebraically
closed, ultrametric field over `k = Fq(θ)` with `‖θ‖ = q` and nonzero constants of norm one, so
the hypotheses of the theorems above can be satisfied. The development constructs `C_∞` as the
completion of an algebraic closure of `Fq((1/θ))`. -/
theorem exists_cinfField (Fq : Type) [Field Fq] [Fintype Fq] :
    ∃ (K : Type) (_ : NormedField K) (_ : Algebra (RatFunc Fq) K), CinfField Fq K := by
  obtain ⟨K, _, _, h⟩ := DenisAxSchanuel.exists_cinfField Fq
  exact ⟨K, inferInstance, inferInstance, cinfField_of_dev h⟩

/-- **The series `e_C^{[a]}(u)` converges.** In every `C_∞`-like field, the series
`∑_m expRankCoeff 1 a m · u^m` whose sum is `carlitzHyperExp a u` is summable, for every `a`
and `u`. -/
theorem carlitzHyperExp_summable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] (a : ℕ) (u : K) :
    Summable (fun m => algebraMap (RatFunc Fq) K (expRankCoeff (Fq := Fq) 1 a m) * u ^ m) := by
  simp only [expRankCoeff_eq_dev]
  exact DenisAxSchanuel.carlitzHyperExp_summable (Fq := Fq) (K := K) a u

end UnifiedDrinfeldSchanuel
