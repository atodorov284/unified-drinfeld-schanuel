module

public import UnifiedDrinfeldSchanuel.Foundations.Cinf
public import UnifiedDrinfeldSchanuel.Denis.MultiRank

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-!
# Supporting statements for the Denis corollaries

Two sanity statements about the hypotheses and the definitions used in the statements of
Denis's conjecture and of Pellarin's corollaries (`Denis/Corollaries.lean`).

* `exists_cinfField`: the hypothesis `CinfField Fq K` is satisfiable, so the statements are not
  vacuous. The witness is the concrete field `Cinf Fq`, the completion of an algebraic closure of
  `Fq((θ⁻¹))` (`Foundations/Cinf.lean`).
* `carlitzHyperExp_summable`: the series defining `carlitzHyperExp a u` converges for every `u`
  in a `CinfField`, so `carlitzHyperExp a u` is the genuine value of a convergent sum and not the
  junk value `0` that `tsum` assigns to non-summable families.

No new definitions are introduced here.
-/

namespace DenisAxSchanuel

/-- Non-vacuity of the `CinfField` hypothesis: for every finite field `Fq` there is a normed field
`K` with a `RatFunc Fq`-algebra structure satisfying `CinfField Fq K` (complete, algebraically
closed, ultrametric, `‖θ‖ = q` and nonzero constants of norm one). The witness is the concrete
`C_∞ = Cinf Fq`, the completion of an algebraic closure of `Fq((θ⁻¹))`. -/
theorem exists_cinfField (Fq : Type) [Field Fq] [Fintype Fq] :
    ∃ (K : Type) (_ : NormedField K) (_ : Algebra (RatFunc Fq) K), CinfField Fq K :=
  ⟨Cinf Fq, inferInstance, inferInstance, inferInstance⟩

/-- The series `∑_m (∂^{[a]} D_m^{-1}) u^m` defining `carlitzHyperExp a u` (`Defs.lean`, D10) is
summable for every `a` and every `u` in a `CinfField`. Hence `carlitzHyperExp a u` is the value
of a convergent sum (the Carlitz hyperderivative exponential is entire), not the junk value that
`tsum` assigns to a non-summable family. The proof reduces to the sum over the support
`m = q^M` (`CarlitzAxSchanuelB.expRankCoeff_eq_zero_of_not_pow`) and uses the growth bound
`d9e_summable_expRank_powers` (rank `1`). -/
theorem carlitzHyperExp_summable {Fq : Type*} [Field Fq] [Fintype Fq]
    {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K] (a : ℕ) (u : K) :
    Summable (fun m => algebraMap (RatFunc Fq) K
      (CarlitzAxSchanuelB.expRankCoeff (Fq := Fq) 1 a m) * u ^ m) := by
  classical
  have hq : 2 ≤ Fintype.card Fq ^ 1 := by
    rw [pow_one]; exact Fintype.one_lt_card
  have hinj : Function.Injective (fun M : ℕ => (Fintype.card Fq ^ 1) ^ M) :=
    fun x y h => Nat.pow_right_injective hq h
  refine (hinj.summable_iff ?_).mp
    (d9e_summable_expRank_powers (Fq := Fq) (K := K) 1 Nat.one_pos a u)
  intro m hm
  have hnot : ¬ ∃ M : ℕ, m = CarlitzAxSchanuelB.qRank (Fq := Fq) 1 ^ M := by
    rintro ⟨M, rfl⟩
    exact hm ⟨M, rfl⟩
  rw [CarlitzAxSchanuelB.expRankCoeff_eq_zero_of_not_pow 1 a m hnot, map_zero, zero_mul]

end DenisAxSchanuel
