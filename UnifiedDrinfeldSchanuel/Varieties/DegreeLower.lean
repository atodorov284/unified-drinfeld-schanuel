module

public import UnifiedDrinfeldSchanuel.Varieties.Basic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Lower bound for the Hilbert function (task VD-N2 helpers)

Stars and bars, `dim Ω[x_1..x_e]_{≤H} = binom(H+e,e)`, and the lower bound `HF_V(H) ≥ binom(H+e,e)`
for `V` carrying `e` independent affine-linear coordinates. Used by `Varieties/Degree.lean`.
-/

open MvPolynomial

namespace DenisAxSchanuel.Var

/-- Stars and bars: the number of `f : Fin e → ℕ` with `∑ f ≤ H` is `binom(H+e, e)`. -/
theorem card_simplex (e : ℕ) : ∀ H : ℕ,
    Nat.card {f : Fin e → ℕ // ∑ i, f i ≤ H} = (H + e).choose e := by
  induction e with
  | zero =>
    intro H
    have : Unique {f : Fin 0 → ℕ // ∑ i, f i ≤ H} :=
      ⟨⟨fun _ => 0, by simp⟩, fun x => Subtype.ext (Subsingleton.elim _ _)⟩
    simp
  | succ e ih =>
    intro H
    let E : {f : Fin (e + 1) → ℕ // ∑ i, f i ≤ H} ≃
        Σ a : Fin (H + 1), {g : Fin e → ℕ // ∑ i, g i ≤ H - a} :=
      { toFun := fun f => ⟨⟨f.1 0, by have := f.2; rw [Fin.sum_univ_succ] at this; omega⟩,
          ⟨Fin.tail f.1, by have := f.2; rw [Fin.sum_univ_succ] at this; simp only [Fin.tail]; omega⟩⟩
        invFun := fun p => ⟨Fin.cons (p.1 : ℕ) p.2.1, by
          have := p.2.2; have h2 := p.1.2; rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; omega⟩
        left_inv := fun f => Subtype.ext (Fin.cons_self_tail f.1)
        right_inv := fun p => by
          obtain ⟨a, g, hg⟩ := p
          simp
          exact HEq.rfl }
    have hfin : ∀ a : Fin (H + 1), Finite {g : Fin e → ℕ // ∑ i, g i ≤ H - a} := by
      intro a
      apply Nat.finite_of_card_ne_zero
      rw [ih]; exact (Nat.choose_pos (by omega)).ne'
    rw [Nat.card_congr E, Nat.card_sigma]
    simp_rw [ih]
    rw [Fin.sum_univ_eq_sum_range (fun a => (H - a + e).choose e) (H + 1)]
    rw [← Finset.sum_range_reflect]
    have : ∑ j ∈ Finset.range (H + 1), (H - (H + 1 - 1 - j) + e).choose e =
        ∑ j ∈ Finset.range (H + 1), (j + e).choose e := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.mp hj
      congr 2; omega
    rw [this]
    have h2 := Nat.sum_Icc_choose (H + e) e
    rw [show Finset.Icc e (H + e) = Finset.Ico e (H + e + 1) from by ext x; simp,
      Finset.sum_Ico_eq_sum_range] at h2
    rw [show H + e + 1 - e = H + 1 by omega] at h2
    simp_rw [add_comm e] at h2
    rw [show H + (e + 1) = H + e + 1 by ring]
    simpa [add_comm e] using h2

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {m : ℕ}

omit [IsAlgClosed Ω] in
/-- `dim_Ω Ω[x_1..x_e]_{≤ H} = binom(H+e, e)`. -/
theorem finrank_restrictTotalDegree (e H : ℕ) :
    Module.finrank Ω (restrictTotalDegree (Fin e) Ω H) = (H + e).choose e := by
  refine (Module.finrank_eq_nat_card_basis
    (MvPolynomial.basisRestrictSupport Ω {n : Fin e →₀ ℕ | (n.sum fun _ k => k) ≤ H} :
      Module.Basis _ Ω (restrictTotalDegree (Fin e) Ω H))).trans ?_
  rw [← card_simplex e H]
  refine Nat.card_congr
    { toFun := fun n => ⟨fun i => n.1 i, by
        have := n.2; simp only [Set.mem_ofPred_eq] at this
        rwa [Finsupp.sum_fintype _ _ (by simp)] at this⟩
      invFun := fun f => ⟨Finsupp.equivFunOnFinite.symm f.1, by
        show (Finsupp.equivFunOnFinite.symm f.1).sum (fun _ k => k) ≤ H
        rw [Finsupp.sum_fintype _ _ (by simp)]; simpa using f.2⟩
      left_inv := fun n => Subtype.ext (by ext i; simp)
      right_inv := fun f => Subtype.ext (by ext i; simp) }

omit [IsAlgClosed Ω] in
/-- Total degree does not increase under substitution of degree-`≤ 1` polynomials. -/
theorem totalDegree_aeval_le_one {σ τ : Type*} (f : σ → MvPolynomial τ Ω)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (P : MvPolynomial σ Ω) :
    (MvPolynomial.aeval f P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum P]
  rw [map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le ?_
  intro m hm
  rw [MvPolynomial.aeval_monomial]
  have hC : (algebraMap Ω (MvPolynomial τ Ω) (P.coeff m)).totalDegree = 0 := by
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C]
  have hprod : (m.prod fun i e => f i ^ e).totalDegree ≤ m.sum (fun _ e => e) := by
    calc (m.prod fun i e => f i ^ e).totalDegree
        ≤ ∑ i ∈ m.support, (f i ^ m i).totalDegree := by
          rw [Finsupp.prod]
          exact MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ i ∈ m.support, m i * (f i).totalDegree := by
          refine Finset.sum_le_sum fun i hi => ?_
          simpa [mul_comm] using MvPolynomial.totalDegree_pow (f i) (m i)
      _ ≤ ∑ i ∈ m.support, m i * 1 := by
          refine Finset.sum_le_sum fun i hi => ?_
          exact Nat.mul_le_mul_left _ (hf i)
      _ = m.sum (fun _ e => e) := by simp [Finsupp.sum, mul_one]
  calc (algebraMap Ω (MvPolynomial τ Ω) (P.coeff m) * (m.prod fun i e => f i ^ e)).totalDegree
      ≤ (algebraMap Ω (MvPolynomial τ Ω) (P.coeff m)).totalDegree +
        (m.prod fun i e => f i ^ e).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ ≤ P.totalDegree := by
      rw [hC, zero_add]
      exact hprod.trans (MvPolynomial.le_totalDegree hm)

/-- Lower bound for the Hilbert function (N2 core). If `y_1..y_e` are polynomials of degree `≤ 1`
with no nonzero polynomial relation on `V`, then `HF_V(H) ≥ binom(H+e, e)`: the monomials of
degree `≤ H` in the `y_j` are linearly independent modulo `I(V)`. -/
theorem choose_le_HF_of_independent {V : Set (Fin m → Ω)} {e : ℕ}
    (y : Fin e → MvPolynomial (Fin m) Ω) (hy : ∀ j, (y j).totalDegree ≤ 1)
    (hind : ∀ Q : MvPolynomial (Fin e) Ω,
      (∀ x ∈ V, eval (fun j => eval x (y j)) Q = 0) → Q = 0) (H : ℕ) :
    (H + e).choose e ≤ HF Ω V H := by
  classical
  let I : Ideal (MvPolynomial (Fin m) Ω) := vanishingIdeal Ω V
  let mk := (Ideal.Quotient.mkₐ Ω I).toLinearMap
  let M := (restrictTotalDegree (Fin m) Ω H).map mk
  let L0 : MvPolynomial (Fin e) Ω →ₗ[Ω] (MvPolynomial (Fin m) Ω ⧸ I) :=
    mk.comp (MvPolynomial.aeval y).toLinearMap
  let L1 : restrictTotalDegree (Fin e) Ω H →ₗ[Ω] (MvPolynomial (Fin m) Ω ⧸ I) :=
    L0.comp (restrictTotalDegree (Fin e) Ω H).subtype
  have hmaps : ∀ q, L1 q ∈ M := by
    intro q
    refine Submodule.mem_map.mpr ⟨MvPolynomial.aeval y q.1, ?_, rfl⟩
    rw [mem_restrictTotalDegree]
    exact (totalDegree_aeval_le_one y hy q.1).trans ((mem_restrictTotalDegree _ _ _).mp q.2)
  let L : restrictTotalDegree (Fin e) Ω H →ₗ[Ω] M := L1.codRestrict M hmaps
  have hev : ∀ (x : Fin m → Ω) (Q : MvPolynomial (Fin e) Ω),
      eval x (MvPolynomial.aeval y Q) = eval (fun j => eval x (y j)) Q := by
    intro x Q
    have : (eval x).comp (MvPolynomial.aeval y).toRingHom = eval (fun j => eval x (y j)) := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp
      · intro j; simp
    exact congrArg (fun F => F Q) this
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro q hq
    have h1 : L1 q = 0 := by
      have := congrArg Subtype.val hq
      simpa [L] using this
    have h2 : MvPolynomial.aeval y q.1 ∈ I := by
      have : Ideal.Quotient.mk I (MvPolynomial.aeval y q.1) = 0 := h1
      exact Ideal.Quotient.eq_zero_iff_mem.mp this
    have h3 : q.1 = 0 := by
      apply hind
      intro x hx
      have := h2 x hx
      rw [MvPolynomial.aeval_eq_eval] at this
      rw [← hev]; exact this
    exact Subtype.ext h3
  have hfin : Module.Finite Ω M := inferInstance
  calc (H + e).choose e = Module.finrank Ω (restrictTotalDegree (Fin e) Ω H) :=
        (finrank_restrictTotalDegree e H).symm
    _ ≤ Module.finrank Ω M := LinearMap.finrank_le_finrank_of_injective hinj
    _ = HF Ω V H := rfl

end DenisAxSchanuel.Var
