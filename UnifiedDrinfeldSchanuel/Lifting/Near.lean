module

public import UnifiedDrinfeldSchanuel.Lifting.NearBasic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Split of L4 (`lem:near`), part 2

Continuation of `Lifting/NearBasic.lean` (split for size, declarations unchanged): from
`l45d_integral` on, including L4-2 and the assembly `exists_near`.
-/

namespace DenisAxSchanuel

open MvPolynomial Filter
open scoped TensorProduct

variable {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]
variable {M : Type*} [NontriviallyNormedField M] [IsUltrametricDist M] [CompleteSpace M]
  [IsAlgClosed M] [Algebra 𝔽 M]

/-- L4-5d helper (integrality of the image coordinates, concrete form). Route: each non-marking
coordinate `s_l` satisfies the relation `Ψl(δ, λ, s_l) = 0` of `hint`, with `T`-leading coefficient
`L_l(δ, λ)`; the `T`-leading coefficient `L_D(δ, λ)` of `Ψl` is constant `cl(δ₀)` on the `δ₀`
specialization (its values on the `λ`-line are nonzero constants: `a_D(a_D - c) = 0` on the infinite
field `M` forces `a_D` constant), so `G := ∏_l L_l(δ, λ)` is nonzero at `δ₀` for every `λ, T`,
and `s_l` is integral over `M[δ, λ][1/G]`. The marking coordinates `x_{mark i}` and the
linear forms `Λ(s)`, `Λ_*(s)` are in the image subring. Statement only; the proof is open. -/
theorem l45d_integral (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) {ν : ℕ}
    (δ₀ : Fin (S.h + 1) → M) (Λ : Fin ν → Fin (S.m - (S.h + 1)) → M)
    (Λs : Fin (S.m - (S.h + 1)) → M)
    (hint : ∀ l : Fin (S.m - (S.h + 1)), ∃ (Ψl : MvPolynomial (Fin (S.h + 1 + ν + 1)) M)
        (cl : MvPolynomial (Fin (S.h + 1)) M),
        (∀ x ∈ V, eval (Fin.append (Fin.append (fun i => x (S.mark i))
          (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l)) Ψl = 0) ∧
        l45StrongLead δ₀ Ψl cl) :
    ∃ G : MvPolynomial (Fin (S.h + 1 + ν + 1)) M,
      (∀ (lam : Fin ν → M) (T : M),
        MvPolynomial.eval (Fin.append (Fin.append δ₀ lam) (fun _ : Fin 1 => T)) G ≠ 0) ∧
      ∀ i : Fin S.m, ∃ k : ℕ,
        IsIntegral ↥(MvPolynomial.aeval (R := M) (l45d_yy S V Λ Λs)).range
        ((MvPolynomial.aeval (R := M) (l45d_yy S V Λ Λs) G) ^ k *
          Ideal.Quotient.mk (MvPolynomial.vanishingIdeal M V) (MvPolynomial.X i)) := by
  classical
  choose Ψ cl hΨ hstr using hint
  have hcov : ∀ i : Fin S.m, (∃ j, S.mark j = i) ∨ (∃ l, S.nonMarkIdx l = i) := by
    intro i
    by_cases hi : (i : ℕ) < S.h + 1
    · exact Or.inl ⟨⟨i, hi⟩, Fin.ext rfl⟩
    · refine Or.inr ⟨⟨i - (S.h + 1), ?_⟩, Fin.ext ?_⟩
      · have := i.isLt
        omega
      · simp [FrobSystem.nonMarkIdx]
        have := i.isLt
        omega
  have hyyR : ∀ k, l45d_yy S V Λ Λs k ∈ (MvPolynomial.aeval (R := M) (l45d_yy S V Λ Λs)).range :=
    fun k => ⟨MvPolynomial.X k, by simp⟩
  refine ⟨∏ l, MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd 1 (Fin.castAdd ν i))
    (cl l), ?_, ?_⟩
  · intro lam T
    rw [map_prod, Finset.prod_ne_zero_iff]
    intro l _
    obtain ⟨_, _, _, _, _, hne⟩ := hstr l
    rw [MvPolynomial.eval_rename]
    have hc : (Fin.append (Fin.append δ₀ lam) (fun _ : Fin 1 => T)) ∘
        (fun i : Fin (S.h + 1) => Fin.castAdd 1 (Fin.castAdd ν i)) = δ₀ := by
      funext i
      simp
    rw [hc]
    exact hne
  · intro i
    refine ⟨1, ?_⟩
    rw [pow_one, map_prod]
    have hG : (∏ l, MvPolynomial.aeval (R := M) (l45d_yy S V Λ Λs)
        (MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd 1 (Fin.castAdd ν i)) (cl l))) ∈
        (MvPolynomial.aeval (R := M) (l45d_yy S V Λ Λs)).range :=
      Subalgebra.prod_mem _ (fun l _ => AlgHom.mem_range_self _ _)
    rcases hcov i with ⟨j, rfl⟩ | ⟨l, rfl⟩
    · have hm : Ideal.Quotient.mk (MvPolynomial.vanishingIdeal M V) (MvPolynomial.X (S.mark j)) ∈
          (MvPolynomial.aeval (R := M) (l45d_yy S V Λ Λs)).range := by
        have e : Ideal.Quotient.mk (MvPolynomial.vanishingIdeal M V) (MvPolynomial.X (S.mark j)) =
            l45d_yy S V Λ Λs (Fin.castAdd 1 (Fin.castAdd ν j)) := by
          simp [l45d_yy, l45d_poly]
        rw [e]
        exact hyyR _
      exact l45d_isIntegral_of_mem _ (Subalgebra.mul_mem _ hG hm)
    · have hint' := l45d_nonmark_int S V δ₀ Λ Λs l (Ψ l) (cl l) (hΨ l) (hstr l)
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
      have hrest : (∏ l' ∈ Finset.univ.erase l, MvPolynomial.aeval (R := M)
          (l45d_yy S V Λ Λs) (MvPolynomial.rename (fun i : Fin (S.h + 1) =>
            Fin.castAdd 1 (Fin.castAdd ν i)) (cl l'))) ∈
          (MvPolynomial.aeval (R := M) (l45d_yy S V Λ Λs)).range :=
        Subalgebra.prod_mem _ (fun l' _ => AlgHom.mem_range_self _ _)
      have := (l45d_isIntegral_of_mem _ hrest).mul hint'
      convert this using 1
      ring

/-- L4-5c (`lem:near`, roots come from the fibre). Every root `T` of `Ψ(δ₀, λ, ·)` is
`Λ_*(s x)` for some `x` in the marked fibre with `Λ(s x) = λ`. Route: the map
`x ↦ (δ, Λ s x, Λ_* s x)` from `V` to `Z(Ψ)` is finite near `δ = δ₀` (integrality from `hint`,
leading coefficient `c(δ₀) ≠ 0`), hence closed with image `Z(Ψ)` there (lying over:
`Ideal.exists_ideal_over_maximal_of_isIntegral`). -/
theorem l45_lyingOver (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) {Δ ν : ℕ} (hdeg : Var.deg V ≤ Δ)
    (hdim : Var.dim V = (S.h + 1 + ν : ℕ)) (δ₀ : Fin (S.h + 1) → M)
    (hδ₀ : ∀ P : MvPolynomial (Fin (S.h + 1)) 𝔽, P ≠ 0 → aeval δ₀ P ≠ 0) (k : ℕ)
    (Λ : Fin ν → Fin (S.m - (S.h + 1)) → M) (hΛ : ∀ j l, InFin (𝔽 := 𝔽) k (Λ j l))
    (hfin : ∀ lam : Fin ν → M,
      ({x ∈ S.fibre V δ₀ | (fun j => ∑ l, Λ j l * S.nonMark x l) = lam}).Finite)
    (hint : ∀ l : Fin (S.m - (S.h + 1)), ∃ (Ψl : MvPolynomial (Fin (S.h + 1 + ν + 1)) M)
        (cl : MvPolynomial (Fin (S.h + 1)) M),
        (∀ x ∈ V, eval (Fin.append (Fin.append (fun i => x (S.mark i))
          (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l)) Ψl = 0) ∧
        l45StrongLead δ₀ Ψl cl)
    (Λs : Fin (S.m - (S.h + 1)) → M) (hΛs : ∀ l, InFin (𝔽 := 𝔽) k (Λs l))
    (Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) M) (hΨ : l45ImageEq S V Λ Λs Ψ)
    (c : MvPolynomial (Fin (S.h + 1)) M)
    (hlead : ∀ lam : Fin ν → M,
        let p : Polynomial M := MvPolynomial.eval₂ Polynomial.C
          (Fin.append (Fin.append (fun i => Polynomial.C (δ₀ i)) (fun j => Polynomial.C (lam j)))
            (fun _ : Fin 1 => (Polynomial.X : Polynomial M))) Ψ
        0 < p.natDegree ∧ p.leadingCoeff = eval δ₀ c) :
    ∀ lam : Fin ν → M,
      let p : Polynomial M := MvPolynomial.eval₂ Polynomial.C
          (Fin.append (Fin.append (fun i => Polynomial.C (δ₀ i)) (fun j => Polynomial.C (lam j)))
            (fun _ : Fin 1 => (Polynomial.X : Polynomial M))) Ψ
      ∀ T : M, p.eval T = 0 → ∃ x ∈ S.fibre V δ₀,
        (fun j => ∑ l, Λ j l * S.nonMark x l) = lam ∧ ∑ l, Λs l * S.nonMark x l = T := by
  intro lam
  dsimp only
  intro T hT
  obtain ⟨G, hGne, hGint⟩ := l45d_integral S V δ₀ Λ Λs hint
  have hgen : Algebra.adjoin M (Set.range (fun i : Fin S.m =>
      Ideal.Quotient.mk (MvPolynomial.vanishingIdeal M V) (MvPolynomial.X i))) = ⊤ := by
    rw [eq_top_iff]
    rintro b -
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
    induction g using MvPolynomial.induction_on with
    | C a => exact Subalgebra.algebraMap_mem _ a
    | add g h hg hh => rw [map_add]; exact add_mem hg hh
    | mul_X g i hg => rw [map_mul]; exact mul_mem hg (Algebra.subset_adjoin ⟨i, rfl⟩)
  have hker : ∀ R : MvPolynomial (Fin (S.h + 1 + ν + 1)) M,
      MvPolynomial.aeval (l45d_yy S V Λ Λs) R = 0 →
        MvPolynomial.eval (Fin.append (Fin.append δ₀ lam) (fun _ : Fin 1 => T)) R = 0 := by
    intro R hR
    have hR' : ∀ x ∈ V, MvPolynomial.eval (l45Img S Λ Λs x) R = 0 := by
      intro x hx
      have hmk : Ideal.Quotient.mk (MvPolynomial.vanishingIdeal M V)
          (MvPolynomial.aeval (l45d_poly S Λ Λs) R) = 0 := by
        rw [← l45d_aeval_mk]
        exact hR
      have hv := (MvPolynomial.mem_vanishingIdeal_iff.mp
        (Ideal.Quotient.eq_zero_iff_mem.mp hmk)) x hx
      have hv' : MvPolynomial.eval x (MvPolynomial.aeval (l45d_poly S Λ Λs) R) = 0 := hv
      rw [l45d_eval_aeval] at hv'
      have hfun : (fun k => MvPolynomial.eval x (l45d_poly S Λ Λs k)) = l45Img S Λ Λs x :=
        funext (l45d_eval_poly S Λ Λs x)
      rw [hfun] at hv'
      exact hv'
    obtain ⟨Q, hQ⟩ := hΨ.2.2 R hR'
    have hΨp : MvPolynomial.eval (Fin.append (Fin.append δ₀ lam) (fun _ : Fin 1 => T)) Ψ = 0 := by
      rw [← l45c_eval_T S δ₀ ν lam T Ψ]
      exact hT
    rw [hQ, map_mul, hΨp, zero_mul]
  obtain ⟨χ, hχ⟩ := l45d_lying_over (l45d_yy S V Λ Λs)
    (fun i : Fin S.m => Ideal.Quotient.mk (MvPolynomial.vanishingIdeal M V) (MvPolynomial.X i))
    hgen (Fin.append (Fin.append δ₀ lam) (fun _ : Fin 1 => T)) hker G (hGne lam T) hGint
  set x : Fin S.m → M := fun i => χ (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal M V)
    (MvPolynomial.X i)) with hxdef
  have hcomp : χ.comp (Ideal.Quotient.mkₐ M (MvPolynomial.vanishingIdeal M V)) =
      MvPolynomial.aeval x := MvPolynomial.algHom_ext (fun i => by simp [hxdef])
  have hkey : ∀ g : MvPolynomial (Fin S.m) M,
      χ (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal M V) g) = MvPolynomial.eval x g := by
    intro g
    have := DFunLike.congr_fun hcomp g
    exact this
  have hl : ∀ k, l45Img S Λ Λs x k = Fin.append (Fin.append δ₀ lam) (fun _ : Fin 1 => T) k := by
    intro k
    rw [← l45d_eval_poly S Λ Λs x k, ← hkey]
    exact hχ k
  have hxV : x ∈ V := by
    obtain ⟨I0, hI0⟩ := hV.1
    rw [hI0, MvPolynomial.mem_zeroLocus_iff]
    intro p hp
    have hmapV : MvPolynomial.map (algebraMap 𝔽 M) p ∈ MvPolynomial.vanishingIdeal M V := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro y hy
      rw [hI0, MvPolynomial.mem_zeroLocus_iff] at hy
      rw [l45d_aeval_map]
      exact hy p hp
    have h0 : χ (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal M V)
        (MvPolynomial.map (algebraMap 𝔽 M) p)) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmapV, map_zero]
    rw [hkey] at h0
    have h1 : MvPolynomial.aeval x (MvPolynomial.map (algebraMap 𝔽 M) p) = 0 := h0
    rw [l45d_aeval_map] at h1
    exact h1
  refine ⟨x, ⟨hxV, fun i => ?_⟩, ?_, ?_⟩
  · have h1 := hl (Fin.castAdd 1 (Fin.castAdd ν i))
    simpa [l45Img, Fin.append_left] using h1
  · funext j
    have h2 := hl (Fin.castAdd 1 (Fin.natAdd (S.h + 1) j))
    simpa [l45Img, Fin.append_left, Fin.append_right] using h2
  · have h3 := hl (Fin.natAdd (S.h + 1 + ν) 0)
    simpa [l45Img, Fin.append_right] using h3

/-- L4-5. Hypersurface equation. With `Λ` as in L4-2 and any linear form `Λ_*` over `𝔽_{Q^k}`,
there is `Ψ(δ, λ, T)` with coefficients in `𝔽_{Q^k}`, total degree `≤ Δ`, vanishing on the
image of `V` under `(δ, Λ∘s, Λ_*∘s)`, whose leading coefficient in `T` is `c(δ)` for a nonzero
polynomial `c` over `𝔽_{Q^k}` (so `|c(δ₀)| ≥ 1` at a marking, A2b), and such that for `δ = δ₀` every root `T` of `Ψ(δ₀, λ, ·)` is `Λ_*(s x)` for some
`x ∈ V_{δ₀}` with `Λ(s x) = λ`; moreover `Ψ(δ₀, λ, ·)` has positive degree in `T`. Variables:
`Fin (h+1)` (δ), then `Fin ν` (λ), then the last one (`T`). -/
theorem exists_hypersurface_eq (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) {Δ ν : ℕ} (hdeg : Var.deg V ≤ Δ)
    (hdim : Var.dim V = (S.h + 1 + ν : ℕ)) (δ₀ : Fin (S.h + 1) → M)
    (hδ₀ : ∀ P : MvPolynomial (Fin (S.h + 1)) 𝔽, P ≠ 0 → aeval δ₀ P ≠ 0) (k : ℕ)
    (Λ : Fin ν → Fin (S.m - (S.h + 1)) → M) (hΛ : ∀ j l, InFin (𝔽 := 𝔽) k (Λ j l))
    (hfin : ∀ lam : Fin ν → M,
      ({x ∈ S.fibre V δ₀ | (fun j => ∑ l, Λ j l * S.nonMark x l) = lam}).Finite)
    (hint : ∀ l : Fin (S.m - (S.h + 1)), ∃ (Ψl : MvPolynomial (Fin (S.h + 1 + ν + 1)) M)
        (cl : MvPolynomial (Fin (S.h + 1)) M),
        (∀ x ∈ V, eval (Fin.append (Fin.append (fun i => x (S.mark i))
          (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l)) Ψl = 0) ∧
        l45StrongLead δ₀ Ψl cl)
    (Λs : Fin (S.m - (S.h + 1)) → M) (hΛs : ∀ l, InFin (𝔽 := 𝔽) k (Λs l)) :
    ∃ (Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) M) (c : MvPolynomial (Fin (S.h + 1)) M),
      (∀ μ, InFin (𝔽 := 𝔽) k (Ψ.coeff μ)) ∧ Ψ.totalDegree ≤ Δ ∧
      c ≠ 0 ∧ (∀ μ, InFin (𝔽 := 𝔽) k (c.coeff μ)) ∧
      (∀ x ∈ V, eval (Fin.append (Fin.append (fun i => x (S.mark i))
          (fun j => ∑ l, Λ j l * S.nonMark x l)) (fun _ => ∑ l, Λs l * S.nonMark x l)) Ψ = 0) ∧
      ∀ lam : Fin ν → M,
        let p : Polynomial M := MvPolynomial.eval₂ Polynomial.C
          (Fin.append (Fin.append (fun i => Polynomial.C (δ₀ i)) (fun j => Polynomial.C (lam j)))
            (fun _ : Fin 1 => (Polynomial.X : Polynomial M))) Ψ
        0 < p.natDegree ∧ p.leadingCoeff = eval δ₀ c ∧
        ∀ T : M, p.eval T = 0 → ∃ x ∈ S.fibre V δ₀,
          (fun j => ∑ l, Λ j l * S.nonMark x l) = lam ∧ ∑ l, Λs l * S.nonMark x l = T := by
  obtain ⟨Ψ, hΨfin, hΨdeg, hΨ⟩ :=
    l45_hypersurface S hV hdom hdeg hdim δ₀ hδ₀ k Λ hΛ hfin hint Λs hΛs
  obtain ⟨c, hcne, hcfin, hlead⟩ :=
    l45_leadingCoeff S hV hdom hdeg hdim δ₀ hδ₀ k Λ hΛ hfin hint Λs hΛs Ψ hΨfin hΨ
  have hroot := l45_lyingOver S hV hdom hdeg hdim δ₀ hδ₀ k Λ hΛ hfin hint Λs hΛs Ψ hΨ c hlead
  refine ⟨Ψ, c, hΨfin, hΨdeg, hcne, hcfin, hΨ.2.1, ?_⟩
  intro lam
  exact ⟨(hlead lam).1, (hlead lam).2, hroot lam⟩

/-- L4-2c Noether-position predicate (split of `l42c_noether`; restated 2026-12-23). For a fixed
`Λ` and marking `δ₀`, every non-marking coordinate `s_l` satisfies on `V` a relation `Ψl` over
`M[δ, λ]` whose `T`-leading part is `cl(δ) T^d`, with `cl ≠ 0` and `cl(δ₀) ≠ 0`, and whose
remaining terms have `T`-degree `< d`. The coefficients of `cl` are evaluations at `Λ` of
polynomials over `𝔽` in the entries of `Λ`; in particular they lie in `𝔽_{Q^k}` when the entries
of `Λ` do. (The earlier version asked for `cl` with coefficients in `𝔽`; that is false for
general `Λ ∈ M^{ν×s}`, e.g. for `V = {δ s₁² + s₁ s₂ + 1 = 0}` and `Λ = (θ, 1)` the kernel of
`M[δ,λ,T] → M[V]` is generated by `(δ - θ) T² + λ T + 1`.) -/
def l42c_NP (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) (ν : ℕ)
    (δ₀ : Fin (S.h + 1) → M)
    (Λ : Fin ν → Fin (S.m - (S.h + 1)) → M) : Prop :=
  ∀ l : Fin (S.m - (S.h + 1)), ∃ (Ψl : MvPolynomial (Fin (S.h + 1 + ν + 1)) M)
    (cl : MvPolynomial (Fin (S.h + 1)) M),
    cl ≠ 0 ∧ MvPolynomial.eval δ₀ cl ≠ 0 ∧
    (∀ μ : Fin (S.h + 1) →₀ ℕ, ∃ P : MvPolynomial (Fin ν × Fin (S.m - (S.h + 1))) 𝔽,
      cl.coeff μ = MvPolynomial.eval (fun il => Λ il.1 il.2) (P.map (algebraMap 𝔽 M))) ∧
    (∀ x ∈ V, eval (Fin.append (Fin.append (fun i => x (S.mark i))
      (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l)) Ψl = 0) ∧
    ∃ (d : ℕ) (R : MvPolynomial (Fin (S.h + 1 + ν + 1)) M), 0 < d ∧
      Ψl = MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd 1 (Fin.castAdd ν i))
        cl * MvPolynomial.X (Fin.last (S.h + 1 + ν)) ^ d + R ∧
      (∀ μ ∈ R.support, μ (Fin.last (S.h + 1 + ν)) < d)

/-- Relaxed degree bound for the bad-locus polynomial `B` of `l42c_noether_chow` (owner-approved
2026-12-23, message 2066): `(max 1 Δ * (m + 1)) ^ c`, where `c` depends only on the system `S`.
The exponent `c` is always taken to satisfy `1 ≤ c`, so the bound is at least `max 1 Δ`. -/
def l42cBound (S : FrobSystem 𝔽) (Δ c : ℕ) : ℕ :=
  (max 1 Δ * (S.m + 1)) ^ c

/-- The relaxed bound dominates `Δ` whenever the exponent is positive. -/
private lemma le_l42cBound (S : FrobSystem 𝔽) {Δ c : ℕ} (hc : 1 ≤ c) :
    Δ ≤ l42cBound S Δ c := by
  unfold l42cBound
  have hbase1 : 1 ≤ max 1 Δ * (S.m + 1) := by
    have h1 : 1 ≤ max 1 Δ := le_max_left _ _
    have h2 : 1 ≤ S.m + 1 := Nat.succ_pos S.m
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hΔ : Δ ≤ max 1 Δ * (S.m + 1) := by
    calc Δ ≤ max 1 Δ := le_max_right _ _
      _ = max 1 Δ * 1 := (mul_one _).symm
      _ ≤ max 1 Δ * (S.m + 1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le _))
  calc Δ ≤ max 1 Δ * (S.m + 1) := hΔ
    _ = (max 1 Δ * (S.m + 1)) ^ 1 := (pow_one _).symm
    _ ≤ (max 1 Δ * (S.m + 1)) ^ c := Nat.pow_le_pow_right hbase1 hc

/-- Evaluation of a polynomial in the generic matrix entries over `𝔽` at a matrix `Λ` over `M`. -/
noncomputable def l42cEv {ν : ℕ} {s : ℕ} (Λ : Fin ν → Fin s → M) :
    MvPolynomial (Fin ν × Fin s) 𝔽 →+* M :=
  MvPolynomial.eval₂Hom (algebraMap 𝔽 M) (fun il => Λ il.1 il.2)

/-- Polynomial ring of the generic matrix entries `Λ_{j,l}` over `𝔽`. -/
abbrev L42Lam (S : FrobSystem 𝔽) (ν : ℕ) : Type _ :=
  MvPolynomial (Fin ν × Fin (S.m - (S.h + 1))) 𝔽

/-- L4-2c: the shape-and-vanishing predicate of a universal Noether relation (no degree bound):
`Ψ` over `𝔽[Λ][δ, λ, T]` has `T`-leading part `cl(δ) T^d` with `cl ≠ 0`, lower terms of `T`-degree
`< d`, and vanishes on `V` after evaluating `Λ` at every matrix over `M`. -/
def l42cRel (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) (ν : ℕ)
    (l : Fin (S.m - (S.h + 1)))
    (Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν))
    (cl : MvPolynomial (Fin (S.h + 1)) (L42Lam S ν)) : Prop :=
  cl ≠ 0 ∧
    (∃ (d : ℕ) (R : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν)), 0 < d ∧
      Ψ = MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd 1 (Fin.castAdd ν i))
        cl * MvPolynomial.X (Fin.last (S.h + 1 + ν)) ^ d + R ∧
      (∀ μ ∈ R.support, μ (Fin.last (S.h + 1 + ν)) < d)) ∧
    ∀ Λ : Fin ν → Fin (S.m - (S.h + 1)) → M, ∀ x ∈ V,
      eval (Fin.append (Fin.append (fun i => x (S.mark i))
        (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l))
        (MvPolynomial.map (l42cEv Λ) Ψ) = 0

/-- L4-2c helper A0: the vanishing predicate of `l42cRel` (membership in the ideal `𝔞` of universal
relations among `(δ, λ, T = s_l)` on `V`, polynomial in the generic matrix `Λ` over `𝔽`). -/
def l42cKer (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) (ν : ℕ)
    (l : Fin (S.m - (S.h + 1)))
    (Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν)) : Prop :=
  ∀ Λ : Fin ν → Fin (S.m - (S.h + 1)) → M, ∀ x ∈ V,
    eval (Fin.append (Fin.append (fun i => x (S.mark i))
      (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l))
      (MvPolynomial.map (l42cEv Λ) Ψ) = 0


/-- Column index of the `(δ, λ, T)`-monomials in helper B: exponent vectors with entries `≤ B`. -/
abbrev L42Col (S : FrobSystem 𝔽) (ν B : ℕ) : Type _ :=
  Fin (S.h + 1 + ν + 1) → Fin (B + 1)

/-- The monomial of `(δ, λ, T)` with exponent vector `f`. -/
noncomputable def l42cMon {n B : ℕ} (f : Fin n → Fin (B + 1)) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (f i : ℕ))

/-- The `δ`-exponent part of a column (exponents of the marking variables). -/
noncomputable def l42cDelta (S : FrobSystem 𝔽) (ν B : ℕ) (f : L42Col S ν B) :
    Fin (S.h + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun k => (f (Fin.castAdd 1 (Fin.castAdd ν k)) : ℕ))

/-- The `λ`-exponents of a column all vanish. -/
private def l42cLamFree (S : FrobSystem 𝔽) (ν B : ℕ) (f : L42Col S ν B) : Prop :=
  ∀ j : Fin ν, (f (Fin.castAdd 1 (Fin.natAdd (S.h + 1) j)) : ℕ) = 0

/-- Admissible columns for the `T`-degree `d`: total degree `≤ B`, and either the `T`-exponent is
`< d`, or it equals `d` and the column is `λ`-free (the shape of `rename cl * T^d + R`). -/
private def l42cAllowed (S : FrobSystem 𝔽) (ν B d : ℕ) (f : L42Col S ν B) : Prop :=
  (∑ i, (f i : ℕ)) ≤ B ∧
    ((f (Fin.last (S.h + 1 + ν)) : ℕ) < d ∨
      ((f (Fin.last (S.h + 1 + ν)) : ℕ) = d ∧ l42cLamFree S ν B f))

/-- L4-2c helper B0 (dimension count). From `dim V = h+1+ν` and the ambient dimension `m`:
`h + 1 + ν ≤ m`. -/
private lemma l42c_nu_le (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    {ν : ℕ} (hdim : Var.dim V = (S.h + 1 + ν : ℕ)) :
    S.h + 1 + ν ≤ S.m := by
  have hdimR : ringKrullDim (MvPolynomial (Fin S.m) M) = (S.m : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite (R := M) (ι := Fin S.m),
      ringKrullDim_eq_zero_of_field M]
    simp
  have hle : Var.dim V ≤ (S.m : WithBot ℕ∞) := by
    unfold Var.dim
    exact (ringKrullDim_quotient_le _).trans hdimR.le
  rw [hdim] at hle
  exact_mod_cast hle

/-- L4-2c helper B1 (row count). The Hilbert function bound `HF_V(B) ≤ 2^m (max 1 Δ)^m (B+1)^{h+1+ν}`
from `Var.HF_le`. -/
private lemma l42c_HF_bound (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    (hV : Var.IsIrredOver 𝔽 M V) (Δ ν : ℕ) (hdeg : Var.deg V ≤ Δ)
    (hdim : Var.dim V = (S.h + 1 + ν : ℕ)) (B : ℕ) :
    Var.HF 𝔽 V B ≤ 2 ^ S.m * (max 1 Δ) ^ S.m * (B + 1) ^ (S.h + 1 + ν) := by
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ, Var.deg V = δ :=
    ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.coe_ne_top Δ) hdeg) |>.imp
      fun _ h => h.symm
  have hδΔ : δ ≤ Δ := by
    have := hdeg
    rw [hδ] at this
    exact_mod_cast this
  refine (Var.HF_le (F := 𝔽) hV.1 hV.2.1 hdim hδ B).trans ?_
  have : max 1 δ ≤ max 1 Δ := max_le_max le_rfl hδΔ
  gcongr

/-- L4-2c helper B2 (numerics). `r · B` with `r ≤ 2^m (max 1 Δ)^m (B+1)^{h+1+ν}` and
`h+1+ν ≤ m` is below `(max 1 Δ (B+1)(m+1))^{3m+1}`. -/
private lemma l42c_arith (S : FrobSystem 𝔽) (Δ ν B : ℕ) (hν : S.h + 1 + ν ≤ S.m) :
    2 ^ S.m * (max 1 Δ) ^ S.m * (B + 1) ^ (S.h + 1 + ν) * B ≤
      (max 1 Δ * (B + 1) * (S.m + 1)) ^ (3 * S.m + 1) := by
  set D := max 1 Δ
  set X := D * (B + 1) * (S.m + 1) with hX
  have hD1 : 1 ≤ D := le_max_left _ _
  have hDX : D ≤ X := by
    rw [hX, mul_assoc]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hBX : B + 1 ≤ X := by
    rw [hX, mul_comm D, mul_assoc]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hmX : S.m + 1 ≤ X := by
    rw [hX]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hX1 : 1 ≤ X := le_trans (by omega) hmX
  have h2 : 2 ^ S.m ≤ X ^ S.m :=
    Nat.pow_le_pow_left (le_trans (by have := S.hm; omega) hmX) _
  have h3 : D ^ S.m ≤ X ^ S.m := Nat.pow_le_pow_left hDX _
  have h4 : (B + 1) ^ (S.h + 1 + ν) ≤ X ^ S.m :=
    (Nat.pow_le_pow_left hBX _).trans (Nat.pow_le_pow_right hX1 hν)
  have h5 : B ≤ X := by omega
  calc 2 ^ S.m * D ^ S.m * (B + 1) ^ (S.h + 1 + ν) * B
      ≤ X ^ S.m * X ^ S.m * X ^ S.m * X := by gcongr
    _ = X ^ (3 * S.m + 1) := by ring

section l42cLinAlg

open Matrix

/-- Columns outside `S0` replaced by zero. -/
private noncomputable def l42cZeroCols {R : Type*} [Zero R] {r c : ℕ} (A : Matrix (Fin r) (Fin c) R)
    (S0 : Finset (Fin c)) : Matrix (Fin r) (Fin c) R :=
  fun i l => if l ∈ S0 then A i l else 0

private lemma l42c_cramer_core {F : Type*} [Field F] {n r c ρ d : ℕ}
    (A : Matrix (Fin r) (Fin c) (MvPolynomial (Fin n) F)) (hd : ∀ i j, (A i j).totalDegree ≤ d)
    (S0 : Finset (Fin c)) (R0 : Fin ρ ↪ Fin r) (C0 : Fin ρ ↪ Fin c) (hC0 : ∀ q, C0 q ∈ S0)
    (hΔ : (A.submatrix R0 C0).det ≠ 0)
    (hrk : ((l42cZeroCols A S0).map
      (algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F)))).rank ≤ ρ)
    (j : Fin c) (hjS : j ∈ S0) (hj : j ∉ Set.range C0) :
    ∃ v : Fin c → MvPolynomial (Fin n) F, A *ᵥ v = 0 ∧ (∀ k, k ∉ S0 → v k = 0) ∧ v j ≠ 0 ∧
      ∀ k, (v k).totalDegree ≤ ρ * d := by
  classical
  set φ := algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F))
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  set Ab := l42cZeroCols A S0 with hAb
  have hdb : ∀ i l, (Ab i l).totalDegree ≤ d := by
    intro i l
    simp only [hAb, l42cZeroCols]
    split_ifs
    · exact hd i l
    · simp
  have hsub : Ab.submatrix R0 C0 = A.submatrix R0 C0 := by
    ext x y
    simp [hAb, l42cZeroCols, hC0 y]
  have hrank : ∀ (R1 : Fin (ρ + 1) ↪ Fin r) (C1 : Fin (ρ + 1) ↪ Fin c),
      (Ab.submatrix R1 C1).det = 0 := by
    intro R1 C1
    by_contra hne
    have hne' : ((Ab.map φ).submatrix R1 C1).det ≠ 0 := by
      have : ((Ab.map φ).submatrix R1 C1) = (Ab.submatrix R1 C1).map φ := rfl
      have hdm : ((Ab.submatrix R1 C1).map φ).det = φ (Ab.submatrix R1 C1).det := by
        simpa using (RingHom.map_det φ (Ab.submatrix R1 C1)).symm
      rw [this, hdm]
      exact fun h => hne (hφ (by rw [h, map_zero]))
    have hunit : IsUnit ((Ab.map φ).submatrix R1 C1) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hne')
    have h1 := Matrix.rank_of_isUnit _ hunit
    have h2 := Matrix.rank_submatrix_le (Ab.map φ) R1 C1
    simp only [Fintype.card_fin] at h1
    omega
  obtain ⟨v, hAv, hvj, hvout, hvdeg⟩ :=
    Var.exists_cramer_kernel Ab hdb R0 C0 (by rwa [hsub]) hrank j hj
  have hsupp : ∀ k, k ∉ S0 → v k = 0 := by
    intro k hk
    refine hvout k ?_ ?_
    · rintro ⟨q, rfl⟩
      exact hk (hC0 q)
    · rintro rfl
      exact hk hjS
  refine ⟨v, ?_, hsupp, by rw [hvj, hsub]; exact hΔ, hvdeg⟩
  rw [← hAv]
  funext i
  simp only [Matrix.mulVec, dotProduct, hAb, l42cZeroCols]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : l ∈ S0
  · simp [hl]
  · simp [hl, hsupp l hl]

/-- A nonzero minor of `A.map φ` uses only columns where `A` is not identically zero. -/
private lemma l42c_minor_cols {R K : Type*} [CommRing R] [Field K] (φ : R →+* K) {r c ρ : ℕ}
    (A : Matrix (Fin r) (Fin c) R) (S0 : Finset (Fin c))
    (R0 : Fin ρ ↪ Fin r) (C0 : Fin ρ ↪ Fin c)
    (hΔ : ((l42cZeroCols A S0).map φ |>.submatrix R0 C0).det ≠ 0) (q : Fin ρ) : C0 q ∈ S0 := by
  by_contra hq
  apply hΔ
  refine Matrix.det_eq_zero_of_column_eq_zero q fun i => ?_
  simp [l42cZeroCols, hq]

/-- Variant (a) of the Cramer reduction: a kernel vector supported on `S0` with nonzero entry
`j` can be replaced by one with entries of degree `≤ r * d`. -/
private lemma l42c_cramer_of_ker {F : Type*} [Field F] {n r c d : ℕ}
    (A : Matrix (Fin r) (Fin c) (MvPolynomial (Fin n) F)) (hd : ∀ i j, (A i j).totalDegree ≤ d)
    (S0 : Finset (Fin c)) (v0 : Fin c → MvPolynomial (Fin n) F) (hv0 : A *ᵥ v0 = 0)
    (hsupp : ∀ k, k ∉ S0 → v0 k = 0) (j : Fin c) (hjS : j ∈ S0) (hvj : v0 j ≠ 0) :
    ∃ v : Fin c → MvPolynomial (Fin n) F, A *ᵥ v = 0 ∧ (∀ k, k ∉ S0 → v k = 0) ∧ v j ≠ 0 ∧
      ∀ k, (v k).totalDegree ≤ r * d := by
  classical
  set φ := algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F))
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  set S1 := S0.erase j
  obtain ⟨Az, hAz⟩ : ∃ Az, Az = (l42cZeroCols A S1).map φ := ⟨_, rfl⟩
  obtain ⟨R0, C0, hdet, -⟩ := Var.exists_nonzero_maximal_minor Az
  have hC1 : ∀ q, C0 q ∈ S1 := l42c_minor_cols φ A S1 R0 C0 (hAz ▸ hdet)
  have hsubK : Az.submatrix R0 C0 = (A.submatrix R0 C0).map φ := by
    ext x y
    simp [hAz, l42cZeroCols, hC1 y]
  have hΔ : (A.submatrix R0 C0).det ≠ 0 := by
    intro h0
    apply hdet
    rw [hsubK]
    have hdm : ((A.submatrix R0 C0).map φ).det = φ (A.submatrix R0 C0).det := by
      simpa using (RingHom.map_det φ (A.submatrix R0 C0)).symm
    rw [hdm, h0, map_zero]
  have hj : j ∉ Set.range C0 := by
    rintro ⟨q, hq⟩
    have := hC1 q
    rw [hq] at this
    simp [S1] at this
  -- column `j` lies in the span of the columns of `Az`
  obtain ⟨Ab, hAb⟩ : ∃ Ab, Ab = (l42cZeroCols A S0).map φ := ⟨_, rfl⟩
  set w : Fin c → FractionRing (MvPolynomial (Fin n) F) := fun l => -((φ (v0 j))⁻¹ * φ (v0 l))
  have hφvj : φ (v0 j) ≠ 0 := fun h => hvj (hφ (by rw [h, map_zero]))
  have hw : ∀ i, (Az *ᵥ w) i = φ (A i j) := by
    intro i
    have h0 : ∑ l, A i l * v0 l = 0 := by
      have := congrFun hv0 i
      simpa [Matrix.mulVec, dotProduct] using this
    have h0' : ∑ l, φ (A i l) * φ (v0 l) = 0 := by
      have := congrArg φ h0
      simpa [map_sum, map_mul] using this
    have hsplit : ∑ l, Az i l * φ (v0 l) = ∑ l, φ (A i l) * φ (v0 l) - φ (A i j) * φ (v0 j) := by
      refine eq_sub_of_add_eq ?_
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
        ← Finset.sum_erase_add (Finset.univ : Finset (Fin c)) (fun l => φ (A i l) * φ (v0 l))
          (Finset.mem_univ j)]
      have hAzj : Az i j = 0 := by simp [hAz, l42cZeroCols, S1]
      rw [hAzj, zero_mul, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun l hl => ?_
      have hlj : l ≠ j := Finset.ne_of_mem_erase hl
      by_cases hlS : l ∈ S0
      · simp [hAz, l42cZeroCols, S1, hlj, hlS]
      · simp [hAz, l42cZeroCols, S1, hlS, hsupp l hlS]
    simp only [Matrix.mulVec, dotProduct, w]
    have : ∑ l, Az i l * -((φ (v0 j))⁻¹ * φ (v0 l)) =
        -((φ (v0 j))⁻¹ * ∑ l, Az i l * φ (v0 l)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [this, hsplit, h0']
    field_simp
    ring
  have key : ∀ u i, (Ab *ᵥ u) i = (Az *ᵥ u) i + u j * φ (A i j) := by
    intro u i
    simp only [hAb, hAz, Matrix.mulVec, dotProduct, Matrix.map_apply, l42cZeroCols]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
      ← Finset.sum_erase_add (Finset.univ : Finset (Fin c)) _ (Finset.mem_univ j)]
    have hrest : ∑ x ∈ Finset.univ.erase j, φ (if x ∈ S0 then A i x else 0) * u x =
        ∑ x ∈ Finset.univ.erase j, φ (if x ∈ S1 then A i x else 0) * u x := by
      refine Finset.sum_congr rfl fun l hl => ?_
      have hlj : l ≠ j := Finset.ne_of_mem_erase hl
      simp [S1, hlj]
    rw [hrest]
    simp [S1, hjS]
    ring
  have hrk : Ab.rank ≤ Az.rank := by
    rw [Matrix.rank, Matrix.rank]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨u, rfl⟩
    refine ⟨u + u j • w, ?_⟩
    funext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, hw, smul_eq_mul, key]
  obtain ⟨v, hAv, hvS, hvj', hvdeg⟩ :=
    l42c_cramer_core A hd S0 R0 C0 (fun q => Finset.mem_of_mem_erase (hC1 q)) hΔ
      (by rw [← hAb]; exact hrk.trans (le_of_eq rfl)) j hjS hj
  refine ⟨v, hAv, hvS, hvj', fun k => (hvdeg k).trans ?_⟩
  exact Nat.mul_le_mul_right _ (Matrix.rank_le_height Az)

/-- Variant (b) (pigeonhole): more admissible columns than rows give a nonzero kernel vector with
entries of degree `≤ r * d`. -/
private lemma l42c_cramer_of_card {F : Type*} [Field F] {n r c d : ℕ}
    (A : Matrix (Fin r) (Fin c) (MvPolynomial (Fin n) F)) (hd : ∀ i j, (A i j).totalDegree ≤ d)
    (S0 : Finset (Fin c)) (hcard : r < S0.card) :
    ∃ v : Fin c → MvPolynomial (Fin n) F, A *ᵥ v = 0 ∧ (∀ k, k ∉ S0 → v k = 0) ∧ v ≠ 0 ∧
      ∀ k, (v k).totalDegree ≤ r * d := by
  classical
  set φ := algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F))
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  set Ab := (l42cZeroCols A S0).map φ with hAb
  obtain ⟨R0, C0, hdet, -⟩ := Var.exists_nonzero_maximal_minor Ab
  have hC0 : ∀ q, C0 q ∈ S0 := l42c_minor_cols φ A S0 R0 C0 hdet
  have hsubK : Ab.submatrix R0 C0 = (A.submatrix R0 C0).map φ := by
    ext x y
    simp [hAb, l42cZeroCols, hC0 y]
  have hΔ : (A.submatrix R0 C0).det ≠ 0 := by
    intro h0
    apply hdet
    rw [hsubK]
    have hdm : ((A.submatrix R0 C0).map φ).det = φ (A.submatrix R0 C0).det := by
      simpa using (RingHom.map_det φ (A.submatrix R0 C0)).symm
    rw [hdm, h0, map_zero]
  have hρ : Ab.rank ≤ r := Matrix.rank_le_height Ab
  obtain ⟨j, hjS, hj⟩ : ∃ j ∈ S0, j ∉ Set.range C0 := by
    by_contra hcon
    push Not at hcon
    have hsub : S0 ⊆ Finset.univ.map C0 := by
      intro k hk
      obtain ⟨q, rfl⟩ := hcon k hk
      simp
    have := Finset.card_le_card hsub
    simp at this
    omega
  obtain ⟨v, hAv, hvS, hvj', hvdeg⟩ := l42c_cramer_core A hd S0 R0 C0 hC0 hΔ le_rfl j hjS hj
  refine ⟨v, hAv, hvS, fun h => hvj' (by rw [h]; rfl), fun k => (hvdeg k).trans ?_⟩
  exact Nat.mul_le_mul_right _ hρ

/-- Transport of the Cramer reductions to arbitrary finite column and variable types: given
`A` over `F[τ]` with entries of degree `≤ d` and a column set `S0`, either (a) a kernel vector
supported on `S0` with nonzero entry `j`, or (b) `r < #S0`, yields a kernel vector supported on
`S0`, nonzero (at `j` in case (a)), with entries of degree `≤ r * d`. -/
private lemma l42c_linalg_gen {F : Type*} [Field F] {τ σ : Type*} [Fintype τ] [Fintype σ] [DecidableEq σ]
    {r d : ℕ} (A : Matrix (Fin r) σ (MvPolynomial τ F)) (hd : ∀ i f, (A i f).totalDegree ≤ d)
    (S0 : Finset σ) (j : σ) (hjS : j ∈ S0)
    (hyp : (∃ v0 : σ → MvPolynomial τ F, A *ᵥ v0 = 0 ∧ (∀ k, k ∉ S0 → v0 k = 0) ∧ v0 j ≠ 0) ∨
      r < S0.card) :
    ∃ v : σ → MvPolynomial τ F, A *ᵥ v = 0 ∧ (∀ k, k ∉ S0 → v k = 0) ∧ v ≠ 0 ∧
      ((∃ v0 : σ → MvPolynomial τ F, A *ᵥ v0 = 0 ∧ (∀ k, k ∉ S0 → v0 k = 0) ∧ v0 j ≠ 0) →
        v j ≠ 0) ∧ ∀ k, (v k).totalDegree ≤ r * d := by
  classical
  set eσ := Fintype.equivFin σ
  set eτ := Fintype.equivFin τ
  set ψ := MvPolynomial.renameEquiv F eτ
  set A' : Matrix (Fin r) (Fin (Fintype.card σ)) (MvPolynomial (Fin (Fintype.card τ)) F) :=
    Matrix.of fun i k => ψ (A i (eσ.symm k)) with hA'
  have hd' : ∀ i k, (A' i k).totalDegree ≤ d := by
    intro i k
    simp only [hA', Matrix.of_apply, ψ, MvPolynomial.renameEquiv_apply]
    exact (MvPolynomial.totalDegree_rename_le _ _).trans (hd _ _)
  set S0' := S0.map eσ.toEmbedding
  have hmem : ∀ k, k ∈ S0' ↔ eσ.symm k ∈ S0 := by
    intro k
    simp [S0']
  -- transport back
  have back : ∀ v' : Fin (Fintype.card σ) → MvPolynomial (Fin (Fintype.card τ)) F,
      A' *ᵥ v' = 0 → A *ᵥ (fun f => ψ.symm (v' (eσ f))) = 0 := by
    intro v' hv'
    funext i
    have h := congrArg ψ.symm (congrFun hv' i)
    simp only [Matrix.mulVec, dotProduct, hA', Matrix.of_apply, map_sum, map_mul,
      AlgEquiv.symm_apply_apply, Pi.zero_apply, map_zero] at h ⊢
    rw [← h]
    exact (Equiv.sum_comp eσ.symm _).symm.trans (by simp)
  have hdegback : ∀ p, (ψ.symm p).totalDegree = p.totalDegree := by
    intro p
    simp only [ψ, MvPolynomial.renameEquiv_symm, MvPolynomial.renameEquiv_apply]
    exact MvPolynomial.totalDegree_renameEquiv _ _
  by_cases ha : ∃ v0 : σ → MvPolynomial τ F, A *ᵥ v0 = 0 ∧ (∀ k, k ∉ S0 → v0 k = 0) ∧ v0 j ≠ 0
  · obtain ⟨v0, hv0, hsupp, hvj⟩ := ha
    obtain ⟨v', hAv', hvS', hvj', hvdeg'⟩ :=
      l42c_cramer_of_ker A' hd' S0' (fun k => ψ (v0 (eσ.symm k))) (by
        funext i
        have h := congrArg ψ (congrFun hv0 i)
        simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Pi.zero_apply, map_zero] at h
        simp only [Matrix.mulVec, dotProduct, hA', Matrix.of_apply, Pi.zero_apply]
        rw [← h]
        exact (Equiv.sum_comp eσ.symm (fun f => ψ (A i f) * ψ (v0 f)))) (fun k hk => by
          rw [hsupp _ ((hmem k).not.mp hk), map_zero]) (eσ j) (by simp [hmem, hjS])
        (by simpa using hvj)
    refine ⟨fun f => ψ.symm (v' (eσ f)), back v' hAv', fun k hk => ?_, ?_, fun _ => ?_,
      fun k => by rw [hdegback]; exact hvdeg' _⟩
    · show ψ.symm (v' (eσ k)) = 0
      rw [hvS' _ (by simpa [hmem] using hk), map_zero]
    · intro h
      exact hvj' (by simpa using congrFun h j)
    · simpa using hvj'
  · have hcard : r < S0.card := hyp.resolve_left ha
    obtain ⟨v', hAv', hvS', hvne', hvdeg'⟩ :=
      l42c_cramer_of_card A' hd' S0' (by simpa [S0'] using hcard)
    refine ⟨fun f => ψ.symm (v' (eσ f)), back v' hAv', fun k hk => ?_, ?_, fun h => (ha h).elim,
      fun k => by rw [hdegback]; exact hvdeg' _⟩
    · show ψ.symm (v' (eσ k)) = 0
      rw [hvS' _ (by simpa [hmem] using hk), map_zero]
    · intro h
      apply hvne'
      funext k
      have := congrFun h (eσ.symm k)
      simpa using this

end l42cLinAlg

/-- L4-2c helper B3 (Cramer on a column subset, pure linear algebra over a polynomial ring over a
field). If `v0` is a kernel vector of `A` supported on `S0` with `v0 j ≠ 0`, `j ∈ S0`, then there is
a kernel vector `v` supported on `S0` with `v j ≠ 0` and entries of total degree `≤ r · B`. Proof:
`exists_nonzero_maximal_minor` over the fraction field of the polynomial ring to pick a maximal
minor on `S0 \ {j}` (column `j` is dependent on it), then `exists_cramer_kernel` (Hermann.lean),
after clearing to the polynomial ring. Sorried; statement-first. -/
private lemma l42c_linalg {F : Type*} [Field F] {τ : Type*} [Fintype τ] {r B : ℕ} {σ : Type*}
    [Fintype σ] [DecidableEq σ]
    (A : Matrix (Fin r) σ (MvPolynomial τ F)) (hA : ∀ i f, (A i f).totalDegree ≤ B)
    (S0 : Finset σ) (v0 : σ → MvPolynomial τ F) (hv0 : A.mulVec v0 = 0)
    (hsupp : ∀ f, f ∉ S0 → v0 f = 0) (j : σ) (hj : j ∈ S0) (hvj : v0 j ≠ 0) :
    ∃ v : σ → MvPolynomial τ F, A.mulVec v = 0 ∧ (∀ f, f ∉ S0 → v f = 0) ∧ v j ≠ 0 ∧
      ∀ f, (v f).totalDegree ≤ r * B := by
  obtain ⟨v, hAv, hvS, -, hvj', hvdeg⟩ :=
    l42c_linalg_gen A hA S0 j hj (Or.inl ⟨v0, hv0, hsupp, hvj⟩)
  exact ⟨v, hAv, hvS, hvj' ⟨v0, hv0, hsupp, hvj⟩, hvdeg⟩

private lemma l42cMon_apply {n B : ℕ} (f : Fin n → Fin (B + 1)) (i : Fin n) :
    l42cMon f i = (f i : ℕ) := by
  simp [l42cMon]

private lemma l42c_finsupp_sum_eq {n : ℕ} (μ : Fin n →₀ ℕ) :
    (μ.sum fun _ e => e) = ∑ i, μ i :=
  Finsupp.sum_fintype μ (fun _ e => e) (fun _ => rfl)

private lemma l42cMon_sum {n B : ℕ} (f : Fin n → Fin (B + 1)) :
    ((l42cMon f).sum fun _ e => e) = ∑ i, (f i : ℕ) := by
  rw [l42c_finsupp_sum_eq]
  simp [l42cMon_apply]

section l42cMat

open Matrix

/-- All coefficients (in `𝔽[κ]`) of `q` have total degree `≤ k`. -/
private def l42cCD {ι κ : Type*} (q : MvPolynomial ι (MvPolynomial κ 𝔽)) (k : ℕ) : Prop :=
  ∀ γ, (q.coeff γ).totalDegree ≤ k

private lemma l42cCD_mono {ι κ : Type*} {q : MvPolynomial ι (MvPolynomial κ 𝔽)} {a b : ℕ}
    (h : l42cCD q a) (hab : a ≤ b) : l42cCD q b := fun γ => (h γ).trans hab

private lemma l42cCD_C {ι κ : Type*} {p : MvPolynomial κ 𝔽} {a : ℕ} (h : p.totalDegree ≤ a) :
    l42cCD (C p : MvPolynomial ι (MvPolynomial κ 𝔽)) a := by
  classical
  intro γ
  rw [coeff_C]
  split_ifs
  · exact h
  · simp

private lemma l42cCD_X {ι κ : Type*} (i : ι) : l42cCD (X i : MvPolynomial ι (MvPolynomial κ 𝔽)) 0 := by
  classical
  intro γ
  rw [coeff_X]
  split_ifs <;> simp

private lemma l42cCD_one {ι κ : Type*} : l42cCD (1 : MvPolynomial ι (MvPolynomial κ 𝔽)) 0 := by
  classical
  intro γ
  rw [coeff_one]
  split_ifs <;> simp

private lemma l42cCD_zero {ι κ : Type*} (a : ℕ) : l42cCD (0 : MvPolynomial ι (MvPolynomial κ 𝔽)) a := by
  intro γ
  simp

private lemma l42cCD_sum {ι κ α : Type*} (s : Finset α) (f : α → MvPolynomial ι (MvPolynomial κ 𝔽))
    {a : ℕ} (h : ∀ i ∈ s, l42cCD (f i) a) : l42cCD (∑ i ∈ s, f i) a := by
  intro γ
  rw [coeff_sum]
  exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => h i hi γ)

private lemma l42cCD_mul {ι κ : Type*} {p q : MvPolynomial ι (MvPolynomial κ 𝔽)} {a b : ℕ}
    (hp : l42cCD p a) (hq : l42cCD q b) : l42cCD (p * q) (a + b) := by
  classical
  intro γ
  rw [coeff_mul]
  exact (totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun x _ => (totalDegree_mul _ _).trans (add_le_add (hp _) (hq _)))

private lemma l42cCD_pow {ι κ : Type*} {p : MvPolynomial ι (MvPolynomial κ 𝔽)} {a : ℕ}
    (hp : l42cCD p a) (k : ℕ) : l42cCD (p ^ k) (k * a) := by
  induction k with
  | zero => simpa using (l42cCD_one (𝔽 := 𝔽) (ι := ι) (κ := κ))
  | succ k ih =>
    rw [pow_succ]
    exact l42cCD_mono (l42cCD_mul ih hp) (by ring_nf; omega)

private lemma l42cCD_prod {ι κ α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → MvPolynomial ι (MvPolynomial κ 𝔽)) (a : α → ℕ) (h : ∀ i ∈ s, l42cCD (f i) (a i)) :
    l42cCD (∏ i ∈ s, f i) (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (l42cCD_one (𝔽 := 𝔽) (ι := ι) (κ := κ))
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact l42cCD_mul (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma l42cMon_injective {n B : ℕ} : Function.Injective (l42cMon (n := n) (B := B)) := by
  intro f g h
  funext i
  have := congrArg (fun μ : Fin n →₀ ℕ => μ i) h
  simp only [l42cMon] at this
  exact Fin.ext (by simpa using this)

/-- A polynomial of total degree `≤ B` is the sum of its monomials indexed by exponent vectors
with entries `≤ B`. -/
private lemma l42c_sum_mon {R : Type*} [CommSemiring R] {n B : ℕ} (Ψ : MvPolynomial (Fin n) R)
    (hΨ : Ψ.totalDegree ≤ B) :
    Ψ = ∑ f : Fin n → Fin (B + 1), monomial (l42cMon f) (Ψ.coeff (l42cMon f)) := by
  classical
  ext ν
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases h : ∃ f : Fin n → Fin (B + 1), l42cMon f = ν
  · obtain ⟨f, rfl⟩ := h
    rw [Finset.sum_eq_single f]
    · simp
    · intro g _ hg
      rw [if_neg]
      exact fun h' => hg (l42cMon_injective h')
    · simp
  · rw [Finset.sum_eq_zero fun g _ => if_neg fun h' => h ⟨g, h'⟩]
    by_contra hne
    apply h
    have hsupp : ν ∈ Ψ.support := mem_support_iff.mpr hne
    have hdeg := (le_totalDegree hsupp).trans hΨ
    have hsum : ν.sum (fun _ e => e) = ∑ j, ν j := Finsupp.sum_fintype _ _ (fun _ => rfl)
    rw [hsum] at hdeg
    refine ⟨fun i => ⟨ν i, Nat.lt_succ_of_le
      ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hdeg)⟩, ?_⟩
    ext i
    simp [l42cMon]

private lemma l42c_coeff_mon_eq_zero {R : Type*} [CommSemiring R] {n B : ℕ} (Ψ : MvPolynomial (Fin n) R)
    (hΨ : Ψ.totalDegree ≤ B) (f : Fin n → Fin (B + 1)) (hf : B < ∑ i, (f i : ℕ)) :
    Ψ.coeff (l42cMon f) = 0 := by
  by_contra hne
  have := le_totalDegree (mem_support_iff.mpr hne)
  rw [l42cMon_sum] at this
  omega

/-- A linear map `𝔽[x] → 𝔽^{HF_V(B)}` whose kernel on `𝔽[x]_{≤B}` is `I_𝔽(V) ∩ 𝔽[x]_{≤B}`. -/
private lemma l42c_proj {Ω : Type*} [Field Ω] [Algebra 𝔽 Ω] {m : ℕ} (V : Set (Fin m → Ω)) (B : ℕ) :
    ∃ Pr : MvPolynomial (Fin m) 𝔽 →ₗ[𝔽] (Fin (Var.HF 𝔽 V B) → 𝔽),
      ∀ p : MvPolynomial (Fin m) 𝔽, p.totalDegree ≤ B →
        (Pr p = 0 ↔ ∀ x ∈ V, aeval x p = 0) := by
  classical
  set I := vanishingIdeal 𝔽 V
  set W := (restrictTotalDegree (Fin m) 𝔽 B).map (Ideal.Quotient.mkₐ 𝔽 I).toLinearMap
  have hW : Module.finrank 𝔽 W = Var.HF 𝔽 V B := rfl
  let b := Module.finBasisOfFinrankEq 𝔽 W hW
  let π₀ : restrictTotalDegree (Fin m) 𝔽 B →ₗ[𝔽] (Fin (Var.HF 𝔽 V B) → 𝔽) :=
    b.equivFun.toLinearMap ∘ₗ ((Ideal.Quotient.mkₐ 𝔽 I).toLinearMap.submoduleMap _)
  obtain ⟨Pr, hPr⟩ := LinearMap.exists_extend π₀
  refine ⟨Pr, fun p hp => ?_⟩
  have hpm : p ∈ restrictTotalDegree (Fin m) 𝔽 B := (mem_restrictTotalDegree _ _ _).mpr hp
  have h1 : Pr p = π₀ ⟨p, hpm⟩ := by
    rw [← hPr]
    rfl
  rw [h1]
  simp only [π₀, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff]
  rw [← Subtype.coe_inj]
  change (Ideal.Quotient.mkₐ 𝔽 I p) = 0 ↔ _
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact MvPolynomial.mem_vanishingIdeal_iff

/-- L4-2c matrix lemma (generic form). Let `y_i ∈ 𝔽[x][Λ]` have `Λ`-degree `≤ 1` and coefficients of
`x`-degree `≤ 1`. There is a matrix `A` over `𝔽[Λ]`, rows indexed by `HF_V(B)`, columns by exponent
vectors, entries of `Λ`-degree `≤ B`, such that a polynomial `Ψ` over `𝔽[Λ]` of total degree `≤ B`
vanishes at `y(x, Λ)` for all `Λ ∈ M` and `x ∈ V` iff its coefficient vector lies in the kernel
of `A`. -/
private lemma l42c_matrix_gen {Ω : Type*} [Field Ω] [Infinite Ω] [Algebra 𝔽 Ω] {σΛ : Type*} {m n : ℕ}
    (V : Set (Fin m → Ω)) (B : ℕ) (y : Fin n → MvPolynomial σΛ (MvPolynomial (Fin m) 𝔽))
    (hyc : ∀ i, l42cCD (y i) 1) (hyd : ∀ i, (y i).totalDegree ≤ 1) :
    ∃ A : Matrix (Fin (Var.HF 𝔽 V B)) (Fin n → Fin (B + 1)) (MvPolynomial σΛ 𝔽),
      (∀ i f, (A i f).totalDegree ≤ B) ∧
      ∀ Ψ : MvPolynomial (Fin n) (MvPolynomial σΛ 𝔽), Ψ.totalDegree ≤ B →
        ((∀ Λ : σΛ → Ω, ∀ x ∈ V,
            eval (fun i => eval₂ (eval₂Hom (algebraMap 𝔽 Ω) x) Λ (y i))
              (MvPolynomial.map (eval₂Hom (algebraMap 𝔽 Ω) Λ) Ψ) = 0) ↔
          A *ᵥ (fun f => Ψ.coeff (l42cMon f)) = 0) := by
  classical
  obtain ⟨Pr, hPr⟩ := l42c_proj (𝔽 := 𝔽) V B
  set P := MvPolynomial (Fin m) 𝔽
  let G : (Fin n → Fin (B + 1)) → MvPolynomial σΛ P := fun f => ∏ i, y i ^ (f i : ℕ)
  have hGc : ∀ f, l42cCD (G f) (∑ i, (f i : ℕ)) := by
    intro f
    have := l42cCD_prod Finset.univ (fun i => y i ^ (f i : ℕ)) (fun i => (f i : ℕ) * 1)
      (fun i _ => l42cCD_pow (hyc i) _)
    simpa using this
  have hGd : ∀ f, (G f).totalDegree ≤ ∑ i, (f i : ℕ) := by
    intro f
    refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (totalDegree_pow _ _).trans ?_
    simpa using Nat.mul_le_mul_left (f i : ℕ) (hyd i)
  let A : Matrix (Fin (Var.HF 𝔽 V B)) (Fin n → Fin (B + 1)) (MvPolynomial σΛ 𝔽) :=
    Matrix.of fun r f => if ∑ i, (f i : ℕ) ≤ B then
      ∑ γ ∈ (G f).support, monomial γ (Pr ((G f).coeff γ) r) else 0
  have hAcoeff : ∀ r f γ, ∑ i, (f i : ℕ) ≤ B → (A r f).coeff γ = Pr ((G f).coeff γ) r := by
    intro r f γ hf
    simp only [A, Matrix.of_apply, if_pos hf, coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hγ
    · rfl
    · rw [notMem_support_iff.mp hγ, map_zero, Pi.zero_apply]
  have hAdeg : ∀ r f, (A r f).totalDegree ≤ B := by
    intro r f
    simp only [A, Matrix.of_apply]
    split_ifs with hf
    · refine totalDegree_finsetSum_le fun γ hγ => ?_
      refine (totalDegree_monomial_le _ _).trans ?_
      exact (le_totalDegree hγ).trans ((hGd f).trans hf)
    · simp
  refine ⟨A, hAdeg, fun Ψ hΨ => ?_⟩
  set c : (Fin n → Fin (B + 1)) → MvPolynomial σΛ 𝔽 := fun f => Ψ.coeff (l42cMon f)
  let Φ : MvPolynomial σΛ P := ∑ f, MvPolynomial.map (algebraMap 𝔽 P) (c f) * G f
  -- (E1) evaluation
  have hE1 : ∀ (Λ : σΛ → Ω) (x : Fin m → Ω),
      eval (fun i => eval₂ (eval₂Hom (algebraMap 𝔽 Ω) x) Λ (y i))
        (MvPolynomial.map (eval₂Hom (algebraMap 𝔽 Ω) Λ) Ψ) =
      eval₂ (eval₂Hom (algebraMap 𝔽 Ω) x) Λ Φ := by
    intro Λ x
    have hcomp : (eval₂Hom (algebraMap 𝔽 Ω) x).comp (algebraMap 𝔽 P) = algebraMap 𝔽 Ω := by
      ext a
      simp [P]
    conv_lhs => rw [l42c_sum_mon Ψ hΨ]
    simp only [Φ, map_sum, map_monomial, eval₂_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [eval_monomial, eval₂_mul, eval₂_map, hcomp, eval₂_prod]
    simp only [eval₂_pow]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [l42cMon]
  -- (E2) vanishing coefficientwise
  have hE2 : (∀ Λ : σΛ → Ω, ∀ x ∈ V, eval₂ (eval₂Hom (algebraMap 𝔽 Ω) x) Λ Φ = 0) ↔
      ∀ γ, ∀ x ∈ V, aeval x (Φ.coeff γ) = 0 := by
    constructor
    · intro H γ x hx
      have h0 : MvPolynomial.map (eval₂Hom (algebraMap 𝔽 Ω) x) Φ = 0 :=
        MvPolynomial.funext fun Λ => by rw [eval_map, map_zero]; exact H Λ x hx
      have := congrArg (fun q => q.coeff γ) h0
      simpa [coeff_map, aeval_def] using this
    · intro H Λ x hx
      rw [eval₂_eq]
      refine Finset.sum_eq_zero fun γ _ => ?_
      have := H γ x hx
      rw [aeval_def] at this
      simp [this]
  -- (E3) degree of coefficients
  have hE3 : ∀ γ, (Φ.coeff γ).totalDegree ≤ B := by
    refine l42cCD_sum _ _ fun f _ => ?_
    by_cases hcf : c f = 0
    · rw [hcf, map_zero, zero_mul]
      exact l42cCD_zero _
    · have hf : ∑ i, (f i : ℕ) ≤ B := by
        by_contra hlt
        exact hcf (l42c_coeff_mon_eq_zero Ψ hΨ f (by omega))
      have hmap : l42cCD (MvPolynomial.map (algebraMap 𝔽 P) (c f)) 0 := by
        intro γ
        rw [coeff_map]
        simp [P, MvPolynomial.algebraMap_eq]
      exact l42cCD_mono (l42cCD_mul hmap (hGc f)) (by omega)
  -- (E5) the matrix computes the projections of the coefficients
  have hE5 : ∀ r γ, ((A *ᵥ c) r).coeff γ = Pr (Φ.coeff γ) r := by
    intro r γ
    simp only [Matrix.mulVec, dotProduct, coeff_sum, Φ, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hf : ∑ i, (f i : ℕ) ≤ B
    · rw [mul_comm, coeff_mul, coeff_mul, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun ab _ => ?_
      rw [hAcoeff r f ab.2 hf, coeff_map, ← Algebra.smul_def, map_smul]
      rfl
    · have hc0 : c f = 0 := l42c_coeff_mon_eq_zero Ψ hΨ f (by omega)
      rw [hc0]
      simp
  -- assemble
  constructor
  · intro H
    have H' : ∀ Λ : σΛ → Ω, ∀ x ∈ V, eval₂ (eval₂Hom (algebraMap 𝔽 Ω) x) Λ Φ = 0 :=
      fun Λ x hx => (hE1 Λ x).symm.trans (H Λ x hx)
    have H2 := hE2.mp H'
    funext r
    ext γ
    rw [hE5, (hPr _ (hE3 γ)).mpr (H2 γ)]
    simp
  · intro H Λ x hx
    rw [hE1]
    refine hE2.mpr (fun γ => (hPr _ (hE3 γ)).mp ?_) Λ x hx
    funext r
    have := congrArg (fun q => q.coeff γ) (congrFun H r)
    simpa [hE5] using this

end l42cMat

/-- L4-2c helper B6 (kernel equivalence with the Hilbert-function row space). For every `l`
and `B` there is a matrix `A` over `𝔽[Λ]` with rows indexed by `HF_V(B)` and entries of
`Λ`-degree `≤ B` such that, for every `Ψ` of total degree `≤ B`, the vanishing of `Ψ` on `V` at all
matrices `Λ` over `M` is equivalent to `A · (coefficients of Ψ) = 0`. Uses `span_vanishing_le_of_perfect`
(Galois descent, `𝔽` finite hence perfect), a projection `𝔽[x]_{≤B} → 𝔽^{HF_V(B)}` with kernel
`I_𝔽(V) ∩ 𝔽[x]_{≤B}`, and `MvPolynomial.funext` over the infinite field `M`. Sorried;
statement-first. -/
private lemma l42c_matrix (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    (hV : Var.IsIrredOver 𝔽 M V) (ν B : ℕ) (l : Fin (S.m - (S.h + 1))) :
    ∃ A : Matrix (Fin (Var.HF 𝔽 V B)) (L42Col S ν B) (L42Lam S ν),
      (∀ i f, (A i f).totalDegree ≤ B) ∧
      ∀ Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν), Ψ.totalDegree ≤ B →
        ((∀ Λ : Fin ν → Fin (S.m - (S.h + 1)) → M, ∀ x ∈ V,
            eval (Fin.append (Fin.append (fun i => x (S.mark i))
              (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l))
              (MvPolynomial.map (l42cEv Λ) Ψ) = 0) ↔
          A.mulVec (fun f => Ψ.coeff (l42cMon f)) = 0) := by
  classical
  set y : Fin (S.h + 1 + ν + 1) → MvPolynomial (Fin ν × Fin (S.m - (S.h + 1)))
      (MvPolynomial (Fin S.m) 𝔽) :=
    Fin.append (Fin.append (fun i => C (X (S.mark i)))
      (fun j => ∑ l', X (j, l') * C (X (S.nonMarkIdx l')))) (fun _ => C (X (S.nonMarkIdx l)))
    with hy
  have hy1 : ∀ i, y (Fin.castAdd 1 (Fin.castAdd ν i)) = C (X (S.mark i)) := fun i => by
    rw [hy, Fin.append_left, Fin.append_left]
  have hy2 : ∀ j, y (Fin.castAdd 1 (Fin.natAdd (S.h + 1) j)) =
      ∑ l', X (j, l') * C (X (S.nonMarkIdx l')) := fun j => by
    rw [hy, Fin.append_left, Fin.append_right]
  have hy3 : ∀ k : Fin 1, y (Fin.natAdd (S.h + 1 + ν) k) = C (X (S.nonMarkIdx l)) := fun k => by
    rw [hy, Fin.append_right]
  clear_value y
  have hyc : ∀ i, l42cCD (y i) 1 := by
    intro i
    refine Fin.addCases (fun i => Fin.addCases (fun i => ?_) (fun j => ?_) i) (fun k => ?_) i
    rotate_left
    · rw [hy1]
      exact l42cCD_C (by simp)
    · rw [hy2]
      refine l42cCD_sum _ _ fun l' _ => ?_
      exact l42cCD_mono (l42cCD_mul (l42cCD_X (𝔽 := 𝔽) (κ := Fin S.m) (j, l'))
        (l42cCD_C (a := 1) (by simp))) (by omega)
    · rw [hy3]
      exact l42cCD_C (by simp)
  have hyd : ∀ i, (y i).totalDegree ≤ 1 := by
    intro i
    refine Fin.addCases (fun i => Fin.addCases (fun i => ?_) (fun j => ?_) i) (fun k => ?_) i
    rotate_left
    · rw [hy1, totalDegree_C]; omega
    · rw [hy2]
      refine totalDegree_finsetSum_le fun l' _ => ?_
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C]
      simp
    · rw [hy3, totalDegree_C]; omega
  obtain ⟨A, hAdeg, hA⟩ := l42c_matrix_gen V B y hyc hyd
  refine ⟨A, hAdeg, fun Ψ hΨ => ?_⟩
  rw [← hA Ψ hΨ]
  have hpt : ∀ (Λ : Fin ν → Fin (S.m - (S.h + 1)) → M) (x : Fin S.m → M),
      (fun i => eval₂ (eval₂Hom (algebraMap 𝔽 M) x) (fun il => Λ il.1 il.2) (y i)) =
      Fin.append (Fin.append (fun i => x (S.mark i))
        (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l) := by
    intro Λ x
    funext i
    refine Fin.addCases (fun i => Fin.addCases (fun i => ?_) (fun j => ?_) i) (fun k => ?_) i
    rotate_left
    · rw [hy1]
      simp
    · rw [hy2]
      simp [FrobSystem.nonMark, eval₂_sum]
    · rw [hy3]
      simp [FrobSystem.nonMark]
  constructor
  · intro H Λ' x hx
    have := H (fun j l' => Λ' (j, l')) x hx
    rw [← hpt] at this
    exact this
  · intro H Λ x hx
    have := H (fun il => Λ il.1 il.2) x hx
    rw [hpt] at this
    exact this

/-- L4-2c helper A2a (building a polynomial from coefficients on a column set of bounded degree). -/
private lemma l42c_build_simple {R : Type*} [CommSemiring R] {n E : ℕ}
    (S0 : Finset (Fin n → Fin (E + 1))) (hS0 : ∀ f ∈ S0, ∑ i, (f i : ℕ) ≤ E)
    (v : (Fin n → Fin (E + 1)) → R) (hv : ∀ f, f ∉ S0 → v f = 0) :
    ∃ Ψ : MvPolynomial (Fin n) R, (∀ f, Ψ.coeff (l42cMon f) = v f) ∧ Ψ.totalDegree ≤ E := by
  classical
  refine ⟨∑ f ∈ S0, monomial (l42cMon f) (v f), fun f => ?_, ?_⟩
  · rw [coeff_sum]
    simp only [coeff_monomial]
    by_cases hf : f ∈ S0
    · rw [Finset.sum_eq_single f]
      · simp
      · intro g _ hg
        rw [if_neg]
        exact fun h' => hg (l42cMon_injective h')
      · intro h; exact (h hf).elim
    · rw [hv f hf]
      refine Finset.sum_eq_zero fun g hg => ?_
      rw [if_neg]
      intro h'
      exact hf (l42cMon_injective h' ▸ hg)
  · refine totalDegree_finsetSum_le fun f hf => ?_
    refine (totalDegree_monomial_le _ _).trans ?_
    exact (show ((l42cMon f).sum fun _ e => e) ≤ E by rw [l42cMon_sum]; exact hS0 f hf)

/-- L4-2c helper A2b (numerics of the pigeonhole). With `t = 2^m D^m (2n)^n` and `E = n t`,
`2^m D^m (E+1)^(n-1) < t^n` and `E ≤ (D (m+1))^(4m+3)` when `1 ≤ n ≤ m+1`, `1 ≤ D`. -/
private lemma l42c_ker_arith (m D k : ℕ) (hD : 1 ≤ D) (hm : 1 ≤ m) (hk : k + 1 ≤ m + 1) :
    2 ^ m * D ^ m * ((k + 1) * (2 ^ m * D ^ m * (2 * (k + 1)) ^ (k + 1)) + 1) ^ k <
        (2 ^ m * D ^ m * (2 * (k + 1)) ^ (k + 1)) ^ (k + 1) ∧
      (k + 1) * (2 ^ m * D ^ m * (2 * (k + 1)) ^ (k + 1)) ≤ (D * (m + 1)) ^ (4 * m + 3) := by
  set a := 2 ^ m * D ^ m with ha
  have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr (by positivity)
  set t := a * (2 * (k + 1)) ^ (k + 1) with ht
  have ht' : t = a * (2 * (k + 1)) ^ k * (2 * (k + 1)) := by rw [ht, pow_succ]; ring
  have hb1 : 1 ≤ a * (2 * (k + 1)) ^ k := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr (by positivity)
  constructor
  · have hE : (k + 1) * t + 1 ≤ 2 * (k + 1) * t := by nlinarith
    calc a * ((k + 1) * t + 1) ^ k ≤ a * (2 * (k + 1) * t) ^ k := by gcongr
      _ = a * (2 * (k + 1)) ^ k * t ^ k := by rw [mul_pow]; ring
      _ < t * t ^ k := by
          apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
          rw [ht']
          nlinarith
      _ = t ^ (k + 1) := by ring
  · set X := D * (m + 1) with hX
    have hm1 : m + 1 ≤ X := by rw [hX]; nlinarith
    have hDX : D ≤ X := by rw [hX]; nlinarith
    have hX1 : 1 ≤ X := le_trans (by omega) hm1
    have h2X : 2 ≤ X := le_trans (by omega) hm1
    have h2 : 2 ^ m ≤ X ^ m := Nat.pow_le_pow_left h2X _
    have h2' : 2 ^ (k + 1) ≤ X ^ (m + 1) :=
      (Nat.pow_le_pow_right (by omega) hk).trans (Nat.pow_le_pow_left h2X _)
    have h3 : (k + 1) ^ (k + 1) ≤ X ^ (m + 1) :=
      (Nat.pow_le_pow_left (by omega : k + 1 ≤ X) _).trans (Nat.pow_le_pow_right hX1 hk)
    calc (k + 1) * (a * (2 * (k + 1)) ^ (k + 1))
        = (k + 1) * (2 ^ m * D ^ m * (2 ^ (k + 1) * (k + 1) ^ (k + 1))) := by rw [ha, mul_pow]
      _ ≤ X * (X ^ m * X ^ m * (X ^ (m + 1) * X ^ (m + 1))) := by
          have hk1 : k + 1 ≤ X := by omega
          have hD' : D ^ m ≤ X ^ m := Nat.pow_le_pow_left hDX _
          gcongr
      _ = X ^ (4 * m + 3) := by ring

/-- L4-2c helper A2 (pigeonhole). The ideal `𝔞` of `l42cKer` contains a nonzero element of
`(δ, λ, T)`-degree at most `l42cBound S Δ c`.  Proof: the map from `𝔽(Λ)[δ,λ,T]_{≤E}` (dimension
`C(E+h+ν+2, h+ν+2)`) to `𝔽(Λ) ⊗ 𝔽[x]_{≤E}/I(V)_{≤E}` (dimension `≤ HF_V(E) ≤ 2^m (max 1 Δ)^m
(E+1)^{h+1+ν}` by `Var.HF_le`; `λ_j = Σ Λ_{jl} s_l` has degree 1) has a kernel once `E ≳ (max 1 Δ)^m`;
clear denominators in `𝔽[Λ]`. -/
private theorem l42c_ker_small (S : FrobSystem 𝔽) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ (V : Set (Fin S.m → M))
      (hV : Var.IsIrredOver 𝔽 M V) (Δ ν : ℕ)
      (hdeg : Var.deg V ≤ Δ) (hdim : Var.dim V = (S.h + 1 + ν : ℕ))
      (l : Fin (S.m - (S.h + 1))),
      ∃ Ψ₁ : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν),
        Ψ₁ ≠ 0 ∧ l42cKer S V ν l Ψ₁ ∧ Ψ₁.totalDegree ≤ l42cBound S Δ c := by
  refine ⟨4 * S.m + 3, by omega, ?_⟩
  intro V hV Δ ν hdeg hdim l
  classical
  have hk := l42c_nu_le (M := M) S hdim
  have hD : 1 ≤ max 1 Δ := le_max_left _ _
  obtain ⟨harith1, harith2⟩ := l42c_ker_arith S.m (max 1 Δ) (S.h + 1 + ν) hD (by have := S.hm; omega) (by omega)
  set t := 2 ^ S.m * (max 1 Δ) ^ S.m * (2 * (S.h + 1 + ν + 1)) ^ (S.h + 1 + ν + 1) with ht
  set E := (S.h + 1 + ν + 1) * t with hE
  have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have htE : t ≤ E + 1 := by rw [hE]; nlinarith
  obtain ⟨A, hAdeg, hA⟩ := l42c_matrix S hV ν E l
  let emb : (Fin (S.h + 1 + ν + 1) → Fin t) ↪ L42Col S ν E :=
    ⟨fun g i => Fin.castLE htE (g i), fun g g' h => funext fun i => Fin.ext (by
      simpa using congrArg Fin.val (congrFun h i))⟩
  set S0 : Finset (L42Col S ν E) := Finset.univ.map emb with hS0def
  have hcardS0 : S0.card = t ^ (S.h + 1 + ν + 1) := by
    simp [hS0def, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hS0 : ∀ f ∈ S0, ∑ i, (f i : ℕ) ≤ E := by
    intro f hf
    obtain ⟨g, -, rfl⟩ := Finset.mem_map.mp hf
    calc ∑ i, ((emb g i : Fin (E + 1)) : ℕ) = ∑ i, ((g i : Fin t) : ℕ) := rfl
      _ ≤ ∑ _i : Fin (S.h + 1 + ν + 1), t := Finset.sum_le_sum fun i _ => (g i).isLt.le
      _ = E := by simp [hE]
  have hHF := l42c_HF_bound S hV Δ ν hdeg hdim E
  have hcard : Var.HF 𝔽 V E < S0.card := by
    rw [hcardS0]
    exact lt_of_le_of_lt hHF harith1
  have hj : emb (fun _ => ⟨0, ht1⟩) ∈ S0 := Finset.mem_map_of_mem _ (Finset.mem_univ _)
  obtain ⟨v, hAv, hvS, hvne, -, -⟩ := l42c_linalg_gen A hAdeg S0 _ hj (Or.inr hcard)
  obtain ⟨Ψ, hcoeff, hdegΨ⟩ := l42c_build_simple S0 hS0 v hvS
  refine ⟨Ψ, ?_, ?_, ?_⟩
  · intro h0
    apply hvne
    funext f
    rw [← hcoeff f, h0]
    simp
  · refine (hA Ψ hdegΨ).mpr ?_
    rw [show (fun f => Ψ.coeff (l42cMon f)) = v from funext hcoeff]
    exact hAv
  · refine hdegΨ.trans ?_
    unfold l42cBound
    exact harith2

section L42cReduce

open Polynomial

/-- Pseudo-division by a nonzero polynomial over a domain. -/
private theorem l42c_pseudoDiv {D : Type*} [CommRing D] [IsDomain D] (q : D[X]) (hq : q ≠ 0) :
    ∀ F : D[X], ∃ (k : ℕ) (Q R : D[X]),
      Polynomial.C q.leadingCoeff ^ k * F = Q * q + R ∧ R.degree < q.degree := by
  intro F
  induction hn : F.natDegree using Nat.strong_induction_on generalizing F with
  | _ n ih =>
  by_cases hlt : F.degree < q.degree
  · exact ⟨0, 0, F, by simp, hlt⟩
  push Not at hlt
  have hF : F ≠ 0 := by
    rintro rfl
    simp at hlt
    exact hq hlt
  have hle : q.natDegree ≤ F.natDegree := natDegree_le_natDegree hlt
  have hlq : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  have hlF : F.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hF
  set p1 := Polynomial.C q.leadingCoeff * F with hp1
  set p2 := Polynomial.C F.leadingCoeff * Polynomial.X ^ (F.natDegree - q.natDegree) * q with hp2
  have hd1 : p1.degree = F.degree := by
    rw [hp1, degree_C_mul hlq]
  have hd2 : p2.degree = F.degree := by
    rw [hp2, degree_mul, degree_mul, degree_C hlF, degree_X_pow, zero_add,
      degree_eq_natDegree hq, degree_eq_natDegree hF]
    norm_cast
    omega
  have hp1ne : p1 ≠ 0 := by
    rw [hp1]; exact mul_ne_zero (by simpa using hlq) hF
  have hlc : p1.leadingCoeff = p2.leadingCoeff := by
    rw [hp1, hp2, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C,
      leadingCoeff_C, leadingCoeff_X_pow, mul_one, mul_comm]
  have hdeg : (p1 - p2).degree < F.degree := by
    have := degree_sub_lt_left (hd1.trans hd2.symm) hp1ne hlc
    rwa [hd1] at this
  by_cases h0 : p1 - p2 = 0
  · refine ⟨1, Polynomial.C F.leadingCoeff * Polynomial.X ^ (F.natDegree - q.natDegree), 0, ?_, ?_⟩
    · rw [pow_one, add_zero]
      have : p1 = p2 := sub_eq_zero.mp h0
      rw [← hp1, this]
    · rw [degree_zero]; exact bot_lt_iff_ne_bot.mpr (by simpa using hq)
  have hnlt : (p1 - p2).natDegree < n := by
    rw [← hn]
    exact natDegree_lt_natDegree h0 hdeg
  obtain ⟨k, Q, R, hQR, hR⟩ := ih _ hnlt (p1 - p2) rfl
  refine ⟨k + 1, Q + Polynomial.C q.leadingCoeff ^ k * (Polynomial.C F.leadingCoeff * Polynomial.X ^ (F.natDegree - q.natDegree)),
    R, ?_, hR⟩
  rw [pow_succ]
  have : Polynomial.C q.leadingCoeff ^ k * (p1 - p2) = Q * q + R := hQR
  rw [hp1, hp2] at this
  linear_combination this

/-- Core of the minimal-polynomial reduction: in a prime ideal `𝔟` of `D[X]` (`D` a UFD) that
contains no nonzero constants, a nonzero element `F₁` has a prime factor `P ∈ 𝔟` of positive degree
dividing every element of `𝔟`. -/
private theorem l42c_prime_generator {D : Type*} [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
    (𝔟 : Ideal D[X]) (h𝔟 : 𝔟.IsPrime) (hC : ∀ c : D, Polynomial.C c ∈ 𝔟 → c = 0)
    (F₁ : D[X]) (hF₁ : F₁ ∈ 𝔟) (hF₁ne : F₁ ≠ 0) :
    ∃ P ∈ 𝔟, 0 < P.natDegree ∧ ∀ F ∈ 𝔟, P ∣ F := by
  classical
  have hex : ∃ n, ∃ G ∈ 𝔟, G ≠ 0 ∧ G.natDegree = n := ⟨_, F₁, hF₁, hF₁ne, rfl⟩
  set n := Nat.find hex with hn
  obtain ⟨G, hG, hGne, hGn⟩ := Nat.find_spec hex
  have hmin : ∀ H ∈ 𝔟, H ≠ 0 → n ≤ H.natDegree := fun H hH hHne =>
    Nat.find_min' hex ⟨H, hH, hHne, rfl⟩
  -- an irreducible factor of `G` lying in `𝔟`
  have hGnu : ¬ IsUnit G := fun hu => h𝔟.ne_top (Ideal.eq_top_of_isUnit_mem _ hG hu)
  have hprod : (UniqueFactorizationMonoid.factors G).prod ∈ 𝔟 := by
    obtain ⟨c, hc⟩ := (UniqueFactorizationMonoid.factors_prod hGne).symm.dvd
    rw [hc]; exact 𝔟.mul_mem_right _ hG
  obtain ⟨P, hPf, hP𝔟⟩ := (Ideal.IsPrime.multiset_prod_mem_iff_exists_mem h𝔟 _).mp hprod
  have hPirr : Irreducible P := UniqueFactorizationMonoid.irreducible_of_factor P hPf
  have hPdvd : P ∣ G := UniqueFactorizationMonoid.dvd_of_mem_factors hPf
  have hPne : P ≠ 0 := hPirr.ne_zero
  have hPn : P.natDegree = n := by
    refine le_antisymm ?_ (hmin P hP𝔟 hPne)
    exact (natDegree_le_of_dvd hPdvd hGne).trans (le_of_eq (hGn.trans hn.symm))
  have hPpos : 0 < P.natDegree := by
    by_contra h0
    push Not at h0
    have hPC : P = Polynomial.C (P.coeff 0) := eq_C_of_natDegree_le_zero h0
    have := hC _ (hPC ▸ hP𝔟)
    exact hPne (by rw [hPC, this, Polynomial.C_0])
  refine ⟨P, hP𝔟, hPpos, fun F hF => ?_⟩
  obtain ⟨k, Q, R, hQR, hR⟩ := l42c_pseudoDiv P hPne F
  have hR𝔟 : R ∈ 𝔟 := by
    have h1 : Polynomial.C P.leadingCoeff ^ k * F ∈ 𝔟 := 𝔟.mul_mem_left _ hF
    have : R = Polynomial.C P.leadingCoeff ^ k * F - Q * P := by rw [hQR]; ring
    rw [this]; exact 𝔟.sub_mem h1 (𝔟.mul_mem_left _ hP𝔟)
  have hR0 : R = 0 := by
    by_contra hRne
    have h1 := hmin R hR𝔟 hRne
    have h2 : R.natDegree < P.natDegree := natDegree_lt_natDegree hRne hR
    omega
  rw [hR0, add_zero] at hQR
  have hPprime : Prime P := hPirr.prime
  have hdvd : P ∣ Polynomial.C P.leadingCoeff ^ k * F := ⟨Q, by rw [hQR, mul_comm]⟩
  rcases hPprime.dvd_or_dvd hdvd with h | h
  · exfalso
    have hc : P ∣ Polynomial.C P.leadingCoeff := hPprime.dvd_of_dvd_pow h
    have hlne : Polynomial.C P.leadingCoeff ≠ 0 := by simpa using hPne
    have := natDegree_le_of_dvd hc hlne
    rw [natDegree_C] at this
    omega
  · exact h


open MvPolynomial in
/-- The last variable as the polynomial variable. -/
noncomputable def l42cEquivLast (R : Type*) [CommRing R] (N : ℕ) :
    MvPolynomial (Fin (N + 1)) R ≃ₐ[R] Polynomial (MvPolynomial (Fin N) R) :=
  (MvPolynomial.renameEquiv R (finRotate (N + 1))).trans (MvPolynomial.finSuccEquiv R N)

open MvPolynomial in
private theorem l42cEquivLast_natDegree {R : Type*} [CommRing R] {N : ℕ}
    (Ψ : MvPolynomial (Fin (N + 1)) R) :
    (l42cEquivLast R N Ψ).natDegree = MvPolynomial.degreeOf (Fin.last N) Ψ := by
  simp only [l42cEquivLast, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply]
  rw [MvPolynomial.natDegree_finSuccEquiv, ← finRotate_last,
    MvPolynomial.degreeOf_rename_of_injective (finRotate (N + 1)).injective]

open MvPolynomial in
private theorem l42cEquivLast_rename_castSucc {R : Type*} [CommRing R] {N : ℕ}
    (p : MvPolynomial (Fin N) R) :
    l42cEquivLast R N (MvPolynomial.rename Fin.castSucc p) = Polynomial.C p := by
  simp only [l42cEquivLast, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_rename]
  have hf : (⇑(finRotate (N + 1)) ∘ Fin.castSucc) = Fin.succ := by
    funext i
    apply Fin.ext
    rw [Function.comp_apply, coe_finRotate_of_ne_last (Fin.castSucc_lt_last i).ne]
    simp
  rw [hf]
  induction p using MvPolynomial.induction_on with
  | C a => simpa [Polynomial.algebraMap_apply] using (MvPolynomial.finSuccEquiv R N).commutes a
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, MvPolynomial.finSuccEquiv_X_succ]

open MvPolynomial in
private theorem l42cEquivLast_X_last {R : Type*} [CommRing R] {N : ℕ} :
    l42cEquivLast R N (MvPolynomial.X (Fin.last N)) = Polynomial.X := by
  simp [l42cEquivLast, MvPolynomial.finSuccEquiv_X_zero]


open MvPolynomial in
private theorem l42c_degreeOf_mul {R : Type*} [CommRing R] [IsDomain R] {N : ℕ} (j : Fin N)
    {a b : MvPolynomial (Fin N) R} (ha : a ≠ 0) (hb : b ≠ 0) :
    MvPolynomial.degreeOf j (a * b) = MvPolynomial.degreeOf j a + MvPolynomial.degreeOf j b := by
  rcases N with _ | n
  · exact j.elim0
  have key : ∀ p : MvPolynomial (Fin (n + 1)) R, MvPolynomial.degreeOf j p =
      (MvPolynomial.finSuccEquiv R n (MvPolynomial.rename (Equiv.swap j 0) p)).natDegree := by
    intro p
    rw [MvPolynomial.natDegree_finSuccEquiv]
    have := MvPolynomial.degreeOf_rename_of_injective (p := p) (Equiv.swap j 0).injective j
    rw [Equiv.swap_apply_left] at this
    exact this.symm
  have hinj : ∀ p : MvPolynomial (Fin (n + 1)) R, p ≠ 0 →
      MvPolynomial.finSuccEquiv R n (MvPolynomial.rename (Equiv.swap j 0) p) ≠ 0 := by
    intro p hp h
    apply hp
    have h1 := (MvPolynomial.finSuccEquiv R n).injective (h.trans (map_zero _).symm)
    exact MvPolynomial.rename_injective _ (Equiv.swap j 0).injective (h1.trans (map_zero _).symm)
  rw [key, key a, key b, map_mul, map_mul, Polynomial.natDegree_mul (hinj a ha) (hinj b hb)]

open MvPolynomial in
private theorem l42c_dvd_rename {R : Type*} [CommRing R] [IsDomain R] {k N : ℕ} (f : Fin k → Fin N)
    (hf : Function.Injective f) {a : MvPolynomial (Fin N) R} {c : MvPolynomial (Fin k) R}
    (hc : c ≠ 0) (h : a ∣ MvPolynomial.rename f c) :
    ∃ c' : MvPolynomial (Fin k) R, a = MvPolynomial.rename f c' := by
  classical
  obtain ⟨b, hb⟩ := h
  have hrc : MvPolynomial.rename f c ≠ 0 := by
    intro h0; apply hc
    exact MvPolynomial.rename_injective f hf (h0.trans (map_zero _).symm)
  have ha : a ≠ 0 := by rintro rfl; rw [zero_mul] at hb; exact hrc hb
  have hb0 : b ≠ 0 := by rintro rfl; rw [mul_zero] at hb; exact hrc hb
  have hvars : (↑a.vars : Set (Fin N)) ⊆ Set.range f := by
    intro j hj
    have hj' : MvPolynomial.degreeOf j a ≠ 0 := MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hj
    have h2 : MvPolynomial.degreeOf j (MvPolynomial.rename f c) ≠ 0 := by
      rw [hb, l42c_degreeOf_mul j ha hb0]; omega
    have h3 := MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr h2
    have h4 := MvPolynomial.vars_rename f c h3
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h4
    exact ⟨i, hi⟩
  obtain ⟨q, hq⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range a f hf hvars
  exact ⟨q, hq.symm⟩

open MvPolynomial in
/-- Reduction of a universal relation to a divisor of a small element of a prime relation ideal. -/
private theorem l42c_reduce_core {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {k ν : ℕ} (𝔞 : Ideal (MvPolynomial (Fin (k + ν + 1)) R)) (h𝔞 : 𝔞.IsPrime)
    (hindep : ∀ Q ∈ 𝔞, (∀ μ ∈ Q.support, μ (Fin.last (k + ν)) = 0) → Q = 0)
    (Ψ₀ : MvPolynomial (Fin (k + ν + 1)) R) (h0𝔞 : Ψ₀ ∈ 𝔞)
    (cl₀ : MvPolynomial (Fin k) R) (hcl₀ : cl₀ ≠ 0) (d₀ : ℕ)
    (R₀ : MvPolynomial (Fin (k + ν + 1)) R) (hd₀ : 0 < d₀)
    (hΨ₀ : Ψ₀ = MvPolynomial.rename (fun i : Fin k => Fin.castAdd 1 (Fin.castAdd ν i)) cl₀ *
      MvPolynomial.X (Fin.last (k + ν)) ^ d₀ + R₀)
    (hR₀ : ∀ μ ∈ R₀.support, μ (Fin.last (k + ν)) < d₀)
    (Ψ₁ : MvPolynomial (Fin (k + ν + 1)) R) (h1𝔞 : Ψ₁ ∈ 𝔞) (h1ne : Ψ₁ ≠ 0) :
    ∃ Ψ ∈ 𝔞, ∃ cl : MvPolynomial (Fin k) R, cl ≠ 0 ∧
      (∃ (d : ℕ) (R' : MvPolynomial (Fin (k + ν + 1)) R), 0 < d ∧
        Ψ = MvPolynomial.rename (fun i : Fin k => Fin.castAdd 1 (Fin.castAdd ν i)) cl *
          MvPolynomial.X (Fin.last (k + ν)) ^ d + R' ∧
        ∀ μ ∈ R'.support, μ (Fin.last (k + ν)) < d) ∧
      Ψ.totalDegree ≤ Ψ₁.totalDegree := by
  classical
  set e := l42cEquivLast R (k + ν) with he
  have hren : ∀ c : MvPolynomial (Fin k) R,
      MvPolynomial.rename (fun i : Fin k => Fin.castAdd 1 (Fin.castAdd ν i)) c =
        MvPolynomial.rename Fin.castSucc (MvPolynomial.rename (Fin.castAdd ν) c) := by
    intro c; rw [MvPolynomial.rename_rename]; rfl
  have hsymmC : ∀ c, e.symm (Polynomial.C c) = MvPolynomial.rename Fin.castSucc c := by
    intro c; rw [AlgEquiv.symm_apply_eq, he, l42cEquivLast_rename_castSucc]
  have hsymmX : e.symm Polynomial.X = MvPolynomial.X (Fin.last (k + ν)) := by
    rw [AlgEquiv.symm_apply_eq, he, l42cEquivLast_X_last]
  have hsupp : ∀ (Q : MvPolynomial (Fin (k + ν + 1)) R), ∀ μ ∈ Q.support,
      μ (Fin.last (k + ν)) ≤ (e Q).natDegree := by
    intro Q μ hμ
    rw [he, l42cEquivLast_natDegree]
    exact MvPolynomial.monomial_le_degreeOf _ hμ
  let 𝔟 : Ideal (Polynomial (MvPolynomial (Fin (k + ν)) R)) := 𝔞.comap e.symm.toRingHom
  have hmem : ∀ F, F ∈ 𝔟 ↔ e.symm F ∈ 𝔞 := fun F => Iff.rfl
  have h𝔟 : 𝔟.IsPrime := Ideal.comap_isPrime _ _
  have hC : ∀ c, Polynomial.C c ∈ 𝔟 → c = 0 := by
    intro c hc
    rw [hmem, hsymmC] at hc
    have h0 := hindep _ hc (fun μ hμ => by
      have := hsupp _ μ hμ
      rw [← hsymmC, AlgEquiv.apply_symm_apply, Polynomial.natDegree_C] at this
      omega)
    exact MvPolynomial.rename_injective _ (Fin.castSucc_injective _) (h0.trans (map_zero _).symm)
  have hF1 : e Ψ₁ ∈ 𝔟 := by rw [hmem, AlgEquiv.symm_apply_apply]; exact h1𝔞
  have hF1ne : e Ψ₁ ≠ 0 := by
    intro h; apply h1ne; exact e.injective (h.trans (map_zero _).symm)
  obtain ⟨P, hP𝔟, hPpos, hPdvd⟩ := l42c_prime_generator 𝔟 h𝔟 hC (e Ψ₁) hF1 hF1ne
  have hPne : P ≠ 0 := by rintro rfl; simp at hPpos
  -- leading coefficient of `e Ψ₀`
  have hF0 : e Ψ₀ = Polynomial.C (MvPolynomial.rename (Fin.castAdd ν) cl₀) * Polynomial.X ^ d₀ +
      e R₀ := by
    rw [hΨ₀, map_add, map_mul, map_pow, hren, he, l42cEquivLast_rename_castSucc,
      l42cEquivLast_X_last]
  have hR₀deg : (e R₀).degree < (Polynomial.C (MvPolynomial.rename (Fin.castAdd ν) cl₀) *
      Polynomial.X ^ d₀ : Polynomial _).degree := by
    have hc0 : MvPolynomial.rename (Fin.castAdd ν) cl₀ ≠ 0 := by
      intro h0; apply hcl₀
      exact MvPolynomial.rename_injective _ (Fin.castAdd_injective _ _) (h0.trans (map_zero _).symm)
    rw [Polynomial.degree_C_mul_X_pow d₀ hc0]
    have hnat : (e R₀).natDegree < d₀ := by
      rw [he, l42cEquivLast_natDegree, MvPolynomial.degreeOf_lt_iff hd₀]
      exact hR₀
    by_cases hz : e R₀ = 0
    · rw [hz, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree hz]; exact_mod_cast hnat
  have hlc0 : (e Ψ₀).leadingCoeff = MvPolynomial.rename (Fin.castAdd ν) cl₀ := by
    rw [hF0, add_comm (Polynomial.C _ * _) (e R₀), Polynomial.leadingCoeff_add_of_degree_lt hR₀deg,
      Polynomial.leadingCoeff_C_mul_X_pow]
  obtain ⟨G, hG⟩ := hPdvd (e Ψ₀) (by rw [hmem, AlgEquiv.symm_apply_apply]; exact h0𝔞)
  have hlcdvd : P.leadingCoeff ∣ MvPolynomial.rename (Fin.castAdd ν) cl₀ := by
    rw [← hlc0, hG, Polynomial.leadingCoeff_mul]; exact dvd_mul_right _ _
  obtain ⟨cl, hcl⟩ := l42c_dvd_rename (Fin.castAdd ν) (Fin.castAdd_injective _ _) hcl₀ hlcdvd
  have hclne : cl ≠ 0 := by
    rintro rfl; rw [map_zero, Polynomial.leadingCoeff_eq_zero] at hcl; exact hPne hcl
  refine ⟨e.symm P, hP𝔟, cl, hclne, ⟨P.natDegree, e.symm P.eraseLead, hPpos, ?_, ?_⟩, ?_⟩
  · conv_lhs => rw [← Polynomial.eraseLead_add_C_mul_X_pow P]
    rw [map_add, map_mul, map_pow, hsymmC, hsymmX, hcl, hren, add_comm (e.symm P.eraseLead)]
  · intro μ hμ
    have h1 := hsupp _ μ hμ
    rw [AlgEquiv.apply_symm_apply] at h1
    rcases Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero P with h | h
    · omega
    · rw [h, map_zero] at hμ; simp at hμ
  · obtain ⟨H, hH⟩ := hPdvd (e Ψ₁) hF1
    have hΨ₁ : Ψ₁ = e.symm P * e.symm H := by
      rw [← map_mul, ← hH, AlgEquiv.symm_apply_apply]
    have hH0 : e.symm H ≠ 0 := by
      intro h; rw [h, mul_zero] at hΨ₁; exact h1ne hΨ₁
    have hP0 : e.symm P ≠ 0 := by
      intro h; rw [h, zero_mul] at hΨ₁; exact h1ne hΨ₁
    rw [hΨ₁, MvPolynomial.totalDegree_mul_of_isDomain hP0 hH0]
    omega

/-- Evaluating a polynomial over `𝔽[Λ]` at algebraically independent elements of `A` is
injective into `A[Λ]`. -/
private theorem l42c_eval_ne_zero {𝔽 A : Type*} [Field 𝔽] [CommRing A] [IsDomain A] [Algebra 𝔽 A]
    {ι : Type*} {k : ℕ} (δa : Fin k → A) (hδ : AlgebraicIndependent 𝔽 δa)
    (cl : MvPolynomial (Fin k) (MvPolynomial ι 𝔽)) (hcl : cl ≠ 0) :
    MvPolynomial.eval₂ (MvPolynomial.map (algebraMap 𝔽 A)) (fun i => MvPolynomial.C (δa i)) cl ≠ 0 := by
  classical
  let y : Fin k ⊕ ι → MvPolynomial ι A :=
    Sum.elim (fun i => MvPolynomial.C (δa i)) MvPolynomial.X
  have hy : AlgebraicIndependent 𝔽 y := by
    have h := hδ.sumElim_comp (MvPolynomial.algebraicIndependent_X ι A)
    have h2 := h.comp (Equiv.sumComm (Fin k) ι) (Equiv.injective _)
    convert h2 using 1
    funext z
    rcases z with z | z <;> rfl
  have heq : MvPolynomial.eval₂ (MvPolynomial.map (algebraMap 𝔽 A))
      (fun i => MvPolynomial.C (δa i)) cl =
      MvPolynomial.aeval y ((MvPolynomial.sumAlgEquiv 𝔽 (Fin k) ι).symm cl) := by
    obtain ⟨Q, rfl⟩ := (MvPolynomial.sumAlgEquiv 𝔽 (Fin k) ι).surjective cl
    rw [AlgEquiv.symm_apply_apply]
    change ((MvPolynomial.eval₂Hom (MvPolynomial.map (algebraMap 𝔽 A))
      (fun i => MvPolynomial.C (δa i))).comp
      (MvPolynomial.sumAlgEquiv 𝔽 (Fin k) ι).toRingEquiv.toRingHom) Q =
      (MvPolynomial.aeval y).toRingHom Q
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [MvPolynomial.algebraMap_eq]
    · intro i
      rcases i with i | i <;> simp [y]
  rw [heq]
  intro h0
  apply hcl
  have := (algebraicIndependent_iff_injective_aeval.mp hy) (h0.trans (map_zero _).symm)
  exact (MvPolynomial.sumAlgEquiv 𝔽 (Fin k) ι).symm.injective (this.trans (map_zero _).symm)

/-- Algebraic independence of a family of the right size over which `A[Λ]` is algebraic. -/
private theorem l42c_indep_of_rel {𝔽 A : Type*} [Field 𝔽] [CommRing A] [IsDomain A] [Algebra 𝔽 A]
    {ι κ : Type} [Fintype ι] [Fintype κ] {m n : ℕ} (a : Fin m → A)
    (ha : Function.Surjective (MvPolynomial.aeval (R := 𝔽) a))
    (htr : Algebra.trdeg 𝔽 A = n) (hcard : Fintype.card κ = n + Fintype.card ι)
    (w : κ → MvPolynomial ι A) (hX : ∀ i, ∃ k, w k = MvPolynomial.X i)
    (hrel : ∀ j, ∃ p : Polynomial (MvPolynomial κ 𝔽),
      p.map (MvPolynomial.aeval w).toRingHom ≠ 0 ∧
      Polynomial.eval₂ (MvPolynomial.aeval w).toRingHom (MvPolynomial.C (a j)) p = 0) :
    AlgebraicIndependent 𝔽 w := by
  classical
  let B := MvPolynomial ι A
  let R' : Subalgebra 𝔽 B := Algebra.adjoin 𝔽 (Set.range w)
  have hR'mem : ∀ q, MvPolynomial.aeval w q ∈ R' := fun q => by
    show _ ∈ Algebra.adjoin 𝔽 (Set.range w)
    rw [← MvPolynomial.aeval_range]; exact ⟨q, rfl⟩
  let ψ : MvPolynomial κ 𝔽 →ₐ[𝔽] R' := (MvPolynomial.aeval w).codRestrict R' hR'mem
  let T : Subalgebra 𝔽 B := (Subalgebra.algebraicClosure R' B).restrictScalars 𝔽
  have hmemT : ∀ b : B, b ∈ T ↔ IsAlgebraic R' b := fun b => Iff.rfl
  have hR'T : ∀ b ∈ R', b ∈ T := fun b hb => by
    rw [hmemT]; exact isAlgebraic_algebraMap (⟨b, hb⟩ : R')
  have hgen : ∀ j, MvPolynomial.C (a j) ∈ T := by
    intro j
    obtain ⟨p, hp0, hp⟩ := hrel j
    rw [hmemT]
    refine ⟨p.map ψ.toRingHom, ?_, ?_⟩
    · intro h
      apply hp0
      have h2 := congrArg (Polynomial.map (R'.val.toRingHom)) h
      rw [Polynomial.map_map, Polynomial.map_zero] at h2
      exact h2
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact hp
  have hall : ∀ b : B, b ∈ T := by
    intro b
    induction b using MvPolynomial.induction_on with
    | C x =>
      obtain ⟨p, rfl⟩ := ha x
      have : MvPolynomial.C (MvPolynomial.aeval a p) =
          MvPolynomial.aeval (fun j => (MvPolynomial.C (a j) : B)) p := by
        induction p using MvPolynomial.induction_on with
        | C c => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p i hp => simp [hp]
      rw [this]
      have hle : Algebra.adjoin 𝔽 (Set.range (fun j => (MvPolynomial.C (a j) : B))) ≤ T :=
        Algebra.adjoin_le (Set.range_subset_iff.mpr hgen)
      exact hle (by rw [← MvPolynomial.aeval_range]; exact ⟨p, rfl⟩)
    | add p q hp hq => exact T.add_mem hp hq
    | mul_X p i hp =>
      refine T.mul_mem hp (hR'T _ ?_)
      obtain ⟨k, hk⟩ := hX i
      rw [← hk]; exact Algebra.subset_adjoin ⟨k, rfl⟩
  haveI : Algebra.IsAlgebraic R' B := ⟨fun b => (hmemT b).mp (hall b)⟩
  have hB : Algebra.trdeg 𝔽 B = (n : Cardinal) + Cardinal.lift (Cardinal.mk ι) := by
    rw [← trdeg_add_eq (A := B) 𝔽 A, htr, MvPolynomial.trdeg_of_isDomain]
  refine (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite 𝔽 w ?_).1
  rw [hB]
  simp [Cardinal.mk_fintype, hcard]

end L42cReduce

/-- The substitution `δ ↦ x_mark`, `λ_j ↦ Σ Λ_{jl} s_l`, `T ↦ s_l`, into polynomials in the generic
matrix `Λ` with coefficients in `𝔽[x]`. -/
noncomputable def l42cSubst (S : FrobSystem 𝔽) (ν : ℕ) (l : Fin (S.m - (S.h + 1))) :
    MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν) →+*
      MvPolynomial (Fin ν × Fin (S.m - (S.h + 1))) (MvPolynomial (Fin S.m) 𝔽) :=
  MvPolynomial.eval₂Hom (MvPolynomial.map (algebraMap 𝔽 (MvPolynomial (Fin S.m) 𝔽)))
    (Fin.append (Fin.append (fun i => MvPolynomial.C (MvPolynomial.X (S.mark i)))
      (fun j => ∑ l', MvPolynomial.X (j, l') * MvPolynomial.C (MvPolynomial.X (S.nonMarkIdx l'))))
      (fun _ => MvPolynomial.C (MvPolynomial.X (S.nonMarkIdx l))))

private lemma l42cSubst_eval (S : FrobSystem 𝔽) (ν : ℕ) (l : Fin (S.m - (S.h + 1)))
    (Λ : Fin ν → Fin (S.m - (S.h + 1)) → M) (x : Fin S.m → M)
    (Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν)) :
    MvPolynomial.eval₂ (MvPolynomial.aeval (R := 𝔽) x).toRingHom (fun il => Λ il.1 il.2)
      (l42cSubst S ν l Ψ) =
    eval (Fin.append (Fin.append (fun i => x (S.mark i))
      (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l))
      (MvPolynomial.map (l42cEv Λ) Ψ) := by
  let g : MvPolynomial (Fin ν × Fin (S.m - (S.h + 1))) (MvPolynomial (Fin S.m) 𝔽) →+* M :=
    MvPolynomial.eval₂Hom (MvPolynomial.aeval (R := 𝔽) x).toRingHom (fun il => Λ il.1 il.2)
  change (g.comp (l42cSubst S ν l)) Ψ = ((MvPolynomial.eval _).comp
    (MvPolynomial.map (l42cEv Λ))) Ψ
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, l42cSubst, MvPolynomial.eval₂Hom_C, MvPolynomial.map_C,
      MvPolynomial.eval_C, g, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map, l42cEv]
    congr 1
    ext a
    simp
  · intro i
    simp only [RingHom.comp_apply, l42cSubst, MvPolynomial.eval₂Hom_X', MvPolynomial.map_X,
      MvPolynomial.eval_X, g, MvPolynomial.coe_eval₂Hom]
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · refine Fin.addCases (fun a1 => ?_) (fun a2 => ?_) a
      · simp
      · simp [FrobSystem.nonMark]
    · simp [FrobSystem.nonMark]

abbrev l42cA (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) : Type _ :=
  MvPolynomial (Fin S.m) 𝔽 ⧸ MvPolynomial.vanishingIdeal 𝔽 V

abbrev l42cB (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) (ν : ℕ) : Type _ :=
  MvPolynomial (Fin ν × Fin (S.m - (S.h + 1))) (l42cA S V)

/-- The map `𝔽[Λ][δ, λ, T] → A[Λ]`, `A = 𝔽[x]/I_𝔽(V)`, whose kernel is the ideal of universal
relations of `(δ, λ, s_l)` on `V`. -/
noncomputable def l42cPhi (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) (ν : ℕ)
    (l : Fin (S.m - (S.h + 1))) :
    MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν) →+* l42cB S V ν :=
  (MvPolynomial.map (Ideal.Quotient.mk _)).comp (l42cSubst S ν l)

theorem l42c_ker_iff (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) (ν : ℕ)
    (l : Fin (S.m - (S.h + 1))) (Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν)) :
    l42cKer S V ν l Ψ ↔ l42cPhi S V ν l Ψ = 0 := by
  classical
  let I := MvPolynomial.vanishingIdeal 𝔽 V
  constructor
  · intro h
    refine MvPolynomial.ext _ _ fun α => ?_
    rw [l42cPhi, RingHom.comp_apply, MvPolynomial.coeff_map]
    change _ = (0 : MvPolynomial (Fin S.m) 𝔽 ⧸ I)
    refine Ideal.Quotient.eq_zero_iff_mem.mpr (MvPolynomial.mem_vanishingIdeal_iff.mpr ?_)
    intro x hx
    have hmap : MvPolynomial.map (MvPolynomial.aeval (R := 𝔽) x).toRingHom
        (l42cSubst S ν l Ψ) = 0 := by
      apply MvPolynomial.funext
      intro f
      rw [MvPolynomial.eval_map, map_zero]
      have := h (fun j l' => f (j, l')) x hx
      rw [← l42cSubst_eval] at this
      exact this
    have : (MvPolynomial.map (MvPolynomial.aeval (R := 𝔽) x).toRingHom
        (l42cSubst S ν l Ψ)).coeff α = 0 := by rw [hmap]; rfl
    rw [MvPolynomial.coeff_map] at this
    exact this
  · intro h Λ x hx
    rw [← l42cSubst_eval]
    have hc : ∀ α, (l42cSubst S ν l Ψ).coeff α ∈ I := by
      intro α
      have : (l42cPhi S V ν l Ψ).coeff α = 0 := by rw [h]; rfl
      rw [l42cPhi, RingHom.comp_apply, MvPolynomial.coeff_map] at this
      exact Ideal.Quotient.eq_zero_iff_mem.mp this
    rw [MvPolynomial.eval₂_eq]
    refine Finset.sum_eq_zero fun α _ => ?_
    have := (MvPolynomial.mem_vanishingIdeal_iff.mp (hc α)) x hx
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this ⊢
    rw [this, zero_mul]

/-- The universal relations among `(δ, λ, s_l)` on `V` form a prime ideal. -/
private theorem l42c_ker_ideal (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (hV : Var.IsIrredOver 𝔽 M V) (ν : ℕ) (l : Fin (S.m - (S.h + 1))) :
    ∃ 𝔞 : Ideal (MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν)), 𝔞.IsPrime ∧
      ∀ Ψ, Ψ ∈ 𝔞 ↔ l42cKer S V ν l Ψ := by
  haveI : (MvPolynomial.vanishingIdeal 𝔽 V).IsPrime := hV.2.2
  refine ⟨RingHom.ker (l42cPhi S V ν l), RingHom.ker_isPrime _, fun Ψ => ?_⟩
  rw [RingHom.mem_ker, l42c_ker_iff]

/-- The images of `δ, λ` (left) and of the generic matrix entries (right) in `A[Λ]`. -/
noncomputable def l42cW (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) (ν : ℕ) :
    Fin (S.h + 1 + ν) ⊕ (Fin ν × Fin (S.m - (S.h + 1))) → l42cB S V ν :=
  Sum.elim (Fin.append (fun i => MvPolynomial.C (Ideal.Quotient.mk _ (MvPolynomial.X (S.mark i))))
    (fun j => ∑ l', MvPolynomial.X (j, l') *
      MvPolynomial.C (Ideal.Quotient.mk _ (MvPolynomial.X (S.nonMarkIdx l')))))
    (fun il => MvPolynomial.X il)

private lemma l42cPhi_rename (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) (ν : ℕ)
    (l : Fin (S.m - (S.h + 1))) (Q : MvPolynomial (Fin (S.h + 1 + ν)) (L42Lam S ν)) :
    l42cPhi S V ν l (MvPolynomial.rename Fin.castSucc Q) =
      MvPolynomial.aeval (l42cW S V ν)
        ((MvPolynomial.sumAlgEquiv 𝔽 (Fin (S.h + 1 + ν)) _).symm Q) := by
  obtain ⟨Q, rfl⟩ := (MvPolynomial.sumAlgEquiv 𝔽 (Fin (S.h + 1 + ν))
    (Fin ν × Fin (S.m - (S.h + 1)))).surjective Q
  rw [AlgEquiv.symm_apply_apply]
  change ((l42cPhi S V ν l).comp ((MvPolynomial.rename Fin.castSucc).toRingHom.comp
    (MvPolynomial.sumAlgEquiv 𝔽 _ _).toRingEquiv.toRingHom)) Q =
    (MvPolynomial.aeval (l42cW S V ν)).toRingHom Q
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, AlgEquiv.coe_toRingEquiv, MvPolynomial.sumAlgEquiv_C_inl,
      AlgHom.toRingHom_eq_coe, MvPolynomial.rename_C, MvPolynomial.aeval_C, l42cPhi, l42cSubst,
      MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, MvPolynomial.map_C]
    rfl
  · intro i
    rcases i with i | il
    · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, AlgEquiv.coe_toRingEquiv, MvPolynomial.sumAlgEquiv_X_inl,
        AlgHom.toRingHom_eq_coe, MvPolynomial.rename_X, MvPolynomial.aeval_X, l42cPhi, l42cSubst,
        MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, l42cW, Sum.elim_inl]
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · rw [show (Fin.castAdd ν a).castSucc = Fin.castAdd 1 (Fin.castAdd ν a) from rfl,
          Fin.append_left, Fin.append_left, Fin.append_left]
        simp
      · rw [show (Fin.natAdd (S.h + 1) b).castSucc = Fin.castAdd 1 (Fin.natAdd (S.h + 1) b) from rfl,
          Fin.append_left, Fin.append_right, Fin.append_right]
        simp
    · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, AlgEquiv.coe_toRingEquiv, MvPolynomial.sumAlgEquiv_X_inr,
        AlgHom.toRingHom_eq_coe, MvPolynomial.rename_C, MvPolynomial.aeval_X, l42cPhi, l42cSubst,
        MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, l42cW, Sum.elim_inr, MvPolynomial.map_X]


/-- Polynomial form of `l42cPhi`: `T` is the polynomial variable, evaluated at `s_l`. -/
lemma l42cPhi_eq (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) (ν : ℕ)
    (l : Fin (S.m - (S.h + 1))) (Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν)) :
    l42cPhi S V ν l Ψ = Polynomial.eval₂ (MvPolynomial.aeval (l42cW S V ν)).toRingHom
      (MvPolynomial.C (Ideal.Quotient.mk _ (MvPolynomial.X (S.nonMarkIdx l))))
      ((l42cEquivLast _ _ Ψ).map
        (MvPolynomial.sumAlgEquiv 𝔽 (Fin (S.h + 1 + ν))
          (Fin ν × Fin (S.m - (S.h + 1)))).symm.toAlgHom.toRingHom) := by
  let σ : MvPolynomial (Fin (S.h + 1 + ν)) (L42Lam S ν) →+* _ :=
    (MvPolynomial.sumAlgEquiv 𝔽 (Fin (S.h + 1 + ν))
      (Fin ν × Fin (S.m - (S.h + 1)))).symm.toAlgHom.toRingHom
  have hren : ∀ Q, Polynomial.eval₂ (MvPolynomial.aeval (l42cW S V ν)).toRingHom
      (MvPolynomial.C (Ideal.Quotient.mk _ (MvPolynomial.X (S.nonMarkIdx l))))
      ((l42cEquivLast _ _ (MvPolynomial.rename Fin.castSucc Q)).map σ) =
      l42cPhi S V ν l (MvPolynomial.rename Fin.castSucc Q) := by
    intro Q
    rw [l42cEquivLast_rename_castSucc, Polynomial.map_C, Polynomial.eval₂_C, l42cPhi_rename]
    rfl
  change l42cPhi S V ν l Ψ = ((Polynomial.eval₂RingHom (MvPolynomial.aeval (l42cW S V ν)).toRingHom
      (MvPolynomial.C (Ideal.Quotient.mk _ (MvPolynomial.X (S.nonMarkIdx l))))).comp
      ((Polynomial.mapRingHom σ).comp (l42cEquivLast _ _).toRingEquiv.toRingHom)) Ψ
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro r
    have h1 := hren (MvPolynomial.C r)
    rw [MvPolynomial.rename_C] at h1
    exact h1.symm
  · intro i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        AlgEquiv.coe_toRingEquiv, l42cEquivLast_X_last, Polynomial.coe_mapRingHom,
        Polynomial.map_X, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      simp only [l42cPhi, l42cSubst, RingHom.comp_apply, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X]
      rw [show Fin.last (S.h + 1 + ν) = Fin.natAdd (S.h + 1 + ν) (0 : Fin 1) from rfl,
        Fin.append_right, MvPolynomial.map_C]
    · have h1 := hren (MvPolynomial.X i')
      rw [MvPolynomial.rename_X] at h1
      exact h1.symm

/-- `MarkDominant` says the marking coordinates are algebraically independent in `A`. -/
private lemma l42c_mark_indep (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (hdom : S.MarkDominant V) :
    AlgebraicIndependent 𝔽 (fun i : Fin (S.h + 1) =>
      (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal 𝔽 V) (MvPolynomial.X (S.mark i)) :
        l42cA S V)) := by
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
  intro P hP
  apply hdom P
  intro x hx
  have hmk : MvPolynomial.aeval (fun i : Fin (S.h + 1) =>
      (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal 𝔽 V) (MvPolynomial.X (S.mark i)) :
        l42cA S V)) P =
      Ideal.Quotient.mkₐ 𝔽 (MvPolynomial.vanishingIdeal 𝔽 V) (MvPolynomial.rename S.mark P) := by
    rw [MvPolynomial.aeval_unique (Ideal.Quotient.mkₐ 𝔽 (MvPolynomial.vanishingIdeal 𝔽 V)),
      MvPolynomial.aeval_rename]
    rfl
  rw [hmk, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
    MvPolynomial.mem_vanishingIdeal_iff] at hP
  have := hP x hx
  rwa [MvPolynomial.aeval_rename] at this

/-- The image of a nonzero `λ`-free leading coefficient `cl(δ)` in `A[Λ]` is nonzero. -/
private lemma l42c_phi_lead_ne (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) (ν : ℕ) (l : Fin (S.m - (S.h + 1)))
    (cl : MvPolynomial (Fin (S.h + 1)) (L42Lam S ν)) (hcl : cl ≠ 0) :
    l42cPhi S V ν l (MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd 1 (Fin.castAdd ν i))
      cl) ≠ 0 := by
  haveI : (MvPolynomial.vanishingIdeal 𝔽 V).IsPrime := hV.2.2
  have heq : l42cPhi S V ν l (MvPolynomial.rename
      (fun i : Fin (S.h + 1) => Fin.castAdd 1 (Fin.castAdd ν i)) cl) =
      MvPolynomial.eval₂ (MvPolynomial.map (algebraMap 𝔽 (l42cA S V)))
        (fun i => MvPolynomial.C (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal 𝔽 V)
          (MvPolynomial.X (S.mark i)))) cl := by
    change ((l42cPhi S V ν l).comp (MvPolynomial.rename
      (fun i : Fin (S.h + 1) => Fin.castAdd 1 (Fin.castAdd ν i))).toRingHom) cl =
      (MvPolynomial.eval₂Hom (MvPolynomial.map (algebraMap 𝔽 (l42cA S V))) _) cl
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.rename_C, l42cPhi, l42cSubst, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_C, MvPolynomial.map_map]
      rfl
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.rename_X, l42cPhi, l42cSubst, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X, Fin.append_left, MvPolynomial.map_C]
  rw [heq]
  exact l42c_eval_ne_zero _ (l42c_mark_indep S V hdom) cl hcl

open scoped TensorProduct in
/-- Base-change invariance of the dimension of the coordinate ring of a closed set
(copy of `AffinoidCore.l9a_dim_zeroLocus_eq_aux`, not imported here). -/
private lemma l42c_dim_zeroLocus_eq_aux {F K : Type*} [Field F] [Field K] [IsAlgClosed K]
    [Algebra F K] {m : ℕ} (I : Ideal (MvPolynomial (Fin m) F)) :
    Var.dim (MvPolynomial.zeroLocus K I) = ringKrullDim (MvPolynomial (Fin m) F ⧸ I) := by
  classical
  let R := MvPolynomial (Fin m) F
  let B := MvPolynomial (Fin m) K
  let φ : R →+* B := MvPolynomial.map (algebraMap F K)
  have hzero : MvPolynomial.zeroLocus K I = MvPolynomial.zeroLocus K (I.map φ) := by
    ext x
    change (∀ p ∈ I, (MvPolynomial.aeval (R := F) x) p = 0) ↔
      (∀ p ∈ I.map φ, (MvPolynomial.aeval (R := K) x) p = 0)
    have hcomap : Ideal.comap φ
        (RingHom.ker (MvPolynomial.aeval (R := K) x).toRingHom) =
        RingHom.ker (MvPolynomial.aeval (R := F) x).toRingHom := by
      ext q
      simp only [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      rw [show (MvPolynomial.aeval (R := K) x) (φ q) =
          (MvPolynomial.aeval (R := F) x) q from
        MvPolynomial.aeval_map_algebraMap (A := K) x q]
    constructor
    · intro h p hp
      have hI : I ≤ Ideal.comap φ
          (RingHom.ker (MvPolynomial.aeval (R := K) x).toRingHom) := by
        rw [hcomap]
        exact h
      have hle : I.map φ ≤ RingHom.ker
          (MvPolynomial.aeval (R := K) x).toRingHom :=
        (Ideal.map_le_iff_le_comap).mpr hI
      exact hle hp
    · intro h q hq
      have hmem : φ q ∈ I.map φ := Ideal.mem_map_of_mem _ hq
      have hz := h (φ q) hmem
      rwa [show (MvPolynomial.aeval (R := K) x) (φ q) =
          (MvPolynomial.aeval (R := F) x) q from
        MvPolynomial.aeval_map_algebraMap (A := K) x q] at hz
  have hrad : MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K I) =
      (I.map φ).radical := by
    rw [hzero]
    exact MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := K) (I := I.map φ)
  let e1 : (R ⧸ I) ⊗[F] K ≃+* (R ⊗[F] K) ⧸ I.map (algebraMap R (R ⊗[F] K)) :=
    (Algebra.TensorProduct.quotientTensorEquiv (R := F) (S := F) (T := K) (A := R) I).toRingEquiv
  let ρ : R ⊗[F] K ≃+* B :=
    (Algebra.TensorProduct.comm F R K).toRingEquiv.trans
      (MvPolynomial.algebraTensorAlgEquiv F K).toRingEquiv
  have hρ : ∀ q : R, ρ (algebraMap R (R ⊗[F] K) q) = φ q := by
    intro q
    change (MvPolynomial.algebraTensorAlgEquiv F K)
      ((Algebra.TensorProduct.comm F R K) (algebraMap R (R ⊗[F] K) q)) = φ q
    have h1 : algebraMap R (R ⊗[F] K) q = q ⊗ₜ[F] (1 : K) := rfl
    rw [h1, Algebra.TensorProduct.comm_tmul]
    rw [show (MvPolynomial.algebraTensorAlgEquiv (σ := Fin m) F K) ((1 : K) ⊗ₜ[F] q) =
        (1 : K) • MvPolynomial.map (algebraMap F K) q from
      MvPolynomial.algebraTensorAlgEquiv_tmul (R := F) (A := K) (σ := Fin m) (1 : K) q]
    simp [φ]
  have hmap' : ρ.toRingHom.comp (algebraMap R (R ⊗[F] K)) = φ := by
    apply RingHom.ext
    intro q
    exact hρ q
  have hmap : I.map φ = (I.map (algebraMap R (R ⊗[F] K))).map ρ := by
    rw [← hmap']
    exact (Ideal.map_map (algebraMap R (R ⊗[F] K)) ρ.toRingHom).symm
  let e2 : (R ⊗[F] K ⧸ I.map (algebraMap R (R ⊗[F] K))) ≃+* (B ⧸ I.map φ) :=
    Ideal.quotientEquiv (I.map (algebraMap R (R ⊗[F] K))) (I.map φ) ρ hmap
  have hdim : ringKrullDim (B ⧸ I.map φ) = ringKrullDim (R ⧸ I) := by
    calc ringKrullDim (B ⧸ I.map φ)
        = ringKrullDim ((R ⊗[F] K) ⧸ I.map (algebraMap R (R ⊗[F] K))) :=
          (ringKrullDim_eq_of_ringEquiv e2).symm
      _ = ringKrullDim ((R ⧸ I) ⊗[F] K) :=
          (ringKrullDim_eq_of_ringEquiv e1).symm
      _ = ringKrullDim (K ⊗[F] (R ⧸ I)) :=
          ringKrullDim_eq_of_ringEquiv (Algebra.TensorProduct.comm F (R ⧸ I) K).toRingEquiv
      _ = ringKrullDim (R ⧸ I) :=
          TauCeti.ringKrullDim_tensorProduct_field_of_finiteType K (R ⧸ I)
  have hrad_dim : ringKrullDim (B ⧸ (I.map φ).radical) = ringKrullDim (B ⧸ I.map φ) := by
    rw [ringKrullDim_quotient, ringKrullDim_quotient, PrimeSpectrum.zeroLocus_radical]
  unfold Var.dim
  rw [hrad, hrad_dim]
  exact hdim

/-- `trdeg 𝔽 A = dim V` for the `𝔽`-coordinate ring `A` of `V`. -/
theorem l42c_trdeg_A (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (hV : Var.IsIrredOver 𝔽 M V) (ν : ℕ) (hdim : Var.dim V = (S.h + 1 + ν : ℕ)) :
    Algebra.trdeg 𝔽 (l42cA S V) = (S.h + 1 + ν : ℕ) := by
  haveI : (MvPolynomial.vanishingIdeal 𝔽 V).IsPrime := hV.2.2
  have hVeq : MvPolynomial.zeroLocus M (MvPolynomial.vanishingIdeal 𝔽 V) = V := by
    obtain ⟨J, hJ⟩ := hV.1
    apply Set.Subset.antisymm
    · rw [hJ]
      intro x hx p hp
      apply hx
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro y hy
      exact hy p hp
    · intro x hx p hp
      exact (MvPolynomial.mem_vanishingIdeal_iff.mp hp) x hx
  have hdimA : ringKrullDim (l42cA S V) = (S.h + 1 + ν : ℕ) := by
    rw [← hdim, ← hVeq, l42c_dim_zeroLocus_eq_aux, hVeq]
  exact (Var.ringKrullDim_eq_trdeg_of_fg (F := 𝔽) _).mp hdimA

/-- `δ, λ, Λ` are algebraically independent over `𝔽` in `A[Λ]` once every coordinate satisfies a
universal relation (transcendence degree count). -/
private theorem l42c_W_indep (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) (ν : ℕ)
    (hdim : Var.dim V = (S.h + 1 + ν : ℕ))
    (hall : ∀ l' : Fin (S.m - (S.h + 1)), ∃ (Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν))
      (cl : MvPolynomial (Fin (S.h + 1)) (L42Lam S ν)), l42cRel S V ν l' Ψ cl) :
    AlgebraicIndependent 𝔽 (l42cW S V ν) := by
  classical
  haveI : (MvPolynomial.vanishingIdeal 𝔽 V).IsPrime := hV.2.2
  let I := MvPolynomial.vanishingIdeal 𝔽 V
  refine l42c_indep_of_rel (𝔽 := 𝔽) (A := l42cA S V) (m := S.m) (n := S.h + 1 + ν)
    (fun j => Ideal.Quotient.mk I (MvPolynomial.X j)) ?_ (l42c_trdeg_A S V hV ν hdim) ?_
    (l42cW S V ν) (fun il => ⟨Sum.inr il, rfl⟩) ?_
  · intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨p, ?_⟩
    have := DFunLike.congr_fun (MvPolynomial.aeval_unique (Ideal.Quotient.mkₐ 𝔽 I)) p
    exact this.symm
  · simp [Fintype.card_sum, Fintype.card_prod]
  · intro j
    by_cases hj : (j : ℕ) < S.h + 1
    · refine ⟨Polynomial.X - Polynomial.C (MvPolynomial.X (Sum.inl (Fin.castAdd ν ⟨j, hj⟩))), ?_, ?_⟩
      · rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
        exact Polynomial.X_sub_C_ne_zero _
      · have hm : S.mark ⟨j, hj⟩ = j := Fin.ext rfl
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, l42cW,
          Sum.elim_inl, Fin.append_left, hm]
        exact sub_self _
    · let l' : Fin (S.m - (S.h + 1)) := ⟨(j : ℕ) - (S.h + 1), by have := j.isLt; omega⟩
      have hjl : S.nonMarkIdx l' = j := by
        apply Fin.ext; simp [l', FrobSystem.nonMarkIdx]; omega
      obtain ⟨Ψ, cl, hcl, ⟨d, R, hd, hΨ, hR⟩, hvan⟩ := hall l'
      have hφ : l42cPhi S V ν l' Ψ = 0 := (l42c_ker_iff S V ν l' Ψ).mp hvan
      rw [l42cPhi_eq] at hφ
      refine ⟨(l42cEquivLast _ _ Ψ).map (MvPolynomial.sumAlgEquiv 𝔽 (Fin (S.h + 1 + ν))
          (Fin ν × Fin (S.m - (S.h + 1)))).symm.toAlgHom.toRingHom, ?_, ?_⟩
      swap
      · rw [← hjl]; exact hφ
      · -- the coefficient at `d` is the image of `cl(δ)`, which is nonzero
        intro h0
        set e := l42cEquivLast (L42Lam S ν) (S.h + 1 + ν)
        have hcoeff : (e Ψ).coeff d = MvPolynomial.rename (Fin.castAdd ν) cl := by
          have hre : (e R).natDegree < d := by
            rw [l42cEquivLast_natDegree, MvPolynomial.degreeOf_lt_iff hd]; exact hR
          rw [hΨ, map_add, map_mul, map_pow, show (fun i : Fin (S.h + 1) =>
              Fin.castAdd 1 (Fin.castAdd ν i)) = Fin.castSucc ∘ Fin.castAdd ν from rfl,
            ← MvPolynomial.rename_rename, l42cEquivLast_rename_castSucc, l42cEquivLast_X_last,
            Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, if_pos rfl,
            Polynomial.coeff_eq_zero_of_natDegree_lt hre, add_zero]
        have h1 := congrArg (fun p : Polynomial (l42cB S V ν) => p.coeff d) h0
        simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at h1
        rw [hcoeff] at h1
        apply l42c_phi_lead_ne S V hV hdom ν l' cl hcl
        rw [show (fun i : Fin (S.h + 1) => Fin.castAdd 1 (Fin.castAdd ν i)) =
            Fin.castSucc ∘ Fin.castAdd ν from rfl, ← MvPolynomial.rename_rename, l42cPhi_rename]
        exact h1

/-- L4-2c helper A3 (independence of `δ, λ`). If every coordinate has a universal relation
(`l42cRel`, i.e. `x` is integral over `𝔽(Λ)[δ,λ]` up to a `δ`-denominator), then no nonzero
`T`-free polynomial lies in `𝔞`: `(δ, λ)` are algebraically independent over `𝔽(Λ)` on `V`, because
`trdeg 𝔽(Λ)(V) = dim V = h+1+ν` (`ringKrullDim_eq_trdeg_of_fg`, flat base change to `𝔽(Λ)`). -/
private theorem l42c_ker_indep (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) (ν : ℕ)
    (hdim : Var.dim V = (S.h + 1 + ν : ℕ))
    (hall : ∀ l' : Fin (S.m - (S.h + 1)), ∃ (Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν))
      (cl : MvPolynomial (Fin (S.h + 1)) (L42Lam S ν)), l42cRel S V ν l' Ψ cl)
    (l : Fin (S.m - (S.h + 1)))
    (Q : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν)) (hQ : Q ≠ 0)
    (hQT : ∀ μ ∈ Q.support, μ (Fin.last (S.h + 1 + ν)) = 0) : ¬ l42cKer S V ν l Q := by
  classical
  intro hK
  rw [l42c_ker_iff] at hK
  have hvars : (↑Q.vars : Set (Fin (S.h + 1 + ν + 1))) ⊆ Set.range Fin.castSucc := by
    intro j hj
    refine Fin.lastCases (fun hj => ?_) (fun i _ => ⟨i, rfl⟩) j hj
    exfalso
    have h1 := MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hj
    have h2 : MvPolynomial.degreeOf (Fin.last (S.h + 1 + ν)) Q < 1 := by
      rw [MvPolynomial.degreeOf_lt_iff one_pos]
      intro μ hμ; rw [hQT μ hμ]; exact one_pos
    omega
  obtain ⟨Q', rfl⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range Q Fin.castSucc
    (Fin.castSucc_injective _) hvars
  rw [l42cPhi_rename] at hK
  have hind := l42c_W_indep S V hV hdom ν hdim hall
  have h0 := (algebraicIndependent_iff_injective_aeval.mp hind) (hK.trans (map_zero _).symm)
  have h1 := (MvPolynomial.sumAlgEquiv 𝔽 _ _).symm.injective (h0.trans (map_zero _).symm)
  exact hQ (by rw [h1, map_zero])

/-- L4-2c helper A4 (Gauss/minimal polynomial reduction; pure algebra). Given `δ, λ` independent
(helper A3's conclusion), a universal relation `(Ψ₀, cl₀)` with `λ`-free leading coefficient and any
nonzero `Ψ₁ ∈ 𝔞`, there is a universal relation `(Ψ, cl)` with `Ψ.totalDegree ≤ Ψ₁.totalDegree`.
Proof: `𝔞` is prime (`V` irreducible over `𝔽`) and `𝔞 ∩ 𝔽(Λ)[δ,λ] = 0`, so over
`K' = 𝔽(Λ)(δ,λ)` the ideal `𝔞 K'[T]` is generated by the minimal polynomial `μ` of `T`; let `P` be
its primitive part in the UFD `𝔽(Λ)[δ,λ][T]` (Gauss). Then `P ∣ Ψ₁` and `P ∣ Ψ₀`, so
`deg P ≤ deg Ψ₁`, `lc_T(P) ∣ cl₀` is `λ`-free, and `P` times a common denominator in `𝔽[Λ]` is `Ψ`. -/
private theorem l42c_ker_reduce (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (hV : Var.IsIrredOver 𝔽 M V) (ν : ℕ) (l : Fin (S.m - (S.h + 1)))
    (hindep : ∀ Q : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν), Q ≠ 0 →
      (∀ μ ∈ Q.support, μ (Fin.last (S.h + 1 + ν)) = 0) → ¬ l42cKer S V ν l Q)
    (Ψ₀ : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν))
    (cl₀ : MvPolynomial (Fin (S.h + 1)) (L42Lam S ν)) (h0 : l42cRel S V ν l Ψ₀ cl₀)
    (Ψ₁ : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν)) (h1ne : Ψ₁ ≠ 0)
    (h1 : l42cKer S V ν l Ψ₁) :
    ∃ (Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν))
      (cl : MvPolynomial (Fin (S.h + 1)) (L42Lam S ν)),
      l42cRel S V ν l Ψ cl ∧ Ψ.totalDegree ≤ Ψ₁.totalDegree := by
  classical
  obtain ⟨𝔞, h𝔞, hmem⟩ := l42c_ker_ideal S V hV ν l
  obtain ⟨hcl0, ⟨d₀, R₀, hd₀, hΨ₀, hR₀⟩, hvan0⟩ := h0
  obtain ⟨Ψ, hΨ𝔞, cl, hcl, hshape, hdeg⟩ := l42c_reduce_core (k := S.h + 1) (ν := ν) 𝔞 h𝔞
    (fun Q hQ hQT => by
      by_contra hne
      exact hindep Q hne hQT ((hmem Q).mp hQ))
    Ψ₀ ((hmem _).mpr hvan0) cl₀ hcl0 d₀ R₀ hd₀ hΨ₀ hR₀ Ψ₁ ((hmem _).mpr h1) h1ne
  exact ⟨Ψ, cl, ⟨hcl, hshape, (hmem Ψ).mp hΨ𝔞⟩, hdeg⟩

/-- Every coordinate index is a marking or a non-marking index. -/
private lemma l42c_mark_or_nonMark (S : FrobSystem 𝔽) (i : Fin S.m) :
    (∃ j, S.mark j = i) ∨ ∃ l', S.nonMarkIdx l' = i := by
  by_cases hi : (i : ℕ) < S.h + 1
  · exact Or.inl ⟨⟨i, hi⟩, Fin.ext (by simp [FrobSystem.mark])⟩
  · refine Or.inr ⟨⟨(i : ℕ) - (S.h + 1), by have := i.2; omega⟩, Fin.ext ?_⟩
    simp [FrobSystem.nonMarkIdx]
    omega

/-- The `𝔽`-coordinate ring of `V` is generated by the marking and non-marking coordinates. -/
private lemma l42c_gen (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) :
    Algebra.adjoin 𝔽 (Set.range (fun i : Fin (S.h + 1) =>
        (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal 𝔽 V) (MvPolynomial.X (S.mark i)) :
          l42cA S V)) ∪
      Set.range (fun l' : Fin (S.m - (S.h + 1)) =>
        (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal 𝔽 V) (MvPolynomial.X (S.nonMarkIdx l')) :
          l42cA S V))) = ⊤ := by
  rw [eq_top_iff]
  rintro a -
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction p using MvPolynomial.induction_on with
  | C c => exact Subalgebra.algebraMap_mem _ c
  | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
  | mul_X p i hp =>
    rw [map_mul]
    refine Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ?_)
    rcases l42c_mark_or_nonMark S i with ⟨j, rfl⟩ | ⟨l', rfl⟩
    · exact Or.inl ⟨j, rfl⟩
    · exact Or.inr ⟨l', rfl⟩

/-- The evaluation of `l42cPhi_eq` is the evaluation `chiA` of `NoetherTransport`. -/
private lemma l42c_chiA_eq (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) (ν : ℕ) :
    (MvPolynomial.aeval (l42cW S V ν)).toRingHom.comp
      (MvPolynomial.sumAlgEquiv 𝔽 (Fin (S.h + 1 + ν))
        (Fin ν × Fin (S.m - (S.h + 1)))).symm.toAlgHom.toRingHom =
      NoetherTransport.chiA (ν := ν)
        (fun i : Fin (S.h + 1) =>
          (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal 𝔽 V) (MvPolynomial.X (S.mark i)) :
            l42cA S V))
        (fun l' : Fin (S.m - (S.h + 1)) =>
          (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal 𝔽 V)
            (MvPolynomial.X (S.nonMarkIdx l')) : l42cA S V)) := by
  apply MvPolynomial.ringHom_ext'
  · apply MvPolynomial.ringHom_ext
    · intro a
      simp [NoetherTransport.chiA]
    · intro il
      simp [NoetherTransport.chiA, l42cW]
  · intro i
    change MvPolynomial.aeval (l42cW S V ν)
      ((MvPolynomial.sumAlgEquiv 𝔽 _ _).symm (MvPolynomial.X i)) = _
    rw [MvPolynomial.sumAlgEquiv_symm_X, MvPolynomial.aeval_X]
    simp [NoetherTransport.chiA, l42cW]

/-- L4-2c helper A1 (generic Noether position, no degree bound; this is the old
`l42c_generic_finite`). Every non-marking coordinate satisfies a universal relation of the shape of
`l42cRel`.  Proof: `NoetherTransport.exists_relation` (which applies
`GenericNoether.exists_universal_relation_of_generic_finite` to `K = 𝔽(δ)` and the localization
`B` of the coordinate ring at `𝔽[δ] ∖ 0`, a domain of Krull dimension `ν` by `l42c_trdeg_A`, and
clears the `𝔽[δ]`-denominators), then `l42cPhi_eq` and `l42c_ker_iff`. -/
private theorem l42c_universal_unbounded (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) (ν : ℕ)
    (hdim : Var.dim V = (S.h + 1 + ν : ℕ)) (l : Fin (S.m - (S.h + 1))) :
    ∃ (Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν))
      (cl : MvPolynomial (Fin (S.h + 1)) (L42Lam S ν)), l42cRel S V ν l Ψ cl := by
  classical
  haveI : (MvPolynomial.vanishingIdeal 𝔽 V).IsPrime := hV.2.2
  obtain ⟨cl, hcl, D, P, hD, hPD, hPhigh, hPev⟩ :=
    NoetherTransport.exists_relation (𝔽 := 𝔽) (A := l42cA S V) (k := S.h + 1) (ν := ν)
      (Nat.succ_pos _) _ (l42c_mark_indep S V hdom) _ (l42c_gen S V)
      (l42c_trdeg_A S V hV ν hdim) l
  set e := l42cEquivLast (L42Lam S ν) (S.h + 1 + ν) with he
  have hren : ∀ c : MvPolynomial (Fin (S.h + 1)) (L42Lam S ν),
      MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd 1 (Fin.castAdd ν i)) c =
        MvPolynomial.rename Fin.castSucc (MvPolynomial.rename (Fin.castAdd ν) c) := by
    intro c; rw [MvPolynomial.rename_rename]; rfl
  have hsymmC : ∀ c, e.symm (Polynomial.C c) = MvPolynomial.rename Fin.castSucc c := by
    intro c; rw [AlgEquiv.symm_apply_eq, he, l42cEquivLast_rename_castSucc]
  have hsymmX : e.symm Polynomial.X = MvPolynomial.X (Fin.last (S.h + 1 + ν)) := by
    rw [AlgEquiv.symm_apply_eq, he, l42cEquivLast_X_last]
  have hsupp : ∀ (Q : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν)), ∀ μ ∈ Q.support,
      μ (Fin.last (S.h + 1 + ν)) ≤ (e Q).natDegree := by
    intro Q μ hμ
    rw [he, l42cEquivLast_natDegree]
    exact MvPolynomial.monomial_le_degreeOf _ hμ
  have hcl' : MvPolynomial.rename (Fin.castAdd ν) cl ≠ 0 := by
    intro h0; apply hcl
    exact MvPolynomial.rename_injective _ (Fin.castAdd_injective _ _) (h0.trans (map_zero _).symm)
  have hdeg : P.natDegree = D := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      exact hPhigh j (by exact_mod_cast hj)
    · rw [hPD]; exact hcl'
  have hlead : P.leadingCoeff = MvPolynomial.rename (Fin.castAdd ν) cl := by
    rw [Polynomial.leadingCoeff, hdeg, hPD]
  refine ⟨e.symm P, cl, hcl, ⟨P.natDegree, e.symm P.eraseLead, by omega, ?_, ?_⟩, ?_⟩
  · conv_lhs => rw [← Polynomial.eraseLead_add_C_mul_X_pow P]
    rw [map_add, map_mul, map_pow, hsymmC, hsymmX, hlead, hren, add_comm (e.symm P.eraseLead)]
  · intro μ hμ
    have h1 := hsupp _ μ hμ
    rw [AlgEquiv.apply_symm_apply] at h1
    rcases Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero P with h | h
    · omega
    · rw [h, map_zero] at hμ; simp at hμ
  · refine (l42c_ker_iff S V ν l _).mpr ?_
    rw [l42cPhi_eq, AlgEquiv.apply_symm_apply, Polynomial.eval₂_map, l42c_chiA_eq]
    exact hPev

/-- L4-2c helper A (effective Noether position, degree in the `(δ, λ, T)` variables only).
The universal relation of `l42c_universal` can be chosen with total degree (in `δ, λ, T`, with
coefficients in `𝔽[Λ]`) at most `l42cBound S Δ c`; no bound on the `Λ`-degrees is claimed.
Suggested proof (see the proof sketch in the commit message / board): (i) pigeonhole with
`Var.HF_le` (`HF_V(E) ≤ 2^m (max 1 Δ)^m (E+1)^{h+1+ν}`) gives a nonzero element `Ψ₁` of the kernel
of `𝔽(Λ)[δ,λ,T]_{≤E} → 𝔽(Λ)[V]` once `E ≳ Δ^m`; (ii) the relation ideal `𝔭` of
`(δ, λ, T)` in `𝔽[Λ][V]` is a height-one prime of a UFD, hence principal `(P)`; `Ψ₁ ∈ 𝔭` so
`deg P ≤ E`; (iii) `GenericNoether.exists_universal_relation_of_generic_finite` (with
`K = 𝔽(δ)`) gives a relation with leading coefficient `cl₀(δ, Λ)` free of `λ`, and `P ∣` it
forces the `T`-leading coefficient of `P` to be free of `λ`. -/
private theorem l42c_relation_bounded (S : FrobSystem 𝔽) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ (V : Set (Fin S.m → M))
      (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) (Δ ν : ℕ)
      (hdeg : Var.deg V ≤ Δ) (hdim : Var.dim V = (S.h + 1 + ν : ℕ))
      (l : Fin (S.m - (S.h + 1))),
      ∃ (Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν))
        (cl : MvPolynomial (Fin (S.h + 1)) (L42Lam S ν)),
        l42cRel S V ν l Ψ cl ∧ Ψ.totalDegree ≤ l42cBound S Δ c := by
  obtain ⟨c, hc, hsmall⟩ := l42c_ker_small (M := M) S
  refine ⟨c, hc, ?_⟩
  intro V hV hdom Δ ν hdeg hdim l
  obtain ⟨Ψ₁, h1ne, h1, h1deg⟩ := hsmall V hV Δ ν hdeg hdim l
  have hall := fun l' => l42c_universal_unbounded (M := M) S V hV hdom ν hdim l'
  obtain ⟨Ψ₀, cl₀, h0⟩ := hall l
  have hindep := fun Q hQ hQT => l42c_ker_indep (M := M) S V hV hdom ν hdim hall l Q hQ hQT
  obtain ⟨Ψ, cl, hrel, hdegΨ⟩ := l42c_ker_reduce (M := M) S V hV ν l hindep Ψ₀ cl₀ h0 Ψ₁ h1ne h1
  exact ⟨Ψ, cl, hrel, hdegΨ.trans h1deg⟩

/-- The embedding of the `δ` variables into the `(δ, λ, T)` variables is injective. -/
private lemma l42c_emb_injective (h ν : ℕ) :
    Function.Injective
      (fun i : Fin (h + 1) => (Fin.castAdd 1 (Fin.castAdd ν i) : Fin (h + 1 + ν + 1))) := by
  intro a b hab
  simpa [Fin.ext_iff] using hab

/-- A `λ`-free column is the monomial `δ^{δpart} T^{f_T}`. -/
private lemma l42cMon_split (S : FrobSystem 𝔽) (ν B : ℕ) (f : L42Col S ν B)
    (hf : l42cLamFree S ν B f) :
    l42cMon f = Finsupp.mapDomain (fun i : Fin (S.h + 1) => Fin.castAdd 1 (Fin.castAdd ν i))
        (l42cDelta S ν B f) +
      Finsupp.single (Fin.last (S.h + 1 + ν)) (f (Fin.last (S.h + 1 + ν)) : ℕ) := by
  ext i
  rw [Finsupp.add_apply, l42cMon_apply]
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · rw [Finsupp.mapDomain_of_notMem_range, Finsupp.single_eq_same, zero_add]
    rintro ⟨k, hk⟩
    simp [Fin.ext_iff] at hk
    omega
  · refine Fin.addCases (fun k => ?_) (fun j => ?_) i'
    · have hk : (Fin.castSucc (Fin.castAdd ν k) : Fin (S.h + 1 + ν + 1)) =
          (fun i : Fin (S.h + 1) => Fin.castAdd 1 (Fin.castAdd ν i)) k := rfl
      rw [hk, Finsupp.mapDomain_apply_of_injective (l42c_emb_injective _ _),
        Finsupp.single_eq_of_ne (by simp [Fin.ext_iff]; omega)]
      simp [l42cDelta]
    · rw [Finsupp.mapDomain_of_notMem_range, Finsupp.single_eq_of_ne (by simp [Fin.ext_iff]; omega)]
      · rw [add_zero]
        exact hf j
      · rintro ⟨k, hk⟩
        simp [Fin.ext_iff] at hk
        omega

/-- L4-2c helper B4 (coefficients of a shaped relation). If `Ψ = rename cl * T^d + R` with
`T`-degree of `R` below `d` and `Ψ.totalDegree ≤ B`, then: (i) the coefficient of every column not
admissible for `d` vanishes; (ii) on `λ`-free columns with `T`-exponent `d`, the coefficient is
`cl.coeff` of the `δ`-part; (iii) each nonzero coefficient of `cl` is realised by such a column.
Sorried; statement-first. -/
private lemma l42c_shape_coeff (S : FrobSystem 𝔽) (ν B d : ℕ)
    (Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν))
    (cl : MvPolynomial (Fin (S.h + 1)) (L42Lam S ν))
    (R : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν))
    (hΨ : Ψ = MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd 1 (Fin.castAdd ν i)) cl *
      MvPolynomial.X (Fin.last (S.h + 1 + ν)) ^ d + R)
    (hR : ∀ μ ∈ R.support, μ (Fin.last (S.h + 1 + ν)) < d) (hdeg : Ψ.totalDegree ≤ B) :
    (∀ f : L42Col S ν B, ¬ l42cAllowed S ν B d f → Ψ.coeff (l42cMon f) = 0) ∧
    (∀ f : L42Col S ν B, l42cLamFree S ν B f → (f (Fin.last (S.h + 1 + ν)) : ℕ) = d →
      Ψ.coeff (l42cMon f) = cl.coeff (l42cDelta S ν B f)) ∧
    (∀ α : Fin (S.h + 1) →₀ ℕ, cl.coeff α ≠ 0 → ∃ f : L42Col S ν B,
      l42cAllowed S ν B d f ∧ l42cLamFree S ν B f ∧
      (f (Fin.last (S.h + 1 + ν)) : ℕ) = d ∧ l42cDelta S ν B f = α) := by
  classical
  set emb : Fin (S.h + 1) → Fin (S.h + 1 + ν + 1) :=
    fun i => Fin.castAdd 1 (Fin.castAdd ν i) with hemb
  set T : Fin (S.h + 1 + ν + 1) := Fin.last (S.h + 1 + ν) with hTdef
  have hinj : Function.Injective emb := l42c_emb_injective _ _
  have hcoeff : ∀ μ : Fin (S.h + 1 + ν + 1) →₀ ℕ, d ≤ μ T →
      Ψ.coeff μ = (MvPolynomial.rename emb cl).coeff (μ - Finsupp.single T d) := by
    intro μ hμ
    have hRμ : R.coeff μ = 0 := by
      by_contra h
      exact absurd (hR μ (MvPolynomial.mem_support_iff.mpr h)) (not_lt.mpr hμ)
    rw [hΨ, MvPolynomial.coeff_add, hRμ, add_zero, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.coeff_mul_monomial', if_pos (Finsupp.single_le_iff.mpr hμ), mul_one]
  have hTnot : T ∉ Set.range emb := by
    rintro ⟨k, hk⟩
    simp [emb, T, Fin.ext_iff] at hk
    omega
  have hLnot : ∀ j : Fin ν, Fin.castAdd 1 (Fin.natAdd (S.h + 1) j) ∉ Set.range emb := by
    rintro j ⟨k, hk⟩
    simp [emb, Fin.ext_iff] at hk
    omega
  have hsplit : ∀ f : L42Col S ν B, l42cLamFree S ν B f → (f T : ℕ) = d →
      l42cMon f - Finsupp.single T d = Finsupp.mapDomain emb (l42cDelta S ν B f) := by
    intro f hf hd
    rw [l42cMon_split S ν B f hf, ← hTdef, hd, add_tsub_cancel_right]
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    by_cases hB : (∑ i, (f i : ℕ)) ≤ B
    · have hdT : d ≤ (f T : ℕ) := by
        by_contra h
        exact hf ⟨hB, Or.inl (not_le.mp h)⟩
      rw [hcoeff _ (by rw [l42cMon_apply]; exact hdT)]
      apply MvPolynomial.coeff_rename_eq_zero
      intro u hu
      exfalso
      rcases lt_or_eq_of_le hdT with hlt | heq
      · have h1 := congrArg (fun μ => μ T) hu
        simp only [Finsupp.mapDomain_of_notMem_range u T hTnot, Finsupp.tsub_apply,
          Finsupp.single_eq_same, l42cMon_apply] at h1
        omega
      · have hnl : ¬ l42cLamFree S ν B f := fun hl => hf ⟨hB, Or.inr ⟨heq.symm, hl⟩⟩
        simp only [l42cLamFree, not_forall] at hnl
        obtain ⟨j, hj⟩ := hnl
        have h1 := congrArg (fun μ => μ (Fin.castAdd 1 (Fin.natAdd (S.h + 1) j))) hu
        simp only [Finsupp.mapDomain_of_notMem_range u _ (hLnot j), Finsupp.tsub_apply,
          l42cMon_apply] at h1
        rw [Finsupp.single_eq_of_ne (by simp [T, Fin.ext_iff]; omega)] at h1
        omega
    · apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      have := l42cMon_sum f
      simp only [Finsupp.sum] at this
      rw [this]
      omega
  · intro f hf hd
    rw [hcoeff _ (by rw [l42cMon_apply, hd]), hsplit f hf hd,
      MvPolynomial.coeff_rename_mapDomain _ hinj]
  · intro α hα
    set μ : Fin (S.h + 1 + ν + 1) →₀ ℕ := Finsupp.mapDomain emb α + Finsupp.single T d with hμ
    have hμT : μ T = d := by
      simp [μ, Finsupp.mapDomain_of_notMem_range α T hTnot]
    have hμc : Ψ.coeff μ = cl.coeff α := by
      rw [hcoeff μ hμT.ge, hμ, add_tsub_cancel_right, MvPolynomial.coeff_rename_mapDomain _ hinj]
    have hmem : μ ∈ Ψ.support := MvPolynomial.mem_support_iff.mpr (by rw [hμc]; exact hα)
    have hμB : ∑ i, μ i ≤ B := by
      rw [← l42c_finsupp_sum_eq]
      exact (MvPolynomial.le_totalDegree hmem).trans hdeg
    have hle : ∀ i, μ i ≤ B := fun i =>
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hμB
    refine ⟨fun i => ⟨μ i, Nat.lt_succ_of_le (hle i)⟩, ?_, ?_, ?_, ?_⟩
    · refine ⟨hμB, Or.inr ⟨hμT, ?_⟩⟩
      intro j
      have hj2 := j.2
      simp [μ, Finsupp.mapDomain_of_notMem_range α _ (hLnot j), T, Fin.ext_iff,
        Finsupp.single_apply] <;> omega
    · intro j
      have hj2 := j.2
      simp [μ, Finsupp.mapDomain_of_notMem_range α _ (hLnot j), T, Fin.ext_iff,
        Finsupp.single_apply] <;> omega
    · exact hμT
    · ext k
      have hk : (Fin.castAdd 1 (Fin.castAdd ν k) : Fin (S.h + 1 + ν + 1)) = emb k := rfl
      simp only [l42cDelta, Finsupp.coe_equivFunOnFinite_symm]
      rw [hk, hμ, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective hinj,
        Finsupp.single_eq_of_ne (by simp [emb, T, Fin.ext_iff]; omega), add_zero]

/-- L4-2c helper B5 (rebuilding a relation from admissible coefficients). Given coefficients
`v` supported on the columns admissible for `d`, with `(v f).totalDegree ≤ D`, the polynomial
`Ψ' = ∑ f, monomial (l42cMon f) (v f)` has the shape `rename cl' * T^d + R'` with `cl'` the
`λ`-free part, `Ψ'.totalDegree ≤ B`, `Ψ'.coeff (l42cMon f) = v f`, the coefficients of `cl'` have
total degree `≤ D`, and `cl'.coeff (l42cDelta f) = v f` on `λ`-free columns with `T`-exponent `d`.
Sorried; statement-first. -/
private lemma l42c_build (S : FrobSystem 𝔽) (ν B d D : ℕ) (v : L42Col S ν B → L42Lam S ν)
    (hv : ∀ f, ¬ l42cAllowed S ν B d f → v f = 0) (hvD : ∀ f, (v f).totalDegree ≤ D) :
    ∃ (Ψ' : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν))
      (cl' : MvPolynomial (Fin (S.h + 1)) (L42Lam S ν)),
      (∀ f, Ψ'.coeff (l42cMon f) = v f) ∧
      (∃ R : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν),
        Ψ' = MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd 1 (Fin.castAdd ν i)) cl' *
          MvPolynomial.X (Fin.last (S.h + 1 + ν)) ^ d + R ∧
        (∀ μ ∈ R.support, μ (Fin.last (S.h + 1 + ν)) < d)) ∧
      Ψ'.totalDegree ≤ B ∧
      (∀ β, (cl'.coeff β).totalDegree ≤ D) ∧
      (∀ f, l42cLamFree S ν B f → (f (Fin.last (S.h + 1 + ν)) : ℕ) = d →
        cl'.coeff (l42cDelta S ν B f) = v f) := by
  classical
  set emb : Fin (S.h + 1) → Fin (S.h + 1 + ν + 1) :=
    fun i => Fin.castAdd 1 (Fin.castAdd ν i) with hemb
  set T : Fin (S.h + 1 + ν + 1) := Fin.last (S.h + 1 + ν) with hTdef
  set G : Finset (L42Col S ν B) :=
    Finset.univ.filter (fun f => l42cLamFree S ν B f ∧ (f T : ℕ) = d) with hG
  set L : Finset (L42Col S ν B) := Finset.univ.filter (fun f => (f T : ℕ) < d) with hL
  have hmonInj : Function.Injective (fun f : L42Col S ν B => l42cMon f) := by
    intro f g h
    funext i
    apply Fin.ext
    have := congrArg (fun μ => μ i) h
    simpa [l42cMon_apply] using this
  have hδinj : ∀ f ∈ G, ∀ g ∈ G, l42cDelta S ν B f = l42cDelta S ν B g → f = g := by
    intro f hf g hg hfg
    obtain ⟨hfl, hfd⟩ := (Finset.mem_filter.mp hf).2
    obtain ⟨hgl, hgd⟩ := (Finset.mem_filter.mp hg).2
    apply hmonInj
    show l42cMon f = l42cMon g
    rw [l42cMon_split S ν B f hfl, l42cMon_split S ν B g hgl, ← hTdef, hfd, hgd, hfg]
  refine ⟨∑ f, MvPolynomial.monomial (l42cMon f) (v f),
    ∑ f ∈ G, MvPolynomial.monomial (l42cDelta S ν B f) (v f), ?_,
    ⟨∑ f ∈ L, MvPolynomial.monomial (l42cMon f) (v f), ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro g
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single_of_mem g (Finset.mem_univ g) (fun f _ hfg => if_neg
      (fun h => hfg (hmonInj h))), if_pos rfl]
  · have hG' : ∑ f ∈ Finset.univ.filter (fun f => ¬ (f T : ℕ) < d),
          MvPolynomial.monomial (l42cMon f) (v f) =
        ∑ f ∈ G, MvPolynomial.monomial (l42cMon f) (v f) := by
      rw [Finset.sum_filter, hG, Finset.sum_filter]
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hvf : v f = 0
      · simp [hvf]
      have ha : l42cAllowed S ν B d f := by
        by_contra h
        exact hvf (hv f h)
      by_cases hlt : (f T : ℕ) < d
      · rw [if_neg (not_not.mpr hlt), if_neg (fun h => by omega)]
      · rcases ha.2 with h | h
        · exact absurd h hlt
        · rw [if_pos hlt, if_pos ⟨h.2, h.1⟩]
    have hren : MvPolynomial.rename emb (∑ f ∈ G, MvPolynomial.monomial (l42cDelta S ν B f) (v f)) *
        MvPolynomial.X T ^ d = ∑ f ∈ G, MvPolynomial.monomial (l42cMon f) (v f) := by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun f hf => ?_
      obtain ⟨hfl, hfd⟩ := (Finset.mem_filter.mp hf).2
      rw [MvPolynomial.rename_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul, mul_one, l42cMon_split S ν B f hfl, ← hTdef, hfd]
    rw [hren, ← hG', ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun f => (f T : ℕ) < d)]
    exact add_comm _ _
  · intro μ hμ
    obtain ⟨f, hfL, hμf⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hμ)
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hμf), l42cMon_apply]
    exact (Finset.mem_filter.mp hfL).2
  · refine MvPolynomial.totalDegree_finsetSum_le fun f _ => ?_
    by_cases hvf : v f = 0
    · simp [hvf]
    rw [MvPolynomial.totalDegree_monomial _ hvf, l42cMon_sum]
    by_contra h
    exact hvf (hv f (fun ha => h ha.1))
  · intro β
    rw [MvPolynomial.coeff_sum]
    refine MvPolynomial.totalDegree_finsetSum_le fun f _ => ?_
    rw [MvPolynomial.coeff_monomial]
    split_ifs
    · exact hvD f
    · simp
  · intro g hgl hgd
    have hgG : g ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgl, hgd⟩
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single_of_mem g hgG (fun f hf hfg => if_neg
      (fun h => hfg (hδinj f hf g hgG h))), if_pos rfl]

/-- L4-2c helper B (Cramer degree reduction). A universal relation `Ψ` of `(δ,λ,T)`-degree `≤ B`
(any `Λ`-degrees) yields another one whose leading coefficient `cl'` has `Λ`-degree at most
`(max 1 Δ * (B+1) * (m+1))^c`, `c` depending only on `S`. Proof: the monomials `δ^α λ^β T^k`
(`k < d`, plus `δ^α T^d`), `|α|+|β|+k ≤ B`, map to `𝔽[Λ] ⊗ 𝔽[x]_{≤B}/I(V)_{≤B}` (a free module of
rank `r = HF_V(B) ≤ 2^m (max 1 Δ)^m (B+1)^{h+1+ν}`, `Var.HF_le`), with matrix entries of
`Λ`-degree `≤ B`; the coefficient vector of `Ψ` is a kernel vector with nonzero `cl` entry `j`;
choose a maximal nonzero minor avoiding column `j` (`exists_nonzero_maximal_minor` over
`Frac 𝔽[Λ]`) and apply `exists_cramer_kernel` (Hermann.lean): degrees `≤ rank * B ≤ r * B`. -/
private theorem l42c_cramer (S : FrobSystem 𝔽) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ (V : Set (Fin S.m → M))
      (hV : Var.IsIrredOver 𝔽 M V) (Δ ν : ℕ)
      (hdeg : Var.deg V ≤ Δ) (hdim : Var.dim V = (S.h + 1 + ν : ℕ))
      (l : Fin (S.m - (S.h + 1))) (B : ℕ)
      (Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν))
      (cl : MvPolynomial (Fin (S.h + 1)) (L42Lam S ν)),
      l42cRel S V ν l Ψ cl → Ψ.totalDegree ≤ B →
      ∃ (Ψ' : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν))
        (cl' : MvPolynomial (Fin (S.h + 1)) (L42Lam S ν)),
        l42cRel S V ν l Ψ' cl' ∧
        ∀ μ, (cl'.coeff μ).totalDegree ≤ (max 1 Δ * (B + 1) * (S.m + 1)) ^ c := by
  refine ⟨3 * S.m + 1, by omega, ?_⟩
  intro V hV Δ ν hdeg hdim l B Ψ cl hrel hΨB
  obtain ⟨hne, ⟨d, R, hd, hΨ, hR⟩, hvan⟩ := hrel
  obtain ⟨A, hAdeg, hAiff⟩ := l42c_matrix S hV ν B l
  obtain ⟨hshape0, hshape1, hshape2⟩ := l42c_shape_coeff S ν B d Ψ cl R hΨ hR hΨB
  obtain ⟨α0, hα0⟩ : ∃ α, cl.coeff α ≠ 0 := MvPolynomial.ne_zero_iff.mp hne
  obtain ⟨j, hjA, hjL, hjd, hjα⟩ := hshape2 α0 hα0
  classical
  set S0 : Finset (L42Col S ν B) := Finset.univ.filter (fun f => l42cAllowed S ν B d f) with hS0
  have hjS0 : j ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjA⟩
  have hvj : (fun f => Ψ.coeff (l42cMon f)) j ≠ 0 := by
    show Ψ.coeff (l42cMon j) ≠ 0
    rw [hshape1 j hjL hjd, hjα]
    exact hα0
  have hv0 : A.mulVec (fun f => Ψ.coeff (l42cMon f)) = 0 := (hAiff Ψ hΨB).mp hvan
  have hsupp : ∀ f, f ∉ S0 → (fun f => Ψ.coeff (l42cMon f)) f = 0 := by
    intro f hf
    apply hshape0 f
    intro hA'
    exact hf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA'⟩)
  obtain ⟨v, hAv, hvS0, hvj', hvdeg⟩ := l42c_linalg A hAdeg S0 _ hv0 hsupp j hjS0 hvj
  have hvA : ∀ f, ¬ l42cAllowed S ν B d f → v f = 0 := fun f hf =>
    hvS0 f (fun hmem => hf (Finset.mem_filter.mp hmem).2)
  obtain ⟨Ψ', cl', hcoeff, ⟨R', hΨ', hR'⟩, hdegΨ', hcldeg, hcl'val⟩ :=
    l42c_build S ν B d (Var.HF 𝔽 V B * B) v hvA hvdeg
  have hcl'ne : cl' ≠ 0 := by
    intro h0
    apply hvj'
    rw [← hcl'val j hjL hjd, h0]
    simp
  have hvan' : A.mulVec (fun f => Ψ'.coeff (l42cMon f)) = 0 := by
    have hfun : (fun f => Ψ'.coeff (l42cMon f)) = v := funext hcoeff
    rw [hfun]
    exact hAv
  refine ⟨Ψ', cl', ⟨hcl'ne, ⟨d, R', hd, hΨ', hR'⟩, (hAiff Ψ' hdegΨ').mpr hvan'⟩, ?_⟩
  intro μ
  refine (hcldeg μ).trans ?_
  have hHF := l42c_HF_bound S hV Δ ν hdeg hdim B
  have hnu := l42c_nu_le (M := M) S hdim
  exact (Nat.mul_le_mul_right B hHF).trans (l42c_arith S Δ ν B hnu)

/-- L4-2c helper (universal Noether relation with degree bound; restated 2026-12-23, replaces
`l42c_generic_finite`). Hard core, to be proved from `GenericNoether`
(`exists_universal_relation_of_generic_finite`, generic finiteness over `𝔽(δ)`) together with a
Cramer-rule degree count (an `N × N` linear system over the `s`-monomials of degree `≤ Δ`).
For each non-marking coordinate `l` there is a universal relation `Ψ` over `𝔽[Λ][δ, λ, T]`, monic
up to `cl(δ)` in `T`, with `cl ≠ 0`, `Λ`-degree of every coefficient of `cl` at most
`(max 1 Δ * (m+1))^c`, vanishing on `V` after evaluation at every matrix `Λ` over `M`. -/
theorem l42c_universal (S : FrobSystem 𝔽) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ (V : Set (Fin S.m → M))
      (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) (Δ ν : ℕ)
      (hdeg : Var.deg V ≤ Δ) (hdim : Var.dim V = (S.h + 1 + ν : ℕ))
      (l : Fin (S.m - (S.h + 1))),
      ∃ (Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) (MvPolynomial (Fin ν × Fin (S.m - (S.h + 1))) 𝔽))
        (cl : MvPolynomial (Fin (S.h + 1)) (MvPolynomial (Fin ν × Fin (S.m - (S.h + 1))) 𝔽)),
        cl ≠ 0 ∧ (∀ μ, (cl.coeff μ).totalDegree ≤ l42cBound S Δ c) ∧
        (∃ (d : ℕ) (R : MvPolynomial (Fin (S.h + 1 + ν + 1))
            (MvPolynomial (Fin ν × Fin (S.m - (S.h + 1))) 𝔽)), 0 < d ∧
          Ψ = MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd 1 (Fin.castAdd ν i))
            cl * MvPolynomial.X (Fin.last (S.h + 1 + ν)) ^ d + R ∧
          (∀ μ ∈ R.support, μ (Fin.last (S.h + 1 + ν)) < d)) ∧
        ∀ Λ : Fin ν → Fin (S.m - (S.h + 1)) → M, ∀ x ∈ V,
          eval (Fin.append (Fin.append (fun i => x (S.mark i))
            (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l))
            (MvPolynomial.map (l42cEv Λ) Ψ) = 0 := by
  
  obtain ⟨c1, hc1, hA⟩ := l42c_relation_bounded (M := M) S
  obtain ⟨c2, hc2, hB⟩ := l42c_cramer (M := M) S
  refine ⟨(c1 + 2) * c2, Nat.mul_pos (by omega) (by omega), ?_⟩
  intro V hV hdom Δ ν hdeg hdim l
  obtain ⟨Ψ, cl, hrel, hΨdeg⟩ := hA V hV hdom Δ ν hdeg hdim l
  obtain ⟨Ψ', cl', hrel', hcl'⟩ := hB V hV Δ ν hdeg hdim l (l42cBound S Δ c1) Ψ cl hrel hΨdeg
  obtain ⟨hne, hshape, hvan⟩ := hrel'
  refine ⟨Ψ', cl', hne, ?_, hshape, hvan⟩
  intro μ
  refine (hcl' μ).trans ?_
  set a : ℕ := max 1 Δ * (S.m + 1) with ha
  have h2 : 2 ≤ a := by
    have h1 : 1 ≤ max 1 Δ := le_max_left _ _
    have := S.hm
    nlinarith
  have hbase : max 1 Δ * (l42cBound S Δ c1 + 1) * (S.m + 1) ≤ a ^ (c1 + 2) := by
    have hpos : 1 ≤ a ^ c1 := Nat.one_le_pow _ _ (by omega)
    have : max 1 Δ * (l42cBound S Δ c1 + 1) * (S.m + 1) = a * (a ^ c1 + 1) := by
      unfold l42cBound; rw [← ha]; ring
    rw [this, pow_add]
    have h3 : a * (a ^ c1 + 1) ≤ a ^ c1 * (a * a) := by
      nlinarith [Nat.mul_le_mul hpos h2, Nat.mul_le_mul_left a hpos]
    simpa [sq] using h3
  have hfin : (max 1 Δ * (l42cBound S Δ c1 + 1) * (S.m + 1)) ^ c2 ≤ a ^ ((c1 + 2) * c2) := by
    exact (Nat.pow_le_pow_left hbase c2).trans (by rw [pow_mul])
  unfold l42cBound at hfin ⊢
  rw [← ha] at hfin ⊢
  exact hfin

private lemma l42c_clEval_ne {σ τ : Type*}
    (cl : MvPolynomial σ (MvPolynomial τ 𝔽)) (hcl : cl ≠ 0) (δ₀ : σ → M)
    (hδ₀ : ∀ P : MvPolynomial σ 𝔽, P ≠ 0 → aeval δ₀ P ≠ 0) :
    MvPolynomial.eval₂ (MvPolynomial.map (algebraMap 𝔽 M) : MvPolynomial τ 𝔽 →+* MvPolynomial τ M)
      (fun i => (MvPolynomial.C (δ₀ i) : MvPolynomial τ M)) cl ≠ 0 := by
  classical
  obtain ⟨μ, hμ⟩ := MvPolynomial.ne_zero_iff.mp hcl
  obtain ⟨ν, hν⟩ := MvPolynomial.ne_zero_iff.mp hμ
  set Q : MvPolynomial σ 𝔽 := ∑ m ∈ cl.support, monomial m ((cl.coeff m).coeff ν) with hQ
  have hQμ : Q.coeff μ ≠ 0 := by
    rw [hQ, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single μ]
    · simpa using hν
    · intro b _ hb; rw [MvPolynomial.coeff_monomial]; simp [hb]
    · intro h; exact absurd (MvPolynomial.mem_support_iff.mpr hμ) h
  have hQ0 : Q ≠ 0 := fun h => hQμ (by simp [h])
  have hA := hδ₀ Q hQ0
  intro hzero
  apply hA
  have hc : (MvPolynomial.eval₂ (MvPolynomial.map (algebraMap 𝔽 M) : MvPolynomial τ 𝔽 →+* MvPolynomial τ M)
      (fun i => (MvPolynomial.C (δ₀ i) : MvPolynomial τ M)) cl).coeff ν = 0 := by
    rw [hzero]; simp
  rw [MvPolynomial.eval₂_eq, MvPolynomial.coeff_sum] at hc
  rw [hQ, map_sum]
  rw [← hc]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [aeval_monomial]
  have : (∏ i ∈ m.support, (MvPolynomial.C (δ₀ i) : MvPolynomial τ M) ^ m i)
      = MvPolynomial.C (∏ i ∈ m.support, δ₀ i ^ m i) := by
    simp [map_prod, map_pow]
  rw [this]
  have h2 : (MvPolynomial.map (algebraMap 𝔽 M) (cl.coeff m) * MvPolynomial.C (∏ i ∈ m.support, δ₀ i ^ m i)).coeff ν
      = algebraMap 𝔽 M ((cl.coeff m).coeff ν) * ∏ i ∈ m.support, δ₀ i ^ m i := by
    rw [mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, mul_comm]
  rw [h2]
  rfl

private lemma l42c_clEval_deg {σ τ : Type*}
    (cl : MvPolynomial σ (MvPolynomial τ 𝔽)) (δ₀ : σ → M) (B : ℕ)
    (hB : ∀ μ, (cl.coeff μ).totalDegree ≤ B) :
    (MvPolynomial.eval₂ (MvPolynomial.map (algebraMap 𝔽 M) : MvPolynomial τ 𝔽 →+* MvPolynomial τ M)
      (fun i => (MvPolynomial.C (δ₀ i) : MvPolynomial τ M)) cl).totalDegree ≤ B := by
  classical
  rw [MvPolynomial.eval₂_eq]
  refine MvPolynomial.totalDegree_finsetSum_le fun m _ => ?_
  have : (∏ i ∈ m.support, (MvPolynomial.C (δ₀ i) : MvPolynomial τ M) ^ m i)
      = MvPolynomial.C (∏ i ∈ m.support, δ₀ i ^ m i) := by
    simp [map_prod, map_pow]
  rw [this]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, add_zero]
  refine le_trans ?_ (hB m)
  exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)

private lemma l42c_clEval_eval {σ τ : Type*}
    (cl : MvPolynomial σ (MvPolynomial τ 𝔽)) (δ₀ : σ → M) (a : τ → M) :
    MvPolynomial.eval a (MvPolynomial.eval₂ (MvPolynomial.map (algebraMap 𝔽 M) : MvPolynomial τ 𝔽 →+* MvPolynomial τ M)
      (fun i => (MvPolynomial.C (δ₀ i) : MvPolynomial τ M)) cl) =
    MvPolynomial.eval δ₀ (MvPolynomial.map (MvPolynomial.eval₂Hom (algebraMap 𝔽 M) a) cl) := by
  rw [MvPolynomial.eval_map]
  have := MvPolynomial.eval₂_comp_left (MvPolynomial.eval a)
    (MvPolynomial.map (algebraMap 𝔽 M) : MvPolynomial τ 𝔽 →+* MvPolynomial τ M)
    (fun i => (MvPolynomial.C (δ₀ i) : MvPolynomial τ M)) cl
  rw [this]
  congr 1
  · apply MvPolynomial.ringHom_ext <;> intro x <;> simp
  · funext i; simp

/-- L4-2c helper (bounded generic finiteness; formal bridge from `l42c_universal`). The polynomial
`P` can be chosen with total degree bounded by `(max 1 Δ * (m + 1)) ^ c`, with `1 ≤ c` and `c`
depending only on `S`. -/
private theorem l42c_bounded (S : FrobSystem 𝔽) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ (V : Set (Fin S.m → M))
      (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) (Δ ν : ℕ)
      (hdeg : Var.deg V ≤ Δ) (hdim : Var.dim V = (S.h + 1 + ν : ℕ))
      (δ₀ : Fin (S.h + 1) → M)
      (hδ₀ : ∀ P : MvPolynomial (Fin (S.h + 1)) 𝔽, P ≠ 0 → aeval δ₀ P ≠ 0),
      ∃ P : MvPolynomial (Fin ν × Fin (S.m - (S.h + 1))) M,
        P ≠ 0 ∧ P.totalDegree ≤ l42cBound S Δ c ∧
        ∀ Λ : Fin ν → Fin (S.m - (S.h + 1)) → M,
          MvPolynomial.eval (fun il => Λ il.1 il.2) P ≠ 0 → l42c_NP S V ν δ₀ Λ := by
  obtain ⟨c', hc'1, hc'⟩ := l42c_universal (M := M) S
  refine ⟨c' + 1, by omega, fun V hV hdom Δ ν hdeg hdim δ₀ hδ₀ => ?_⟩
  choose Ψ cl hcl hcdeg hdec hvan using fun l => hc' V hV hdom Δ ν hdeg hdim l
  let Pl : Fin (S.m - (S.h + 1)) → MvPolynomial (Fin ν × Fin (S.m - (S.h + 1))) M := fun l =>
    MvPolynomial.eval₂ (MvPolynomial.map (algebraMap 𝔽 M) :
      MvPolynomial (Fin ν × Fin (S.m - (S.h + 1))) 𝔽 →+*
        MvPolynomial (Fin ν × Fin (S.m - (S.h + 1))) M)
      (fun i => (MvPolynomial.C (δ₀ i) : MvPolynomial (Fin ν × Fin (S.m - (S.h + 1))) M)) (cl l)
  refine ⟨∏ l, Pl l, ?_, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun l _ => l42c_clEval_ne (cl l) (hcl l) δ₀ hδ₀
  · refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    have h1 : ∀ l ∈ (Finset.univ : Finset (Fin (S.m - (S.h + 1)))),
        (Pl l).totalDegree ≤ l42cBound S Δ c' := fun l _ =>
      l42c_clEval_deg (cl l) δ₀ _ (hcdeg l)
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    unfold l42cBound
    rw [pow_succ, mul_comm ((max 1 Δ * (S.m + 1)) ^ c')]
    refine Nat.mul_le_mul_right _ ?_
    have : 1 ≤ max 1 Δ := le_max_left _ _
    calc S.m - (S.h + 1) ≤ S.m + 1 := by omega
      _ ≤ max 1 Δ * (S.m + 1) := Nat.le_mul_of_pos_left _ (by omega)
  · intro Λ hΛ l
    have hP : ∏ l', MvPolynomial.eval (fun il => Λ il.1 il.2) (Pl l') ≠ 0 := by
      rw [← map_prod (MvPolynomial.eval (fun il => Λ il.1 il.2)) Pl Finset.univ]; exact hΛ
    have hprod := Finset.prod_ne_zero_iff.mp hP l (Finset.mem_univ l)
    have hev : MvPolynomial.eval (fun il => Λ il.1 il.2) (Pl l) =
        MvPolynomial.eval δ₀ (MvPolynomial.map (l42cEv Λ) (cl l)) :=
      l42c_clEval_eval (cl l) δ₀ (fun il => Λ il.1 il.2)
    rw [hev] at hprod
    obtain ⟨d, R, hd, hΨ, hR⟩ := hdec l
    refine ⟨MvPolynomial.map (l42cEv Λ) (Ψ l), MvPolynomial.map (l42cEv Λ) (cl l),
      ?_, hprod, ?_, hvan l Λ, d, MvPolynomial.map (l42cEv Λ) R, hd, ?_, ?_⟩
    · intro h0; apply hprod; rw [h0]; simp
    · intro μ
      refine ⟨(cl l).coeff μ, ?_⟩
      rw [MvPolynomial.coeff_map, MvPolynomial.eval_map]
      rfl
    · rw [hΨ, map_add, map_mul, map_pow, MvPolynomial.map_X, MvPolynomial.map_rename]
    · intro μ hμ
      exact hR μ (MvPolynomial.support_map_subset _ _ hμ)

/-- L4-2c helper: for a domain `A` over a field `M` with `A` finitely generated over `M`
(here used only through `Algebra.IsAlgebraic`), `trdeg M A = trdeg M (Frac A)`. -/
private lemma l42c_trdeg_frac {A : Type*} [CommRing A] [IsDomain A] [Algebra M A] :
    Algebra.trdeg M A = Algebra.trdeg M (FractionRing A) := by
  have hiso : Algebra.IsAlgebraic A (FractionRing A) :=
    (IsFractionRing.isAlgebraic_iff' A A (FractionRing A)).mp inferInstance
  haveI : FaithfulSMul M A :=
    (faithfulSMul_iff_algebraMap_injective M A).mpr (algebraMap M A).injective
  haveI : FaithfulSMul A (FractionRing A) :=
    (faithfulSMul_iff_algebraMap_injective A (FractionRing A)).mpr (IsFractionRing.injective A _)
  have hadd := trdeg_add_eq (R := M) (S := A) (A := FractionRing A)
  rw [trdeg_eq_zero (R := A) (A := FractionRing A), add_zero] at hadd
  exact hadd

set_option maxHeartbeats 400000 in
/-- L4-2c helper (surjectivity on the fibre, placed after `l45d_lying_over`/`l45d_int_of_rel`/
`l45a2_purity`/`l45a2_comp_dominant` to reuse them directly without touching `l42c_noether_chow`). -/
private theorem l42c_surj_core (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) {Δ ν : ℕ}
    (hdeg : Var.deg V ≤ Δ) (hdim : Var.dim V = (S.h + 1 + ν : ℕ))
    (δ₀ : Fin (S.h + 1) → M)
    (hδ₀ : ∀ P : MvPolynomial (Fin (S.h + 1)) 𝔽, P ≠ 0 → aeval δ₀ P ≠ 0)
    (Λ : Fin ν → Fin (S.m - (S.h + 1)) → M) (hNP : l42c_NP S V ν δ₀ Λ) :
    ∀ lam : Fin ν → M, ∃ x ∈ S.fibre V δ₀, (fun j => ∑ l, Λ j l * S.nonMark x l) = lam := by
  classical
  have hVc : Var.IsClosedOver M M V := l45a_closed_M hV.1
  have hVne : V.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h1 := hdom 1 (by simp [h])
    exact one_ne_zero h1
  obtain ⟨x₀, hx₀⟩ := hVne
  have hcov : V = ⋃₀ Var.components V := (Var.components_finite hVc).2
  have hx₀' : x₀ ∈ ⋃₀ Var.components V := by rwa [← hcov]
  obtain ⟨C, hCcomp, hx₀C⟩ := hx₀'
  have hCsub : C ⊆ V := hCcomp.1
  have hCc : Var.IsClosedOver M M C := hCcomp.2.1.1
  have hCprime : (vanishingIdeal M C).IsPrime := hCcomp.2.1.2.2
  choose Ψ cl hcl_ne hcl_δ₀ hcl_coeff hΨ_van d R hd_pos hΨ_eq hR_deg using hNP
  let mk_y_poly : Fin (S.h + 1 + ν) → MvPolynomial (Fin S.m) M :=
    Fin.append (fun i => MvPolynomial.X (S.mark i))
      (fun j => ∑ l : Fin (S.m - (S.h + 1)),
        MvPolynomial.C (Λ j l) *
          MvPolynomial.X (Fin.cast (by have := S.hm; omega) (Fin.natAdd (S.h + 1) l)))
  let G : MvPolynomial (Fin (S.h + 1 + ν)) M :=
    ∏ l : Fin (S.m - (S.h + 1)),
      MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd ν i) (cl l)
  have hint_of : ∀ (U : Set (Fin S.m → M)), U ⊆ V →
      let B := MvPolynomial (Fin S.m) M ⧸ vanishingIdeal M U
      let z : Fin S.m → B := fun i => Ideal.Quotient.mk (vanishingIdeal M U) (MvPolynomial.X i)
      let y : Fin (S.h + 1 + ν) → B := fun i =>
        Ideal.Quotient.mk (vanishingIdeal M U) (mk_y_poly i)
      ∀ j : Fin S.m, ∃ k : ℕ, IsIntegral ↥(MvPolynomial.aeval (R := M) y).range
        ((MvPolynomial.aeval (R := M) y G) ^ k * z j) := by
    intro U hUV B z y j
    let R' : Subalgebra M B := (MvPolynomial.aeval (R := M) y).range
    by_cases hj : (j : ℕ) < S.h + 1
    · refine ⟨0, ?_⟩
      rw [pow_zero, one_mul]
      have hmem : z j ∈ R' := by
        refine ⟨MvPolynomial.X (Fin.castAdd ν ⟨j, hj⟩), ?_⟩
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
        change Ideal.Quotient.mk (vanishingIdeal M U) (mk_y_poly (Fin.castAdd ν ⟨j, hj⟩)) = z j
        simp only [mk_y_poly, Fin.append_left]
        rfl
      exact isIntegral_algebraMap (x := (⟨z j, hmem⟩ : R'))
    · let l : Fin (S.m - (S.h + 1)) := ⟨(j : ℕ) - (S.h + 1), by have := j.isLt; omega⟩
      have hjl : Fin.cast (by have := S.hm; omega) (Fin.natAdd (S.h + 1) l) = j := by
        apply Fin.ext; simp [l]; omega
      have hcl_mem : MvPolynomial.aeval (R := M) y
          (MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd ν i) (cl l)) ∈ R' :=
        AlgHom.mem_range_self _ _
      have hG_div : ∃ Ql : MvPolynomial (Fin (S.h + 1 + ν)) M,
          G = Ql * MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd ν i) (cl l) := by
        refine ⟨∏ l' ∈ Finset.univ.erase l,
            MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd ν i) (cl l'), ?_⟩
        exact (Finset.prod_erase_mul Finset.univ
          (fun l' => MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd ν i) (cl l'))
          (Finset.mem_univ l)).symm
      have hrel_eval : MvPolynomial.aeval (R := M)
          (Fin.append y (fun _ : Fin 1 => z j)) (Ψ l) = 0 := by
        have hcomp_eval : ∀ x ∈ U,
            MvPolynomial.eval (Fin.append (Fin.append (fun i => x (S.mark i))
              (fun j' => ∑ l', Λ j' l' * S.nonMark x l')) (fun _ => S.nonMark x l)) (Ψ l) = 0 :=
          fun x hx => hΨ_van l x (hUV hx)
        let P_emb : MvPolynomial (Fin S.m) M :=
          MvPolynomial.aeval (R := M)
            (Fin.append mk_y_poly (fun _ : Fin 1 => MvPolynomial.X j)) (Ψ l)
        have hP_mem : P_emb ∈ vanishingIdeal M U := by
          rw [MvPolynomial.mem_vanishingIdeal_iff]
          intro x hx
          have h := hcomp_eval x hx
          have hfeq : MvPolynomial.aeval (R := M) x P_emb =
              MvPolynomial.eval (Fin.append (Fin.append (fun i => x (S.mark i))
                (fun j' => ∑ l', Λ j' l' * S.nonMark x l')) (fun _ => S.nonMark x l)) (Ψ l) := by
            let ev : MvPolynomial (Fin (S.h + 1 + ν + 1)) M →+* M :=
              (MvPolynomial.aeval (R := M) x).toRingHom.comp
                (MvPolynomial.aeval (R := M)
                  (Fin.append mk_y_poly (fun _ : Fin 1 => MvPolynomial.X j))).toRingHom
            have hev : ev = MvPolynomial.eval
                (Fin.append (Fin.append (fun i => x (S.mark i))
                  (fun j' => ∑ l', Λ j' l' * S.nonMark x l')) (fun _ => S.nonMark x l)) := by
              apply MvPolynomial.ringHom_ext
              · intro r; simp [ev]
              · intro i
                refine Fin.addCases (fun a => ?_) (fun b => ?_) i
                · refine Fin.addCases (fun a1 => ?_) (fun a2 => ?_) a
                  · simp [ev, mk_y_poly, FrobSystem.mark]
                  · simp only [ev, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
                      MvPolynomial.aeval_X, Fin.append_left, Fin.append_right,
                      mk_y_poly, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.eval_X]
                    rfl
                · have hb : b = 0 := Subsingleton.elim b 0
                  subst hb
                  simp only [ev, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
                    MvPolynomial.aeval_X, Fin.append_right, MvPolynomial.eval_X,
                    FrobSystem.nonMark]
                  rw [← hjl]; rfl
            exact DFunLike.congr_fun hev (Ψ l)
          rw [hfeq, h]
        have hmk0 : Ideal.Quotient.mk (vanishingIdeal M U) P_emb = 0 :=
          (Ideal.Quotient.eq_zero_iff_mem).mpr hP_mem
        have hcomp_mk :
            (Ideal.Quotient.mk (vanishingIdeal M U)).comp
              (MvPolynomial.aeval (R := M)
                (Fin.append mk_y_poly (fun _ : Fin 1 => MvPolynomial.X j))).toRingHom =
            (MvPolynomial.aeval (R := M) (Fin.append y (fun _ : Fin 1 => z j))).toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro r
            simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              MvPolynomial.aeval_C]
            rfl
          · intro i
            refine Fin.addCases (fun a => ?_) (fun b => ?_) i
            · refine Fin.addCases (fun a1 => ?_) (fun a2 => ?_) a
              · simp [y, z, mk_y_poly]
              · simp [y, z, mk_y_poly, map_sum, map_mul]
            · have hb : b = 0 := Subsingleton.elim b 0
              subst hb; simp [z]
        exact (DFunLike.congr_fun hcomp_mk (Ψ l)).symm.trans hmk0
      have hspan_mem : MvPolynomial.aeval (R := M) y
          (MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd ν i) (cl l)) *
          z j ^ d l ∈ Submodule.span R' (Set.range fun k' : Fin (d l) => z j ^ (k' : ℕ)) := by
        rw [hΨ_eq l, map_add, map_mul, map_pow, MvPolynomial.aeval_X,
          show (Fin.last (S.h + 1 + ν)) = Fin.natAdd (S.h + 1 + ν) 0 from rfl,
          Fin.append_right, MvPolynomial.aeval_rename] at hrel_eval
        have hcl_eq : MvPolynomial.aeval (R := M)
            (Fin.append y (fun _ : Fin 1 => z j) ∘
              fun i : Fin (S.h + 1) => Fin.castAdd 1 (Fin.castAdd ν i)) (cl l) =
            MvPolynomial.aeval (R := M) y
              (MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd ν i) (cl l)) := by
          rw [MvPolynomial.aeval_rename]
          congr 2; funext i; simp [Fin.append_left]
        rw [hcl_eq] at hrel_eval
        have hlead_eq : MvPolynomial.aeval (R := M) y
            (MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd ν i) (cl l)) * z j ^ d l =
            -(MvPolynomial.aeval (R := M) (Fin.append y (fun _ : Fin 1 => z j)) (R l)) :=
          eq_neg_of_add_eq_zero_left hrel_eval
        rw [hlead_eq]
        refine Submodule.neg_mem _ ?_
        rw [MvPolynomial.as_sum (R l), map_sum]
        refine Submodule.sum_mem _ fun μ hμ => ?_
        have hμlt : μ (Fin.last (S.h + 1 + ν)) < d l := hR_deg l μ hμ
        have hmono : MvPolynomial.aeval (R := M) (Fin.append y (fun _ : Fin 1 => z j))
            (MvPolynomial.monomial μ ((R l).coeff μ)) =
            (MvPolynomial.aeval (R := M) y
              (MvPolynomial.monomial
                (Finsupp.equivFunOnFinite.symm fun a : Fin (S.h + 1 + ν) => μ (Fin.castAdd 1 a))
                ((R l).coeff μ))) * z j ^ (μ (Fin.last (S.h + 1 + ν))) := by
          rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, mul_assoc]
          congr 1
          rw [Finsupp.prod_of_support_subset μ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
            Fin.prod_univ_castSucc,
            Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
          congr 1
          · refine Finset.prod_congr rfl fun a _ => ?_
            have ha : (Fin.append y (fun _ : Fin 1 => z j)) a.castSucc = y a := by
              change (Fin.append y (fun _ : Fin 1 => z j)) (Fin.castAdd 1 a) = y a
              exact Fin.append_left y (fun _ : Fin 1 => z j) a
            rw [ha]
            rfl
          · have hl : (Fin.append y (fun _ : Fin 1 => z j)) (Fin.last (S.h + 1 + ν)) = z j := by
              change (Fin.append y (fun _ : Fin 1 => z j)) (Fin.natAdd (S.h + 1 + ν) 0) = z j
              exact Fin.append_right y (fun _ : Fin 1 => z j) 0
            rw [hl]
        rw [hmono]
        exact Submodule.smul_mem _
          (⟨MvPolynomial.aeval (R := M) y _, AlgHom.mem_range_self _ _⟩ : R')
          (Submodule.subset_span ⟨⟨μ (Fin.last (S.h + 1 + ν)), hμlt⟩, rfl⟩)
      have hint_cl : IsIntegral R' (MvPolynomial.aeval (R := M) y
          (MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd ν i) (cl l)) * z j) :=
        l45d_int_of_rel R' (z j) _ hcl_mem (d l) (hd_pos l) hspan_mem
      obtain ⟨Ql, hQl⟩ := hG_div
      refine ⟨1, ?_⟩
      rw [pow_one, hQl, map_mul, mul_assoc]
      exact (isIntegral_algebraMap (x := (⟨MvPolynomial.aeval (R := M) y Ql,
        AlgHom.mem_range_self _ _⟩ : R'))).mul hint_cl
  let BC := MvPolynomial (Fin S.m) M ⧸ vanishingIdeal M C
  haveI : IsDomain BC := Ideal.Quotient.isDomain _
  let zC : Fin S.m → BC := fun i => Ideal.Quotient.mk (vanishingIdeal M C) (MvPolynomial.X i)
  let yC : Fin (S.h + 1 + ν) → BC := fun i =>
    Ideal.Quotient.mk (vanishingIdeal M C) (mk_y_poly i)
  let RC : Subalgebra M BC := (MvPolynomial.aeval (R := M) yC).range
  haveI : IsDomain RC := inferInstance
  have hGC_ne : MvPolynomial.aeval (R := M) yC G ≠ 0 := by
    have hprod_ne : ∀ l : Fin (S.m - (S.h + 1)),
        MvPolynomial.aeval (R := M) yC
          (MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd ν i) (cl l)) ≠ 0 := by
      intro l h0
      apply hcl_ne l
      apply l45a2_comp_dominant S hV hdom hCcomp (cl l)
      intro x hxC
      have hvan : MvPolynomial.rename S.mark (cl l) ∈ vanishingIdeal M C := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        have hcomp_mk :
            (Ideal.Quotient.mk (vanishingIdeal M C)).comp
              (MvPolynomial.rename S.mark).toRingHom =
            (MvPolynomial.aeval (R := M) yC).toRingHom.comp
              (MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd ν i)).toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro r
            simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              MvPolynomial.rename_C, MvPolynomial.aeval_C]
            rfl
          · intro i; simp [yC, zC, mk_y_poly]
        exact (DFunLike.congr_fun hcomp_mk (cl l)).trans h0
      have h := MvPolynomial.mem_vanishingIdeal_iff.mp hvan x hxC
      rwa [MvPolynomial.aeval_rename] at h
    rw [show G = ∏ l : Fin (S.m - (S.h + 1)),
        MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd ν i) (cl l) from rfl,
      map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun l _ => hprod_ne l
  have hkerC : ∀ R' : MvPolynomial (Fin (S.h + 1 + ν)) M,
      MvPolynomial.aeval (R := M) yC R' = 0 → R' = 0 := by
    have htr_eq : Algebra.trdeg M (FractionRing RC) = Algebra.trdeg M (FractionRing BC) := by
      let inc : FractionRing RC →ₐ[M] FractionRing BC :=
        { toRingHom := IsFractionRing.lift (A := RC) (K := FractionRing RC) (L := FractionRing BC)
            (g := (algebraMap BC (FractionRing BC)).comp RC.val.toRingHom)
            (fun a b hab => by
              have hval : (a : BC) = (b : BC) :=
                (IsFractionRing.injective BC (FractionRing BC)) hab
              exact Subtype.ext hval)
          commutes' := fun r => by
            let g : RC →+* FractionRing BC :=
              (algebraMap BC (FractionRing BC)).comp RC.val.toRingHom
            have hg : Function.Injective g := fun a b hab =>
              Subtype.ext ((IsFractionRing.injective BC (FractionRing BC)) hab)
            change IsFractionRing.lift hg (algebraMap RC (FractionRing RC) (algebraMap M RC r)) = _
            rw [IsFractionRing.lift_algebraMap]
            rfl }
      letI : Algebra (FractionRing RC) (FractionRing BC) := inc.toAlgebra
      have hinc_alg : ∀ a : RC,
          algebraMap (FractionRing RC) (FractionRing BC) (algebraMap RC (FractionRing RC) a) =
            algebraMap BC (FractionRing BC) a.1 := by
        intro a
        let g : RC →+* FractionRing BC :=
          (algebraMap BC (FractionRing BC)).comp RC.val.toRingHom
        have hg : Function.Injective g := fun x y hxy =>
          Subtype.ext ((IsFractionRing.injective BC (FractionRing BC)) hxy)
        exact IsFractionRing.lift_algebraMap hg a
      have halg : ∀ b : BC, IsAlgebraic (FractionRing RC) (algebraMap BC (FractionRing BC) b) := by
        have hgen : ∀ j : Fin S.m,
            IsAlgebraic (FractionRing RC) (algebraMap BC (FractionRing BC) (zC j)) := by
          intro j
          obtain ⟨k, hk⟩ := hint_of C hCsub j
          have hg_ne' : algebraMap BC (FractionRing BC) (MvPolynomial.aeval (R := M) yC G ^ k) ≠ 0 := by
            rw [map_pow]
            exact pow_ne_zero k (by
              intro h
              exact hGC_ne ((IsFractionRing.injective BC (FractionRing BC)) (by simpa using h)))
          have hg_in_K : IsAlgebraic (FractionRing RC)
              (algebraMap BC (FractionRing BC) (MvPolynomial.aeval (R := M) yC G ^ k)) := by
            let a : RC := ⟨MvPolynomial.aeval (R := M) yC G ^ k,
              RC.pow_mem (AlgHom.mem_range_self _ G) k⟩
            rw [show algebraMap BC (FractionRing BC) (MvPolynomial.aeval (R := M) yC G ^ k) =
              algebraMap (FractionRing RC) (FractionRing BC) (algebraMap RC (FractionRing RC) a)
              from (hinc_alg a).symm]
            exact isAlgebraic_algebraMap _
          have hprod_alg : IsAlgebraic (FractionRing RC)
              (algebraMap BC (FractionRing BC) (MvPolynomial.aeval (R := M) yC G ^ k * zC j)) := by
            obtain ⟨q, hq_monic, hq_eval⟩ := hk
            refine ⟨q.map (algebraMap RC (FractionRing RC)), (hq_monic.map _).ne_zero, ?_⟩
            rw [Polynomial.aeval_def]
            have hcomp_alg : (algebraMap (FractionRing RC) (FractionRing BC)).comp
                (algebraMap RC (FractionRing RC)) =
                (algebraMap BC (FractionRing BC)).comp (algebraMap RC BC) := by
              ext a; exact hinc_alg a
            rw [Polynomial.eval₂_map]
            change Polynomial.eval₂ ((algebraMap (FractionRing RC) (FractionRing BC)).comp
                (algebraMap RC (FractionRing RC))) _ q = 0
            rw [hcomp_alg, ← Polynomial.hom_eval₂, hq_eval, map_zero]
          have heq_div : algebraMap BC (FractionRing BC) (zC j) =
              algebraMap BC (FractionRing BC) (MvPolynomial.aeval (R := M) yC G ^ k * zC j) *
              (algebraMap BC (FractionRing BC) (MvPolynomial.aeval (R := M) yC G ^ k))⁻¹ := by
            rw [map_mul, mul_comm, ← mul_assoc, inv_mul_cancel₀ hg_ne', one_mul]
          rw [heq_div]
          exact hprod_alg.mul hg_in_K.inv
        intro b
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
        induction q using MvPolynomial.induction_on with
        | C r =>
            have hcr : algebraMap BC (FractionRing BC) (Ideal.Quotient.mk _ (MvPolynomial.C r)) =
                algebraMap (FractionRing RC) (FractionRing BC) (algebraMap M (FractionRing RC) r) :=
              (inc.commutes r).symm
            rw [hcr]
            exact isAlgebraic_algebraMap _
        | add p q hp hq =>
            rw [(Ideal.Quotient.mk (vanishingIdeal M C)).map_add,
              (algebraMap BC (FractionRing BC)).map_add]
            exact hp.add hq
        | mul_X p i hp =>
            rw [(Ideal.Quotient.mk (vanishingIdeal M C)).map_mul,
              (algebraMap BC (FractionRing BC)).map_mul]
            exact hp.mul (hgen i)
      haveI : Algebra.IsAlgebraic (FractionRing RC) (FractionRing BC) := ⟨fun x => by
        obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := BC) x
        rw [div_eq_mul_inv]
        exact (halg a).mul (IsAlgebraic.inv_iff.mpr (halg b))⟩
      letI : SMul (FractionRing RC) (FractionRing BC) := ⟨fun x y => inc x * y⟩
      haveI : IsScalarTower M (FractionRing RC) (FractionRing BC) :=
        { smul_assoc := fun r x y => by
            change inc (r • x) * y = r • (inc x * y)
            rw [Algebra.smul_def, Algebra.smul_def,
              show inc (algebraMap M (FractionRing RC) r * x) =
                inc (algebraMap M (FractionRing RC) r) * inc x from inc.toRingHom.map_mul _ _,
              inc.commutes]
            ring }
      haveI : FaithfulSMul M (FractionRing RC) :=
        (faithfulSMul_iff_algebraMap_injective M (FractionRing RC)).mpr
          (algebraMap M (FractionRing RC)).injective
      haveI : FaithfulSMul (FractionRing RC) (FractionRing BC) :=
        (faithfulSMul_iff_algebraMap_injective (FractionRing RC) (FractionRing BC)).mpr
          (algebraMap (FractionRing RC) (FractionRing BC)).injective
      have hadd := trdeg_add_eq (R := M) (S := FractionRing RC) (A := FractionRing BC)
      rw [trdeg_eq_zero (R := FractionRing RC) (A := FractionRing BC), add_zero] at hadd
      exact hadd
    have hdimC : Var.dim C = (S.h + 1 + ν : ℕ) := by
      have hp := l45a2_purity hV C hCcomp
      rw [hdim] at hp
      exact hp
    have htrC : Algebra.trdeg M (FractionRing BC) = (S.h + 1 + ν : ℕ) := by
      have hk : ringKrullDim BC = ((S.h + 1 + ν : ℕ) : WithBot ℕ∞) := by
        have hp := l45a2_purity hV C hCcomp
        rw [hdim] at hp
        simpa [Var.dim, BC] using hp
      have htrB : Algebra.trdeg M BC = (S.h + 1 + ν : ℕ) :=
        (Var.ringKrullDim_eq_trdeg_of_fg (F := M) (A := BC) (S.h + 1 + ν)).mp hk
      have hfrac : Algebra.trdeg M (FractionRing BC) = Algebra.trdeg M BC :=
        (l42c_trdeg_frac (M := M) (A := BC)).symm
      rw [hfrac, htrB]
    intro R' hR'
    by_contra hR'ne
    let P_ker : Ideal (MvPolynomial (Fin (S.h + 1 + ν)) M) :=
      RingHom.ker (MvPolynomial.aeval (R := M) yC).toRingHom
    have hPprime : P_ker.IsPrime := RingHom.ker_isPrime _
    have hPne : P_ker ≠ ⊥ := by
      intro hbot
      have : R' ∈ (⊥ : Ideal (MvPolynomial (Fin (S.h + 1 + ν)) M)) := hbot ▸ hR'
      exact hR'ne this
    have hRC_dim : ringKrullDim RC = (S.h + 1 + ν : ℕ) := by
      haveI : Algebra.FiniteType M RC := Algebra.FiniteType.of_surjective
        (MvPolynomial.aeval (R := M) yC).rangeRestrict
        (fun z => by
          obtain ⟨p, hp⟩ := z.2
          exact ⟨p, Subtype.ext hp⟩)
      have htrR : Algebra.trdeg M RC = (S.h + 1 + ν : ℕ) := by
        have hfrac : Algebra.trdeg M (FractionRing RC) = Algebra.trdeg M RC :=
          (l42c_trdeg_frac (M := M) (A := RC)).symm
        rw [← hfrac, htr_eq, htrC]
      exact (Var.ringKrullDim_eq_trdeg_of_fg (F := M) (A := RC) (S.h + 1 + ν)).mpr htrR
    have heq_RC : ringKrullDim (MvPolynomial (Fin (S.h + 1 + ν)) M ⧸ P_ker) =
        ringKrullDim RC :=
      ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivRange
        (MvPolynomial.aeval (R := M) yC).toRingHom)
    have hdim_quot : ringKrullDim (MvPolynomial (Fin (S.h + 1 + ν)) M ⧸ P_ker) =
        ((S.h + 1 + ν : ℕ) : WithBot ℕ∞) := heq_RC.trans hRC_dim
    -- Strict drop: if `P_ker ≠ ⊥`, prepending `⊥` to any prime chain in `M[δ,λ]/P_ker`
    -- yields a chain in `M[δ,λ]` of length `+ 1`, contradicting `dim M[δ,λ] = h + 1 + ν`.
    have hlt : ringKrullDim (MvPolynomial (Fin (S.h + 1 + ν)) M ⧸ P_ker) + 1 ≤
        ringKrullDim (MvPolynomial (Fin (S.h + 1 + ν)) M) := by
      unfold ringKrullDim
      have hdim_eq : Order.krullDim (PrimeSpectrum (MvPolynomial (Fin (S.h + 1 + ν)) M ⧸ P_ker)) =
          ⨆ p : LTSeries (PrimeSpectrum (MvPolynomial (Fin (S.h + 1 + ν)) M ⧸ P_ker)),
            (p.length : ℕ∞) := Order.krullDim_eq_iSup_length
      have h_le : ∀ p : LTSeries (PrimeSpectrum (MvPolynomial (Fin (S.h + 1 + ν)) M ⧸ P_ker)),
          ((p.length + 1 : ℕ) : WithBot ℕ∞) ≤
            Order.krullDim (PrimeSpectrum (MvPolynomial (Fin (S.h + 1 + ν)) M)) := by
        intro p
        let q_emb : PrimeSpectrum (MvPolynomial (Fin (S.h + 1 + ν)) M ⧸ P_ker) ↪o
            PrimeSpectrum (MvPolynomial (Fin (S.h + 1 + ν)) M) :=
          { toFun := fun q => ⟨q.asIdeal.comap (Ideal.Quotient.mk P_ker), q.isPrime.comap _⟩
            inj' := fun q₁ q₂ h => by
              apply PrimeSpectrum.ext
              have := congrArg PrimeSpectrum.asIdeal h
              exact Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective this
            map_rel_iff' := by
              intro q₁ q₂
              change q₁.asIdeal.comap (Ideal.Quotient.mk P_ker) ≤
                q₂.asIdeal.comap (Ideal.Quotient.mk P_ker) ↔ q₁.asIdeal ≤ q₂.asIdeal
              exact Ideal.comap_le_comap_iff_of_surjective _ Ideal.Quotient.mk_surjective _ _ }
        let p0 : LTSeries (PrimeSpectrum (MvPolynomial (Fin (S.h + 1 + ν)) M)) :=
          { length := p.length + 1
            toFun := Fin.cons ⟨⊥, Ideal.isPrime_bot⟩ (fun i => q_emb (p i))
            step := fun i => by
              refine Fin.cases ?_ (fun j => ?_) i
              · change (⊥ : Ideal _) < (p 0).asIdeal.comap (Ideal.Quotient.mk P_ker)
                refine lt_of_le_of_ne bot_le fun h => hPne ?_
                have hle : P_ker ≤ (p 0).asIdeal.comap (Ideal.Quotient.mk P_ker) := by
                  intro a ha
                  change Ideal.Quotient.mk P_ker a ∈ (p 0).asIdeal
                  rw [(Ideal.Quotient.eq_zero_iff_mem).mpr ha]
                  exact (p 0).asIdeal.zero_mem
                exact le_bot_iff.mp (h ▸ hle)
              · exact q_emb.strictMono (p.step j) }
        rw [Order.krullDim_eq_iSup_length]
        exact WithBot.coe_le_coe.mpr
          (le_iSup (fun q : LTSeries (PrimeSpectrum (MvPolynomial (Fin (S.h + 1 + ν)) M)) =>
            (q.length : ℕ∞)) p0)
      obtain ⟨p_max, hp_max⟩ := exists_lt_of_lt_ciSup
        (f := fun p : LTSeries (PrimeSpectrum (MvPolynomial (Fin (S.h + 1 + ν)) M ⧸ P_ker)) => (p.length : ℕ∞))
        (by
          have : Order.krullDim (PrimeSpectrum (MvPolynomial (Fin (S.h + 1 + ν)) M ⧸ P_ker)) =
              ((S.h + 1 + ν : ℕ) : WithBot ℕ∞) := hdim_quot
          rw [hdim_eq] at this
          have hfin : (⨆ p : LTSeries (PrimeSpectrum (MvPolynomial (Fin (S.h + 1 + ν)) M ⧸ P_ker)),
              (p.length : ℕ∞)) = ((S.h + 1 + ν : ℕ) : ℕ∞) := WithBot.coe_injective this
          rw [hfin]
          by_cases h0 : S.h + 1 + ν = 0
          · have hPsub : P_ker = ⊥ := by
              have hF : IsField (MvPolynomial (Fin (S.h + 1 + ν)) M) := by
                let e : MvPolynomial (Fin (S.h + 1 + ν)) M ≃+* M :=
                  (MvPolynomial.renameEquiv M (finCongr h0)).toRingEquiv.trans
                    (MvPolynomial.isEmptyRingEquiv M (Fin 0))
                exact e.toMulEquiv.isField (Field.toIsField M)
              exact ((Ring.isField_iff_maximal_bot.mp hF).eq_of_le hPprime.ne_top bot_le).symm
            exact absurd hPsub hPne
          · show ((S.h + 1 + ν - 1 : ℕ) : ℕ∞) < ((S.h + 1 + ν : ℕ) : ℕ∞)
            exact_mod_cast Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos)
      have hp_eq : S.h + 1 + ν ≤ p_max.length := by
        have hlt_nat : S.h + 1 + ν - 1 < p_max.length := by exact_mod_cast hp_max
        omega
      have hle_max := h_le p_max
      have : ((S.h + 1 + ν + 1 : ℕ) : WithBot ℕ∞) ≤ ((p_max.length + 1 : ℕ) : WithBot ℕ∞) := by
        exact_mod_cast Nat.add_le_add_right hp_eq 1
      calc Order.krullDim (PrimeSpectrum (MvPolynomial (Fin (S.h + 1 + ν)) M ⧸ P_ker)) + 1
          = ((S.h + 1 + ν + 1 : ℕ) : WithBot ℕ∞) := by
              change ringKrullDim (MvPolynomial (Fin (S.h + 1 + ν)) M ⧸ P_ker) + 1 = _
              rw [hdim_quot]; norm_cast
        _ ≤ ((p_max.length + 1 : ℕ) : WithBot ℕ∞) := this
        _ ≤ Order.krullDim (PrimeSpectrum (MvPolynomial (Fin (S.h + 1 + ν)) M)) := hle_max
    have hpoly_dim : ringKrullDim (MvPolynomial (Fin (S.h + 1 + ν)) M) =
        ((S.h + 1 + ν : ℕ) : WithBot ℕ∞) := by
      have htrP : Algebra.trdeg M (MvPolynomial (Fin (S.h + 1 + ν)) M) = (S.h + 1 + ν : ℕ) := by
        simpa using (MvPolynomial.algebraicIndependent_X (Fin (S.h + 1 + ν)) M).trdeg_eq
      exact (Var.ringKrullDim_eq_trdeg_of_fg (F := M)
        (A := MvPolynomial (Fin (S.h + 1 + ν)) M) (S.h + 1 + ν)).mpr htrP
    rw [hdim_quot, hpoly_dim] at hlt
    have hcontra : S.h + 1 + ν + 1 ≤ S.h + 1 + ν := by exact_mod_cast hlt
    omega
  intro lam
  let B := MvPolynomial (Fin S.m) M ⧸ vanishingIdeal M V
  let z : Fin S.m → B := fun i => Ideal.Quotient.mk (vanishingIdeal M V) (MvPolynomial.X i)
  let y : Fin (S.h + 1 + ν) → B := fun i =>
    Ideal.Quotient.mk (vanishingIdeal M V) (mk_y_poly i)
  have hz : Algebra.adjoin M (Set.range z) = ⊤ := by
    rw [eq_top_iff]
    intro b hb
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
    clear hb
    induction q using MvPolynomial.induction_on with
    | C r => exact (Algebra.adjoin M (Set.range z)).algebraMap_mem r
    | add p q hp hq => rw [map_add]; exact (Algebra.adjoin M (Set.range z)).add_mem hp hq
    | mul_X p i hp =>
        rw [map_mul]
        exact (Algebra.adjoin M (Set.range z)).mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)
  have hker : ∀ R' : MvPolynomial (Fin (S.h + 1 + ν)) M,
      MvPolynomial.aeval (R := M) y R' = 0 → MvPolynomial.eval (Fin.append δ₀ lam) R' = 0 := by
    intro R' hR'
    have hR'C : MvPolynomial.aeval (R := M) yC R' = 0 := by
      let qmap : B →ₐ[M] BC := Ideal.Quotient.factorₐ M (MvPolynomial.vanishingIdeal_anti_mono hCsub)
      have hcomp : qmap.comp (MvPolynomial.aeval (R := M) y) = MvPolynomial.aeval (R := M) yC := by
        apply MvPolynomial.algHom_ext
        intro i
        simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
        rfl
      rw [← hcomp]
      change qmap (MvPolynomial.aeval (R := M) y R') = 0
      rw [hR', map_zero]
    rw [hkerC R' hR'C, map_zero]
  have hG_ne : MvPolynomial.eval (Fin.append δ₀ lam) G ≠ 0 := by
    rw [show G = ∏ l : Fin (S.m - (S.h + 1)),
        MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd ν i) (cl l) from rfl,
      map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun l _ => ?_
    rw [MvPolynomial.eval_rename]
    have hcomp_eq : (Fin.append δ₀ lam ∘ fun i : Fin (S.h + 1) => Fin.castAdd ν i) = δ₀ := by
      funext i; exact Fin.append_left δ₀ lam i
    rw [hcomp_eq]
    exact hcl_δ₀ l
  obtain ⟨χ, hχ⟩ := l45d_lying_over y z hz (Fin.append δ₀ lam) hker G hG_ne
    (hint_of V Set.Subset.rfl)
  let x : Fin S.m → M := fun i => χ (z i)
  have hχ_mk : ∀ p : MvPolynomial (Fin S.m) M,
      χ (Ideal.Quotient.mk (vanishingIdeal M V) p) = MvPolynomial.eval x p := by
    have hcomp : χ.comp (Ideal.Quotient.mkₐ M (vanishingIdeal M V)) = MvPolynomial.aeval (R := M) x := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, MvPolynomial.aeval_X]
    intro p
    exact DFunLike.congr_fun hcomp p
  have hxV : x ∈ V := by
    obtain ⟨I, hI⟩ := hVc
    rw [hI, MvPolynomial.mem_zeroLocus_iff]
    intro f hf
    have hfV : f ∈ vanishingIdeal M V := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro w hw
      rw [hI, MvPolynomial.mem_zeroLocus_iff] at hw
      exact hw f hf
    have h0 := hχ_mk f
    rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hfV, map_zero] at h0
    exact h0.symm
  refine ⟨x, ⟨hxV, fun i => ?_⟩, funext fun j => ?_⟩
  · have hi := hχ (Fin.castAdd ν i)
    have hmk_i : y (Fin.castAdd ν i) =
        Ideal.Quotient.mk (vanishingIdeal M V) (MvPolynomial.X (S.mark i)) := by
      change Ideal.Quotient.mk (vanishingIdeal M V) (mk_y_poly (Fin.castAdd ν i)) = _
      congr 1
      exact Fin.append_left _ _ i
    rw [hmk_i, hχ_mk, MvPolynomial.eval_X] at hi
    rwa [Fin.append_left] at hi
  · have hj := hχ (Fin.natAdd (S.h + 1) j)
    have hmk_j : y (Fin.natAdd (S.h + 1) j) =
        Ideal.Quotient.mk (vanishingIdeal M V)
          (∑ l : Fin (S.m - (S.h + 1)),
            MvPolynomial.C (Λ j l) *
              MvPolynomial.X (Fin.cast (by have := S.hm; omega) (Fin.natAdd (S.h + 1) l))) := by
      change Ideal.Quotient.mk (vanishingIdeal M V) (mk_y_poly (Fin.natAdd (S.h + 1) j)) = _
      congr 1
      exact Fin.append_right _ _ j
    rw [hmk_j, hχ_mk, map_sum, Fin.append_right] at hj
    rw [← hj]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    rfl


/-- L4-2c helper (surjectivity on the fibre from the Noether-position relations; split of
`l42c_noether_chow`). If every non-marking coordinate satisfies a relation with `δ`-only leading
coefficient, then `λ = Λ s` maps the fibre `V_{δ₀}` onto `M^ν` (finite projection of equal
dimension). -/
private theorem l42c_surj (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) {Δ ν : ℕ}
    (hdeg : Var.deg V ≤ Δ) (hdim : Var.dim V = (S.h + 1 + ν : ℕ))
    (δ₀ : Fin (S.h + 1) → M)
    (hδ₀ : ∀ P : MvPolynomial (Fin (S.h + 1)) 𝔽, P ≠ 0 → aeval δ₀ P ≠ 0)
    (Λ : Fin ν → Fin (S.m - (S.h + 1)) → M) (hNP : l42c_NP S V ν δ₀ Λ) :
    ∀ lam : Fin ν → M, ∃ x ∈ S.fibre V δ₀, (fun j => ∑ l, Λ j l * S.nonMark x l) = lam :=
  l42c_surj_core S hV hdom hdeg hdim δ₀ hδ₀ Λ hNP

/-- L4-2c integrality step (split of `l42c_noether`, proved): repackage `l42c_NP` as
`l45StrongLead` relations. -/
private lemma l42c_noether_int (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)} {ν : ℕ}
    (δ₀ : Fin (S.h + 1) → M)
    (Λ : Fin ν → Fin (S.m - (S.h + 1)) → M) (hNP : l42c_NP S V ν δ₀ Λ) :
    ∀ l : Fin (S.m - (S.h + 1)), ∃ (Ψl : MvPolynomial (Fin (S.h + 1 + ν + 1)) M)
      (cl : MvPolynomial (Fin (S.h + 1)) M),
      (∀ μ : Fin (S.h + 1) →₀ ℕ,
        ∃ P : MvPolynomial (Fin ν × Fin (S.m - (S.h + 1))) 𝔽,
          cl.coeff μ = MvPolynomial.eval (fun il => Λ il.1 il.2) (P.map (algebraMap 𝔽 M))) ∧
      (∀ x ∈ V, eval (Fin.append (Fin.append (fun i => x (S.mark i))
        (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l)) Ψl = 0) ∧
      l45StrongLead δ₀ Ψl cl := by
  intro l
  obtain ⟨Ψl, cl, hcl0, heval, hcoef, hvan, d, R, hd, hΨ, hR⟩ := hNP l
  exact ⟨Ψl, cl, hcoef, hvan, d, R, hd, hΨ, hR, heval⟩

/-- L4-2c helper (Noether position over `𝔽(δ)`, chow side; restated with the owner-approved
relaxed degree bound). There is `c ≥ 1` depending only on `S` and a nonzero polynomial `B` in
the entries of a `ν × (m - h - 1)` matrix, of total degree at most
`(max 1 Δ * (m + 1)) ^ c`, such that every `Λ` with `B(Λ) ≠ 0` gives a surjective projection on
the fibre `V_{δ₀}` and the Noether-position predicate `l42c_NP`. -/
theorem l42c_noether_chow (S : FrobSystem 𝔽) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ (V : Set (Fin S.m → M))
      (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) (Δ ν : ℕ)
      (hdeg : Var.deg V ≤ Δ) (hdim : Var.dim V = (S.h + 1 + ν : ℕ))
      (δ₀ : Fin (S.h + 1) → M)
      (hδ₀ : ∀ P : MvPolynomial (Fin (S.h + 1)) 𝔽, P ≠ 0 → aeval δ₀ P ≠ 0),
      ∃ B : MvPolynomial (Fin ν × Fin (S.m - (S.h + 1))) M,
        B ≠ 0 ∧ B.totalDegree ≤ l42cBound S Δ c ∧
        ∀ Λ : Fin ν → Fin (S.m - (S.h + 1)) → M,
          MvPolynomial.eval (fun il => Λ il.1 il.2) B ≠ 0 →
          (∀ lam : Fin ν → M, ∃ x ∈ S.fibre V δ₀,
            (fun j => ∑ l, Λ j l * S.nonMark x l) = lam) ∧
          l42c_NP S V ν δ₀ Λ := by
  obtain ⟨c, hc1, hc⟩ := l42c_bounded (M := M) S
  refine ⟨c, hc1, fun V hV hdom Δ ν hdeg hdim δ₀ hδ₀ => ?_⟩
  obtain ⟨B, hB0, hBdeg, hgood⟩ := hc V hV hdom Δ ν hdeg hdim δ₀ hδ₀
  refine ⟨B, hB0, hBdeg, fun Λ hBΛ => ?_⟩
  have hNP := hgood Λ hBΛ
  exact ⟨l42c_surj S hV hdom hdeg hdim δ₀ hδ₀ Λ hNP, hNP⟩

/-- L4-2c helper (Noether position over `𝔽(δ)`). As `l42c_noether_chow`, with `l42c_NP` upgraded
to `l45StrongLead` relations using `hδ₀`. -/
theorem l42c_noether (S : FrobSystem 𝔽) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ (V : Set (Fin S.m → M))
      (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) (Δ ν : ℕ)
      (hdeg : Var.deg V ≤ Δ) (hdim : Var.dim V = (S.h + 1 + ν : ℕ))
      (δ₀ : Fin (S.h + 1) → M)
      (hδ₀ : ∀ P : MvPolynomial (Fin (S.h + 1)) 𝔽, P ≠ 0 → aeval δ₀ P ≠ 0),
      ∃ B : MvPolynomial (Fin ν × Fin (S.m - (S.h + 1))) M,
        B ≠ 0 ∧ B.totalDegree ≤ l42cBound S Δ c ∧
        ∀ Λ : Fin ν → Fin (S.m - (S.h + 1)) → M,
          MvPolynomial.eval (fun il => Λ il.1 il.2) B ≠ 0 →
          (∀ lam : Fin ν → M, ∃ x ∈ S.fibre V δ₀,
            (fun j => ∑ l, Λ j l * S.nonMark x l) = lam) ∧
          (∀ l : Fin (S.m - (S.h + 1)), ∃ (Ψl : MvPolynomial (Fin (S.h + 1 + ν + 1)) M)
            (cl : MvPolynomial (Fin (S.h + 1)) M),
            (∀ μ : Fin (S.h + 1) →₀ ℕ,
              ∃ P : MvPolynomial (Fin ν × Fin (S.m - (S.h + 1))) 𝔽,
                cl.coeff μ = MvPolynomial.eval (fun il => Λ il.1 il.2)
                  (P.map (algebraMap 𝔽 M))) ∧
            (∀ x ∈ V, eval (Fin.append (Fin.append (fun i => x (S.mark i))
              (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l)) Ψl = 0) ∧
            l45StrongLead δ₀ Ψl cl) := by
  obtain ⟨c, hc1, hc⟩ := l42c_noether_chow (M := M) S
  refine ⟨c, hc1, fun V hV hdom Δ ν hdeg hdim δ₀ hδ₀ => ?_⟩
  obtain ⟨B, hB0, hBdeg, hgood⟩ := hc V hV hdom Δ ν hdeg hdim δ₀ hδ₀
  refine ⟨B, hB0, hBdeg, fun Λ hBΛ => ?_⟩
  obtain ⟨hsurj, hNP⟩ := hgood Λ hBΛ
  exact ⟨hsurj, l42c_noether_int S δ₀ Λ hNP⟩

/-- An `𝔽`-polynomial evaluated at `Λ` with entries in `𝔽_{Q^k}` has value in `𝔽_{Q^k}`. -/
private lemma l42c_inFin_eval {ν s : ℕ} (k : ℕ)
    (Λ : Fin ν → Fin s → M) (hΛ : ∀ j l, InFin (𝔽 := 𝔽) k (Λ j l))
    (P : MvPolynomial (Fin ν × Fin s) 𝔽) :
    InFin (𝔽 := 𝔽) k
      (MvPolynomial.eval (fun il => Λ il.1 il.2) (P.map (algebraMap 𝔽 M))) := by
  classical
  obtain ⟨p, hpcharF, ⟨npos, hnpos⟩, hp, hqcard⟩ := FiniteField.card' 𝔽
  haveI : Fact p.Prime := ⟨hp⟩
  have hinj : Function.Injective (algebraMap 𝔽 M) := RingHom.injective _
  haveI : CharP M p := charP_of_injective_algebraMap hinj p
  have hq2 : 1 < Fintype.card 𝔽 := Fintype.one_lt_card
  let Q : ℕ := Fintype.card 𝔽 ^ k
  have hQpos : 0 < Q := pow_pos (Fintype.card_pos) k
  have hpow : ∀ x y : M, (x + y) ^ Q = x ^ Q + y ^ Q := by
    intro x y
    -- Frobenius iterates in characteristic p
    have hqcard' : Fintype.card 𝔽 = p ^ npos := by simpa using hqcard
    have hQp : Q = p ^ (npos * k) := by
      dsimp [Q]
      rw [hqcard', ← pow_mul]
    rw [hQp]
    exact add_pow_char_pow_of_commute (p := p) (n := npos * k) (Commute.all x y)
  have hfixC : ∀ c : 𝔽, (algebraMap 𝔽 M c) ^ Q = algebraMap 𝔽 M c := by
    intro c
    rw [← map_pow]
    congr 1
    change c ^ (Fintype.card 𝔽 ^ k) = c
    exact FiniteField.pow_card_pow k c
  have hfixΛ : ∀ il : Fin ν × Fin s, (Λ il.1 il.2) ^ Q = Λ il.1 il.2 :=
    fun il => hΛ il.1 il.2
  unfold InFin
  change (MvPolynomial.eval (fun il => Λ il.1 il.2) (P.map (algebraMap 𝔽 M))) ^ Q = _
  induction P using MvPolynomial.induction_on with
  | C a =>
      simp only [MvPolynomial.map_C, MvPolynomial.eval_C]
      exact hfixC a
  | add P1 P2 h1 h2 =>
      simp only [map_add]
      rw [hpow, h1, h2]
  | mul_X P j hP =>
      simp only [map_mul, MvPolynomial.map_X, map_mul, MvPolynomial.eval_X]
      rw [mul_pow, hP, hfixΛ j]

/-- Closedness of an intersection of two closed sets (as in `v2_isClosedOver_inter_closed`). -/
private lemma l42c_inter_closed {n : ℕ} {Z W : Set (Fin n → M)} (hZ : Var.IsClosedOver M M Z)
    (hW : Var.IsClosedOver M M W) : Var.IsClosedOver M M (Z ∩ W) := by
  obtain ⟨I, rfl⟩ := hZ
  obtain ⟨J, rfl⟩ := hW
  refine ⟨I ⊔ J, ?_⟩
  ext x
  rw [Set.mem_inter_iff, MvPolynomial.mem_zeroLocus_iff,
    MvPolynomial.mem_zeroLocus_iff, MvPolynomial.mem_zeroLocus_iff]
  constructor
  · rintro ⟨h1, h2⟩ p hp
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hp
    rw [map_add, h1 a ha, h2 b hb, add_zero]
  · intro h
    exact ⟨fun a ha => h a (Ideal.mem_sup_left ha),
      fun b hb => h b (Ideal.mem_sup_right hb)⟩

/-- Evaluation at `T₀` of the `T`-polynomial obtained by specializing `δ` and `λ` (copy of
`l45c_eval_T`, placed here so that it is available to the L4-2c helpers). -/
private lemma l42c_eval_T (S : FrobSystem 𝔽) (δ₀ : Fin (S.h + 1) → M) (ν : ℕ)
    (lam : Fin ν → M) (T₀ : M) (P : MvPolynomial (Fin (S.h + 1 + ν + 1)) M) :
    Polynomial.eval T₀ (MvPolynomial.eval₂ Polynomial.C
        (Fin.append (Fin.append (fun i => Polynomial.C (δ₀ i)) (fun j => Polynomial.C (lam j)))
          (fun _ : Fin 1 => (Polynomial.X : Polynomial M))) P) =
      MvPolynomial.eval (Fin.append (Fin.append δ₀ lam) (fun _ : Fin 1 => T₀)) P := by
  have key := MvPolynomial.map_eval₂Hom (Polynomial.C : M →+* Polynomial M)
    (Fin.append (Fin.append (fun i => Polynomial.C (δ₀ i)) (fun j => Polynomial.C (lam j)))
      (fun _ : Fin 1 => (Polynomial.X : Polynomial M))) (Polynomial.evalRingHom T₀) P
  have hf : (Polynomial.evalRingHom T₀).comp (Polynomial.C : M →+* Polynomial M) = RingHom.id M := by
    ext a
    simp
  have hg : (fun i => (Polynomial.evalRingHom T₀)
      (Fin.append (Fin.append (fun i => Polynomial.C (δ₀ i)) (fun j => Polynomial.C (lam j)))
        (fun _ : Fin 1 => (Polynomial.X : Polynomial M)) i)) =
      Fin.append (Fin.append δ₀ lam) (fun _ : Fin 1 => T₀) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simp
      · simp
    · simp
  erw [← Polynomial.coe_evalRingHom, key, hf, hg]
  rfl

/-- L4-2c helper (finite fibres). If the integral relations of `l42c_noether` hold with
`l45StrongLead`, then for every `lam` the set `{x ∈ V_{δ₀} | Λ s x = lam}` is finite: each `s_l(x)`
is a root of a polynomial in `T` of positive degree (`l45StrongLead.pointwise`), and `x` is
determined by `s(x)` on the fibre, since the marking coordinates equal `δ₀`. -/
private lemma l42c_finite (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)} {ν : ℕ}
    (δ₀ : Fin (S.h + 1) → M) (Λ : Fin ν → Fin (S.m - (S.h + 1)) → M)
    (hint : ∀ l : Fin (S.m - (S.h + 1)), ∃ (Ψl : MvPolynomial (Fin (S.h + 1 + ν + 1)) M)
        (cl : MvPolynomial (Fin (S.h + 1)) M),
        (∀ x ∈ V, eval (Fin.append (Fin.append (fun i => x (S.mark i))
          (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l)) Ψl = 0) ∧
        l45StrongLead δ₀ Ψl cl)
    (lam : Fin ν → M) :
    ({x ∈ S.fibre V δ₀ | (fun j => ∑ l, Λ j l * S.nonMark x l) = lam}).Finite := by
  classical
  choose Ψ cl hrel hlead using hint
  have hPne : ∀ l, MvPolynomial.eval₂ Polynomial.C
      (Fin.append (Fin.append (fun i => Polynomial.C (δ₀ i)) (fun j => Polynomial.C (lam j)))
        (fun _ : Fin 1 => (Polynomial.X : Polynomial M))) (Ψ l) ≠ 0 := by
    intro l h0
    have hd : 0 < (MvPolynomial.eval₂ Polynomial.C
        (Fin.append (Fin.append (fun i => Polynomial.C (δ₀ i)) (fun j => Polynomial.C (lam j)))
          (fun _ : Fin 1 => (Polynomial.X : Polynomial M))) (Ψ l)).natDegree :=
      (l45StrongLead.pointwise (hlead l) lam).1
    rw [h0, Polynomial.natDegree_zero] at hd
    exact absurd hd (lt_irrefl 0)
  have hroot : ∀ x ∈ {x ∈ S.fibre V δ₀ | (fun j => ∑ l, Λ j l * S.nonMark x l) = lam},
      ∀ l, (MvPolynomial.eval₂ Polynomial.C
        (Fin.append (Fin.append (fun i => Polynomial.C (δ₀ i)) (fun j => Polynomial.C (lam j)))
          (fun _ : Fin 1 => (Polynomial.X : Polynomial M))) (Ψ l)).IsRoot (S.nonMark x l) := by
    intro x hx l
    obtain ⟨⟨hxV, hxm⟩, hxl⟩ := hx
    have h := hrel l x hxV
    rw [show (fun i => x (S.mark i)) = δ₀ from funext hxm, hxl] at h
    rw [Polynomial.IsRoot.def, l42c_eval_T]
    exact h
  have hmk : ∀ x y : Fin S.m → M, (∀ j : Fin (S.h + 1), x (S.mark j) = y (S.mark j)) →
      (∀ k : Fin (S.m - (S.h + 1)), x (S.nonMarkIdx k) = y (S.nonMarkIdx k)) → x = y := by
    intro x y hm hn
    funext i
    have hi' := i.isLt
    by_cases hi : (i : ℕ) < S.h + 1
    · have e : i = S.mark ⟨i, hi⟩ := Fin.ext rfl
      rw [e]
      exact hm _
    · have e : i = S.nonMarkIdx ⟨i - (S.h + 1), by omega⟩ := by
        apply Fin.ext
        simp only [FrobSystem.nonMarkIdx, Fin.val_cast, Fin.val_natAdd]
        omega
      rw [e]
      exact hn _
  refine Set.Finite.of_finite_image (f := fun x : Fin S.m → M => fun l => S.nonMark x l) ?_ ?_
  · refine (Set.Finite.pi (t := fun l => {t : M | (MvPolynomial.eval₂ Polynomial.C
        (Fin.append (Fin.append (fun i => Polynomial.C (δ₀ i)) (fun j => Polynomial.C (lam j)))
          (fun _ : Fin 1 => (Polynomial.X : Polynomial M))) (Ψ l)).IsRoot t})
        (fun l => Polynomial.finite_setOfPred_isRoot (hPne l))).subset ?_
    rintro _ ⟨x, hx, rfl⟩ l _
    exact hroot x hx l
  · rintro x hx y hy hxy
    obtain ⟨⟨_, hxm⟩, _⟩ := hx
    obtain ⟨⟨_, hym⟩, _⟩ := hy
    apply hmk x y
    · intro j
      rw [hxm j, hym j]
    · intro k
      exact congrFun hxy k

/-- L4-2c helper (degree bound on fibres). The marked fibre over `lam` is `V ∩ E` for the affine
subspace `E = {δ = δ₀, Λ s = lam}`. A finite such set has at most `deg V ≤ Δ` points
(`deg_inter_affineSubspace_le`, `ncard_le_deg_of_finite`). -/
private lemma l42c_bound (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    (hV : Var.IsIrredOver 𝔽 M V) {Δ ν : ℕ} (hdeg : Var.deg V ≤ Δ)
    (δ₀ : Fin (S.h + 1) → M) (Λ : Fin ν → Fin (S.m - (S.h + 1)) → M) (lam : Fin ν → M)
    (hfin : ({x ∈ S.fibre V δ₀ | (fun j => ∑ l, Λ j l * S.nonMark x l) = lam}).Finite) :
    ({x ∈ S.fibre V δ₀ | (fun j => ∑ l, Λ j l * S.nonMark x l) = lam}).ncard ≤ Δ := by
  classical
  have hVc : Var.IsClosedOver M M V := l42_closedOver_baseChange hV.1
  let G : Set (MvPolynomial (Fin S.m) M) :=
    Set.range (fun i : Fin (S.h + 1) => MvPolynomial.X (S.mark i) - MvPolynomial.C (δ₀ i)) ∪
    Set.range (fun j : Fin ν => (∑ l, MvPolynomial.C (Λ j l) * MvPolynomial.X (S.nonMarkIdx l)) -
      MvPolynomial.C (lam j))
  let E : Set (Fin S.m → M) :=
    {x | (∀ i, x (S.mark i) = δ₀ i) ∧ (fun j => ∑ l, Λ j l * S.nonMark x l) = lam}
  have hgen : ∀ x : Fin S.m → M, (∀ g ∈ G, MvPolynomial.aeval x g = 0) ↔ x ∈ E := by
    intro x
    constructor
    · intro h
      refine ⟨fun i => ?_, funext fun j => ?_⟩
      · have := h (MvPolynomial.X (S.mark i) - MvPolynomial.C (δ₀ i)) (Or.inl ⟨i, rfl⟩)
        simpa [sub_eq_zero] using this
      · have := h _ (Or.inr ⟨j, rfl⟩)
        simp only [map_sub, map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
          Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at this
        simpa [FrobSystem.nonMark] using this
    · rintro ⟨hm, hl⟩ g (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · simp [hm i]
      · have := congrFun hl j
        simp only [map_sub, map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
          Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero]
        simpa [FrobSystem.nonMark] using this
  have hEcl : Var.IsClosedOver M M E := by
    refine ⟨Ideal.span G, ?_⟩
    ext x
    rw [MvPolynomial.mem_zeroLocus_iff, ← hgen x]
    constructor
    · intro h p hp
      exact (Ideal.span_le.2 (fun g hg => h g hg) : Ideal.span G ≤
        RingHom.ker (MvPolynomial.aeval x).toRingHom) hp
    · intro h g hg
      exact h g (Ideal.subset_span hg)
  have hsmul : ∀ (c : M) (p1 p2 p3 : Fin S.m → M), p1 ∈ E → p2 ∈ E → p3 ∈ E →
      c • (p1 -ᵥ p2) +ᵥ p3 ∈ E := by
    intro c p1 p2 p3 h1 h2 h3
    obtain ⟨h1m, h1l⟩ := h1
    obtain ⟨h2m, h2l⟩ := h2
    obtain ⟨h3m, h3l⟩ := h3
    refine ⟨fun i => ?_, funext fun j => ?_⟩
    · simp only [vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, h1m i, h2m i, h3m i]
      ring
    · have e1 := congrFun h1l j
      have e2 := congrFun h2l j
      have e3 := congrFun h3l j
      simp only [FrobSystem.nonMark] at e1 e2 e3
      simp only [vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, FrobSystem.nonMark]
      have hsplit : ∀ l, Λ j l * (c * (p1 (S.nonMarkIdx l) - p2 (S.nonMarkIdx l)) +
          p3 (S.nonMarkIdx l)) = c * (Λ j l * p1 (S.nonMarkIdx l)) -
          c * (Λ j l * p2 (S.nonMarkIdx l)) + Λ j l * p3 (S.nonMarkIdx l) := fun l => by ring
      simp only [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [e1, e2, e3]
      ring
  let A : AffineSubspace M (Fin S.m → M) :=
    { carrier := E
      smul_vsub_vadd_mem' := by
        intro c p1 p2 p3 h1 h2 h3
        exact hsmul c p1 p2 p3 h1 h2 h3 }
  have hAcl : Var.IsClosedOver M M (A : Set (Fin S.m → M)) := hEcl
  have hset : {x ∈ S.fibre V δ₀ | (fun j => ∑ l, Λ j l * S.nonMark x l) = lam} =
      V ∩ (A : Set (Fin S.m → M)) := by
    ext x
    constructor
    · rintro ⟨⟨hxV, hxm⟩, hxl⟩
      exact ⟨hxV, hxm, hxl⟩
    · rintro ⟨hxV, hxm, hxl⟩
      exact ⟨⟨hxV, hxm⟩, hxl⟩
  rw [hset] at hfin ⊢
  have h1 := Var.ncard_le_deg_of_finite (l42c_inter_closed hVc hAcl) hfin
  have h2 := Var.deg_inter_affineSubspace_le hVc A
  have h3 : ((V ∩ (A : Set (Fin S.m → M))).ncard : ℕ∞) ≤ (Δ : ℕ∞) :=
    h1.trans (h2.trans hdeg)
  exact_mod_cast h3

/-- L4-2c (bad locus; owner restatement 2026-12-23, message 2066, relaxed degree bound). There is
`c ≥ 1` depending only on `S` and a nonzero polynomial `B` in the entries of a
`ν × (m - h - 1)` matrix, of total degree at most `(max 1 Δ * (m + 1)) ^ c`, such that every `Λ`
over `𝔽_{Q^k}` with `B(Λ) ≠ 0` gives a finite surjective projection of the marked fibre with at
most `Δ` points per fibre, and integral coordinates over `𝔽'[δ, λ]` with leading coefficients
depending on `δ` only. -/
theorem l42_bad_locus (S : FrobSystem 𝔽) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ (V : Set (Fin S.m → M))
      (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) (Δ ν : ℕ)
      (hdeg : Var.deg V ≤ Δ) (hdim : Var.dim V = (S.h + 1 + ν : ℕ))
      (δ₀ : Fin (S.h + 1) → M)
      (hδ₀ : ∀ P : MvPolynomial (Fin (S.h + 1)) 𝔽, P ≠ 0 → aeval δ₀ P ≠ 0)
      (k : ℕ),
      ∃ B : MvPolynomial (Fin ν × Fin (S.m - (S.h + 1))) M,
        B ≠ 0 ∧ B.totalDegree ≤ l42cBound S Δ c ∧
        ∀ Λ : Fin ν → Fin (S.m - (S.h + 1)) → M,
          (∀ j l, InFin (𝔽 := 𝔽) k (Λ j l)) →
          MvPolynomial.eval (fun il => Λ il.1 il.2) B ≠ 0 →
          (∀ lam : Fin ν → M,
            (∃ x ∈ S.fibre V δ₀, (fun j => ∑ l, Λ j l * S.nonMark x l) = lam) ∧
            ({x ∈ S.fibre V δ₀ | (fun j => ∑ l, Λ j l * S.nonMark x l) = lam}).Finite ∧
            ({x ∈ S.fibre V δ₀ | (fun j => ∑ l, Λ j l * S.nonMark x l) = lam}).ncard ≤ Δ) ∧
          (∀ l : Fin (S.m - (S.h + 1)), ∃ (Ψl : MvPolynomial (Fin (S.h + 1 + ν + 1)) M)
          (cl : MvPolynomial (Fin (S.h + 1)) M), (∀ μ, InFin (𝔽 := 𝔽) k (cl.coeff μ)) ∧
          (∀ x ∈ V, eval (Fin.append (Fin.append (fun i => x (S.mark i))
            (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l)) Ψl = 0) ∧
          l45StrongLead δ₀ Ψl cl) := by
  obtain ⟨c, hc1, hc⟩ := l42c_noether (M := M) S
  refine ⟨c, hc1, fun V hV hdom Δ ν hdeg hdim δ₀ hδ₀ k => ?_⟩
  obtain ⟨B, hB0, hBdeg, hgood⟩ := hc V hV hdom Δ ν hdeg hdim δ₀ hδ₀
  refine ⟨B, hB0, hBdeg, ?_⟩
  intro Λ _hΛ hBΛ
  obtain ⟨hsurj, hint0⟩ := hgood Λ hBΛ
  have hint : ∀ l : Fin (S.m - (S.h + 1)), ∃ (Ψl : MvPolynomial (Fin (S.h + 1 + ν + 1)) M)
      (cl : MvPolynomial (Fin (S.h + 1)) M),
      (∀ x ∈ V, eval (Fin.append (Fin.append (fun i => x (S.mark i))
        (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l)) Ψl = 0) ∧
      l45StrongLead δ₀ Ψl cl := fun l => by
    obtain ⟨Ψl, cl, _, hrel, hlead⟩ := hint0 l
    exact ⟨Ψl, cl, hrel, hlead⟩
  refine ⟨fun lam => ⟨hsurj lam, l42c_finite S δ₀ Λ hint lam,
    l42c_bound S hV hdeg δ₀ Λ lam (l42c_finite S δ₀ Λ hint lam)⟩, ?_⟩
  intro l
  obtain ⟨Ψl, cl, hcoef, hrel, hlead⟩ := hint0 l
  refine ⟨Ψl, cl, fun μ => ?_, hrel, hlead⟩
  obtain ⟨P, hP⟩ := hcoef μ
  rw [hP]
  exact l42c_inFin_eval k Λ _hΛ P

/-- Finite-field avoidance for a product-indexed coefficient polynomial, by reindexing the
variables with `finProdFinEquiv` and applying Schwartz–Zippel. -/
theorem exists_eval_ne_zero_of_totalDegree_lt_prod {K : Type*} [CommRing K] [IsDomain K]
    [DecidableEq K] {m n : ℕ} (p : MvPolynomial (Fin m × Fin n) K) (hp : p ≠ 0)
    (A : Finset K) (hdeg : p.totalDegree < A.card) :
    ∃ f ∈ Fintype.piFinset (fun _ : Fin m × Fin n => A), MvPolynomial.eval f p ≠ 0 := by
  classical
  let e := finProdFinEquiv (m := m) (n := n)
  let p' : MvPolynomial (Fin (m * n)) K := MvPolynomial.rename e p
  have hp' : p' ≠ 0 := by
    intro h
    apply hp
    exact (MvPolynomial.rename_injective e e.injective) (by simpa [p'] using h)
  have hdeg' : p'.totalDegree < A.card := by
    rw [show p'.totalDegree = p.totalDegree by simpa [p'] using MvPolynomial.totalDegree_renameEquiv e p]
    exact hdeg
  obtain ⟨g, hg, hgn⟩ := exists_eval_ne_zero_of_totalDegree_lt p' hp' A hdeg'
  refine ⟨fun ij => g (e ij), ?_, ?_⟩
  · exact Fintype.mem_piFinset.mpr (fun ij => (Fintype.mem_piFinset.mp hg) (e ij))
  · change MvPolynomial.eval (g ∘ e) p ≠ 0
    simpa [p', MvPolynomial.eval_rename] using hgn

/- The L4-2 proof is split between finite-fibre projection selection and coordinate integrality.
The owner registered these as separate task rows. -/
theorem l42_finite_fibres (S : FrobSystem 𝔽) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ (V : Set (Fin S.m → M))
      (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) (Δ ν : ℕ)
      (hdeg : Var.deg V ≤ Δ) (hdim : Var.dim V = (S.h + 1 + ν : ℕ))
      (δ₀ : Fin (S.h + 1) → M)
      (hδ₀ : ∀ P : MvPolynomial (Fin (S.h + 1)) 𝔽, P ≠ 0 → aeval δ₀ P ≠ 0)
      (k : ℕ) (hk : l42cBound S Δ c < Fintype.card 𝔽 ^ k),
      ∃ Λ : Fin ν → Fin (S.m - (S.h + 1)) → M, (∀ j l, InFin (𝔽 := 𝔽) k (Λ j l)) ∧
        (∀ lam : Fin ν → M,
            (∃ x ∈ S.fibre V δ₀, (fun j => ∑ l, Λ j l * S.nonMark x l) = lam) ∧
            ({x ∈ S.fibre V δ₀ | (fun j => ∑ l, Λ j l * S.nonMark x l) = lam}).Finite ∧
            ({x ∈ S.fibre V δ₀ | (fun j => ∑ l, Λ j l * S.nonMark x l) = lam}).ncard ≤ Δ) ∧
        (∀ l : Fin (S.m - (S.h + 1)), ∃ (Ψl : MvPolynomial (Fin (S.h + 1 + ν + 1)) M)
          (cl : MvPolynomial (Fin (S.h + 1)) M), (∀ μ, InFin (𝔽 := 𝔽) k (cl.coeff μ)) ∧
          (∀ x ∈ V, eval (Fin.append (Fin.append (fun i => x (S.mark i))
            (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l)) Ψl = 0) ∧
          l45StrongLead δ₀ Ψl cl) := by
  obtain ⟨c, hc1, hc⟩ := l42_bad_locus (M := M) S
  refine ⟨c, hc1, fun V hV hdom Δ ν hdeg hdim δ₀ hδ₀ k hk => ?_⟩
  classical
  obtain ⟨B, hB0, hBdeg, hgood⟩ := hc V hV hdom Δ ν hdeg hdim δ₀ hδ₀ k
  have hk0 : k ≠ 0 := by
    intro hkz
    subst k
    have hlt : l42cBound S Δ c < 1 := by simpa using hk
    have hge1 : 1 ≤ l42cBound S Δ c := by
      unfold l42cBound
      have hbase : 1 ≤ max 1 Δ * (S.m + 1) := by
        have h1 : 1 ≤ max 1 Δ := le_max_left _ _
        have h2 : 1 ≤ S.m + 1 := Nat.succ_pos S.m
        exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      calc (1 : ℕ) = (max 1 Δ * (S.m + 1)) ^ 0 := (pow_zero _).symm
        _ ≤ (max 1 Δ * (S.m + 1)) ^ c := Nat.pow_le_pow_right hbase (Nat.zero_le c)
    omega
  let q : ℕ := Fintype.card 𝔽
  let Q : ℕ := q ^ k
  obtain ⟨p, hpcharF, ⟨npos, hnpos⟩, hp, hqcard⟩ := FiniteField.card' 𝔽
  haveI : Fact p.Prime := ⟨hp⟩
  let s : ℕ := npos
  have hqcard' : q = p ^ s := by simpa [q, s] using hqcard
  have hinj : Function.Injective (algebraMap 𝔽 M) := RingHom.injective _
  haveI : CharP M p := charP_of_injective_algebraMap hinj p
  haveI : ExpChar M p := inferInstance
  have hq2 : 1 < q := by simpa [q] using Fintype.one_lt_card (α := 𝔽)
  have hQ2 : 1 < Q := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    change 1 < q ^ (k' + 1)
    rw [pow_succ']
    have hpos : 0 < q ^ k' := pow_pos (by omega) k'
    exact lt_of_lt_of_le hq2 (Nat.le_mul_of_pos_right q hpos)
  have hqM : (q : M) = 0 := by
    have h1 : ((q : ℕ) : 𝔽) = 0 := by
      change (Fintype.card 𝔽 : 𝔽) = 0
      exact Nat.cast_card_eq_zero 𝔽
    have h3 : algebraMap 𝔽 M ((q : ℕ) : 𝔽) = ((q : ℕ) : M) :=
      map_natCast (algebraMap 𝔽 M) q
    rw [← h3, h1, map_zero]
  have hQM : (Q : M) = 0 := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    change ((q ^ (k' + 1) : ℕ) : M) = 0
    rw [pow_succ, Nat.cast_mul, hqM]
    simp
  let pM : Polynomial M := Polynomial.X ^ Q - Polynomial.X
  have hpMne : pM ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hQ2
  have hrootcard : Fintype.card (pM.rootSet M) = Q := by
    dsimp [pM]
    exact card_rootSet_X_pow_sub_X Q hQ2 hQM
  let A : Finset M := (Finset.univ : Finset (pM.rootSet M)).image Subtype.val
  have hAcard : A.card = Q := by
    calc
      A.card = Fintype.card (pM.rootSet M) := by
        dsimp [A]
        rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ]
      _ = Q := hrootcard
  have hBlt : B.totalDegree < A.card := by
    rw [hAcard]
    exact lt_of_le_of_lt hBdeg hk
  obtain ⟨a, haA, haB⟩ := exists_eval_ne_zero_of_totalDegree_lt_prod B hB0 A hBlt
  let Λ : Fin ν → Fin (S.m - (S.h + 1)) → M := fun j l => a (j, l)
  have hΛ : ∀ j l, InFin (𝔽 := 𝔽) k (Λ j l) := by
    intro j l
    have haRoot : a (j, l) ∈ pM.rootSet M := by
      obtain ⟨z, hz, hza⟩ := Finset.mem_image.mp ((Fintype.mem_piFinset.mp haA) (j, l))
      have heq : a (j, l) = z.val := hza.symm
      simpa [heq] using z.property
    have heval := (Polynomial.mem_rootSet_of_ne hpMne).mp haRoot
    have heq : a (j, l) ^ Q - a (j, l) = 0 := by simpa [pM] using heval
    change a (j, l) ^ Q = a (j, l)
    exact sub_eq_zero.mp heq
  have hBval : MvPolynomial.eval (fun il => Λ il.1 il.2) B ≠ 0 := by
    simpa [Λ] using haB
  exact ⟨Λ, hΛ, hgood Λ hΛ hBval⟩

/-- L4-2. Finite linear projection on the fibre. Let `V` be `𝔽`-irreducible with dominant marking,
`deg V ≤ Δ`, `dim V = h + 1 + ν`, and `δ₀` with algebraically independent coordinates over `𝔽`
(every nonzero `P ∈ 𝔽[δ]` has `P(δ₀) ≠ 0`). If `Q^k > Δ`, there are linear forms
`Λ_1..Λ_ν` with coefficients in `𝔽_{Q^k}` such that `Λ ∘ s` maps `V_{δ₀}` onto `M^ν` with
finite fibres of at most `Δ` points. (Hyperplane at infinity, V2b, V5d, V1c.) Review 2026-12-22:
`hk` strengthened to `max 1 ν * Δ < Q^k` (the bad locus has degree `ν Δ`). -/
theorem exists_finite_projection (S : FrobSystem 𝔽) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ (V : Set (Fin S.m → M))
      (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) (Δ ν : ℕ) (hdeg : Var.deg V ≤ Δ)
      (hdim : Var.dim V = (S.h + 1 + ν : ℕ)) (δ₀ : Fin (S.h + 1) → M)
      (hδ₀ : ∀ P : MvPolynomial (Fin (S.h + 1)) 𝔽, P ≠ 0 → aeval δ₀ P ≠ 0)
      (k : ℕ) (hk : l42cBound S Δ c < Fintype.card 𝔽 ^ k),
      ∃ Λ : Fin ν → Fin (S.m - (S.h + 1)) → M, (∀ j l, InFin (𝔽 := 𝔽) k (Λ j l)) ∧
        (∀ lam : Fin ν → M,
          (∃ x ∈ S.fibre V δ₀, (fun j => ∑ l, Λ j l * S.nonMark x l) = lam) ∧
          ({x ∈ S.fibre V δ₀ | (fun j => ∑ l, Λ j l * S.nonMark x l) = lam}).Finite ∧
          ({x ∈ S.fibre V δ₀ | (fun j => ∑ l, Λ j l * S.nonMark x l) = lam}).ncard ≤ Δ) ∧
        -- finiteness of the projection: each coordinate is integral over `𝔽'[δ, λ]` up to a
        -- leading coefficient depending on `δ` only
        (∀ l : Fin (S.m - (S.h + 1)), ∃ (Ψl : MvPolynomial (Fin (S.h + 1 + ν + 1)) M)
          (cl : MvPolynomial (Fin (S.h + 1)) M), (∀ μ, InFin (𝔽 := 𝔽) k (cl.coeff μ)) ∧
          (∀ x ∈ V, eval (Fin.append (Fin.append (fun i => x (S.mark i))
            (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l)) Ψl = 0) ∧
          l45StrongLead δ₀ Ψl cl) :=
  l42_finite_fibres S


/-- L4-6 glue (pure). The norm of a nonzero element of `𝔽` is one in `M`. -/
theorem l4a_norm_algebraMap (c : 𝔽) (hc : c ≠ 0) : ‖algebraMap 𝔽 M c‖ = 1 := by
  have h1 : c ^ (Fintype.card 𝔽 - 1) = 1 := FiniteField.pow_card_sub_one_eq_one c hc
  have h2 : ‖algebraMap 𝔽 M c‖ ^ (Fintype.card 𝔽 - 1) = 1 := by
    rw [← norm_pow, ← map_pow, h1, map_one, norm_one]
  have hq : Fintype.card 𝔽 - 1 ≠ 0 := by
    have := Fintype.one_lt_card (α := 𝔽)
    omega
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hq).mp h2

/-- L4-4 on a finite set (glue). Vectors of `F` are separated by one linear form with
coefficients in `𝔽_{Q^k}`; zero vectors are trivially fine. -/
theorem l4a_sep_finset {N : ℕ} (F : Finset (Fin N → M)) (k : ℕ)
    (hk : F.card < Fintype.card 𝔽 ^ k) :
    ∃ Λ : Fin N → M, (∀ l, InFin (𝔽 := 𝔽) k (Λ l)) ∧
      ∀ w ∈ F, ‖∑ l, Λ l * w l‖ = ⨆ l, ‖w l‖ := by
  classical
  set F' : Finset (Fin N → M) := F.filter (fun w => w ≠ 0) with hF'
  have hcard : F'.card < Fintype.card 𝔽 ^ k :=
    lt_of_le_of_lt (Finset.card_filter_le _ _) hk
  obtain ⟨Λ, hΛ, hsep⟩ := exists_separating_form (𝔽 := 𝔽) (M := M)
    (fun i : Fin F'.card => (F'.equivFin.symm i : Fin N → M))
    (fun i => (Finset.mem_filter.mp (F'.equivFin.symm i).2).2) k hcard
    (fun c hc => l4a_norm_algebraMap c hc)
  refine ⟨Λ, hΛ, fun w hw => ?_⟩
  by_cases hw0 : w = 0
  · subst hw0
    simp
  · have hwF' : w ∈ F' := Finset.mem_filter.mpr ⟨hw, hw0⟩
    have := hsep (F'.equivFin ⟨w, hwF'⟩)
    simpa using this



/-- Pure glue: `dim` of an irreducible dominant set is at least `h + 1`. -/
theorem l4a_dim_ge (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) :
    ((S.h + 1 : ℕ) : WithBot ℕ∞) ≤ Var.dim V := by
  classical
  -- the marking projection `δ(V)`, stable under `Aut(M/𝔽)` since `V` is `𝔽`-closed
  let Z : Set (Fin (S.h + 1) → M) := (fun x : Fin S.m → M => fun i => x (S.mark i)) '' V
  have hZaut : ∀ τ : M ≃ₐ[𝔽] M, ∀ z ∈ Z, (fun i => τ (z i)) ∈ Z := by
    rintro τ z ⟨x, hx, rfl⟩
    refine ⟨l45pPt τ x, ?_, rfl⟩
    have hmem : l45pPt τ x ∈ l45pSet τ V := ⟨x, hx, rfl⟩
    rwa [l45p_set_F τ hV.1] at hmem
  have hF : ∀ P : MvPolynomial (Fin (S.h + 1)) 𝔽, (∀ z ∈ Z, aeval z P = 0) → P = 0 := by
    intro P hP
    apply hdom P
    intro x hx
    exact hP _ ⟨x, hx, rfl⟩
  have hM := l45a2_mdense hZaut hF
  have hmain : ∀ p : MvPolynomial (Fin (S.h + 1)) M,
      MvPolynomial.rename S.mark p ∈ vanishingIdeal M V → p = 0 := by
    intro p hp
    apply hM p
    rintro z ⟨x, hx, rfl⟩
    have hpx := MvPolynomial.mem_vanishingIdeal_iff.mp hp x hx
    rwa [MvPolynomial.aeval_rename] at hpx
  exact Var.v5cw_card_le_dim (Z := V) S.mark hmain

/-- Pure glue: `A ℓ^C < q^ℓ` eventually. -/
theorem l4a_exp_eventually (A C : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    ∀ᶠ ℓ in (Filter.atTop : Filter ℕ), A * ℓ ^ C < q ^ ℓ := by
  have hr : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have h := tendsto_pow_const_div_const_pow_of_one_lt C hr
  filter_upwards [(tendsto_order.1 h).2 (1 / ((A : ℝ) + 1)) (by positivity)] with n hn
  have hq0 : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  rw [div_lt_iff₀ hq0] at hn
  have h3 : ((A : ℝ) + 1) * (n : ℝ) ^ C < (q : ℝ) ^ n := by
    have := mul_lt_mul_of_pos_left hn (by positivity : (0 : ℝ) < (A : ℝ) + 1)
    rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
  have h4 : (A : ℝ) * (n : ℝ) ^ C < (q : ℝ) ^ n := by
    nlinarith [pow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) C]
  exact_mod_cast h4

/-- Pure glue: every coordinate of `Fin m` is a marking or a non-marking index. -/
theorem l4a_coord_split (S : FrobSystem 𝔽) (j : Fin S.m) :
    (∃ i, S.mark i = j) ∨ ∃ k, S.nonMarkIdx k = j := by
  by_cases hj : (j : ℕ) < S.h + 1
  · exact Or.inl ⟨⟨j, hj⟩, Fin.ext rfl⟩
  · refine Or.inr ⟨⟨j - (S.h + 1), ?_⟩, ?_⟩
    · have := j.isLt
      have := S.hm
      omega
    · apply Fin.ext
      simp only [FrobSystem.nonMarkIdx, Fin.val_cast, Fin.coe_natAdd]
      have := j.isLt
      omega

/-- Pure glue: root closeness for a polynomial over `M` (alg. closed). -/
theorem l4a_root_bound (p : Polynomial M) (hp : 0 < p.natDegree) (T0 : M) :
    ∃ τ : M, p.eval τ = 0 ∧ ‖T0 - τ‖ ^ p.natDegree * ‖p.leadingCoeff‖ ≤ ‖p.eval T0‖ := by
  classical
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp
  have hcard : Multiset.card p.roots = p.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hs : p.roots ≠ 0 := by
    intro h
    rw [h] at hcard
    simp at hcard
    omega
  have hne : p.roots.toFinset.Nonempty := Multiset.toFinset_nonempty.2 hs
  obtain ⟨τ, hτF, hmin⟩ := Finset.exists_min_image p.roots.toFinset (fun a => ‖T0 - a‖) hne
  have hτ : τ ∈ p.roots := Multiset.mem_toFinset.1 hτF
  refine ⟨τ, (Polynomial.mem_roots'.1 hτ).2, ?_⟩
  have hfac : ∀ a ∈ p.roots, ‖T0 - τ‖ ≤ ‖T0 - a‖ := fun a ha =>
    hmin a (Multiset.mem_toFinset.2 ha)
  have key : ∀ s : Multiset M, (∀ a ∈ s, ‖T0 - τ‖ ≤ ‖T0 - a‖) →
      ‖T0 - τ‖ ^ Multiset.card s ≤ (s.map fun a => ‖T0 - a‖).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons b s ih =>
      intro h
      simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons]
      rw [pow_succ']
      exact mul_le_mul (h b (Multiset.mem_cons_self _ _))
        (ih fun a ha => h a (Multiset.mem_cons_of_mem ha)) (by positivity) (norm_nonneg _)
  have hnorm : ∀ s : Multiset M,
      ‖(s.map fun a => T0 - a).prod‖ = (s.map fun a => ‖T0 - a‖).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons b s ih => simp [norm_mul, ih]
  have hev : p.eval T0 = p.leadingCoeff * (p.roots.map fun a => T0 - a).prod := by
    conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard]
    simp [Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def]
  have hk := key p.roots hfac
  rw [hcard] at hk
  rw [hev, norm_mul, hnorm, mul_comm]
  exact mul_le_mul_of_nonneg_left hk (norm_nonneg p.leadingCoeff)

/-- Pure glue: `t^d ≤ b^{-ℓ^(C+E)}` with `d ≤ ℓ^C` forces `t ≤ b^{-ℓ^E}`. -/
theorem l4a_pow_bound {b : ℝ} (hb : 1 < b) (t : ℝ) (ht : 0 ≤ t) (ℓ d C E : ℕ) (hd : 1 ≤ d)
    (hdℓ : d ≤ ℓ ^ C) (h : t ^ d ≤ b ^ (-((ℓ : ℝ) ^ (C + E)))) :
    t ≤ b ^ (-((ℓ : ℝ) ^ E)) := by
  by_contra hcon
  push_neg at hcon
  have hb0 : 0 < b := by linarith
  have hs0 : 0 ≤ b ^ (-((ℓ : ℝ) ^ E)) := Real.rpow_nonneg hb0.le _
  have h1 : (b ^ (-((ℓ : ℝ) ^ E))) ^ d < t ^ d := pow_lt_pow_left₀ hcon hs0 (by omega)
  have hsd : (b ^ (-((ℓ : ℝ) ^ E))) ^ d = b ^ ((-((ℓ : ℝ) ^ E)) * (d : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
  have hdℓ' : (d : ℝ) ≤ (ℓ : ℝ) ^ C := by exact_mod_cast hdℓ
  have hexp : -((ℓ : ℝ) ^ (C + E)) ≤ (-((ℓ : ℝ) ^ E)) * (d : ℝ) := by
    rw [pow_add]
    have := mul_le_mul_of_nonneg_left hdℓ' (pow_nonneg (Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ) E)
    nlinarith
  have h2 : b ^ (-((ℓ : ℝ) ^ (C + E))) ≤ b ^ ((-((ℓ : ℝ) ^ E)) * (d : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hb.le hexp
  linarith

/-- Pure glue: a diagonal extraction from `∀ E, ∀ᶠ ℓ, ∃ x ∈ T ℓ` to a negligible sequence. -/
theorem l4a_diag {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.cofinite) {b : ℝ} (hb : 1 < b) {m : ℕ} {T : ℕ → Set (Fin m → M)}
    (y : Fin m → M)
    (hT : ∀ E : ℕ, ∀ᶠ ℓ in (𝒰 : Filter ℕ), ∃ x ∈ T ℓ, ∀ j, ‖x j - y j‖ ≤ b ^ (-((ℓ : ℝ) ^ E))) :
    ∃ (xhat : ℕ → Fin m → M) (ε : ℕ → ℝ), Negligible 𝒰 b ε ∧
      ∀ᶠ ℓ in (𝒰 : Filter ℕ), xhat ℓ ∈ T ℓ ∧ ∀ j, ‖xhat ℓ j - y j‖ ≤ ε ℓ := by
  classical
  -- `Pr ℓ E`: some point of `T ℓ` lies within `b^{-ℓ^E}` of `y`
  let Pr : ℕ → ℕ → Prop := fun ℓ E => ∃ x ∈ T ℓ, ∀ j, ‖x j - y j‖ ≤ b ^ (-((ℓ : ℝ) ^ E))
  -- `E ℓ`: the largest `E ≤ ℓ` with `Pr ℓ E` (`0` if there is none)
  let E : ℕ → ℕ := fun ℓ => Nat.findGreatest (Pr ℓ) ℓ
  have hspec : ∀ ℓ, Pr ℓ 0 → Pr ℓ (E ℓ) := fun ℓ h0 =>
    Nat.findGreatest_spec (Nat.zero_le ℓ) h0
  have hge : ∀ ℓ C, C ≤ ℓ → Pr ℓ C → C ≤ E ℓ := by
    intro ℓ C hCℓ hC
    by_contra hlt
    push_neg at hlt
    exact Nat.findGreatest_is_greatest hlt hCℓ hC
  -- `𝒰`-most `ℓ` satisfy `C ≤ ℓ` and `1 ≤ ℓ` (a free ultrafilter contains the cofinite sets)
  have hcof : ∀ C : ℕ, ∀ᶠ ℓ in (𝒰 : Filter ℕ), C ≤ ℓ ∧ 1 ≤ ℓ := fun C =>
    h𝒰 (by
      rw [Nat.cofinite_eq_atTop]
      exact (Filter.eventually_ge_atTop (C + 1)).mono fun ℓ hℓ => ⟨by omega, by omega⟩)
  have hex : ∀ ℓ, ∃ x : Fin m → M, Pr ℓ (E ℓ) →
      (x ∈ T ℓ ∧ ∀ j, ‖x j - y j‖ ≤ b ^ (-((ℓ : ℝ) ^ E ℓ))) := by
    intro ℓ
    by_cases h : Pr ℓ (E ℓ)
    · obtain ⟨x, hxT, hxb⟩ := h
      exact ⟨x, fun _ => ⟨hxT, hxb⟩⟩
    · exact ⟨y, fun h' => absurd h' h⟩
  choose xhat hxhat using hex
  refine ⟨xhat, fun ℓ => b ^ (-((ℓ : ℝ) ^ E ℓ)), ?_, ?_⟩
  · intro C
    filter_upwards [hcof C, hT C] with ℓ hℓ hCℓ
    have hEC : C ≤ E ℓ := hge ℓ C hℓ.1 hCℓ
    have hpow : ℓ ^ C ≤ ℓ ^ E ℓ := Nat.pow_le_pow_right hℓ.2 hEC
    have hpowR : (ℓ : ℝ) ^ C ≤ (ℓ : ℝ) ^ E ℓ := by exact_mod_cast hpow
    exact Real.rpow_le_rpow_of_exponent_le hb.le (neg_le_neg hpowR)
  · filter_upwards [hT 0] with ℓ hℓ
    exact hxhat ℓ (hspec ℓ hℓ)

/-- Pure glue: evaluating `eval₂ C g Ψ` at `T` is evaluation of `Ψ` at the values `(g i).eval T`. -/
theorem l4a_eval_eval₂ {σ : Type*} (Ψ : MvPolynomial σ M) (g : σ → Polynomial M) (T : M) :
    (MvPolynomial.eval₂ Polynomial.C g Ψ).eval T = MvPolynomial.eval (fun i => (g i).eval T) Ψ := by
  induction Ψ using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Pure glue: degree of the specialised polynomial `p(T) = Ψ(δ, λ, T)`. -/
theorem l4a_p_natDeg (S : FrobSystem 𝔽) {ν : ℕ}
    (Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) M)
    (δ : Fin (S.h + 1) → M) (lam : Fin ν → M) :
    (MvPolynomial.eval₂ Polynomial.C
      (Fin.append (Fin.append (fun i => Polynomial.C (δ i)) (fun j => Polynomial.C (lam j)))
        (fun _ : Fin 1 => (Polynomial.X : Polynomial M))) Ψ).natDegree ≤ Ψ.totalDegree := by
  set g : Fin (S.h + 1 + ν + 1) → Polynomial M :=
    Fin.append (Fin.append (fun i => Polynomial.C (δ i)) (fun j => Polynomial.C (lam j)))
      (fun _ : Fin 1 => (Polynomial.X : Polynomial M)) with hgdef
  have hg : ∀ i, (g i).natDegree ≤ 1 := by
    intro i
    refine Fin.addCases (fun i' => Fin.addCases (fun a => ?_) (fun b => ?_) i') (fun k => ?_) i <;>
      simp [hgdef, Polynomial.natDegree_X_le]
  rw [MvPolynomial.eval₂_eq']
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => (Polynomial.natDegree_pow_le).trans
    (Nat.mul_le_mul_left _ (hg i))).trans ?_
  have h1 := MvPolynomial.le_totalDegree hd
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
  simpa using h1

/-- Pure glue: a product `∏ g i ^ e i` of polynomials of total degree `≤ 1` has total degree at
most `∑ e i`. -/
private lemma l4a_prod_totalDegree {σ τ : Type*} [DecidableEq σ] (g : σ → MvPolynomial τ M)
    (hg : ∀ i, (g i).totalDegree ≤ 1) (e : σ →₀ ℕ) :
    (∏ i ∈ e.support, g i ^ e i).totalDegree ≤ e.sum (fun _ k => k) := by
  have key : ∀ s : Finset σ, (∏ i ∈ s, g i ^ e i).totalDegree ≤ ∑ i ∈ s, e i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      refine (MvPolynomial.totalDegree_mul _ _).trans (add_le_add ?_ ih)
      exact (MvPolynomial.totalDegree_pow _ _).trans
        (by simpa using mul_le_mul_of_nonneg_left (hg a) (Nat.zero_le (e a)))
  exact key e.support

/-- Pure glue: the polynomial in `x` obtained by substituting `(x_mark, Λ x, Λs x)` into `Ψ`. -/
theorem l4a_subst (S : FrobSystem 𝔽) {ν : ℕ} (Λ : Fin ν → Fin (S.m - (S.h + 1)) → M)
    (Λs : Fin (S.m - (S.h + 1)) → M) (k : ℕ) (hΛ : ∀ j l, InFin (𝔽 := 𝔽) k (Λ j l))
    (hΛs : ∀ l, InFin (𝔽 := 𝔽) k (Λs l))
    (Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) M) (hΨ : ∀ μ, InFin (𝔽 := 𝔽) k (Ψ.coeff μ)) :
    ∃ P : MvPolynomial (Fin S.m) M, (∀ μ, InFin (𝔽 := 𝔽) k (P.coeff μ)) ∧
      P.totalDegree ≤ Ψ.totalDegree ∧ ∀ x : Fin S.m → M,
        MvPolynomial.eval x P = MvPolynomial.eval (Fin.append (Fin.append (fun i => x (S.mark i))
          (fun j => ∑ l, Λ j l * S.nonMark x l)) (fun _ => ∑ l, Λs l * S.nonMark x l)) Ψ := by
  classical
  -- the substitution: marks, `Λ x`, `Λs x` as linear forms in the variables of `Ψ`
  set g : Fin (S.h + 1 + ν + 1) → MvPolynomial (Fin S.m) M :=
    Fin.append (Fin.append (fun i => MvPolynomial.X (S.mark i))
      (fun j => ∑ l, MvPolynomial.C (Λ j l) * MvPolynomial.X (S.nonMarkIdx l)))
      (fun _ : Fin 1 => ∑ l, MvPolynomial.C (Λs l) * MvPolynomial.X (S.nonMarkIdx l)) with hg
  have hgx : ∀ x : Fin S.m → M, (fun j => MvPolynomial.eval x (g j)) =
      Fin.append (Fin.append (fun i => x (S.mark i))
        (fun j => ∑ l, Λ j l * S.nonMark x l)) (fun _ => ∑ l, Λs l * S.nonMark x l) := by
    intro x
    funext j
    refine Fin.addCases (fun a => ?_) (fun c => ?_) j
    · refine Fin.addCases (fun i => ?_) (fun jj => ?_) a
      · simp [hg, Fin.append_left]
      · simp [hg, Fin.append_left, Fin.append_right, FrobSystem.nonMark]
    · simp [hg, Fin.append_right, FrobSystem.nonMark]
  -- a Frobenius power `φ` fixing exactly the elements of `𝔽_{Q^k}`
  obtain ⟨p, hpchar, n, hpp, hcard⟩ := FiniteField.card' 𝔽
  haveI : CharP 𝔽 p := hpchar
  haveI : Fact p.Prime := ⟨hpp⟩
  haveI : ExpChar 𝔽 p := ExpChar.prime hpp
  haveI : ExpChar M p := expChar_of_injective_algebraMap (algebraMap 𝔽 M).injective p
  let φ : M →+* M := iterateFrobenius M p ((n : ℕ) * k)
  have hpow : p ^ ((n : ℕ) * k) = Fintype.card 𝔽 ^ k := by rw [hcard, pow_mul]
  have hφ : ∀ c : M, φ c = c ^ (Fintype.card 𝔽 ^ k) := fun c => by
    show iterateFrobenius M p ((n : ℕ) * k) c = _
    rw [iterateFrobenius_def, hpow]
  have hfixc : ∀ c : M, InFin (𝔽 := 𝔽) k c ↔ φ c = c := fun c => by
    rw [hφ]
    exact Iff.rfl
  have hmapaeval : ∀ F : MvPolynomial (Fin (S.h + 1 + ν + 1)) M,
      MvPolynomial.map φ (MvPolynomial.aeval g F) =
        MvPolynomial.aeval (fun i => MvPolynomial.map φ (g i)) (MvPolynomial.map φ F) := by
    intro F
    induction F using MvPolynomial.induction_on with
    | C a => simp
    | add P Q hP hQ => simp only [map_add, hP, hQ]
    | mul_X P i hP => simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X, hP]
  have hΨfix : MvPolynomial.map φ Ψ = Ψ := by
    ext μ
    rw [MvPolynomial.coeff_map]
    exact (hfixc _).1 (hΨ μ)
  have hgfix : ∀ j, MvPolynomial.map φ (g j) = g j := by
    intro j
    refine Fin.addCases (fun a => ?_) (fun c => ?_) j
    · refine Fin.addCases (fun i => ?_) (fun jj => ?_) a
      · simp [hg, Fin.append_left]
      · simp only [hg, Fin.append_left, Fin.append_right, map_sum, map_mul, MvPolynomial.map_C,
          MvPolynomial.map_X]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [(hfixc _).1 (hΛ jj l)]
    · simp only [hg, Fin.append_right, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [(hfixc _).1 (hΛs l)]
  have hgfun : (fun i => MvPolynomial.map φ (g i)) = g := funext hgfix
  -- each substituted variable has total degree at most one
  have hlinsum : ∀ c : Fin (S.m - (S.h + 1)) → M,
      (∑ l, MvPolynomial.C (c l) * MvPolynomial.X (S.nonMarkIdx l)).totalDegree ≤ 1 := by
    intro c
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp
  have hg1 : ∀ i, (g i).totalDegree ≤ 1 := by
    intro i
    refine Fin.addCases (fun a => ?_) (fun c => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun jj => ?_) a
      · simp [hg, Fin.append_left]
      · simp only [hg, Fin.append_left, Fin.append_right]
        exact hlinsum _
    · simp only [hg, Fin.append_right]
      exact hlinsum _
  refine ⟨MvPolynomial.aeval g Ψ, ?_, ?_, ?_⟩
  · intro μ
    have hfixP : MvPolynomial.map φ (MvPolynomial.aeval g Ψ) = MvPolynomial.aeval g Ψ := by
      rw [hmapaeval, hΨfix, hgfun]
    have hc : (MvPolynomial.map φ (MvPolynomial.aeval g Ψ)).coeff μ =
        (MvPolynomial.aeval g Ψ).coeff μ := by rw [hfixP]
    rw [MvPolynomial.coeff_map] at hc
    exact (hfixc _).2 hc
  · rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
    exact (l4a_prod_totalDegree g hg1 d).trans (MvPolynomial.le_totalDegree hd)
  · intro x
    rw [l45a2e_eval_aeval, hgx x]

/-- L4-core (glue of L4-2, L4-4, L4-5 for one `ℓ`). For a point `y` with marking `δ₀`, the
linear projection `Λ`, a separating form `Λs` on the fibre over `Λ(y)`, and the hypersurface
`Ψ` with the root property, plus the separation property at `y`. -/
theorem l4a_core (S : FrobSystem 𝔽) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ (V : Set (Fin S.m → M))
      (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) (Δ ν : ℕ) (hdeg : Var.deg V ≤ Δ)
      (hdim : Var.dim V = (S.h + 1 + ν : ℕ)) (δ₀ : Fin (S.h + 1) → M)
      (hδ₀ : ∀ P : MvPolynomial (Fin (S.h + 1)) 𝔽, P ≠ 0 → aeval δ₀ P ≠ 0) (k : ℕ)
      (hk : l42cBound S Δ c < Fintype.card 𝔽 ^ k) (y : Fin S.m → M)
      (hy : ∀ i, y (S.mark i) = δ₀ i),
      ∃ (Λ : Fin ν → Fin (S.m - (S.h + 1)) → M) (Λs : Fin (S.m - (S.h + 1)) → M)
        (Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) M) (c' : MvPolynomial (Fin (S.h + 1)) M),
        (∀ j l, InFin (𝔽 := 𝔽) k (Λ j l)) ∧ (∀ l, InFin (𝔽 := 𝔽) k (Λs l)) ∧
        (∀ μ, InFin (𝔽 := 𝔽) k (Ψ.coeff μ)) ∧ Ψ.totalDegree ≤ Δ ∧
        c' ≠ 0 ∧ (∀ μ, InFin (𝔽 := 𝔽) k (c'.coeff μ)) ∧
        (∀ x ∈ V, eval (Fin.append (Fin.append (fun i => x (S.mark i))
            (fun j => ∑ l, Λ j l * S.nonMark x l)) (fun _ => ∑ l, Λs l * S.nonMark x l)) Ψ = 0) ∧
        (∀ lam : Fin ν → M, ∃ p : Polynomial M,
          p = MvPolynomial.eval₂ Polynomial.C
            (Fin.append (Fin.append (fun i => Polynomial.C (δ₀ i)) (fun j => Polynomial.C (lam j)))
              (fun _ : Fin 1 => (Polynomial.X : Polynomial M))) Ψ ∧
          0 < p.natDegree ∧ p.leadingCoeff = eval δ₀ c' ∧
          ∀ T : M, p.eval T = 0 → ∃ x ∈ S.fibre V δ₀,
            (fun j => ∑ l, Λ j l * S.nonMark x l) = lam ∧ ∑ l, Λs l * S.nonMark x l = T) ∧
        (∀ x ∈ S.fibre V δ₀, (fun j => ∑ l, Λ j l * S.nonMark x l) =
            (fun j => ∑ l, Λ j l * S.nonMark y l) →
          ‖(∑ l, Λs l * S.nonMark x l) - ∑ l, Λs l * S.nonMark y l‖ =
            ⨆ l, ‖S.nonMark x l - S.nonMark y l‖) := by
  obtain ⟨c, hc1, hc⟩ := exists_finite_projection (M := M) S
  refine ⟨c, hc1, fun V hV hdom Δ ν hdeg hdim δ₀ hδ₀ k hk y hy => ?_⟩
  classical
  obtain ⟨Λ, hΛ, hfib, hint0⟩ := hc V hV hdom Δ ν hdeg hdim δ₀ hδ₀ k hk
  have hint : ∀ l : Fin (S.m - (S.h + 1)), ∃ (Ψl : MvPolynomial (Fin (S.h + 1 + ν + 1)) M)
      (cl : MvPolynomial (Fin (S.h + 1)) M),
      (∀ x ∈ V, eval (Fin.append (Fin.append (fun i => x (S.mark i))
        (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l)) Ψl = 0) ∧
      l45StrongLead δ₀ Ψl cl := fun l => by
    obtain ⟨Ψl, cl, _, h1, h2⟩ := hint0 l
    exact ⟨Ψl, cl, h1, h2⟩
  have hfinY := (hfib (fun j => ∑ l, Λ j l * S.nonMark y l)).2.1
  have hncY := (hfib (fun j => ∑ l, Λ j l * S.nonMark y l)).2.2
  let F : Finset (Fin (S.m - (S.h + 1)) → M) :=
    hfinY.toFinset.image (fun x => fun l => S.nonMark x l - S.nonMark y l)
  have hFc : F.card ≤ Δ := by
    refine Finset.card_image_le.trans ?_
    rw [Set.ncard_eq_toFinset_card _ hfinY] at hncY
    exact hncY
  have hΔk : Δ < Fintype.card 𝔽 ^ k :=
    lt_of_le_of_lt (le_l42cBound S hc1) hk
  obtain ⟨Λs, hΛs, hsepΛs⟩ := l4a_sep_finset F k (lt_of_le_of_lt hFc hΔk)
  obtain ⟨Ψ, cP, hΨ, hΨdeg, hcne, hcfin, hΨvan, hroot⟩ :=
    exists_hypersurface_eq S hV hdom hdeg hdim δ₀ hδ₀ k Λ hΛ (fun lam => (hfib lam).2.1) hint
      Λs hΛs
  refine ⟨Λ, Λs, Ψ, cP, hΛ, hΛs, hΨ, hΨdeg, hcne, hcfin, hΨvan, ?_, ?_⟩
  · intro lam
    exact ⟨_, rfl, (hroot lam).1, (hroot lam).2.1, (hroot lam).2.2⟩
  · intro x hx hxeq
    have hxF : (fun l => S.nonMark x l - S.nonMark y l) ∈ F :=
      Finset.mem_image.mpr ⟨x, (Set.Finite.mem_toFinset hfinY).mpr ⟨hx, hxeq⟩, rfl⟩
    have h1 := hsepΛs _ hxF
    have hrw : ∑ l, Λs l * (S.nonMark x l - S.nonMark y l) =
        (∑ l, Λs l * S.nonMark x l) - ∑ l, Λs l * S.nonMark y l := by
      rw [← Finset.sum_sub_distrib]
      congr 1
      funext l
      ring
    rw [← hrw]
    exact h1

variable {L : Type*} [NormedField L] [Algebra 𝔽 L]
variable {S : FrobSystem 𝔽} {Gf : GaussField 𝔽 L S.h} {amb : AmbientData 𝔽 L M}
  {η : Fin S.m → L} {G : Fin S.D → PowerSeries M} {𝒰 : Ultrafilter ℕ}
  {Gk : Fin S.D → GaussCompletion M (S.h + 1)} {V : ℕ → Set (Fin S.m → M)}
  {W : ℕ → Set (Fin S.NN → M)}

/-! Moved from `Lifting/Chain.lean` (assembly of L4-2, L4-4, L4-5). Statement unchanged. -/

/-- Glue (approximation, `lem:approx`(a) for polynomials with coefficients in `𝔽_{Q^ℓ}`). -/
theorem l4a_approx (H : LiftChainHyp S Gf amb η G 𝒰 Gk V W) (D : ℕ) :
    ∃ ε : ℕ → ℝ, Negligible 𝒰 ‖Gf.θ‖ ε ∧ ∀ᶠ ℓ in (𝒰 : Filter ℕ),
      ∀ P : MvPolynomial (Fin S.m) M, (∀ μ, InFin (𝔽 := 𝔽) ℓ (P.coeff μ)) →
        P.totalDegree ≤ ℓ ^ D → (∀ x ∈ V ℓ, MvPolynomial.eval x P = 0) →
        ‖MvPolynomial.eval (fun j => amb.ι (η j)) P‖ ≤ ε ℓ := by
  obtain ⟨ε, hεneg, hε⟩ := IsApproxLoci.small_finiteField (𝔽 := 𝔽) H.free
    Gf.one_lt_norm_theta H.V_loci (D + 1)
  refine ⟨ε, hεneg, ?_⟩
  have hge : ∀ᶠ ℓ in (𝒰 : Filter ℕ), 1 ≤ ℓ := by
    apply H.free
    rw [Nat.cofinite_eq_atTop]
    exact Filter.eventually_ge_atTop 1
  filter_upwards [hε, hge] with ℓ hℓ hℓ1
  intro P hP hdeg hvan
  refine hℓ P ⟨ℓ, hℓ1, Nat.le_self_pow (Nat.succ_ne_zero D) ℓ, fun μ => hP μ⟩ ?_ hvan
  exact hdeg.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ D))

/-- Positive-level form of `l4a_norm_ge_one` (proved). Needs `1 ≤ ℓ`, see the note on
`l4a_norm_ge_one`. Gauss norm of a nonzero `𝔽_{Q^ℓ}`-polynomial at the marking is `≥ 1`:
the coefficients are collected in the finite subfield `Kf = {x : x^{Q^ℓ} = x} ⊆ M` and
`GaussField.one_le_norm_aeval_marking` applies. -/
theorem l4a_norm_ge_one_of_pos (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (c : MvPolynomial (Fin (S.h + 1)) M)
    (hc : c ≠ 0) (hcc : ∀ μ, InFin (𝔽 := 𝔽) ℓ (c.coeff μ)) :
    1 ≤ ‖MvPolynomial.eval (fun i => amb.ι (Gf.marking i)) c‖ := by
  classical
  obtain ⟨p, hpchar, ⟨n, hp, hqcard⟩⟩ := FiniteField.card' 𝔽
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP M p := charP_of_injective_algebraMap (RingHom.injective (algebraMap 𝔽 M)) p
  haveI : ExpChar M p := inferInstance
  have hQ : Fintype.card 𝔽 ^ ℓ = p ^ ((n : ℕ) * ℓ) := by rw [hqcard, ← pow_mul]
  have hQ2 : 1 < Fintype.card 𝔽 ^ ℓ := by
    have h2 : 1 < Fintype.card 𝔽 := Fintype.one_lt_card
    exact Nat.one_lt_pow (by omega) h2
  let Kf : Subfield M := (iterateFrobenius M p ((n : ℕ) * ℓ)).eqLocusField (RingHom.id M)
  have hmemK : ∀ x : M, x ∈ Kf ↔ x ^ (Fintype.card 𝔽 ^ ℓ) = x := by
    intro x
    change iterateFrobenius M p ((n : ℕ) * ℓ) x = (RingHom.id M) x ↔ _
    rw [iterateFrobenius_def, RingHom.id_apply, hQ]
  have hfin : (Kf : Set M).Finite := by
    refine (Polynomial.rootSet_finite
      (Polynomial.X ^ (Fintype.card 𝔽 ^ ℓ) - Polynomial.X : Polynomial M) M).subset ?_
    intro x hx
    have hx' := (hmemK x).mp hx
    rw [Polynomial.mem_rootSet_of_ne (Polynomial.X_pow_sub_X_ne_zero hQ2)]
    simp [hx']
  haveI : Finite Kf := hfin.to_subtype
  letI : Algebra Kf M := Kf.subtype.toAlgebra
  have hcK : ∀ μ, c.coeff μ ∈ Kf := fun μ => (hmemK _).mpr (hcc μ)
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial (Fin (S.h + 1)) Kf,
      MvPolynomial.map Kf.subtype P = c := by
    refine ⟨∑ μ ∈ c.support, MvPolynomial.monomial μ (⟨c.coeff μ, hcK μ⟩ : Kf), ?_⟩
    conv_rhs => rw [MvPolynomial.as_sum c]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun μ _ => ?_)
    rw [MvPolynomial.map_monomial]
    rfl
  have hP0 : P ≠ 0 := by
    rintro rfl
    apply hc
    rw [← hP, map_zero]
  have hev : MvPolynomial.eval (fun i => amb.ι (Gf.marking i)) c =
      MvPolynomial.aeval (fun i => amb.ι (Gf.marking i)) P := by
    rw [← hP, MvPolynomial.eval_map, MvPolynomial.aeval_def]
    rfl
  rw [hev]
  exact GaussField.one_le_norm_aeval_marking Gf amb.ι.toRingHom amb.isometry P hP0

/-- Glue (`lem:near`, marking dominance of the approximate loci). -/
theorem l4a_marking_dominant (H : LiftChainHyp S Gf amb η G 𝒰 Gk V W) :
    ∀ᶠ ℓ in (𝒰 : Filter ℕ), S.MarkDominant (V ℓ) :=
  dimension_a_mark H

/-- L4 (`lem:near`). Eventually there is `x̂_ℓ ∈ V ℓ` with `δ(x̂_ℓ) = δ₀` and `‖x̂_ℓ - η‖`
negligible. Split L4-1..L4-6 in README. -/
theorem exists_near (H : LiftChainHyp S Gf amb η G 𝒰 Gk V W) :
    ∃ (xhat : ℕ → Fin S.m → M) (ε : ℕ → ℝ), Negligible 𝒰 ‖Gf.θ‖ ε ∧
      ∀ᶠ ℓ in (𝒰 : Filter ℕ), xhat ℓ ∈ V ℓ ∧
        (∀ i, xhat ℓ (S.mark i) = amb.ι (Gf.marking i)) ∧
        ∀ j, ‖xhat ℓ j - amb.ι (η j)‖ ≤ ε ℓ := by
  classical
  obtain ⟨C, hCdeg⟩ := H.V_loci.deg
  obtain ⟨v, hvdim⟩ := H.V_loci.dim
  have hirr := H.V_loci.irred
  have hdom := l4a_marking_dominant H
  have hfree : ∀ P : ℕ → Prop, (∀ᶠ ℓ in (Filter.atTop : Filter ℕ), P ℓ) →
      ∀ᶠ ℓ in (𝒰 : Filter ℕ), P ℓ := fun P hP =>
    H.free (by rw [Nat.cofinite_eq_atTop]; exact hP)
  have hq : 2 ≤ Fintype.card 𝔽 := by
    have := Fintype.one_lt_card (α := 𝔽)
    omega
  obtain ⟨cexp, hcexp1, hcore⟩ := l4a_core (M := M) S
  have hbig := hfree _ (l4a_exp_eventually ((S.m + 1) ^ cexp) (C * cexp) hq)
  obtain ⟨εA, hεAneg, hεA⟩ := l4a_approx H C
  have hδ₀ : ∀ P : MvPolynomial (Fin (S.h + 1)) 𝔽, P ≠ 0 →
      aeval (fun i => amb.ι (Gf.marking i)) P ≠ 0 := by
    intro P hP h0
    have key : 1 ≤ ‖aeval (fun i => amb.ι (Gf.marking i)) P‖ :=
      Gf.one_le_norm_aeval_marking amb.ι.toRingHom amb.isometry P hP
    rw [h0, norm_zero] at key
    linarith
  have hy : ∀ i, amb.ι (η (S.mark i)) = amb.ι (Gf.marking i) := fun i => by
    rw [H.pt.marking i]
  have hgood : ∀ E : ℕ, ∀ᶠ ℓ in (𝒰 : Filter ℕ), ∃ x ∈
      {x : Fin S.m → M | x ∈ V ℓ ∧ ∀ i, x (S.mark i) = amb.ι (Gf.marking i)},
      ∀ j, ‖x j - amb.ι (η j)‖ ≤ ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ E)) := by
    intro E
    have hnegE := hεAneg (C + E)
    have hpos1 : ∀ᶠ ℓ in (𝒰 : Filter ℕ), 1 ≤ ℓ := by
      apply H.free
      rw [Nat.cofinite_eq_atTop]
      exact Filter.eventually_ge_atTop 1
    filter_upwards [hdom, hirr, hbig, hCdeg, hvdim, hεA, hnegE, hpos1] with ℓ hdomℓ hirrℓ hbigℓ
      hdegℓ hdimℓ hAℓ hnegℓ hposℓ
    have hge := l4a_dim_ge S (V ℓ) hirrℓ hdomℓ
    rw [hdimℓ] at hge
    have hv : S.h + 1 ≤ v := by exact_mod_cast hge
    have hdimν : Var.dim (V ℓ) = ((S.h + 1 + (v - (S.h + 1)) : ℕ) : WithBot ℕ∞) := by
      rw [hdimℓ]
      congr 1
      omega
    have hpow1 : 1 ≤ ℓ ^ C := Nat.one_le_pow C ℓ (by omega)
    have hboundle : l42cBound S (ℓ ^ C) cexp ≤ (S.m + 1) ^ cexp * ℓ ^ (C * cexp) := by
      unfold l42cBound
      rw [max_eq_right hpow1, mul_pow, pow_mul, mul_comm]
    have hkℓ : l42cBound S (ℓ ^ C) cexp < Fintype.card 𝔽 ^ ℓ :=
      lt_of_le_of_lt hboundle hbigℓ
    obtain ⟨Λ, Λs, Ψ, c, hΛ, hΛs, hΨc, hΨdeg, hcne, hcc, hvan, hroot, hsep⟩ :=
      hcore (V ℓ) hirrℓ hdomℓ (ℓ ^ C) (v - (S.h + 1)) hdegℓ hdimν
        (fun i => amb.ι (Gf.marking i)) hδ₀ ℓ hkℓ (fun j => amb.ι (η j)) hy
    obtain ⟨P, hPc, hPdeg, hPev⟩ := l4a_subst S Λ Λs ℓ hΛ hΛs Ψ hΨc
    have hPvan : ∀ x ∈ V ℓ, MvPolynomial.eval x P = 0 := fun x hx => by
      rw [hPev x]
      exact hvan x hx
    have hPapp := hAℓ P hPc (hPdeg.trans hΨdeg) hPvan
    obtain ⟨T0, hT0⟩ : ∃ T0 : M, T0 = ∑ l, Λs l * S.nonMark (fun j' => amb.ι (η j')) l :=
      ⟨_, rfl⟩
    obtain ⟨p, hpdef, hdp, hlead, hrootT⟩ :=
      hroot (fun j => ∑ l, Λ j l * S.nonMark (fun j' => amb.ι (η j')) l)
    have hpT : p.eval T0 = MvPolynomial.eval (fun j => amb.ι (η j)) P := by
      rw [hPev, hpdef, l4a_eval_eval₂, hT0]
      congr 2
      funext i
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · refine Fin.addCases (fun a' => ?_) (fun b' => ?_) a
        · simp [Fin.append_left, H.pt.marking]
        · simp [Fin.append_left, Fin.append_right, Polynomial.eval_finsetSum]
      · simp [Fin.append_right]
    have hdT : p.natDegree ≤ ℓ ^ C := by
      rw [hpdef]
      exact (l4a_p_natDeg S Ψ _ _).trans hΨdeg
    have hlead1 : 1 ≤ ‖p.leadingCoeff‖ := by
      rw [hlead]
      exact l4a_norm_ge_one_of_pos ℓ hposℓ c hcne hcc
    obtain ⟨τ, hτ, hτb⟩ := l4a_root_bound p hdp T0
    have hbound1 : ‖T0 - τ‖ ^ p.natDegree ≤ εA ℓ := by
      have hnn : 0 ≤ ‖T0 - τ‖ ^ p.natDegree := by positivity
      have h1 : ‖T0 - τ‖ ^ p.natDegree ≤ ‖T0 - τ‖ ^ p.natDegree * ‖p.leadingCoeff‖ :=
        le_mul_of_one_le_right hnn hlead1
      rw [hpT] at hτb
      linarith
    have hbound2 : ‖T0 - τ‖ ≤ ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ E)) :=
      l4a_pow_bound Gf.one_lt_norm_theta _ (norm_nonneg _) ℓ p.natDegree C E hdp hdT
        (le_trans hbound1 hnegℓ)
    obtain ⟨x, hxfib, hxproj, hxτ⟩ := hrootT τ hτ
    refine ⟨x, ⟨hxfib.1, hxfib.2⟩, fun j => ?_⟩
    rcases l4a_coord_split S j with ⟨i, rfl⟩ | ⟨kk, rfl⟩
    · have h0 : x (S.mark i) - amb.ι (η (S.mark i)) = 0 := by
        rw [hy i]
        exact sub_eq_zero.mpr (hxfib.2 i)
      rw [h0, norm_zero]
      positivity
    · have hsepx := hsep x hxfib hxproj
      rw [hxτ, ← hT0] at hsepx
      have hle : ‖S.nonMark x kk - S.nonMark (fun j' => amb.ι (η j')) kk‖ ≤ ‖τ - T0‖ := by
        rw [hsepx]
        exact le_ciSup (f := fun l => ‖S.nonMark x l - S.nonMark (fun j' => amb.ι (η j')) l‖)
          (Set.finite_range _).bddAbove kk
      calc ‖x (S.nonMarkIdx kk) - amb.ι (η (S.nonMarkIdx kk))‖
          = ‖S.nonMark x kk - S.nonMark (fun j' => amb.ι (η j')) kk‖ := rfl
        _ ≤ ‖τ - T0‖ := hle
        _ = ‖T0 - τ‖ := norm_sub_rev _ _
        _ ≤ ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ E)) := hbound2
  obtain ⟨xhat, ε, hε, hx⟩ :=
    l4a_diag (𝒰 := 𝒰) H.free Gf.one_lt_norm_theta
      (T := fun ℓ => {x : Fin S.m → M | x ∈ V ℓ ∧ ∀ i, x (S.mark i) = amb.ι (Gf.marking i)})
      (fun j => amb.ι (η j)) hgood
  exact ⟨xhat, ε, hε, hx.mono fun ℓ hℓ => ⟨hℓ.1.1, hℓ.1.2, hℓ.2⟩⟩

end DenisAxSchanuel
