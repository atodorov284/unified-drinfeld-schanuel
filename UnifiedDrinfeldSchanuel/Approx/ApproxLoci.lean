module

public import UnifiedDrinfeldSchanuel.Foundations.Asymptotics
public import UnifiedDrinfeldSchanuel.Varieties.Basic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Approximate loci (task A1)

Preprint `body.tex`, §`sec:effective`–§`ssec:asymptotic`, Lemma `lem:approx`.

Frozen predicate (owner): `IsApproxLoci 𝒰 b a X V` packages the conclusions of `lem:approx`
for a point `a ∈ K^m` of a valued field `K ⊇ 𝔽` and a sequence `V ℓ ⊆ Ω^m` of closed sets over
`𝔽`: eventually `𝔽`-irreducible subsets of `X`, polynomially bounded degree, constant dimension,
(a) negligible values of vanishing polynomials, (c) moderate-inverse values of non-vanishing ones.
-/

namespace DenisAxSchanuel

open MvPolynomial Filter

variable {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra 𝔽 Ω]
variable {K : Type*} [NormedField K] [Algebra 𝔽 K] {m : ℕ}

/-- The conclusions of `lem:approx` (a), (c), plus irreducibility, degree and dimension. -/
structure IsApproxLoci (𝒰 : Ultrafilter ℕ) (b : ℝ) (a : Fin m → K) (X : Set (Fin m → Ω))
    (V : ℕ → Set (Fin m → Ω)) : Prop where
  sub : ∀ᶠ ℓ in (𝒰 : Filter ℕ), V ℓ ⊆ X
  irred : ∀ᶠ ℓ in (𝒰 : Filter ℕ), Var.IsIrredOver 𝔽 Ω (V ℓ)
  deg : ∃ C : ℕ, ∀ᶠ ℓ in (𝒰 : Filter ℕ), Var.deg (V ℓ) ≤ ((ℓ ^ C : ℕ) : ℕ∞)
  dim : ∃ v : ℕ, ∀ᶠ ℓ in (𝒰 : Filter ℕ), Var.dim (V ℓ) = v
  small : ∀ C : ℕ, ∃ ε : ℕ → ℝ, Negligible 𝒰 b ε ∧ ∀ᶠ ℓ in (𝒰 : Filter ℕ),
    ∀ P ∈ vanishingIdeal 𝔽 (V ℓ), P.totalDegree ≤ ℓ ^ C → ‖aeval a P‖ ≤ ε ℓ
  large : ∀ C : ℕ, ∃ C' : ℕ, ∀ᶠ ℓ in (𝒰 : Filter ℕ),
    ∀ P : MvPolynomial (Fin m) 𝔽, P.totalDegree ≤ ℓ ^ C → P ∉ vanishingIdeal 𝔽 (V ℓ) →
      b ^ (-((ℓ : ℝ) ^ C')) ≤ ‖aeval a P‖

/-- A1-final (final assertion of `lem:approx`). A sequence of polynomials of polynomially
bounded degree with negligible values at `a` eventually vanishes on `V ℓ`. -/
theorem IsApproxLoci.eventually_mem {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ cofinite)
    {b : ℝ} (hb : 1 < b) {a : Fin m → K} {X : Set (Fin m → Ω)} {V : ℕ → Set (Fin m → Ω)}
    (hV : IsApproxLoci (𝔽 := 𝔽) 𝒰 b a X V) (P : ℕ → MvPolynomial (Fin m) 𝔽)
    (hdeg : PolyBounded 𝒰 (fun ℓ => (P ℓ).totalDegree))
    (hneg : Negligible 𝒰 b (fun ℓ => ‖aeval a (P ℓ)‖)) :
    ∀ᶠ ℓ in (𝒰 : Filter ℕ), P ℓ ∈ vanishingIdeal 𝔽 (V ℓ) := by
  obtain ⟨C, hC⟩ := hdeg
  obtain ⟨C', hC'⟩ := hV.large C
  have hneg' := hneg (C' + 1)
  have hge : ∀ᶠ ℓ in (𝒰 : Filter ℕ), 2 ≤ ℓ := by
    apply h𝒰
    rw [Nat.cofinite_eq_atTop]
    exact Filter.eventually_ge_atTop 2
  filter_upwards [hC, hC', hneg', hge] with ℓ hdegℓ hlargeℓ hnegℓ hℓ2
  by_contra hmem
  have hlow := hlargeℓ (P ℓ) hdegℓ hmem
  have hbase : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 1 < ℓ)
  have hlt : -((ℓ : ℝ) ^ (C' + 1)) < -((ℓ : ℝ) ^ C') := by
    have hpos : 0 < (ℓ : ℝ) ^ C' := pow_pos (by linarith) _
    rw [pow_succ]
    nlinarith
  have hstrict : b ^ (-((ℓ : ℝ) ^ (C' + 1))) < b ^ (-((ℓ : ℝ) ^ C')) :=
    Real.rpow_lt_rpow_of_exponent_lt hb hlt
  linarith

private lemma norm_eq_one_of_pow_fixed {K : Type*} [NormedField K] {Q : ℕ} (hQ2 : 1 < Q)
    {x : K} (hx0 : x ≠ 0) (hx : x ^ Q = x) : ‖x‖ = 1 := by
  have hQne : Q - 1 ≠ 0 := by omega
  have hpow : x ^ (Q - 1) = 1 := by
    have hQeq : Q = (Q - 1) + 1 := by omega
    rw [hQeq, pow_succ] at hx
    exact mul_right_cancel₀ hx0 (by simpa using hx)
  have hnormpow : ‖x‖ ^ (Q - 1) = 1 := by
    rw [← norm_pow, hpow, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg x) hQne).mp hnormpow

private lemma card_rootSet_X_pow_sub_X {K : Type*} [Field K] [IsAlgClosed K]
    (Q : ℕ) (hQ2 : 1 < Q) (hQ0 : (Q : K) = 0) :
    Fintype.card ((Polynomial.X ^ Q - Polynomial.X : Polynomial K).rootSet K) = Q := by
  classical
  set p : Polynomial K := Polynomial.X ^ Q - Polynomial.X
  have hpne : p ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hQ2
  have hderiv : p.derivative = -1 := by
    dsimp [p]
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
    simp [hQ0]
  have hsep : p.Separable := by
    rw [Polynomial.separable_def, hderiv]
    simpa using (isCoprime_one_right.neg_right (R := Polynomial K))
  have hsplit : (p.map (algebraMap K K)).Splits := by
    simpa using (IsAlgClosed.splits p)
  rw [Polynomial.card_rootSet_eq_natDegree (F := K) (K := K) hsep hsplit]
  exact Polynomial.natDegree_X_pow_sub_X hQ2

private lemma map_eval_eq_eval_map {R : Type*} [CommSemiring R] {σ : Type*} [DecidableEq σ]
    (φ : R →+* R) (P : MvPolynomial σ R) (y : σ → R) :
    φ (MvPolynomial.eval y P) =
      MvPolynomial.eval (fun i => φ (y i)) (MvPolynomial.map φ P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

/-- A1b (`lem:approx`(b)). When `K = Ω` (algebraically closed, so points of `V ℓ` live in `K`),
property (a) extends to polynomials with coefficients in finite subfields `𝔽_{Q^{m_ℓ}} ⊆ K` with
`m_ℓ ≤ ℓ^C`: such polynomials vanishing on `V ℓ` have negligible values at `a`, uniformly. -/
theorem IsApproxLoci.small_finiteField {N : Type*} [NormedField N] [IsUltrametricDist N]
    [IsAlgClosed N] [Algebra 𝔽 N]
    {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ cofinite) {b : ℝ} (hb : 1 < b)
    {a : Fin m → N} {X : Set (Fin m → N)} {V : ℕ → Set (Fin m → N)}
    (hV : IsApproxLoci (Ω := N) (K := N) (𝔽 := 𝔽) 𝒰 b a X V) (C : ℕ) :
    ∃ ε : ℕ → ℝ, Negligible 𝒰 b ε ∧ ∀ᶠ ℓ in (𝒰 : Filter ℕ),
      ∀ P : MvPolynomial (Fin m) N,
        (∃ k : ℕ, 1 ≤ k ∧ k ≤ ℓ ^ C ∧ ∀ μ, (P.coeff μ) ^ (Fintype.card 𝔽 ^ k) = P.coeff μ) →
        P.totalDegree ≤ ℓ ^ C → (∀ x ∈ V ℓ, eval x P = 0) → ‖eval a P‖ ≤ ε ℓ := by
  classical
  obtain ⟨ε, hεneg, hsmall⟩ := hV.small C
  refine ⟨ε, hεneg, ?_⟩
  filter_upwards [hsmall, hV.irred] with ℓ hsmallℓ hirredℓ
  intro P hkdata hdegP hvan
  rcases hkdata with ⟨k, hk1, hkle, hfix⟩
  let q : ℕ := Fintype.card 𝔽
  let Q : ℕ := q ^ k
  obtain ⟨p, hpcharF, ⟨npos, hnpos⟩, hp, hqcard⟩ := FiniteField.card' 𝔽
  haveI : Fact p.Prime := ⟨hp⟩
  let s : ℕ := npos
  have hqcard' : q = p ^ s := by simpa [q, s] using hqcard
  have hinj : Function.Injective (algebraMap 𝔽 N) := RingHom.injective _
  haveI : CharP N p := charP_of_injective_algebraMap hinj p
  haveI : ExpChar N p := inferInstance
  have hq2 : 1 < q := by simpa [q] using Fintype.one_lt_card (α := 𝔽)
  have hQ2 : 1 < Q := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    change 1 < q ^ k
    rw [hr, pow_succ']
    have hpos : 0 < q ^ r := pow_pos (by omega) r
    have hqle : q ≤ q * q ^ r := Nat.le_mul_of_pos_right q hpos
    exact lt_of_lt_of_le hq2 hqle
  have hqN : (q : N) = 0 := by
    have h1 : ((q : ℕ) : 𝔽) = 0 := by
      change (Fintype.card 𝔽 : 𝔽) = 0
      exact Nat.cast_card_eq_zero 𝔽
    have h3 : algebraMap 𝔽 N ((q : ℕ) : 𝔽) = ((q : ℕ) : N) :=
      map_natCast (algebraMap 𝔽 N) q
    rw [← h3, h1, map_zero]
  have hQN : (Q : N) = 0 := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    change ((q ^ k : ℕ) : N) = 0
    rw [hr, pow_succ]
    norm_cast
    rw [Nat.cast_mul, hqN]
    simp
  have hQeq : Q = p ^ (s * k) := by
    change q ^ k = p ^ (s * k)
    rw [hqcard', ← pow_mul]
  have hQeqN : ∀ x : N, x ^ Q = x ^ p ^ (s * k) := fun x => by rw [hQeq]
  let S : Subfield N := (iterateFrobenius N p (s * k)).eqLocusField (RingHom.id N)
  have hmemS : ∀ x : N, x ∈ S ↔ x ^ Q = x := by
    intro x
    change iterateFrobenius N p (s * k) x = x ↔ x ^ Q = x
    rw [iterateFrobenius_def]
    have hpow : x ^ p ^ (s * k) = x ^ Q := (hQeqN x).symm
    rw [hpow]
  have hAlgebraMem : ∀ c : 𝔽, algebraMap 𝔽 N c ∈ S := by
    intro c
    rw [hmemS]
    have hc : c ^ Q = c := by
      dsimp [Q, q]
      exact FiniteField.pow_card_pow k c
    rw [← map_pow, hc]
  let E : IntermediateField 𝔽 N := S.toIntermediateField hAlgebraMem
  have hmemE : ∀ x : N, x ∈ E ↔ x ^ Q = x := fun x => hmemS x
  let pN : Polynomial N := Polynomial.X ^ Q - Polynomial.X
  have hpN_ne : pN ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hQ2
  have hrootcardN : Fintype.card (pN.rootSet N) = Q := by
    dsimp [pN]
    exact card_rootSet_X_pow_sub_X Q hQ2 hQN
  let eE : E ≃ pN.rootSet N :=
    { toFun := fun c =>
        ⟨c.1, (Polynomial.mem_rootSet_of_ne hpN_ne).mpr (by
          have hc : c.1 ^ Q = c.1 := (hmemE c.1).mp c.2
          simp [pN, hc])⟩
      invFun := fun x =>
        ⟨x.1, (hmemE x.1).mpr (by
          have hx := (Polynomial.mem_rootSet_of_ne hpN_ne).mp x.2
          have h : x.1 ^ Q - x.1 = 0 := by simpa [pN] using hx
          exact sub_eq_zero.mp h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  letI : Fintype E := Fintype.ofEquiv (pN.rootSet N) eE.symm
  have hcardE : Fintype.card E = Q := by
    rw [Fintype.card_congr eE]
    exact hrootcardN
  haveI : Module.Finite 𝔽 E :=
    (Module.finite_iff_finite (R := 𝔽) (M := E)).mpr (Finite.of_fintype E)
  have hfinrank : Module.finrank 𝔽 E = k := by
    have hcard := Module.natCard_eq_pow_finrank (K := 𝔽) (V := E)
    rw [Nat.card_eq_fintype_card (α := E), hcardE,
      Nat.card_eq_fintype_card (α := 𝔽)] at hcard
    have hcard' : q ^ k = q ^ Module.finrank 𝔽 E := by simpa [Q, q] using hcard
    exact (Nat.pow_right_injective (by omega : 2 ≤ q) hcard').symm
  haveI : PerfectField 𝔽 := inferInstance
  haveI : Algebra.IsSeparable 𝔽 E := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have htrace : ∀ x : E, algebraMap 𝔽 N (Algebra.trace 𝔽 E x) =
      ∑ j ∈ Finset.range k, (x : N) ^ (q ^ j) := by
    intro x
    have h := FiniteField.algebraMap_trace_eq_sum_pow 𝔽 E x
    rw [hfinrank] at h
    have hqnat : Nat.card 𝔽 = q := by rw [Nat.card_eq_fintype_card]
    rw [hqnat] at h
    have hc := congrArg (fun y : E => (y : N)) h
    simpa [map_sum, map_pow] using hc
  let cE : (Fin m →₀ ℕ) → E := fun μ =>
    ⟨P.coeff μ, (hmemE (P.coeff μ)).mpr (by simpa [q, Q] using hfix μ)⟩
  let Qcoeff : E → MvPolynomial (Fin m) 𝔽 := fun lam =>
    AddMonoidAlgebra.ofCoeff
      (Finsupp.onFinset P.support
        (fun μ => Algebra.trace 𝔽 E (lam * cE μ))
        (by
          intro μ hμ
          by_contra hnot
          have hc0 : cE μ = 0 := by
            apply Subtype.ext
            exact Finsupp.notMem_support_iff.mp hnot
          exact hμ (by simp [hc0])))
  have hQcoeff : ∀ (lam : E) (μ : Fin m →₀ ℕ),
      (Qcoeff lam).coeff μ = Algebra.trace 𝔽 E (lam * cE μ) := by
    intro lam μ
    by_cases hμ : μ ∈ P.support
    · change (Finsupp.onFinset P.support
          (fun μ => Algebra.trace 𝔽 E (lam * cE μ))
          (by
            intro ν hν
            by_contra hnot
            have hc0 : cE ν = 0 := by
              apply Subtype.ext
              exact Finsupp.notMem_support_iff.mp hnot
            exact hν (by simp [hc0]))) μ = _
      simp
    · have hP0 : P.coeff μ = 0 := Finsupp.notMem_support_iff.mp hμ
      have hc0 : cE μ = 0 := by
        apply Subtype.ext
        exact hP0
      change (Finsupp.onFinset P.support
          (fun μ => Algebra.trace 𝔽 E (lam * cE μ))
          (by
            intro ν hν
            by_contra hnot
            have hcν : cE ν = 0 := by
              apply Subtype.ext
              exact Finsupp.notMem_support_iff.mp hnot
            exact hν (by simp [hcν]))) μ = _
      simp [hc0]
  have hdegQ : ∀ lam : E, (Qcoeff lam).totalDegree ≤ P.totalDegree := by
    intro lam
    have hsupp : (Qcoeff lam).support ⊆ P.support := by
      intro μ hμ
      rw [MvPolynomial.mem_support_iff] at hμ ⊢
      intro hP0
      apply hμ
      rw [hQcoeff]
      have hc0 : cE μ = 0 := by
        apply Subtype.ext
        exact hP0
      rw [hc0, mul_zero, map_zero]
    unfold MvPolynomial.totalDegree
    exact Finset.sup_mono hsupp
  have hφ_apply : ∀ (j : ℕ) (x : N),
      iterateFrobenius N p (s * j) x = x ^ (q ^ j) := by
    intro j x
    rw [iterateFrobenius_def]
    have hpowexp : p ^ (s * j) = q ^ j := by
      rw [hqcard', pow_mul]
    rw [hpowexp]
  have hPj_zero : ∀ j < k, ∀ x ∈ V ℓ,
      MvPolynomial.eval x (MvPolynomial.map (iterateFrobenius N p (s * j)) P) = 0 := by
    intro j hj x hx
    let σeq : N ≃+* N := iterateFrobeniusEquiv N p (s * j)
    let σr : N →+* N := iterateFrobenius N p (s * j)
    have hσeq_apply : ∀ z : N, σeq z = σr z := fun z => by
      change iterateFrobenius N p (s * j) z = σr z
      rfl
    have hσfix : ∀ c : 𝔽, σr (algebraMap 𝔽 N c) = algebraMap 𝔽 N c := by
      intro c
      have hc : c ^ (q ^ j) = c := by
        have := FiniteField.pow_card_pow (K := 𝔽) j c
        simpa [q] using this
      rw [hφ_apply j, ← map_pow, hc]
    let σA : N →ₐ[𝔽] N := { σr with commutes' := hσfix }
    have hσA_apply : ∀ z : N, σA z = σeq z := fun z => (hσeq_apply z).symm
    rcases hirredℓ.1 with ⟨Icls, hVeq⟩
    have hxZ : x ∈ MvPolynomial.zeroLocus N Icls := by
      rw [hVeq] at hx
      exact hx
    let y : Fin m → N := fun i => σeq.symm (x i)
    have hyV : y ∈ V ℓ := by
      rw [hVeq]
      intro p hp
      have hσzero : σA (MvPolynomial.aeval y p) = 0 := by
        rw [MvPolynomial.comp_aeval_apply]
        have hcoord : (fun i => σA (y i)) = x := by
          funext i
          rw [hσA_apply]
          exact σeq.apply_symm_apply (x i)
        rw [hcoord]
        exact hxZ p hp
      apply σeq.injective
      rw [map_zero]
      rw [← hσA_apply]
      exact hσzero
    have hPy : MvPolynomial.eval y P = 0 := hvan y hyV
    have hmap := map_eval_eq_eval_map σr P y
    have hσPy : σr (MvPolynomial.eval y P) = 0 := by rw [hPy, map_zero]
    rw [hσPy] at hmap
    have hcoord : (fun i => σr (y i)) = x := by
      funext i
      rw [← hσeq_apply]
      exact σeq.apply_symm_apply (x i)
    rw [hcoord] at hmap
    exact hmap.symm
  have hQpoly : ∀ lam : E,
      MvPolynomial.map (algebraMap 𝔽 N) (Qcoeff lam) =
        ∑ j ∈ Finset.range k,
          MvPolynomial.C ((lam : N) ^ (q ^ j)) *
            MvPolynomial.map (iterateFrobenius N p (s * j)) P := by
    intro lam
    ext μ
    rw [MvPolynomial.coeff_map, hQcoeff, htrace (lam * cE μ), MvPolynomial.coeff_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, hφ_apply j (P.coeff μ)]
    simp [mul_pow, cE]
  have hQvan : ∀ lam : E, Qcoeff lam ∈ vanishingIdeal 𝔽 (V ℓ) := by
    intro lam
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map, hQpoly lam]
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro j hj
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_C]
    have hPj := hPj_zero j (Finset.mem_range.mp hj) x hx
    rw [hPj, mul_zero]

  let b : Module.Basis (Fin (Module.finrank 𝔽 E)) 𝔽 E := Module.finBasis 𝔽 E
  let bd : Module.Basis (Fin (Module.finrank 𝔽 E)) 𝔽 E := b.traceDual
  have hrepr : ∀ (c : E) (i : Fin (Module.finrank 𝔽 E)),
      b.repr c i = Algebra.trace 𝔽 E (c * bd i) := by
    intro c i
    have h := Module.Basis.traceDual_repr_apply (b := bd) c i
    simpa [bd, Module.Basis.traceDual_traceDual, Algebra.traceForm_apply, mul_comm] using h
  have hdecomp : ∀ c : E, (c : N) =
      ∑ i : Fin (Module.finrank 𝔽 E),
        (b i : N) * algebraMap 𝔽 N (Algebra.trace 𝔽 E (bd i * c)) := by
    intro c
    have hsum := b.sum_repr c
    have hval := congrArg (fun y : E => (y : N)) hsum
    rw [← hval]
    change E.val (∑ i, (b.repr c i) • b i) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Algebra.smul_def, map_mul]
    rw [AlgHom.commutes, hrepr c i]
    have htr : Algebra.trace 𝔽 E (c * bd i) = Algebra.trace 𝔽 E (bd i * c) := by
      congr 1
      ring
    rw [htr, mul_comm ((algebraMap 𝔽 N) (Algebra.trace 𝔽 E (bd i * c)))]
    rfl
  have hcoeff_decomp : ∀ μ : Fin m →₀ ℕ,
      P.coeff μ = ∑ i : Fin (Module.finrank 𝔽 E),
        (b i : N) * algebraMap 𝔽 N (Algebra.trace 𝔽 E (bd i * cE μ)) := by
    intro μ
    have h := hdecomp (cE μ)
    have hc : (cE μ : N) = P.coeff μ := rfl
    rw [hc] at h
    exact h
  have hPpoly : P = ∑ i : Fin (Module.finrank 𝔽 E),
      MvPolynomial.C (b i : N) *
        MvPolynomial.map (algebraMap 𝔽 N) (Qcoeff (bd i)) := by
    ext μ
    rw [MvPolynomial.coeff_sum, hcoeff_decomp μ]
    apply Finset.sum_congr rfl
    intro i _
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, hQcoeff]
  have hEvalDecomp : MvPolynomial.eval a P =
      ∑ i : Fin (Module.finrank 𝔽 E),
        (b i : N) * MvPolynomial.aeval a (Qcoeff (bd i)) := by
    rw [hPpoly]
    rw [show MvPolynomial.eval a
        (∑ i : Fin (Module.finrank 𝔽 E),
          MvPolynomial.C (b i : N) *
            MvPolynomial.map (algebraMap 𝔽 N) (Qcoeff (bd i))) =
        ∑ i : Fin (Module.finrank 𝔽 E),
          MvPolynomial.eval a (MvPolynomial.C (b i : N) *
            MvPolynomial.map (algebraMap 𝔽 N) (Qcoeff (bd i))) from
      map_sum (MvPolynomial.eval a) _ _]
    apply Finset.sum_congr rfl
    intro i _
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_C]
    congr 1
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
  have hεnonneg : 0 ≤ ε ℓ := by
    have h0 := hsmallℓ 0
      (by
        rw [MvPolynomial.mem_vanishingIdeal_iff]
        intro x hx
        simp)
      (by simp)
    simpa using h0
  have hterm : ∀ i : Fin (Module.finrank 𝔽 E),
      ‖(b i : N) * MvPolynomial.aeval a (Qcoeff (bd i))‖ ≤ ε ℓ := by
    intro i
    rw [norm_mul]
    have hQsmall := hsmallℓ (Qcoeff (bd i)) (hQvan (bd i))
      (le_trans (hdegQ (bd i)) hdegP)
    have hb_le : ‖(b i : N)‖ ≤ 1 := by
      by_cases h0 : (b i : N) = 0
      · simp [h0]
      · have hfixbi : (b i : N) ^ Q = (b i : N) := (hmemE _).mp (b i).2
        rw [norm_eq_one_of_pow_fixed hQ2 h0 hfixbi]
    have hmul := mul_le_mul hb_le hQsmall (norm_nonneg _) zero_le_one
    simpa using hmul
  have hsum_bound : ‖∑ i : Fin (Module.finrank 𝔽 E),
      (b i : N) * MvPolynomial.aeval a (Qcoeff (bd i))‖ ≤ ε ℓ := by
    classical
    induction (Finset.univ : Finset (Fin (Module.finrank 𝔽 E))) using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty, norm_zero]
        exact hεnonneg
    | insert i s hi ih =>
        rw [Finset.sum_insert hi]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le (hterm i) ih)
  rw [hEvalDecomp]
  exact hsum_bound
end DenisAxSchanuel
