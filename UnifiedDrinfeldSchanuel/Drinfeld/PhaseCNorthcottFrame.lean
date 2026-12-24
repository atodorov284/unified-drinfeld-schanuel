module

public import Mathlib

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false

/-!
# Phase C wave 3: an affine valuative Northcott frame

Helper for the leaf `exists_northcottFrame` of `Drinfeld/PhaseCKummerSpan.lean` (preprint
`main.tex`, §`sec:galois`, proof of Lemma `kum`, third paragraph, which uses finiteness of
functions with bounded poles on a normal projective model).

Construction. Let `R = 𝔽_q[z_1, …, z_n]`, `F = Frac R`, and let `L / F` be a finite extension.

* `ncDegVal i : R → ℤᵐ⁰`, `p ↦ exp (deg_{z_i} p)`, is a valuation; `ncDegValF i` is its extension
  to `F`, and `ncO i` its valuation subring (`deg_{z_i} f ≤ deg_{z_i} g` for `f / g`), which
  contains `u_i = z_i⁻¹`.
* `nc_frame_finite`: elements `y ∈ L` integral over `R` with `u_i^B y` integral over `ncO i` for
  all `i` are finitely many. The minimal polynomial of `y` over `F` has coefficients in `R`
  (`R` is integrally closed), of degree `≤ [L : F]`; the minimal polynomial of `u_i^B y` over
  `F` is its `scaleRoots` and has coefficients in `ncO i`, so every coefficient has
  `deg_{z_i} ≤ B [L : F]`. There are finitely many such polynomials.
* `nc_frame_clear`: every `a ∈ L` has `u_i^A a` integral over `ncO i` for some `A`.
* `nc_exists_frame`: for `K₀` finitely generated over `𝔽_q(T)` and a finite set `S`, Noether
  normalization (`exists_finite_inj_algHom_of_fg`) of `𝔽_q[S, θ, generators]` gives `R ⊆ K₀`
  over which `S` is integral and with `K₀` finite over `F`.
-/

namespace DenisAxSchanuel

open Polynomial

noncomputable section

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-! ### Generic integrality transfer along an injective ring map -/

section Transfer

variable {A : Type*} [CommRing A] {L : Type*} [CommRing L]

theorem nc_int_of_range (ρ : A →+* L) (hρ : Function.Injective ρ) (x : L)
    (hx : IsIntegral ρ.range x) : ∃ p : A[X], p.Monic ∧ p.eval₂ ρ x = 0 := by
  obtain ⟨p, hm, hp⟩ := hx
  let e : A ≃+* ρ.range := RingEquiv.ofBijective ρ.rangeRestrict
    ⟨fun a b h => hρ (congrArg Subtype.val h), ρ.rangeRestrict_surjective⟩
  refine ⟨p.map e.symm.toRingHom, hm.map _, ?_⟩
  have hc : ρ.comp e.symm.toRingHom = algebraMap ρ.range L :=
    RingHom.ext fun a => congrArg Subtype.val (e.apply_symm_apply a)
  rw [eval₂_map, hc]
  exact hp

theorem nc_range_int (ρ : A →+* L) (x : L) (p : A[X]) (hm : p.Monic) (hp : p.eval₂ ρ x = 0) :
    IsIntegral ρ.range x :=
  ⟨p.map ρ.rangeRestrict, hm.map _, by rw [eval₂_map]; exact hp⟩

end Transfer

/-! ### The degree valuations -/

section DegVal

variable {n : ℕ}

open Classical in
/-- `p ↦ exp (deg_{z_i} p)` on `𝔽_q[z_1, …, z_n]`. -/
def ncDegVal (i : Fin n) : Valuation (MvPolynomial (Fin n) Fq) (WithZero (Multiplicative ℤ)) where
  toFun p := if p = 0 then 0 else WithZero.exp (MvPolynomial.degreeOf i p : ℤ)
  map_zero' := by simp
  map_one' := by
    simp only [one_ne_zero, ite_false]
    rw [← MvPolynomial.C_1, MvPolynomial.degreeOf_C, Nat.cast_zero, WithZero.exp_zero]
  map_mul' p q := by
    by_cases hp : p = 0
    · simp [hp]
    by_cases hq : q = 0
    · simp [hq]
    simp only [mul_eq_zero, hp, hq, or_self, if_false, MvPolynomial.degreeOf_mul_eq hp hq]
    rw [Nat.cast_add, WithZero.exp_add]
  map_add_le_max' p q := by
    by_cases hpq : p + q = 0
    · simp [hpq]
    by_cases hp : p = 0
    · simp [hp]
    by_cases hq : q = 0
    · simp [hq]
    simp only [hp, hq, hpq, if_false]
    have := MvPolynomial.degreeOf_add_le i p q
    rcases le_max_iff.1 this with h | h
    · exact le_max_of_le_left (WithZero.exp_le_exp.2 (by exact_mod_cast h))
    · exact le_max_of_le_right (WithZero.exp_le_exp.2 (by exact_mod_cast h))

theorem ncDegVal_ne (i : Fin n) {p : MvPolynomial (Fin n) Fq} (hp : p ≠ 0) :
    ncDegVal i p = WithZero.exp (MvPolynomial.degreeOf i p : ℤ) := by
  simp [ncDegVal, hp]

theorem ncDegVal_supp (i : Fin n) :
    nonZeroDivisors (MvPolynomial (Fin n) Fq) ≤ (ncDegVal (Fq := Fq) i).supp.primeCompl := by
  intro x hx
  have hx0 : x ≠ 0 := nonZeroDivisors.ne_zero hx
  change x ∉ (ncDegVal i).supp
  rw [Valuation.mem_supp_iff, ncDegVal_ne i hx0]
  exact WithZero.coe_ne_zero

/-- The extension of `ncDegVal i` to `F = Frac 𝔽_q[z]`. -/
def ncDegValF (i : Fin n) :
    Valuation (FractionRing (MvPolynomial (Fin n) Fq)) (WithZero (Multiplicative ℤ)) :=
  (ncDegVal i).extendToLocalization (ncDegVal_supp (Fq := Fq) i)
    (FractionRing (MvPolynomial (Fin n) Fq))

/-- The degree valuation subring `{f / g | deg_{z_i} f ≤ deg_{z_i} g}` of `F`. -/
def ncO (i : Fin n) : ValuationSubring (FractionRing (MvPolynomial (Fin n) Fq)) :=
  (ncDegValF (Fq := Fq) i).valuationSubring

/-- `u_i = z_i⁻¹ ∈ F`. -/
def ncU (i : Fin n) : FractionRing (MvPolynomial (Fin n) Fq) :=
  (algebraMap (MvPolynomial (Fin n) Fq) _ (MvPolynomial.X i))⁻¹

theorem ncDegValF_map (i : Fin n) (p : MvPolynomial (Fin n) Fq) :
    ncDegValF i (algebraMap _ (FractionRing (MvPolynomial (Fin n) Fq)) p) = ncDegVal i p :=
  Valuation.extendToLocalization_apply_map_apply _ _ _ p

theorem ncDegValF_U (i : Fin n) : ncDegValF i (ncU (Fq := Fq) i) = WithZero.exp (-1 : ℤ) := by
  classical
  rw [ncU, map_inv₀, ncDegValF_map, ncDegVal_ne i (MvPolynomial.X_ne_zero i),
    MvPolynomial.degreeOf_X, if_pos rfl, WithZero.exp_neg]
  rfl

theorem ncU_ne_zero (i : Fin n) : ncU (Fq := Fq) i ≠ 0 := by
  rw [ncU]
  exact inv_ne_zero (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero i)))

theorem ncU_mem (i : Fin n) : ncU (Fq := Fq) i ∈ ncO i := by
  change ncDegValF i (ncU i) ≤ 1
  rw [ncDegValF_U]
  exact WithZero.exp_le_exp.2 (by norm_num) |>.trans_eq WithZero.exp_zero

/-- A polynomial `a` with `a u_i^k ∈ ncO i` has `deg_{z_i} a ≤ k`. -/
theorem nc_degreeOf_le (i : Fin n) (a : MvPolynomial (Fin n) Fq) (k : ℕ)
    (h : algebraMap _ (FractionRing (MvPolynomial (Fin n) Fq)) a * ncU i ^ k ∈ ncO i) :
    MvPolynomial.degreeOf i a ≤ k := by
  by_cases ha : a = 0
  · rw [ha, MvPolynomial.degreeOf_zero]; exact Nat.zero_le _
  change ncDegValF i _ ≤ 1 at h
  rw [map_mul, map_pow, ncDegValF_U, ncDegValF_map, ncDegVal_ne i ha, ← WithZero.exp_nsmul,
    ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
  simp only [nsmul_eq_mul, mul_neg, mul_one] at h
  omega

theorem nc_val_le_exp (i : Fin n) (x : FractionRing (MvPolynomial (Fin n) Fq)) :
    ∃ e : ℕ, ncDegValF i x ≤ WithZero.exp (e : ℤ) := by
  by_cases hx : ncDegValF i x = 0
  · exact ⟨0, by rw [hx]; exact zero_le⟩
  refine ⟨(WithZero.log (ncDegValF i x)).toNat, ?_⟩
  conv_lhs => rw [← WithZero.exp_log hx]
  exact WithZero.exp_le_exp.2 (Int.self_le_toNat _)

end DegVal

/-! ### Finiteness -/

section Finite

variable {n : ℕ}

theorem nc_bounded_finite (d : ℕ) :
    {a : MvPolynomial (Fin n) Fq | ∀ i, MvPolynomial.degreeOf i a ≤ d}.Finite := by
  classical
  let s0 : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => d)
  haveI : Finite (Set.Iic s0) := (Set.finite_Iic s0).to_subtype
  have hsupp : ∀ a : MvPolynomial (Fin n) Fq, (∀ i, MvPolynomial.degreeOf i a ≤ d) →
      ∀ m ∈ a.support, m ∈ Set.Iic s0 := by
    intro a ha m hm
    intro i
    exact (MvPolynomial.monomial_le_degreeOf i hm).trans (ha i)
  refine Set.Finite.of_injOn (f := fun a (t : Set.Iic s0) => a.coeff t.1) (t := Set.univ)
    (fun _ _ => Set.mem_univ _) ?_ Set.finite_univ
  intro a ha b hb hab
  ext m
  by_cases hm : m ∈ Set.Iic s0
  · exact congrFun hab ⟨m, hm⟩
  · rw [MvPolynomial.notMem_support_iff.1 (fun h => hm (hsupp a ha m h)),
      MvPolynomial.notMem_support_iff.1 (fun h => hm (hsupp b hb m h))]

theorem nc_poly_finite {R : Type*} [CommRing R] (C : Set R) (hC : C.Finite) (N : ℕ) :
    {p : R[X] | p.natDegree ≤ N ∧ ∀ k, p.coeff k ∈ C}.Finite := by
  refine Set.Finite.of_injOn (f := fun p (k : Fin (N + 1)) => p.coeff k)
    (t := Set.pi Set.univ (fun _ : Fin (N + 1) => C)) (fun p hp k _ => hp.2 k) ?_
    (Set.Finite.pi (fun _ => hC))
  intro p hp q hq hpq
  ext k
  by_cases hk : k ≤ N
  · exact congrFun hpq ⟨k, Nat.lt_succ_of_le hk⟩
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp.1 (by omega)),
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq.1 (by omega))]

variable {L : Type*} [Field L] [Algebra (FractionRing (MvPolynomial (Fin n) Fq)) L]

/-- **Northcott finiteness** for the frame. -/
theorem nc_frame_finite [FiniteDimensional (FractionRing (MvPolynomial (Fin n) Fq)) L] (B : ℕ) :
    {y : L | IsIntegral ((algebraMap (FractionRing (MvPolynomial (Fin n) Fq)) L).comp
        (algebraMap (MvPolynomial (Fin n) Fq) _)).range y ∧
      ∀ i, IsIntegral ((algebraMap (FractionRing (MvPolynomial (Fin n) Fq)) L).comp
        (ncO (Fq := Fq) i).subtype).range
        (algebraMap (FractionRing (MvPolynomial (Fin n) Fq)) L (ncU i) ^ B * y)}.Finite := by
  classical
  set R := MvPolynomial (Fin n) Fq
  set F := FractionRing R
  letI : Algebra R L := ((algebraMap F L).comp (algebraMap R F)).toAlgebra
  haveI : IsScalarTower R F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hinjRL : Function.Injective ((algebraMap F L).comp (algebraMap R F)) :=
    (algebraMap F L).injective.comp (IsFractionRing.injective R F)
  set N := Module.finrank F L
  let C : Set R := {a | ∀ i, MvPolynomial.degreeOf i a ≤ B * N}
  have hC : C.Finite := nc_bounded_finite (B * N)
  let T : Set R[X] := {p | p.natDegree ≤ N ∧ ∀ k, p.coeff k ∈ C}
  have hT : T.Finite := nc_poly_finite C hC N
  have hroots : ∀ p ∈ T ∩ {p | p.Monic}, {x : L | aeval x p = 0}.Finite := by
    intro p hp
    have hne : p.map (algebraMap R L) ≠ 0 := (hp.2.map _).ne_zero
    refine (Polynomial.finite_setOf_isRoot hne).subset fun x hx => ?_
    simp only [Set.mem_setOf_eq, IsRoot, eval_map, ← aeval_def] at hx ⊢
    exact hx
  refine ((hT.inter_of_left _).biUnion hroots).subset ?_
  rintro y ⟨hyP, hyO⟩
  obtain ⟨μ0, hμ0m, hμ0⟩ := nc_int_of_range _ hinjRL y hyP
  have hyR : IsIntegral R y := ⟨μ0, hμ0m, hμ0⟩
  have hyF : IsIntegral F y := hyR.tower_top
  have hμF : minpoly F y = (minpoly R y).map (algebraMap R F) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' F hyR
  have hdegF : (minpoly F y).natDegree ≤ N := minpoly.natDegree_le y
  have hdeg : (minpoly R y).natDegree = (minpoly F y).natDegree := by
    rw [hμF, natDegree_map_eq_of_injective (IsFractionRing.injective R F)]
  refine Set.mem_biUnion (x := minpoly R y) ⟨⟨hdeg ▸ hdegF, fun k i => ?_⟩,
    minpoly.monic hyR⟩ (minpoly.aeval R y)
  -- the degree bound at `i`
  set c := (minpoly R y).coeff k
  obtain ⟨p, hpm, hp⟩ := nc_int_of_range ((algebraMap F L).comp (ncO (Fq := Fq) i).subtype)
    ((algebraMap F L).injective.comp Subtype.val_injective) _ (hyO i)
  letI : Algebra (ncO (Fq := Fq) i) L :=
    ((algebraMap F L).comp (ncO (Fq := Fq) i).subtype).toAlgebra
  haveI : IsScalarTower (ncO (Fq := Fq) i) F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  set w : F := ncU i ^ B
  have hw0 : w ≠ 0 := pow_ne_zero _ (ncU_ne_zero i)
  have hwy : algebraMap F L (ncU i) ^ B * y = w • y := by
    rw [Algebra.smul_def, map_pow]
  rw [hwy] at hp
  have hint : IsIntegral (ncO (Fq := Fq) i) (w • y) := ⟨p, hpm, hp⟩
  have h1 : minpoly F (w • y) = (minpoly (ncO (Fq := Fq) i) (w • y)).map
      (algebraMap (ncO (Fq := Fq) i) F) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' F hint
  have h2 : minpoly F (w • y) = (minpoly F y).scaleRoots w :=
    IsIntegrallyClosed.minpoly_smul hw0 hyF
  have hcoef : (minpoly F y).coeff k * w ^ ((minpoly F y).natDegree - k) ∈ ncO (Fq := Fq) i := by
    rw [← coeff_scaleRoots, ← h2, h1, coeff_map]
    exact ((minpoly (ncO (Fq := Fq) i) (w • y)).coeff k).2
  rw [hμF, coeff_map, ← pow_mul] at hcoef
  rw [natDegree_map_eq_of_injective (IsFractionRing.injective R F)] at hcoef
  have := nc_degreeOf_le i c _ hcoef
  refine this.trans ?_
  have : (minpoly R y).natDegree ≤ N := hdeg ▸ hdegF
  calc B * ((minpoly R y).natDegree - k) ≤ B * N := Nat.mul_le_mul_left _ (by omega)

/-- **Clearing** for the frame. -/
theorem nc_frame_clear [FiniteDimensional (FractionRing (MvPolynomial (Fin n) Fq)) L] (i : Fin n)
    (a : L) : ∃ A : ℕ, IsIntegral ((algebraMap (FractionRing (MvPolynomial (Fin n) Fq)) L).comp
        (ncO (Fq := Fq) i).subtype).range
        (algebraMap (FractionRing (MvPolynomial (Fin n) Fq)) L (ncU i) ^ A * a) := by
  classical
  set F := FractionRing (MvPolynomial (Fin n) Fq)
  have ha : IsIntegral F a := .of_finite F a
  set μ := minpoly F a
  choose e he using fun k => nc_val_le_exp (Fq := Fq) i (μ.coeff k)
  set A := ∑ k ∈ Finset.range (μ.natDegree + 1), e k
  set w : F := ncU i ^ A
  set p := μ.scaleRoots w
  have hpO : ∀ k, p.coeff k ∈ ncO (Fq := Fq) i := by
    intro k
    rw [coeff_scaleRoots]
    rcases Nat.lt_or_ge k μ.natDegree with hk | hk
    · change ncDegValF i _ ≤ 1
      rw [map_mul, map_pow, map_pow, ncDegValF_U]
      have hek : e k ≤ A := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (by omega))
      calc ncDegValF i (μ.coeff k) * (WithZero.exp (-1 : ℤ) ^ A) ^ (μ.natDegree - k)
          ≤ WithZero.exp (e k : ℤ) * (WithZero.exp (-1 : ℤ) ^ A) ^ (μ.natDegree - k) :=
            mul_le_mul_left (he k) _
        _ = WithZero.exp ((e k : ℤ) - A * (μ.natDegree - k : ℕ)) := by
          rw [← pow_mul, ← WithZero.exp_nsmul, ← WithZero.exp_add]
          congr 1
          rw [nsmul_eq_mul]
          push_cast
          ring
        _ ≤ WithZero.exp 0 := by
          refine WithZero.exp_le_exp.2 ?_
          have h1 : (1 : ℤ) ≤ (μ.natDegree - k : ℕ) := by
            have : 1 ≤ μ.natDegree - k := by omega
            exact_mod_cast this
          have h2 : (e k : ℤ) ≤ A := by exact_mod_cast hek
          nlinarith
        _ = 1 := WithZero.exp_zero
    · rcases hk.lt_or_eq with hk | hk
      · rw [coeff_eq_zero_of_natDegree_lt hk, zero_mul]; exact (ncO i).zero_mem
      · rw [← hk, Nat.sub_self, pow_zero, mul_one]
        have : μ.coeff μ.natDegree = 1 := minpoly.monic ha
        rw [this]; exact (ncO i).one_mem
  refine ⟨A, ?_⟩
  let T := (ncO (Fq := Fq) i).toSubring
  have hcs : (↑p.coeffs : Set F) ⊆ T := by
    intro x hx
    obtain ⟨k, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hx
    exact hpO k
  refine nc_range_int _ _ (p.toSubring T hcs) ?_ ?_
  · have : (minpoly F a).Monic := minpoly.monic ha
    have hm : p.Monic := (monic_scaleRoots_iff w).2 this
    exact (monic_toSubring p T hcs).2 hm
  · have hev : aeval (algebraMap F L w * a) p = 0 := scaleRoots_aeval_eq_zero (minpoly.aeval F a)
    have hmap := map_toSubring p T hcs
    rw [aeval_def, ← hmap, eval₂_map] at hev
    have hw : algebraMap F L w = algebraMap F L (ncU i) ^ A := map_pow _ _ _
    rw [hw] at hev
    exact hev

end Finite

/-! ### Existence of the frame -/

section Exists

/-- **`exists_northcottFrame`**, unbundled. -/
theorem nc_exists_frame {K₀ : Type*} [Field K₀] [Algebra (RatFunc Fq) K₀]
    (hfg : (⊤ : IntermediateField (RatFunc Fq) K₀).FG) (S : Finset K₀) :
    ∃ (P : Subring K₀) (n : ℕ) (O : Fin n → Subring K₀) (u : Fin n → K₀),
      (∀ i, u i ∈ O i) ∧ (∀ a ∈ S, IsIntegral P a) ∧
      (∀ (i : Fin n) (a : K₀), ∃ A : ℕ, IsIntegral (O i) (u i ^ A * a)) ∧
      ∀ B : ℕ, {y : K₀ | IsIntegral P y ∧ ∀ i, IsIntegral (O i) (u i ^ B * y)}.Finite := by
  classical
  obtain ⟨t, ht⟩ := hfg
  letI : Algebra Fq K₀ :=
    ((algebraMap (RatFunc Fq) K₀).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  let θ : K₀ := algebraMap (RatFunc Fq) K₀ RatFunc.X
  let gens : Finset K₀ := t ∪ S ∪ {θ}
  let Rb : Subalgebra Fq K₀ := Algebra.adjoin Fq (gens : Set K₀)
  haveI : Algebra.FiniteType Fq Rb :=
    (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_adjoin_finset gens)
  obtain ⟨n, g, hginj, hgfin⟩ := exists_finite_inj_algHom_of_fg Fq Rb
  let φ : MvPolynomial (Fin n) Fq →+* K₀ := Rb.val.toRingHom.comp g.toRingHom
  have hφinj : Function.Injective φ := Subtype.val_injective.comp hginj
  have hRb : ∀ x ∈ Rb, ∃ p : (MvPolynomial (Fin n) Fq)[X], p.Monic ∧ p.eval₂ φ x = 0 := by
    intro x hx
    obtain ⟨p, hpm, hp⟩ := hgfin.to_isIntegral ⟨x, hx⟩
    refine ⟨p, hpm, ?_⟩
    have := congrArg Rb.val.toRingHom hp
    rw [map_zero, Polynomial.hom_eval₂] at this
    exact this
  have hgens : ∀ x ∈ gens, ∃ p : (MvPolynomial (Fin n) Fq)[X], p.Monic ∧ p.eval₂ φ x = 0 :=
    fun x hx => hRb x (Algebra.subset_adjoin hx)
  letI : Algebra (FractionRing (MvPolynomial (Fin n) Fq)) K₀ :=
    (IsFractionRing.lift hφinj : FractionRing (MvPolynomial (Fin n) Fq) →+* K₀).toAlgebra
  have hι : (algebraMap (FractionRing (MvPolynomial (Fin n) Fq)) K₀).comp
      (algebraMap (MvPolynomial (Fin n) Fq) _) = φ :=
    RingHom.ext fun a => IsFractionRing.lift_algebraMap hφinj a
  set F := FractionRing (MvPolynomial (Fin n) Fq)
  have hintF : ∀ x ∈ (gens : Set K₀), IsIntegral F x := by
    intro x hx
    obtain ⟨p, hpm, hp⟩ := hgens x hx
    refine ⟨p.map (algebraMap _ F), hpm.map _, ?_⟩
    rw [eval₂_map, hι]; exact hp
  let Lf := IntermediateField.adjoin F (gens : Set K₀)
  haveI : FiniteDimensional F Lf := IntermediateField.finiteDimensional_adjoin hintF
  have hconst : ∀ c : Fq, algebraMap (RatFunc Fq) K₀ (algebraMap Fq (RatFunc Fq) c) ∈ Lf := by
    intro c
    have : algebraMap (RatFunc Fq) K₀ (algebraMap Fq (RatFunc Fq) c) =
        algebraMap F K₀ (algebraMap (MvPolynomial (Fin n) Fq) F (MvPolynomial.C c)) := by
      have h1 := RingHom.congr_fun hι (MvPolynomial.C c)
      rw [RingHom.comp_apply] at h1
      rw [h1]
      change _ = ((g (algebraMap Fq (MvPolynomial (Fin n) Fq) c) : Rb) : K₀)
      rw [g.commutes]
      rfl
    rw [this]; exact Lf.algebraMap_mem _
  have hθ : θ ∈ Lf := IntermediateField.subset_adjoin F _ (by simp [gens])
  have hpoly : ∀ p : Polynomial Fq,
      algebraMap (RatFunc Fq) K₀ (algebraMap (Polynomial Fq) (RatFunc Fq) p) ∈ Lf := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add]; exact Lf.add_mem hp hq
    | monomial k c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X]
      exact Lf.mul_mem (hconst c) (pow_mem hθ k)
  have hrat : ∀ r : RatFunc Fq, algebraMap (RatFunc Fq) K₀ r ∈ Lf := by
    intro r
    rw [← RatFunc.num_div_denom r, map_div₀]
    exact Lf.div_mem (hpoly _) (hpoly _)
  let L' : IntermediateField (RatFunc Fq) K₀ :=
    { Lf.toSubfield with algebraMap_mem' := hrat }
  have htL : (t : Set K₀) ⊆ L' := fun x hx =>
    IntermediateField.subset_adjoin F (gens : Set K₀) (by simp [gens, hx])
  have hall : ∀ x : K₀, x ∈ Lf := by
    intro x
    have : x ∈ (⊤ : IntermediateField (RatFunc Fq) K₀) := trivial
    rw [← ht] at this
    exact (IntermediateField.adjoin_le_iff.2 htL) this
  have hLf : Lf = ⊤ := eq_top_iff.2 fun x _ => hall x
  haveI : FiniteDimensional F K₀ := by
    have : FiniteDimensional F (⊤ : IntermediateField F K₀) := hLf ▸ inferInstance
    exact (IntermediateField.topEquiv (F := F) (E := K₀)).toLinearEquiv.finiteDimensional
  refine ⟨((algebraMap F K₀).comp (algebraMap (MvPolynomial (Fin n) Fq) F)).range, n,
    fun i => ((algebraMap F K₀).comp (ncO (Fq := Fq) i).subtype).range,
    fun i => algebraMap F K₀ (ncU i), fun i => ⟨⟨ncU i, ncU_mem i⟩, rfl⟩, ?_,
    fun i a => nc_frame_clear i a, fun B => nc_frame_finite B⟩
  intro a ha
  obtain ⟨p, hpm, hp⟩ := hgens a (by simp [gens, ha])
  exact nc_range_int _ a p hpm (by rw [hι]; exact hp)

end Exists

end

end DenisAxSchanuel
