module

public import Mathlib

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false

/-!
# Phase C: commutative algebra for (P2)/(P3) of Lemma `kum`

Preprint `main.tex`, §`sec:galois`, proof of Lemma `kum`. Abstract inputs for `endAlg_P2` and
`endAlg_P3` in `PhaseCKummerRow`.

* `exists_row_of_ne_top_artinian`: over a commutative Artinian ring `R`, a proper submodule of
  `R^d` is killed by a nonzero row (embed a simple quotient `R ⧸ m` of `R^d / L` into `R`; the
  maximal ideal `m` is an associated prime since it is a minimal prime).
* `exists_row_of_infinite_colength`: the same over a commutative `O`-algebra `B`, finite as an
  `O`-module and `t`-torsion free, when `O[1/t]` is a field, for submodules of infinite colength
  (localize at `t`, which gives an Artinian ring, and clear denominators).
-/

namespace DenisAxSchanuel

noncomputable section

section Artinian

variable {R : Type*} [CommRing R] [IsArtinianRing R]

/-- In a commutative Artinian ring every maximal ideal annihilates a nonzero element (it is a
minimal prime, hence an associated prime, `minimalPrimes_annihilator_subset_associatedPrimes`). -/
theorem exists_ne_zero_ann_of_isMaximal (m : Ideal R) (hm : m.IsMaximal) :
    ∃ x : R, x ≠ 0 ∧ ∀ y ∈ m, y * x = 0 := by
  have hmin : m ∈ (Module.annihilator R R).minimalPrimes := by
    refine ⟨⟨hm.isPrime, fun r hr => ?_⟩, fun p hp hpm => ?_⟩
    · have := Module.mem_annihilator.mp hr 1
      simp only [smul_eq_mul, mul_one] at this
      rw [this]; exact m.zero_mem
    · have := hp.1
      exact ((IsArtinianRing.isMaximal_of_isPrime p).eq_of_le hm.ne_top hpm).ge
  have hass := Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes R R hmin
  obtain ⟨-, x, hx⟩ := (Submodule.isAssociatedPrime_iff (N := (⊥ : Submodule R R))).mp hass
  refine ⟨x, ?_, fun y hy => ?_⟩
  · rintro rfl
    apply hm.ne_top
    rw [hx, eq_top_iff]
    intro r _
    rw [Submodule.mem_colon_singleton]
    simp
  · have := Submodule.mem_colon_singleton.mp (hx ▸ hy)
    simpa using this

/-- **Proper submodules of `R^d` over a commutative Artinian ring have nonzero annihilating
rows.** -/
theorem exists_row_of_ne_top_artinian {d : ℕ} (L : Submodule R (Fin d → R)) (hL : L ≠ ⊤) :
    ∃ l : Fin d → R, l ≠ 0 ∧ ∀ ℓ ∈ L, ∑ i, l i * ℓ i = 0 := by
  obtain ⟨M, hM, hLM⟩ := (eq_top_or_exists_le_coatom L).resolve_left hL
  have : IsSimpleModule R ((Fin d → R) ⧸ M) := (isSimpleModule_iff_isCoatom).mpr hM
  obtain ⟨m, hm, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp ‹IsSimpleModule R ((Fin d → R) ⧸ M)›
  obtain ⟨x, hx0, hx⟩ := exists_ne_zero_ann_of_isMaximal m hm
  let ι : (R ⧸ m) →ₗ[R] R := m.liftQ (LinearMap.toSpanSingleton R R x) (fun y hy => by
    simp [hx y hy])
  let f : (Fin d → R) →ₗ[R] R := ι ∘ₗ e.toLinearMap ∘ₗ M.mkQ
  have hfL : ∀ ℓ ∈ L, f ℓ = 0 := fun ℓ hℓ => by
    simp [f, (Submodule.Quotient.mk_eq_zero M).mpr (hLM hℓ)]
  have hf_apply : ∀ ℓ : Fin d → R, f ℓ = ∑ i, f (Pi.single i 1) * ℓ i := by
    intro ℓ
    conv_lhs => rw [pi_eq_sum_univ' ℓ]
    simp [map_sum, mul_comm]
  refine ⟨fun i => f (Pi.single i 1), ?_, fun ℓ hℓ => (hf_apply ℓ).symm.trans (hfL ℓ hℓ)⟩
  intro h0
  -- `f` is surjective onto `R x`, in particular nonzero
  obtain ⟨v, hv⟩ := M.mkQ_surjective (e.symm (Ideal.Quotient.mk m 1))
  have : f v = x := by
    simp only [f, ι, LinearMap.comp_apply, hv, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    exact (Submodule.liftQ_apply m _ (1 : R)).trans (by simp)
  apply hx0
  rw [← this, hf_apply v]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [show f (Pi.single i 1) = 0 from congrFun h0 i, zero_mul]

end Artinian

section Localize

variable {O B : Type*} [CommRing O] [CommRing B] [Algebra O B]

/-- `t`-torsion freeness propagates to powers of `t`. -/
theorem smul_pow_eq_zero_of_regular {t : O} (ht : ∀ b : B, t • b = 0 → b = 0) (n : ℕ) (b : B)
    (h : t ^ n • b = 0) : b = 0 := by
  induction n generalizing b with
  | zero => simpa using h
  | succ n ih => exact ih b (ht _ (by rw [← mul_smul, ← pow_succ']; exact h))

/-- The localization of `B` at the powers of `t`. -/
abbrev LocT (t : O) (B : Type*) [CommRing B] [Algebra O B] : Type _ :=
  Localization (Algebra.algebraMapSubmonoid B (Submonoid.powers t))

theorem algebraMapSubmonoid_le_nonZeroDivisors {t : O} (ht : ∀ b : B, t • b = 0 → b = 0) :
    Algebra.algebraMapSubmonoid B (Submonoid.powers t) ≤ nonZeroDivisors B := by
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  rw [mem_nonZeroDivisors_iff_left]
  intro y hy
  refine smul_pow_eq_zero_of_regular ht n y ?_
  rw [Algebra.smul_def]
  simpa using hy

/-- **(P2), abstract form.** Let `B` be a commutative `O`-algebra, finite as an `O`-module and
`t`-torsion free, where `O[1/t]` is a field. A `B`-submodule `L ⊆ B^d` of infinite colength
(containing no `t^c B^d`) is killed by a nonzero row. Localize at `t` (`B[1/t]` is finite over
the field `O[1/t]`, hence Artinian), apply `exists_row_of_ne_top_artinian` to the localized
submodule and clear denominators. -/
theorem exists_row_of_infinite_colength (t : O)
    (hK : IsField (Localization (Submonoid.powers t))) [Module.Finite O B]
    (ht : ∀ b : B, t • b = 0 → b = 0) {d : ℕ} (L : Submodule B (Fin d → B))
    (hL : ∀ c : ℕ, ∃ ℓ : Fin d → B, ℓ ∉ L ∧ ∃ ℓ' : Fin d → B, ℓ = t ^ c • ℓ') :
    ∃ l : Fin d → B, l ≠ 0 ∧ ∀ ℓ ∈ L, ∑ i, l i * ℓ i = 0 := by
  classical
  set S := Algebra.algebraMapSubmonoid B (Submonoid.powers t) with hS
  let : Field (Localization (Submonoid.powers t)) := hK.toField
  have : Module.Finite (Localization (Submonoid.powers t)) (LocT t B) :=
    .of_isLocalization O B (Submonoid.powers t)
  have : IsArtinianRing (LocT t B) := IsArtinianRing.of_finite (Localization (Submonoid.powers t)) _
  have hinj : Function.Injective (algebraMap B (LocT t B)) :=
    IsLocalization.injective _ (algebraMapSubmonoid_le_nonZeroDivisors ht)
  let φ : (Fin d → B) → (Fin d → LocT t B) := fun ℓ i => algebraMap B (LocT t B) (ℓ i)
  have hφinj : Function.Injective φ := fun x y h => funext fun i => hinj (congrFun h i)
  let L' : Submodule (LocT t B) (Fin d → LocT t B) :=
    { carrier := {x | ∃ ℓ ∈ L, ∃ s ∈ S, (fun i => algebraMap B (LocT t B) s * x i) = φ ℓ}
      add_mem' := by
        rintro x y ⟨ℓ, hℓ, s, hs, hx⟩ ⟨ℓ', hℓ', s', hs', hy⟩
        refine ⟨s' • ℓ + s • ℓ', L.add_mem (L.smul_mem _ hℓ) (L.smul_mem _ hℓ'), s * s',
          S.mul_mem hs hs', funext fun i => ?_⟩
        have hx' := congrFun hx i
        have hy' := congrFun hy i
        simp only [φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul] at hx' hy' ⊢
        rw [← hx', ← hy']; ring
      zero_mem' := ⟨0, L.zero_mem, 1, S.one_mem, funext fun i => by simp [φ]⟩
      smul_mem' := by
        rintro z x ⟨ℓ, hℓ, s, hs, hx⟩
        obtain ⟨⟨r, u⟩, hru⟩ := IsLocalization.surj S z
        refine ⟨r • ℓ, L.smul_mem _ hℓ, u * s, S.mul_mem u.2 hs, funext fun i => ?_⟩
        have hx' := congrFun hx i
        simp only [φ, Pi.smul_apply, smul_eq_mul, map_mul] at hx' hru ⊢
        rw [← hx', ← hru]; ring }
  have hL'top : L' ≠ ⊤ := by
    intro htop
    have hmem : ∀ i : Fin d, ∃ n : ℕ, t ^ n • (Pi.single i (1 : B) : Fin d → B) ∈ L := by
      intro i
      obtain ⟨ℓ, hℓ, _, ⟨_, ⟨n, rfl⟩, rfl⟩, hx⟩ :=
        (htop ▸ Submodule.mem_top : Pi.single i 1 ∈ L')
      refine ⟨n, ?_⟩
      convert hℓ using 1
      apply hφinj
      rw [← hx]
      funext j
      by_cases hj : j = i
      · subst hj; simp [φ, Algebra.smul_def]
      · simp [φ, hj]
    choose n hn using hmem
    have hle : ∀ j, n j ≤ ∑ k, n k := fun j =>
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    generalize ∑ k, n k = c at hle
    obtain ⟨ℓ, hℓ, ℓ', rfl⟩ := hL c
    apply hℓ
    have : t ^ c • ℓ' =
        ∑ i, (algebraMap O B (t ^ (c - n i)) * ℓ' i) • t ^ n i • Pi.single i (1 : B) := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
        rw [Algebra.smul_def, Algebra.smul_def, mul_one, mul_right_comm, ← map_mul, ← pow_add,
          Nat.sub_add_cancel (hle j)]
      · intro k _ hkj
        simp [Ne.symm hkj]
      · simp
    rw [this]
    exact L.sum_mem fun i _ => L.smul_mem _ (hn i)
  obtain ⟨l', hl'0, hl'⟩ := exists_row_of_ne_top_artinian L' hL'top
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples S Finset.univ l'
  choose l hl using fun i => hb i (Finset.mem_univ i)
  have hbu : IsUnit (algebraMap B (LocT t B) b) := IsLocalization.map_units _ b
  refine ⟨l, ?_, fun ℓ hℓ => hinj ?_⟩
  · rintro rfl
    apply hl'0
    funext i
    have := hl i
    simp only [Pi.zero_apply, map_zero, Algebra.smul_def] at this
    exact (hbu.mul_right_eq_zero).mp this.symm
  · have h1 := hl' (φ ℓ) ⟨ℓ, hℓ, 1, S.one_mem, by funext i; simp⟩
    simp only [map_sum, map_mul, hl, map_zero, Algebra.smul_def, φ] at h1 ⊢
    simp only [mul_assoc, ← Finset.mul_sum, h1, mul_zero]

/-- `t`-torsion freeness of a module propagates to powers of `t`. -/
theorem smul_pow_eq_zero_of_regular' {V : Type*} [AddCommGroup V] [Module O V] {t : O}
    (ht : ∀ v : V, t • v = 0 → v = 0) (n : ℕ) (v : V) (h : t ^ n • v = 0) : v = 0 := by
  induction n generalizing v with
  | zero => simpa using h
  | succ n ih => exact ih v (ht _ (by rw [← mul_smul, ← pow_succ']; exact h))

/-- **(P3), abstract form.** Let `B` be a commutative `O`-algebra, finite as an `O`-module and
`t`-torsion free and reduced, where `O[1/t]` is a field. Then for every
`t`-torsion free `B`-module `V` that is finite over `O`, the `B`-linear functionals `V → B`
separate points. Route: `B[1/t]` is Artinian and reduced, hence semisimple
(`IsArtinianRing.isSemisimpleRing_of_isReduced`), so `V[1/t]` is projective
(`Module.projective_of_isSemisimpleRing`) and embeds in a free module; a coordinate gives a
functional `g` with `g(w/1) ≠ 0`; multiplying by a common denominator of `g` on finitely many
`O`-generators of `V` makes `g` integral. -/
theorem exists_functional_of_reduced (t : O)
    (hK : IsField (Localization (Submonoid.powers t))) [Module.Finite O B]
    (ht : ∀ b : B, t • b = 0 → b = 0)
    {V : Type*} [AddCommGroup V] [Module O V] [Module B V] [IsScalarTower O B V]
    [Module.Finite O V] (htV : ∀ v : V, t • v = 0 → v = 0)
    [IsReduced B] (w : V) (hw : w ≠ 0) : ∃ f : V →ₗ[B] B, f w ≠ 0 := by
  classical
  set S := Algebra.algebraMapSubmonoid B (Submonoid.powers t) with hS
  let : Field (Localization (Submonoid.powers t)) := hK.toField
  have : Module.Finite (Localization (Submonoid.powers t)) (LocT t B) :=
    .of_isLocalization O B (Submonoid.powers t)
  have : IsArtinianRing (LocT t B) := IsArtinianRing.of_finite (Localization (Submonoid.powers t)) _
  have hinj : Function.Injective (algebraMap B (LocT t B)) :=
    IsLocalization.injective _ (algebraMapSubmonoid_le_nonZeroDivisors ht)
  have : IsReduced (LocT t B) := by
    refine ⟨fun x ⟨n, hn⟩ => ?_⟩
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj S x
    have h0 : algebraMap B (LocT t B) (r ^ n) = 0 := by
      rw [map_pow, ← hrs, mul_pow, hn, zero_mul]
    have hr : r = 0 := IsReduced.eq_zero r ⟨n, hinj (by rw [h0, map_zero])⟩
    have hu := IsLocalization.map_units (LocT t B) s
    rw [hr, map_zero] at hrs
    exact hu.mul_left_eq_zero.mp hrs
  have : IsSemisimpleRing (LocT t B) := IsArtinianRing.isSemisimpleRing_of_isReduced _
  have hproj := Module.projective_of_isSemisimpleRing (LocT t B) (LocalizedModule S V)
  obtain ⟨σ, hσ⟩ := Module.projective_def.mp hproj
  set w' : LocalizedModule S V := LocalizedModule.mk w 1 with hw'
  have hw'0 : w' ≠ 0 := by
    intro h0
    rw [hw', ← LocalizedModule.zero_mk (1 : S), LocalizedModule.mk_eq] at h0
    obtain ⟨⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩⟩, hu⟩ := h0
    apply hw
    refine smul_pow_eq_zero_of_regular' htV n w ?_
    simp only [one_smul, smul_zero] at hu
    rw [← algebraMap_smul B (t ^ n) w]
    exact hu
  have hσw : σ w' ≠ 0 := fun h => hw'0 (by rw [← hσ w', h, map_zero])
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hσw
  let g : LocalizedModule S V →ₗ[LocT t B] LocT t B := Finsupp.lapply i ∘ₗ σ
  have hg : g w' ≠ 0 := hi
  -- a common denominator of `g` on `O`-generators of `V`
  obtain ⟨T, hT⟩ := (Module.Finite.fg_top : (⊤ : Submodule O V).FG)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples S T
    (fun v => g (LocalizedModule.mk v 1))
  let h : V →ₗ[B] LocT t B :=
    ((algebraMap B (LocT t B) b) • g).restrictScalars B ∘ₗ LocalizedModule.mkLinearMap S V
  let R : Submodule B (LocT t B) := LinearMap.range (Algebra.linearMap B (LocT t B))
  have hR : ∀ v, h v ∈ R := by
    intro v
    have hv : v ∈ Submodule.span O (T : Set V) := hT ▸ Submodule.mem_top
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r, hr⟩ := hb x hx
      exact ⟨r, by simpa [h, Algebra.smul_def] using hr⟩
    | zero => simp
    | add x y _ _ hx hy => simpa using R.add_mem hx hy
    | smul o x _ hx =>
      rw [← algebraMap_smul B o x, map_smul]
      exact R.smul_mem _ hx
  let e := LinearEquiv.ofInjective (Algebra.linearMap B (LocT t B)) hinj
  refine ⟨e.symm.toLinearMap ∘ₗ h.codRestrict R hR, fun h0 => hg ?_⟩
  have h1 : h w = 0 := by
    have := congrArg (fun x => ((e x : R) : LocT t B)) h0
    simpa using this
  have hbu : IsUnit (algebraMap B (LocT t B) b) := IsLocalization.map_units _ b
  simp only [h, LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.smul_apply,
    LocalizedModule.mkLinearMap_apply, smul_eq_mul] at h1
  exact hbu.mul_right_eq_zero.mp h1

/-- `𝔽⟦X⟧[1/X]` is a field (it is the Laurent series field). -/
theorem isField_localization_powers_X (F : Type*) [Field F] :
    IsField (Localization (Submonoid.powers (PowerSeries.X : PowerSeries F))) :=
  MulEquiv.isField (Field.toIsField (LaurentSeries F))
    (IsLocalization.algEquiv (Submonoid.powers (PowerSeries.X : PowerSeries F))
      (Localization (Submonoid.powers (PowerSeries.X : PowerSeries F))) (LaurentSeries F)).toMulEquiv

end Localize

end

end DenisAxSchanuel
