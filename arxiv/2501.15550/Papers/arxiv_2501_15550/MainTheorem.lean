module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fisac, "Markov's conjecture on
   integral necklaces", arXiv:2501.15550 (v3), https://arxiv.org/abs/2501.15550v3, DOI:
   https://doi.org/10.1112/blms.70178. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15550.SimpleCurveOrbits

import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Simple Length Spectrum, Geometric Markoff Uniqueness, and Main Theorem

This module completes the formalization of David Fisac's paper "Markov's conjecture on integral
necklaces" (`arXiv:2501.15550v3`, DOI `10.1112/blms.70178`). Building on the `D_6` isometry orbit
decomposition of simple closed geodesics on the modular torus (`SimpleCurveOrbits`) and the
Stern-Brocot / Markoff bijection (`MarkoffTreeBijection`), it establishes:

1. The exact simple length spectrum and multiplicity decomposition of the modular torus (`6` for
   the two shortest lengths `2 * arcosh (3 / 2)` and `2 * arcosh 3`, and `12` times the fiber
   cardinality in `NecklaceNPrime` for all other lengths).
2. Cohn's correspondence between Markoff numbers and hyperbolic lengths of simple closed geodesics,
   together with the equivalence between Markoff's uniqueness conjecture, geometric Markoff
   uniqueness on the modular torus, the multiplicity characterization of the simple length
   spectrum, and injectivity of `Phi` on `NecklaceN`.
3. The main theorem: Markoff's uniqueness conjecture holds if and only if `Phi : NecklaceN → ℤ` is
   injective, and `Set.range Phi = Markoff.markovNumbers`.
4. Unconditional non-degenerate concrete witnesses for Markoff numbers `5` (`ω = [2]`) and `29`
   (`ω = [1, 2]`).

All results in this module are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2501_15550

public section

/-! ## 1. Simple Length Spectrum and Exact Multiplicities -/

/-- The simple length spectrum of the modular torus: the set of hyperbolic lengths of all oriented
simple closed geodesics. -/
noncomputable def simpleLengthSpectrum : Set ℝ :=
  geodesicLength '' {c : ClosedCurve | IsSimpleClosedGeodesic c}

/-- Definitional equality for `simpleLengthSpectrum`. -/
theorem simpleLengthSpectrum_def :
    simpleLengthSpectrum = geodesicLength '' {c : ClosedCurve | IsSimpleClosedGeodesic c} := by
  rfl

/-- Membership characterization for `simpleLengthSpectrum`. -/
@[simp]
theorem mem_simpleLengthSpectrum_iff {ℓ : ℝ} :
    ℓ ∈ simpleLengthSpectrum ↔
      ∃ c : ClosedCurve, IsSimpleClosedGeodesic c ∧ geodesicLength c = ℓ := by
  rw [simpleLengthSpectrum_def, Set.mem_image]
  rfl

/-- The fiber of oriented simple closed geodesics on the modular torus having hyperbolic length
`ℓ`. -/
def simpleLengthFiber (ℓ : ℝ) : Set ClosedCurve :=
  {c : ClosedCurve | IsSimpleClosedGeodesic c ∧ geodesicLength c = ℓ}

/-- Definitional equality for `simpleLengthFiber`. -/
theorem simpleLengthFiber_def (ℓ : ℝ) :
    simpleLengthFiber ℓ = {c : ClosedCurve | IsSimpleClosedGeodesic c ∧ geodesicLength c = ℓ} := by
  rfl

/-- Membership characterization for `simpleLengthFiber`. -/
@[simp]
theorem mem_simpleLengthFiber_iff {ℓ : ℝ} {c : ClosedCurve} :
    c ∈ simpleLengthFiber ℓ ↔ IsSimpleClosedGeodesic c ∧ geodesicLength c = ℓ := by
  rfl

/-- The multiplicity of a length `ℓ` in the oriented simple length spectrum of the modular
torus. -/
noncomputable def simpleLengthMultiplicity (ℓ : ℝ) : ℕ :=
  (simpleLengthFiber ℓ).ncard

/-- Definitional equality for `simpleLengthMultiplicity`. -/
theorem simpleLengthMultiplicity_def (ℓ : ℝ) :
    simpleLengthMultiplicity ℓ = (simpleLengthFiber ℓ).ncard := by
  rfl

private lemma two_mul_arcosh_inj {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (h : 2 * Real.arcosh x = 2 * Real.arcosh y) : x = y := by
  have har : Real.arcosh x = Real.arcosh y := by linarith
  have hc : Real.cosh (Real.arcosh x) = Real.cosh (Real.arcosh y) := congrArg Real.cosh har
  rwa [Real.cosh_arcosh hx, Real.cosh_arcosh hy] at hc

private lemma arcosh_three_mul_Phi_eq_iff {ω : NecklaceN} {m : ℤ} (hm : 1 ≤ m) :
    2 * Real.arcosh (3 * (Phi ω : ℝ) / 2) = 2 * Real.arcosh (3 * (m : ℝ) / 2) ↔ Phi ω = m := by
  constructor
  · intro h
    have h1 : (1 : ℝ) ≤ (Phi ω : ℝ) := by exact_mod_cast Phi_pos ω
    have h2 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have heq := two_mul_arcosh_inj (by linarith) (by linarith) h
    have hR : (Phi ω : ℝ) = (m : ℝ) := by linarith
    exact_mod_cast hR
  · intro h
    rw [h]

private lemma necklaceN_eq_zero_of_Phi_eq_one {ω : NecklaceN} (h : Phi ω = 1) :
    ω = ⟨(([0] : List ℤ) : Cycle ℤ), zero_mem_necklaceN⟩ := by
  by_cases h0 : ω.1 = (([0] : List ℤ) : Cycle ℤ)
  · exact Subtype.ext h0
  · by_cases h1 : ω.1 = (([1] : List ℤ) : Cycle ℤ)
    · have hω : ω = ⟨(([1] : List ℤ) : Cycle ℤ), one_mem_necklaceN⟩ := Subtype.ext h1
      rw [hω, Phi_one] at h; omega
    · have h5 := five_le_Phi_of_mem_necklaceNPrime (mem_necklaceNPrime_iff.mpr ⟨ω.2, h0, h1⟩)
      change 5 ≤ Phi ω at h5; omega

private lemma necklaceN_eq_one_of_Phi_eq_two {ω : NecklaceN} (h : Phi ω = 2) :
    ω = ⟨(([1] : List ℤ) : Cycle ℤ), one_mem_necklaceN⟩ := by
  by_cases h0 : ω.1 = (([0] : List ℤ) : Cycle ℤ)
  · have hω : ω = ⟨(([0] : List ℤ) : Cycle ℤ), zero_mem_necklaceN⟩ := Subtype.ext h0
    rw [hω, Phi_zero] at h; omega
  · by_cases h1 : ω.1 = (([1] : List ℤ) : Cycle ℤ)
    · exact Subtype.ext h1
    · have h5 := five_le_Phi_of_mem_necklaceNPrime (mem_necklaceNPrime_iff.mpr ⟨ω.2, h0, h1⟩)
      change 5 ≤ Phi ω at h5; omega

private lemma mem_necklaceNPrime_of_length_ne {ω : NecklaceN}
    (h0 : 2 * Real.arcosh (3 * (Phi ω : ℝ) / 2) ≠ 2 * Real.arcosh (3 / 2))
    (h1 : 2 * Real.arcosh (3 * (Phi ω : ℝ) / 2) ≠ 2 * Real.arcosh 3) :
    ω.1 ∈ NecklaceNPrime := by
  refine mem_necklaceNPrime_iff.mpr ⟨ω.2, ?_, ?_⟩
  · intro hz
    have hω : ω = ⟨(([0] : List ℤ) : Cycle ℤ), zero_mem_necklaceN⟩ := Subtype.ext hz
    apply h0; rw [hω, Phi_zero]; norm_num
  · intro ho
    have hω : ω = ⟨(([1] : List ℤ) : Cycle ℤ), one_mem_necklaceN⟩ := Subtype.ext ho
    apply h1; rw [hω, Phi_one]; norm_num

private lemma necklaceN_eq_of_isMarkovUniqueAt {ω₁ ω₂ : NecklaceN}
    (hPhi : Phi ω₁ = Phi ω₂) (hu : Markoff.IsMarkovUniqueAt (Phi ω₁)) : ω₁ = ω₂ := by
  set t₁ := necklaceNEquivOrderedMarkoff ω₁
  set t₂ := necklaceNEquivOrderedMarkoff ω₂
  have hmax₁ : t₁.1.2.2 = Phi ω₁ := necklaceNEquivOrderedMarkoff_max ω₁
  have hmax₂ : t₂.1.2.2 = Phi ω₁ := (necklaceNEquivOrderedMarkoff_max ω₂).trans hPhi.symm
  obtain ⟨ha₁, hab₁, hbc₁, heq₁⟩ := mem_orderedMarkoffTriple_iff.mp t₁.2
  obtain ⟨ha₂, hab₂, hbc₂, heq₂⟩ := mem_orderedMarkoffTriple_iff.mp t₂.2
  have huniq := Markoff.isMarkovUniqueAt_iff_ordered.mp hu
    t₁.1.1 t₁.1.2.1 t₂.1.1 t₂.1.2.1
    ha₁ hab₁ (hmax₁ ▸ hbc₁) (hmax₁ ▸ heq₁) ha₂ hab₂ (hmax₂ ▸ hbc₂) (hmax₂ ▸ heq₂)
  exact necklaceNEquivOrderedMarkoff.injective
    (Subtype.ext (Prod.ext huniq.1 (Prod.ext huniq.2 (hmax₁.trans hmax₂.symm))))

private lemma necklaceN_eq_of_isomActCurve {ω₁ ω₂ : NecklaceN} {d : ModularTorusIsom}
    (hd : isomActCurve d (curveOfNecklace ω₁) = curveOfNecklace ω₂) : ω₁ = ω₂ := by
  by_contra hne
  exact Set.disjoint_left.mp (isomOrbit_disjoint hne)
    (mem_isomOrbit_iff.mpr ⟨d, hd⟩) (mem_isomOrbit_iff.mpr ⟨1, isomActCurve_one _⟩)

private lemma exists_isomActCurve_of_same_orbit {c₁ c₂ : ClosedCurve} {ω : NecklaceN}
    (h₁ : c₁ ∈ isomOrbit (curveOfNecklace ω)) (h₂ : c₂ ∈ isomOrbit (curveOfNecklace ω)) :
    ∃ d : ModularTorusIsom, isomActCurve d c₁ = c₂ := by
  rcases mem_isomOrbit_iff.mp h₁ with ⟨d₁, rfl⟩
  rcases mem_isomOrbit_iff.mp h₂ with ⟨d₂, rfl⟩
  refine ⟨d₂ * d₁⁻¹, ?_⟩
  rw [← isomActCurve_mul]
  have hmul : d₂ * d₁⁻¹ * d₁ = d₂ := by simp
  rw [hmul]

/-- The trace-length identity `2 * cosh (ℓ(γ_ω) / 2) = 3 * Φ(ω)` for the canonical simple closed
geodesic associated to `ω : NecklaceN`. -/
theorem two_mul_cosh_half_geodesicLength_curveOfNecklace (ω : NecklaceN) :
    2 * Real.cosh (geodesicLength (curveOfNecklace ω) / 2) = 3 * (Phi ω : ℝ) := by
  rw [geodesicLength_curveOfNecklace]
  have h1 : (1 : ℝ) ≤ (Phi ω : ℝ) := by exact_mod_cast Phi_pos ω
  have hge : (1 : ℝ) ≤ 3 * (Phi ω : ℝ) / 2 := by linarith
  have hhalf : 2 * Real.arcosh (3 * (Phi ω : ℝ) / 2) / 2 = Real.arcosh (3 * (Phi ω : ℝ) / 2) := by
    ring
  rw [hhalf, Real.cosh_arcosh hge]
  ring

/-- Two canonical simple closed geodesics `curveOfNecklace ω₁` and `curveOfNecklace ω₂` have the
same hyperbolic length if and only if `Phi ω₁ = Phi ω₂`. -/
theorem geodesicLength_curveOfNecklace_eq_iff (ω₁ ω₂ : NecklaceN) :
    geodesicLength (curveOfNecklace ω₁) = geodesicLength (curveOfNecklace ω₂) ↔
      Phi ω₁ = Phi ω₂ := by
  constructor
  · intro h
    have hcosh :
        2 * Real.cosh (geodesicLength (curveOfNecklace ω₁) / 2) =
          2 * Real.cosh (geodesicLength (curveOfNecklace ω₂) / 2) := by rw [h]
    rw [two_mul_cosh_half_geodesicLength_curveOfNecklace,
      two_mul_cosh_half_geodesicLength_curveOfNecklace] at hcosh
    have hR : (Phi ω₁ : ℝ) = (Phi ω₂ : ℝ) := by linarith
    exact_mod_cast hR
  · intro h
    rw [geodesicLength_curveOfNecklace, geodesicLength_curveOfNecklace, h]

/-- Every fiber `{ω : NecklaceN | Phi ω = m}` is finite. -/
theorem finite_Phi_fiber (m : ℤ) : {ω : NecklaceN | Phi ω = m}.Finite := by
  let f : NecklaceN → ℤ × ℤ × ℤ := fun ω ↦ (necklaceNEquivOrderedMarkoff ω).1
  have hf : Function.Injective f :=
    Subtype.val_injective.comp necklaceNEquivOrderedMarkoff.injective
  let box : Set (ℤ × ℤ × ℤ) := Set.Icc 1 m ×ˢ (Set.Icc 1 m ×ˢ {m})
  have hbox : box.Finite :=
    (Set.finite_Icc 1 m).prod ((Set.finite_Icc 1 m).prod (Set.finite_singleton m))
  refine (hbox.preimage hf.injOn).subset fun ω hω ↦ ?_
  change Phi ω = m at hω
  have hmax : (necklaceNEquivOrderedMarkoff ω).1.2.2 = m :=
    (necklaceNEquivOrderedMarkoff_max ω).trans hω
  obtain ⟨ha, hab, hbc, _⟩ := mem_orderedMarkoffTriple_iff.mp (necklaceNEquivOrderedMarkoff ω).2
  change (necklaceNEquivOrderedMarkoff ω).1 ∈ box
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, hmax⟩

private lemma finite_length_necklaceN_fiber (ℓ : ℝ) :
    {ω : NecklaceN | 2 * Real.arcosh (3 * (Phi ω : ℝ) / 2) = ℓ}.Finite := by
  by_cases hne : {ω : NecklaceN | 2 * Real.arcosh (3 * (Phi ω : ℝ) / 2) = ℓ}.Nonempty
  · rcases hne with ⟨ω₀, hω₀⟩
    change 2 * Real.arcosh (3 * (Phi ω₀ : ℝ) / 2) = ℓ at hω₀
    refine (finite_Phi_fiber (Phi ω₀)).subset fun ω hω ↦ ?_
    change 2 * Real.arcosh (3 * (Phi ω : ℝ) / 2) = ℓ at hω
    exact (geodesicLength_curveOfNecklace_eq_iff ω ω₀).mp
      (by rw [geodesicLength_curveOfNecklace, geodesicLength_curveOfNecklace, hω, hω₀])
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Set.finite_empty

/-- The set of all simple closed geodesics on the modular torus is the union of the `D_6` orbits of
`curveOfNecklace ω` over all `ω : NecklaceN`. -/
theorem simpleClosedGeodesic_eq_iUnion_isomOrbit :
    {c : ClosedCurve | IsSimpleClosedGeodesic c} =
      ⋃ ω : NecklaceN, isomOrbit (curveOfNecklace ω) := by
  ext c
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  exact ⟨fun hc ↦ (existsUnique_necklaceN_mem_isomOrbit hc).exists,
    fun ⟨ω, hω⟩ ↦ isomOrbit_subset_simpleClosedGeodesic ω hω⟩

/-- Exact disjoint union decomposition of all oriented simple closed geodesics on the modular torus
into the `6` curves of `[0]`, the `6` curves of `[1]`, and the `12`-element `D_6` orbits indexed by
`NecklaceNPrime`. -/
theorem simpleClosedGeodesic_spec_decomposition :
    ({c : ClosedCurve | IsSimpleClosedGeodesic c} =
      ({curveOfWord [letA], curveOfWord [letAInv], curveOfWord [letB], curveOfWord [letBInv]} ∪
        {curveOfWord [letA, letB], curveOfWord [letAInv, letBInv]}) ∪
      ({curveOfWord [letA, letBInv], curveOfWord [letAInv, letB]} ∪
        sameSignCurves (([2] : List ℤ) : Cycle ℤ)) ∪
      ⋃ ω : NecklaceNPrime,
        (mixedSignCurves ω.1 ∪ sameSignCurves (mapAddCycle 1 ω.1) ∪
          sameSignCurves (mapAddCycle 1 (thetaMap ω.1)))) ∧
    Disjoint
      ({curveOfWord [letA], curveOfWord [letAInv], curveOfWord [letB], curveOfWord [letBInv]} ∪
        {curveOfWord [letA, letB], curveOfWord [letAInv, letBInv]})
      ({curveOfWord [letA, letBInv], curveOfWord [letAInv, letB]} ∪
        sameSignCurves (([2] : List ℤ) : Cycle ℤ)) ∧
    (∀ ω : NecklaceNPrime,
      Disjoint
        ({curveOfWord [letA], curveOfWord [letAInv], curveOfWord [letB], curveOfWord [letBInv]} ∪
          {curveOfWord [letA, letB], curveOfWord [letAInv, letBInv]})
        (mixedSignCurves ω.1 ∪ sameSignCurves (mapAddCycle 1 ω.1) ∪
          sameSignCurves (mapAddCycle 1 (thetaMap ω.1))) ∧
      Disjoint
        ({curveOfWord [letA, letBInv], curveOfWord [letAInv, letB]} ∪
          sameSignCurves (([2] : List ℤ) : Cycle ℤ))
        (mixedSignCurves ω.1 ∪ sameSignCurves (mapAddCycle 1 ω.1) ∪
          sameSignCurves (mapAddCycle 1 (thetaMap ω.1)))) ∧
    Pairwise (fun ω₁ ω₂ : NecklaceNPrime ↦
      Disjoint
        (mixedSignCurves ω₁.1 ∪ sameSignCurves (mapAddCycle 1 ω₁.1) ∪
          sameSignCurves (mapAddCycle 1 (thetaMap ω₁.1)))
        (mixedSignCurves ω₂.1 ∪ sameSignCurves (mapAddCycle 1 ω₂.1) ∪
          sameSignCurves (mapAddCycle 1 (thetaMap ω₂.1)))) := by
  have h01 : (⟨(([0] : List ℤ) : Cycle ℤ), zero_mem_necklaceN⟩ : NecklaceN) ≠
      ⟨(([1] : List ℤ) : Cycle ℤ), one_mem_necklaceN⟩ := fun h ↦ by
    have h0 := congrArg Phi h; rw [Phi_zero, Phi_one] at h0; omega
  have hU :
      (⋃ ω : NecklaceNPrime,
        (mixedSignCurves ω.1 ∪ sameSignCurves (mapAddCycle 1 ω.1) ∪
          sameSignCurves (mapAddCycle 1 (thetaMap ω.1)))) =
      ⋃ ω : NecklaceNPrime,
        isomOrbit (curveOfNecklace ⟨ω.1, necklaceNPrime_subset_necklaceN ω.2⟩) :=
    Set.iUnion_congr fun ω ↦ (isomOrbit_of_mem_necklaceNPrime_eq ω.2).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [simpleClosedGeodesic_eq_iUnion_isomOrbit, ← isomOrbit_zero_eq, ← isomOrbit_one_eq, hU]
    ext c
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨ω, hc⟩
      by_cases h0 : ω.1 = (([0] : List ℤ) : Cycle ℤ)
      · exact Or.inl (Or.inl ((Subtype.ext h0 : ω = ⟨_, zero_mem_necklaceN⟩) ▸ hc))
      · by_cases h1 : ω.1 = (([1] : List ℤ) : Cycle ℤ)
        · exact Or.inl (Or.inr ((Subtype.ext h1 : ω = ⟨_, one_mem_necklaceN⟩) ▸ hc))
        · exact Or.inr ⟨⟨ω.1, mem_necklaceNPrime_iff.mpr ⟨ω.2, h0, h1⟩⟩, hc⟩
    · rintro ((hc | hc) | ⟨ω, hc⟩)
      · exact ⟨⟨(([0] : List ℤ) : Cycle ℤ), zero_mem_necklaceN⟩, hc⟩
      · exact ⟨⟨(([1] : List ℤ) : Cycle ℤ), one_mem_necklaceN⟩, hc⟩
      · exact ⟨⟨ω.1, necklaceNPrime_subset_necklaceN ω.2⟩, hc⟩
  · rw [← isomOrbit_zero_eq, ← isomOrbit_one_eq]
    exact isomOrbit_disjoint h01
  · intro ω
    rw [← isomOrbit_zero_eq, ← isomOrbit_one_eq, ← isomOrbit_of_mem_necklaceNPrime_eq ω.2]
    have hne := (mem_necklaceNPrime_iff.mp ω.2).2
    exact ⟨isomOrbit_disjoint (fun h ↦ hne.1 (congrArg (Subtype.val : NecklaceN → Cycle ℤ) h).symm),
      isomOrbit_disjoint (fun h ↦ hne.2 (congrArg (Subtype.val : NecklaceN → Cycle ℤ) h).symm)⟩
  · intro ω₁ ω₂ hne
    rw [← isomOrbit_of_mem_necklaceNPrime_eq ω₁.2, ← isomOrbit_of_mem_necklaceNPrime_eq ω₂.2]
    exact isomOrbit_disjoint
      (fun h ↦ hne (Subtype.ext (congrArg (Subtype.val : NecklaceN → Cycle ℤ) h)))

/-- The fiber of simple closed geodesics of length `ℓ` is the disjoint union of the `D_6` orbits of
`curveOfNecklace ω` over all `ω : NecklaceN` with `2 * arcosh (3 * Φ(ω) / 2) = ℓ`. -/
theorem simpleLengthFiber_eq_biUnion (ℓ : ℝ) :
    simpleLengthFiber ℓ =
      ⋃ ω ∈ {ω : NecklaceN | 2 * Real.arcosh (3 * (Phi ω : ℝ) / 2) = ℓ},
        isomOrbit (curveOfNecklace ω) := by
  ext c
  simp only [mem_simpleLengthFiber_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨hsc, hlen⟩
    obtain ⟨ω, hmem, _⟩ := existsUnique_necklaceN_mem_isomOrbit hsc
    exact ⟨ω, by rw [← geodesicLength_curveOfNecklace, ← geodesicLength_eq_of_mem_isomOrbit hmem,
      hlen], hmem⟩
  · rintro ⟨ω, hlen, hmem⟩
    exact ⟨isomOrbit_subset_simpleClosedGeodesic ω hmem,
      by rw [geodesicLength_eq_of_mem_isomOrbit hmem, geodesicLength_curveOfNecklace, hlen]⟩

/-- Every simple length fiber `simpleLengthFiber ℓ` on the modular torus is finite. -/
theorem finite_simpleLengthFiber (ℓ : ℝ) : (simpleLengthFiber ℓ).Finite := by
  rw [simpleLengthFiber_eq_biUnion]
  exact (finite_length_necklaceN_fiber ℓ).biUnion fun ω _ ↦ isomOrbit_finite _

/-- The simple length spectrum of the modular torus is the image of
`ω ↦ 2 * arcosh (3 * Φ(ω) / 2)` on `NecklaceN`. -/
theorem simpleLengthSpectrum_eq :
    simpleLengthSpectrum =
      Set.range (fun ω : NecklaceN ↦ 2 * Real.arcosh (3 * (Phi ω : ℝ) / 2)) := by
  ext ℓ
  simp only [mem_simpleLengthSpectrum_iff, Set.mem_range]
  constructor
  · rintro ⟨c, hsc, rfl⟩
    obtain ⟨ω, hmem, _⟩ := existsUnique_necklaceN_mem_isomOrbit hsc
    exact ⟨ω, by rw [← geodesicLength_curveOfNecklace, ← geodesicLength_eq_of_mem_isomOrbit hmem]⟩
  · rintro ⟨ω, rfl⟩
    exact ⟨curveOfNecklace ω, isSimpleClosedGeodesic_curveOfNecklace ω,
      geodesicLength_curveOfNecklace ω⟩

private lemma ncard_biUnion_finset_eq_sum {α β : Type*}
    (F : Finset α) (f : α → Set β)
    (hf : ∀ a ∈ F, (f a).Finite) (hd : (F : Set α).PairwiseDisjoint f) :
    (⋃ a ∈ (F : Set α), f a).ncard = ∑ a ∈ F, (f a).ncard := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf_s : ∀ b ∈ s, (f b).Finite := fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have hd_s : (s : Set α).PairwiseDisjoint f := fun x hx y hy hxy ↦
      hd (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem hy) hxy
    have hdisj : Disjoint (f a) (⋃ b ∈ (s : Set α), f b) := by
      rw [Set.disjoint_iUnion₂_right]
      intro b hb
      exact hd (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb) (fun h ↦ ha (h ▸ hb))
    have hset : (⋃ b ∈ ((insert a s : Finset α) : Set α), f b) =
        f a ∪ ⋃ b ∈ (s : Set α), f b := by
      ext x; simp
    rw [hset, Set.ncard_union_eq hdisj (hf a (Finset.mem_insert_self a s))
      (s.finite_toSet.biUnion fun b hb ↦ hf_s b hb), Finset.sum_insert ha, ih hf_s hd_s]

/-- The shortest simple geodesic length `2 * arcosh (3 / 2)` has exact multiplicity `6`. -/
theorem simpleLengthMultiplicity_zero :
    simpleLengthMultiplicity (2 * Real.arcosh (3 / 2)) = 6 := by
  rw [simpleLengthMultiplicity_def, simpleLengthFiber_eq_biUnion]
  have hidx :
      {ω : NecklaceN | 2 * Real.arcosh (3 * (Phi ω : ℝ) / 2) = 2 * Real.arcosh (3 / 2)} =
        {⟨(([0] : List ℤ) : Cycle ℤ), zero_mem_necklaceN⟩} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      have h' : 2 * Real.arcosh (3 * (Phi ω : ℝ) / 2) =
          2 * Real.arcosh (3 * ((1 : ℤ) : ℝ) / 2) := by simpa using h
      exact necklaceN_eq_zero_of_Phi_eq_one ((arcosh_three_mul_Phi_eq_iff (by omega)).mp h')
    · rintro rfl; rw [Phi_zero]; norm_num
  rw [hidx, Set.biUnion_singleton]
  exact ncard_isomOrbit_zero

/-- The second shortest simple geodesic length `2 * arcosh 3` has exact multiplicity `6`. -/
theorem simpleLengthMultiplicity_one :
    simpleLengthMultiplicity (2 * Real.arcosh 3) = 6 := by
  rw [simpleLengthMultiplicity_def, simpleLengthFiber_eq_biUnion]
  have hidx :
      {ω : NecklaceN | 2 * Real.arcosh (3 * (Phi ω : ℝ) / 2) = 2 * Real.arcosh 3} =
        {⟨(([1] : List ℤ) : Cycle ℤ), one_mem_necklaceN⟩} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      have h' : 2 * Real.arcosh (3 * (Phi ω : ℝ) / 2) =
          2 * Real.arcosh (3 * ((2 : ℤ) : ℝ) / 2) := by convert h using 2; norm_num
      exact necklaceN_eq_one_of_Phi_eq_two ((arcosh_three_mul_Phi_eq_iff (by omega)).mp h')
    · rintro rfl; rw [Phi_one]; norm_num
  rw [hidx, Set.biUnion_singleton]
  exact ncard_isomOrbit_one

/-- For every length `ℓ` different from the two singular lengths `2 * arcosh (3 / 2)` and
`2 * arcosh 3`, the multiplicity equals `12` times the cardinality of the `NecklaceNPrime`
fiber. -/
theorem simpleLengthMultiplicity_of_ne_singular {ℓ : ℝ}
    (h0 : ℓ ≠ 2 * Real.arcosh (3 / 2)) (h1 : ℓ ≠ 2 * Real.arcosh 3) :
    simpleLengthMultiplicity ℓ =
      12 * {ω : NecklaceNPrime |
        2 * Real.arcosh (3 * (Phi ⟨ω.1, necklaceNPrime_subset_necklaceN ω.2⟩ : ℝ) / 2) =
          ℓ}.ncard := by
  set T : Set NecklaceNPrime :=
    {ω : NecklaceNPrime |
      2 * Real.arcosh (3 * (Phi ⟨ω.1, necklaceNPrime_subset_necklaceN ω.2⟩ : ℝ) / 2) = ℓ}
  have hT_fin : T.Finite := by
    let ι : NecklaceNPrime → NecklaceN := fun ω ↦ ⟨ω.1, necklaceNPrime_subset_necklaceN ω.2⟩
    have hι : Function.Injective ι := fun _ _ h ↦
      Subtype.ext (congrArg (Subtype.val : NecklaceN → Cycle ℤ) h)
    exact (finite_length_necklaceN_fiber ℓ).preimage hι.injOn
  have hfiber : simpleLengthFiber ℓ =
      ⋃ ω ∈ (hT_fin.toFinset : Set NecklaceNPrime),
        isomOrbit (curveOfNecklace ⟨ω.1, necklaceNPrime_subset_necklaceN ω.2⟩) := by
    rw [simpleLengthFiber_eq_biUnion]
    ext c
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.Finite.mem_toFinset, Finset.mem_coe,
      exists_prop, T]
    constructor
    · rintro ⟨ω, hlen, hmem⟩
      exact ⟨⟨ω.1, mem_necklaceNPrime_of_length_ne (hlen.trans_ne h0) (hlen.trans_ne h1)⟩,
        hlen, hmem⟩
    · rintro ⟨ω, hlen, hmem⟩
      exact ⟨⟨ω.1, necklaceNPrime_subset_necklaceN ω.2⟩, hlen, hmem⟩
  rw [simpleLengthMultiplicity_def, hfiber, ncard_biUnion_finset_eq_sum]
  · have hsum :
        ∑ ω ∈ hT_fin.toFinset,
          (isomOrbit (curveOfNecklace ⟨ω.1, necklaceNPrime_subset_necklaceN ω.2⟩)).ncard =
        ∑ _ω ∈ hT_fin.toFinset, 12 :=
      Finset.sum_congr rfl fun ω _ ↦ ncard_isomOrbit_of_mem_necklaceNPrime ω.2
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm, ← Set.ncard_coe_finset, hT_fin.coe_toFinset]
  · exact fun _ _ ↦ isomOrbit_finite _
  · exact fun _ _ _ _ hne ↦ isomOrbit_disjoint
      (fun h ↦ hne (Subtype.ext (congrArg (Subtype.val : NecklaceN → Cycle ℤ) h)))

/-- Unified exact multiplicity formula for the simple length spectrum of the modular torus in terms
of `Phi` on `[0]`, `[1]`, and `NecklaceNPrime`. -/
theorem remark_rk_spec (ℓ : ℝ) :
    simpleLengthMultiplicity ℓ =
      (if ℓ = 2 * Real.arcosh
          (3 * (Phi ⟨(([0] : List ℤ) : Cycle ℤ), zero_mem_necklaceN⟩ : ℝ) / 2)
        then 6 else 0) +
      (if ℓ = 2 * Real.arcosh
          (3 * (Phi ⟨(([1] : List ℤ) : Cycle ℤ), one_mem_necklaceN⟩ : ℝ) / 2)
        then 6 else 0) +
      12 * {ω : NecklaceNPrime |
        2 * Real.arcosh (3 * (Phi ⟨ω.1, necklaceNPrime_subset_necklaceN ω.2⟩ : ℝ) / 2) =
          ℓ}.ncard := by
  have hℓ0 : 2 * Real.arcosh
      (3 * (Phi ⟨(([0] : List ℤ) : Cycle ℤ), zero_mem_necklaceN⟩ : ℝ) / 2) =
      2 * Real.arcosh (3 / 2) := by rw [Phi_zero]; norm_num
  have hℓ1 : 2 * Real.arcosh
      (3 * (Phi ⟨(([1] : List ℤ) : Cycle ℤ), one_mem_necklaceN⟩ : ℝ) / 2) =
      2 * Real.arcosh 3 := by rw [Phi_one]; norm_num
  have h01 : 2 * Real.arcosh ((3 : ℝ) / 2) ≠ 2 * Real.arcosh (3 : ℝ) := fun h ↦ by
    have := two_mul_arcosh_inj (by norm_num) (by norm_num) h; norm_num at this
  rw [hℓ0, hℓ1]
  by_cases h0 : ℓ = 2 * Real.arcosh (3 / 2)
  · subst h0
    have hemp :
        {ω : NecklaceNPrime |
          2 * Real.arcosh (3 * (Phi ⟨ω.1, necklaceNPrime_subset_necklaceN ω.2⟩ : ℝ) / 2) =
            2 * Real.arcosh (3 / 2)} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; intro h
      have h1 := (arcosh_three_mul_Phi_eq_iff (m := 1) (by omega)).mp (by simpa using h)
      have h5 := five_le_Phi_of_mem_necklaceNPrime ω.2; omega
    simp only [simpleLengthMultiplicity_zero, ↓reduceIte, h01, hemp, Set.ncard_empty]
  · by_cases h1 : ℓ = 2 * Real.arcosh 3
    · subst h1
      have hemp :
          {ω : NecklaceNPrime |
            2 * Real.arcosh (3 * (Phi ⟨ω.1, necklaceNPrime_subset_necklaceN ω.2⟩ : ℝ) / 2) =
              2 * Real.arcosh 3} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; intro h
        have h' : 2 * Real.arcosh (3 * (Phi ⟨ω.1, necklaceNPrime_subset_necklaceN ω.2⟩ : ℝ) / 2) =
            2 * Real.arcosh (3 * ((2 : ℤ) : ℝ) / 2) := by convert h using 2; norm_num
        have h2 := (arcosh_three_mul_Phi_eq_iff (by omega)).mp h'
        have h5 := five_le_Phi_of_mem_necklaceNPrime ω.2; omega
      simp only [simpleLengthMultiplicity_one, ↓reduceIte, h01.symm, hemp, Set.ncard_empty]
    · simp only [h0, h1, ↓reduceIte, zero_add, simpleLengthMultiplicity_of_ne_singular h0 h1]

/-! ## 2. Geometric Markoff Uniqueness and Cohn's Correspondence -/

/-- The geometric Markoff uniqueness conjecture: any two simple closed geodesics on the modular
torus of the same hyperbolic length are related by an isometry of the modular torus. -/
def GeometricMarkovUniqueness : Prop :=
  ∀ c₁ c₂ : ClosedCurve,
    IsSimpleClosedGeodesic c₁ → IsSimpleClosedGeodesic c₂ →
    geodesicLength c₁ = geodesicLength c₂ →
    ∃ d : ModularTorusIsom, isomActCurve d c₁ = c₂

/-- Definitional equality for `GeometricMarkovUniqueness`. -/
theorem geometricMarkovUniqueness_def :
    GeometricMarkovUniqueness =
      (∀ c₁ c₂ : ClosedCurve,
        IsSimpleClosedGeodesic c₁ → IsSimpleClosedGeodesic c₂ →
        geodesicLength c₁ = geodesicLength c₂ →
        ∃ d : ModularTorusIsom, isomActCurve d c₁ = c₂) := by
  rfl

/-- Cohn's correspondence: an integer `x` is a Markoff number if and only if there exists a simple
closed geodesic `c` on the modular torus with `3 * x = 2 * cosh (ℓ(c) / 2)`. -/
theorem cohn_correspondence (x : ℤ) :
    Markoff.IsMarkovNumber x ↔
      ∃ c : ClosedCurve,
        IsSimpleClosedGeodesic c ∧ (3 * x : ℝ) = 2 * Real.cosh (geodesicLength c / 2) := by
  constructor
  · intro hx
    have hmem : x ∈ Set.range Phi := by
      rw [range_Phi_eq_markovNumbers, Markoff.mem_markovNumbers_iff]; exact hx
    rcases hmem with ⟨ω, rfl⟩
    refine ⟨curveOfNecklace ω, isSimpleClosedGeodesic_curveOfNecklace ω, ?_⟩
    rw [two_mul_cosh_half_geodesicLength_curveOfNecklace]
  · rintro ⟨c, hsc, heq⟩
    obtain ⟨ω, hmem, _⟩ := existsUnique_necklaceN_mem_isomOrbit hsc
    rw [geodesicLength_eq_of_mem_isomOrbit hmem,
      two_mul_cosh_half_geodesicLength_curveOfNecklace] at heq
    have hxR : (x : ℝ) = (Phi ω : ℝ) := by linarith
    have hx : x = Phi ω := by exact_mod_cast hxR
    rw [← Markoff.mem_markovNumbers_iff, ← range_Phi_eq_markovNumbers]
    exact ⟨ω, hx.symm⟩

/-- Geometric Markoff uniqueness holds if and only if `Phi : NecklaceN → ℤ` is injective. -/
theorem geometricMarkovUniqueness_iff_injective_Phi :
    GeometricMarkovUniqueness ↔ Function.Injective Phi := by
  rw [geometricMarkovUniqueness_def]
  constructor
  · intro hG ω₁ ω₂ hPhi
    obtain ⟨d, hd⟩ := hG _ _ (isSimpleClosedGeodesic_curveOfNecklace ω₁)
      (isSimpleClosedGeodesic_curveOfNecklace ω₂)
      ((geodesicLength_curveOfNecklace_eq_iff ω₁ ω₂).mpr hPhi)
    exact necklaceN_eq_of_isomActCurve hd
  · intro hinj c₁ c₂ hc₁ hc₂ hlen
    obtain ⟨ω₁, hmem₁, _⟩ := existsUnique_necklaceN_mem_isomOrbit hc₁
    obtain ⟨ω₂, hmem₂, _⟩ := existsUnique_necklaceN_mem_isomOrbit hc₂
    have hlen' : geodesicLength (curveOfNecklace ω₁) = geodesicLength (curveOfNecklace ω₂) := by
      rw [← geodesicLength_eq_of_mem_isomOrbit hmem₁, ← geodesicLength_eq_of_mem_isomOrbit hmem₂,
        hlen]
    have hω : ω₁ = ω₂ := hinj ((geodesicLength_curveOfNecklace_eq_iff ω₁ ω₂).mp hlen')
    exact exists_isomActCurve_of_same_orbit (hω ▸ hmem₁) hmem₂

/-- Geometric Markoff uniqueness holds if and only if the two shortest simple geodesic lengths have
multiplicity `6` and every other simple geodesic length has multiplicity `12`. -/
theorem geometricMarkovUniqueness_iff_multiplicity :
    GeometricMarkovUniqueness ↔
      ∀ ℓ ∈ simpleLengthSpectrum,
        simpleLengthMultiplicity ℓ =
          if ℓ = 2 * Real.arcosh (3 / 2) ∨ ℓ = 2 * Real.arcosh 3 then 6 else 12 := by
  rw [geometricMarkovUniqueness_iff_injective_Phi]
  constructor
  · intro hinj ℓ hℓ
    by_cases h0 : ℓ = 2 * Real.arcosh (3 / 2)
    · subst h0; simp [simpleLengthMultiplicity_zero]
    · by_cases h1 : ℓ = 2 * Real.arcosh 3
      · subst h1; simp [simpleLengthMultiplicity_one]
      · simp only [h0, h1, or_self, ↓reduceIte, simpleLengthMultiplicity_of_ne_singular h0 h1]
        rw [simpleLengthSpectrum_eq] at hℓ
        rcases hℓ with ⟨ω, rfl⟩
        have hnp : ω.1 ∈ NecklaceNPrime := mem_necklaceNPrime_of_length_ne h0 h1
        have hsing :
            {ω' : NecklaceNPrime |
              2 * Real.arcosh (3 * (Phi ⟨ω'.1, necklaceNPrime_subset_necklaceN ω'.2⟩ : ℝ) / 2) =
                2 * Real.arcosh (3 * (Phi ω : ℝ) / 2)} = {⟨ω.1, hnp⟩} := by
          ext ω'
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          constructor
          · intro h
            have hlen :
                geodesicLength (curveOfNecklace ⟨ω'.1, necklaceNPrime_subset_necklaceN ω'.2⟩) =
                  geodesicLength (curveOfNecklace ω) := by
              rw [geodesicLength_curveOfNecklace, geodesicLength_curveOfNecklace, h]
            exact Subtype.ext (congrArg (Subtype.val : NecklaceN → Cycle ℤ)
              (hinj ((geodesicLength_curveOfNecklace_eq_iff _ _).mp hlen)))
          · rintro rfl; rfl
        rw [hsing, Set.ncard_singleton, mul_one]
  · intro hmult ω₁ ω₂ hPhi
    by_cases h10 : ω₁.1 = (([0] : List ℤ) : Cycle ℤ)
    · have hω₁ : ω₁ = ⟨(([0] : List ℤ) : Cycle ℤ), zero_mem_necklaceN⟩ := Subtype.ext h10
      rw [hω₁, Phi_zero] at hPhi
      exact hω₁.trans (necklaceN_eq_zero_of_Phi_eq_one hPhi.symm).symm
    · by_cases h11 : ω₁.1 = (([1] : List ℤ) : Cycle ℤ)
      · have hω₁ : ω₁ = ⟨(([1] : List ℤ) : Cycle ℤ), one_mem_necklaceN⟩ := Subtype.ext h11
        rw [hω₁, Phi_one] at hPhi
        exact hω₁.trans (necklaceN_eq_one_of_Phi_eq_two hPhi.symm).symm
      · have h1np : ω₁.1 ∈ NecklaceNPrime := mem_necklaceNPrime_iff.mpr ⟨ω₁.2, h10, h11⟩
        have h5₁ : 5 ≤ Phi ω₁ := five_le_Phi_of_mem_necklaceNPrime h1np
        have h2np : ω₂.1 ∈ NecklaceNPrime := by
          refine mem_necklaceNPrime_iff.mpr ⟨ω₂.2, ?_, ?_⟩
          · intro hz
            have hω₂ : ω₂ = ⟨(([0] : List ℤ) : Cycle ℤ), zero_mem_necklaceN⟩ := Subtype.ext hz
            rw [hω₂, Phi_zero] at hPhi; omega
          · intro ho
            have hω₂ : ω₂ = ⟨(([1] : List ℤ) : Cycle ℤ), one_mem_necklaceN⟩ := Subtype.ext ho
            rw [hω₂, Phi_one] at hPhi; omega
        set ℓ : ℝ := 2 * Real.arcosh (3 * (Phi ω₁ : ℝ) / 2)
        have hne0 : ℓ ≠ 2 * Real.arcosh (3 / 2) := fun h ↦ by
          have := (arcosh_three_mul_Phi_eq_iff (m := 1) (by omega)).mp (by simpa [ℓ] using h)
          omega
        have hne1 : ℓ ≠ 2 * Real.arcosh 3 := fun h ↦ by
          have h' : 2 * Real.arcosh (3 * (Phi ω₁ : ℝ) / 2) =
              2 * Real.arcosh (3 * ((2 : ℤ) : ℝ) / 2) := by convert h using 2; norm_num
          have := (arcosh_three_mul_Phi_eq_iff (by omega)).mp h'; omega
        have hm := hmult ℓ (simpleLengthSpectrum_eq.symm ▸ ⟨ω₁, rfl⟩)
        simp only [hne0, hne1, or_self, ↓reduceIte,
          simpleLengthMultiplicity_of_ne_singular hne0 hne1] at hm
        rcases Set.ncard_eq_one.mp (by omega :
          {ω : NecklaceNPrime |
            2 * Real.arcosh (3 * (Phi ⟨ω.1, necklaceNPrime_subset_necklaceN ω.2⟩ : ℝ) / 2) =
              ℓ}.ncard = 1) with ⟨ω₀, hω₀⟩
        have hm1 : (⟨ω₁.1, h1np⟩ : NecklaceNPrime) ∈
            {ω : NecklaceNPrime |
              2 * Real.arcosh (3 * (Phi ⟨ω.1, necklaceNPrime_subset_necklaceN ω.2⟩ : ℝ) / 2) =
                ℓ} := rfl
        have hm2 : (⟨ω₂.1, h2np⟩ : NecklaceNPrime) ∈
            {ω : NecklaceNPrime |
              2 * Real.arcosh (3 * (Phi ⟨ω.1, necklaceNPrime_subset_necklaceN ω.2⟩ : ℝ) / 2) =
                ℓ} := by change 2 * Real.arcosh (3 * (Phi ω₂ : ℝ) / 2) = ℓ; rw [← hPhi]
        rw [hω₀, Set.mem_singleton_iff] at hm1 hm2
        exact Subtype.ext (congrArg (Subtype.val : NecklaceNPrime → Cycle ℤ) (hm1.trans hm2.symm))

/-- Direct equivalence between classical Markoff uniqueness and the geometric Markoff uniqueness
conjecture on the modular torus. -/
theorem markovUniquenessConjecture_iff_geometric :
    Markoff.MarkovUniquenessConjecture ↔ GeometricMarkovUniqueness := by
  rw [Markoff.markovUniquenessConjecture_iff, geometricMarkovUniqueness_def]
  constructor
  · intro hM c₁ c₂ hc₁ hc₂ hlen
    obtain ⟨ω₁, hmem₁, _⟩ := existsUnique_necklaceN_mem_isomOrbit hc₁
    obtain ⟨ω₂, hmem₂, _⟩ := existsUnique_necklaceN_mem_isomOrbit hc₂
    have hPhi : Phi ω₁ = Phi ω₂ :=
      (geodesicLength_curveOfNecklace_eq_iff ω₁ ω₂).mp
        (by rw [← geodesicLength_eq_of_mem_isomOrbit hmem₁,
          ← geodesicLength_eq_of_mem_isomOrbit hmem₂, hlen])
    have hω : ω₁ = ω₂ := necklaceN_eq_of_isMarkovUniqueAt hPhi (hM (Phi ω₁))
    exact exists_isomActCurve_of_same_orbit (hω ▸ hmem₁) hmem₂
  · intro hG c
    rw [Markoff.isMarkovUniqueAt_iff_ordered]
    intro a₁ b₁ a₂ b₂ ha₁ hab₁ hbc₁ heq₁ ha₂ hab₂ hbc₂ heq₂
    set t₁ : OrderedMarkoffTriple :=
      ⟨(a₁, b₁, c), mem_orderedMarkoffTriple_iff.mpr ⟨ha₁, hab₁, hbc₁, heq₁⟩⟩
    set t₂ : OrderedMarkoffTriple :=
      ⟨(a₂, b₂, c), mem_orderedMarkoffTriple_iff.mpr ⟨ha₂, hab₂, hbc₂, heq₂⟩⟩
    set ω₁ := necklaceNEquivOrderedMarkoff.symm t₁
    set ω₂ := necklaceNEquivOrderedMarkoff.symm t₂
    have hPhi : Phi ω₁ = Phi ω₂ := by
      rw [← necklaceNEquivOrderedMarkoff_max, ← necklaceNEquivOrderedMarkoff_max,
        necklaceNEquivOrderedMarkoff.apply_symm_apply,
        necklaceNEquivOrderedMarkoff.apply_symm_apply]
    obtain ⟨d, hd⟩ := hG _ _ (isSimpleClosedGeodesic_curveOfNecklace ω₁)
      (isSimpleClosedGeodesic_curveOfNecklace ω₂)
      ((geodesicLength_curveOfNecklace_eq_iff ω₁ ω₂).mpr hPhi)
    have ht_eq : t₁ = t₂ := by
      have happ := congrArg necklaceNEquivOrderedMarkoff (necklaceN_eq_of_isomActCurve hd)
      rwa [necklaceNEquivOrderedMarkoff.apply_symm_apply,
        necklaceNEquivOrderedMarkoff.apply_symm_apply] at happ
    have hval := congrArg (Subtype.val : OrderedMarkoffTriple → ℤ × ℤ × ℤ) ht_eq
    rw [Prod.mk.injEq, Prod.mk.injEq] at hval
    exact ⟨hval.1, hval.2.1⟩

/-- Geometric Markoff uniqueness holds if and only if every real fiber of `necklaceTrace` on
`NecklaceNPrime` is a subsingleton. -/
theorem geometricMarkovUniqueness_iff_necklaceTrace_fiber :
    GeometricMarkovUniqueness ↔
      ∀ ℓ : ℝ, {ω : NecklaceNPrime | (necklaceTrace ω.1 : ℝ) = ℓ}.Subsingleton :=
  markovUniquenessConjecture_iff_geometric.symm.trans
    markovUniquenessConjecture_iff_necklaceTrace_fiber_subsingleton

/-! ## 3. Main Theorem -/

/-- Main theorem: Markoff's uniqueness conjecture is equivalent to injectivity of
`Phi : NecklaceN → ℤ`, and the image of `Phi` is precisely the set of Markoff numbers. -/
theorem main_theorem :
    (Markoff.MarkovUniquenessConjecture ↔ Function.Injective Phi) ∧
      Set.range Phi = Markoff.markovNumbers :=
  ⟨markovUniquenessConjecture_iff_geometric.trans geometricMarkovUniqueness_iff_injective_Phi,
    range_Phi_eq_markovNumbers⟩

/-! ## 4. Unconditional Non-Degenerate Concrete Witnesses -/

/-- Concrete unconditional witness for the Markoff number `5`, realized by the primitive necklace
`[2] ∈ NecklaceNPrime` with hyperbolic length `2 * arcosh (15 / 2)` and exact multiplicity `12`. -/
theorem witness_markov_five :
    ∃ ω : NecklaceNPrime,
      ω.1 = (([2] : List ℤ) : Cycle ℤ) ∧
      Phi ⟨ω.1, necklaceNPrime_subset_necklaceN ω.2⟩ = 5 ∧
      Markoff.IsMarkovNumber 5 ∧
      IsSimpleClosedGeodesic (curveOfNecklace ⟨ω.1, necklaceNPrime_subset_necklaceN ω.2⟩) ∧
      2 * Real.cosh
        (geodesicLength (curveOfNecklace ⟨ω.1, necklaceNPrime_subset_necklaceN ω.2⟩) / 2) = 15 ∧
      simpleLengthMultiplicity (2 * Real.arcosh (15 / 2)) = 12 := by
  refine ⟨⟨(([2] : List ℤ) : Cycle ℤ), two_mem_necklaceNPrime⟩, rfl, Phi_two,
    Markoff.mem_markovNumbers_iff.mp Markoff.five_mem_markovNumbers,
    isSimpleClosedGeodesic_curveOfNecklace _, ?_, ?_⟩
  · rw [two_mul_cosh_half_geodesicLength_curveOfNecklace, Phi_two]; norm_num
  · have hne0 : 2 * Real.arcosh ((15 : ℝ) / 2) ≠ 2 * Real.arcosh ((3 : ℝ) / 2) := fun h ↦ by
      have := two_mul_arcosh_inj (by norm_num) (by norm_num) h; norm_num at this
    have hne1 : 2 * Real.arcosh ((15 : ℝ) / 2) ≠ 2 * Real.arcosh (3 : ℝ) := fun h ↦ by
      have := two_mul_arcosh_inj (by norm_num) (by norm_num) h; norm_num at this
    rw [simpleLengthMultiplicity_of_ne_singular hne0 hne1]
    have hsing :
        {ω : NecklaceNPrime |
          2 * Real.arcosh (3 * (Phi ⟨ω.1, necklaceNPrime_subset_necklaceN ω.2⟩ : ℝ) / 2) =
            2 * Real.arcosh (15 / 2)} =
          {⟨(([2] : List ℤ) : Cycle ℤ), two_mem_necklaceNPrime⟩} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro h
        have h' : 2 * Real.arcosh (3 * (Phi ⟨ω.1, necklaceNPrime_subset_necklaceN ω.2⟩ : ℝ) / 2) =
            2 * Real.arcosh (3 * ((5 : ℤ) : ℝ) / 2) := by convert h using 2; norm_num
        have hPhi5 : Phi ⟨ω.1, necklaceNPrime_subset_necklaceN ω.2⟩ = 5 :=
          (arcosh_three_mul_Phi_eq_iff (by omega)).mp h'
        have hωN :
            (⟨ω.1, necklaceNPrime_subset_necklaceN ω.2⟩ : NecklaceN) =
              ⟨(([2] : List ℤ) : Cycle ℤ),
                necklaceNPrime_subset_necklaceN two_mem_necklaceNPrime⟩ :=
          necklaceN_eq_of_isMarkovUniqueAt (hPhi5.trans Phi_two.symm)
            (hPhi5.symm ▸ Markoff.isMarkovUniqueAt_of_le_five (c := 5) (by omega))
        exact Subtype.ext (congrArg (Subtype.val : NecklaceN → Cycle ℤ) hωN)
      · rintro rfl; rw [Phi_two]; norm_num
    rw [hsing, Set.ncard_singleton, mul_one]

/-- Concrete unconditional witness for the Markoff number `29`, realized by the primitive necklace
`[1, 2] ∈ NecklaceNPrime` with hyperbolic length `2 * arcosh (87 / 2)`. -/
theorem witness_markov_twentyNine :
    ∃ ω : NecklaceNPrime,
      ω.1 = (([1, 2] : List ℤ) : Cycle ℤ) ∧
      Phi ⟨ω.1, necklaceNPrime_subset_necklaceN ω.2⟩ = 29 ∧
      Markoff.IsMarkovNumber 29 ∧
      IsSimpleClosedGeodesic (curveOfNecklace ⟨ω.1, necklaceNPrime_subset_necklaceN ω.2⟩) ∧
      2 * Real.cosh
        (geodesicLength (curveOfNecklace ⟨ω.1, necklaceNPrime_subset_necklaceN ω.2⟩) / 2) = 87 := by
  refine ⟨⟨(([1, 2] : List ℤ) : Cycle ℤ), pair_one_two_mem_necklaceNPrime⟩, rfl, Phi_pair_one_two,
    Markoff.mem_markovNumbers_iff.mp Markoff.twentyNine_mem_markovNumbers,
    isSimpleClosedGeodesic_curveOfNecklace _, ?_⟩
  rw [two_mul_cosh_half_geodesicLength_curveOfNecklace, Phi_pair_one_two]; norm_num

end

end Papers.arxiv_2501_15550
