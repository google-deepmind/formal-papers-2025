module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Aliabad, A. Taherifar, "An extension
   of $F$-spaces and its applications", arXiv:2509.07830, https://arxiv.org/abs/2509.07830.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07830.AlgBackground
public import Papers.arxiv_2509_07830.TopBackground

import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.ContinuousMap.Units

/-!
# Algebraic Characterization of $WCF$-Spaces and Principally Wedded Rings

This module formalizes the ring-theoretic results of Section 4 (Lemma 4.2 through
Proposition 4.11) of A. R. Aliabad and A. Taherifar, *An extension of $F$-spaces and its
applications* (`arXiv:2509.07830`):

- **Lemma 4.2**: $C(X, \mathbb{R})$ is a McCoy ring
  (`isMcCoyRing_continuousMap`), equivalence of $W$-rings and $WSA$-rings in reduced commutative
  $f$-rings (`isWRing_iff_isWSARing_of_isFRing`), and characterizations of $WED$-spaces and
  extremally disconnected spaces via $C(X, \mathbb{R})$ (`isWSARing_continuousMap_iff_isWEDSpace`,
  `isUWRing_continuousMap_iff_extremallyDisconnected`, `isWRing_continuousMap_iff_isWEDSpace`),
- **Remark 4.3**: principal-ideal family characterizations and basic implications among $W$-,
  $UW$-, $PW$-, and $UPW$-rings (`IsUWRing.isUPWRing`, `IsWRing.isPWRing`, `IsUWRing.isWRing`,
  `IsUPWRing.isPWRing`),
- **Proposition 4.4**: preservation of $PW$- and $UPW$-rings under arbitrary
  direct products (`isPWRing_pi_iff`, `isUPWRing_pi_iff`),
- **Proposition 4.6**: characterizations of $W$- and $UW$-rings in direct products via
  product-ideal families (`isWRing_pi_iff_isIdealFamilyWRing`, `isIdealFamilyWRing_pi_iff`,
  `isUWRing_pi_iff_isIdealFamilyUWRing`, `isIdealFamilyUWRing_pi_iff`),
- **Lemma 4.7**: characterization of formally real rings via $n$-realness
  (`isFormallyReal_iff_forall_isNRealRing`) and minimal-prime hulls
  (`isFormallyReal_iff_isReduced_and_hullMin_sum_sq`),
- **Theorem 4.8**: annihilator-double-annihilator and $\mathrm{Min}(R)$
  separation characterizations of $W$- and $UW$-rings,
- **Proposition 4.9**: equivalences among reduced $UPW$-rings,
  $\mathrm{Ann}(a) + \mathrm{Ann}(b) = \mathrm{Ann}(ab)$, and reducedness plus disjoint closures
  of disjoint basic opens (`isUPWRing_iff_annihilator_mul`,
  `isUPWRing_iff_disjoint_basicOpen_disjoint_closure`, `isReduced_and_isUPWRing_tfae`,
  `annihilator_add_eq_annihilator_mul_iff_disjoint_basicOpen_disjoint_closure`), together with the
  counterexample in $\mathbb{Z}/4\mathbb{Z}$ (`exists_isUPWRing_not_isReduced`),
- **Corollary 4.10**: $C(X, \mathbb{R})$ is a $UPW$-ring iff $X$ is an $F$-space
  (`isUPWRing_continuousMap_iff_isFSpace`),
- **Proposition 4.11**: reduced $WSA$-rings with $s.a.c.$ are $PW$-rings (`IsWSARing.isPWRing`)
  alongside a counterexample without reducedness in $\mathbb{Z} \ltimes \mathbb{Z}/2\mathbb{Z}$
  (`exists_isWSARing_sac_not_isPWRing`), left $PP$-rings are $UPW$-rings
  (`isUPWRing_of_isLeftPP`), and commutative Baer and $IN$-rings are $UW$- and $UPW$-rings
  (`isINRing_of_isBaer`, `IsINRing.isUWRing`, `IsINRing.isUPWRing`, `isUWRing_of_isBaer`,
  `isUPWRing_of_isBaer`).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `AN_EXTENSION_OF_F-SP.new.tex`, Section 4 (Lemma 4.2 through
  Proposition 4.11).

## Formalization notes

- Proposition 4.9: the equivalence between $UPW$-rings and
  $\mathrm{Ann}(a) + \mathrm{Ann}(b) = \mathrm{Ann}(ab)$ requires $R$ to be reduced; in
  $\mathbb{Z}/4\mathbb{Z}$, $R$ is a $UPW$-ring with
  $\mathrm{Ann}(2) + \mathrm{Ann}(2) \ne \mathrm{Ann}(4)$ (`exists_isUPWRing_not_isReduced`), while
  (2), (3), and `IsReduced R ∧ IsUPWRing R` are equivalent (`isReduced_and_isUPWRing_tfae`).
- Proposition 4.11(1): $WSA$-rings with $s.a.c.$ need not be $PW$-rings without reducedness
  (`IsWSARing.isPWRing`; counterexample $\mathbb{Z} \ltimes \mathbb{Z}/2\mathbb{Z}$,
  `exists_isWSARing_sac_not_isPWRing`).
-/

public section

namespace Papers.arxiv_2509_07830

open Filter Set Topology
open scoped BoundedContinuousFunction Papers.arxiv_2509_07830

/-! ### 1. Basic Annihilator Helpers and Lemma 4.2 -/

section BasicHelpers

/-- $C(X, \mathbb{R})$ is semiprimitive for every topological space $X$. -/
instance isSemiprimitive_continuousMap {X : Type*} [TopologicalSpace X] :
    IsSemiprimitive C(X, ℝ) := by
  rw [isSemiprimitive_iff, eq_bot_iff]; intro f hf; rw [Ideal.mem_bot]; ext x
  simp only [ContinuousMap.zero_apply]
  let evx : C(X, ℝ) →+* ℝ := (ContinuousMap.evalAlgHom ℝ ℝ x).toRingHom
  have hmax : (RingHom.ker evx).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective evx fun r ↦ ⟨ContinuousMap.const X r, rfl⟩
  exact (Submodule.mem_sInf.mp hf) _ ⟨bot_le, hmax⟩

private lemma annihilator_span_singleton {R : Type*} [CommRing R] (a : R) :
    annihilator R (Ideal.span {a} : Set R) = elemAnnihilator R a := by
  ext r
  rw [mem_annihilator_iff, mem_elemAnnihilator_iff]
  simp only [SetLike.mem_coe, Ideal.mem_span_singleton]
  exact ⟨fun h ↦ h a ⟨1, (mul_one a).symm⟩,
    fun hra _ ⟨c, hc⟩ ↦ by rw [hc, ← mul_assoc, hra, zero_mul]⟩

private lemma span_singleton_inf_eq_bot_iff_mul_eq_zero {R : Type*} [CommRing R] [IsReduced R]
    (a b : R) : Ideal.span {a} ⊓ Ideal.span {b} = ⊥ ↔ a * b = 0 := by
  refine ⟨fun h ↦ ?_, fun hab ↦ eq_bot_iff.mpr fun z hz ↦ ?_⟩
  · have hmem : a * b ∈ Ideal.span {a} ⊓ Ideal.span {b} :=
      ⟨Ideal.mem_span_singleton.mpr ⟨b, rfl⟩, Ideal.mem_span_singleton.mpr ⟨a, mul_comm a b⟩⟩
    rwa [h, Ideal.mem_bot] at hmem
  · rw [Submodule.mem_inf, Ideal.mem_span_singleton, Ideal.mem_span_singleton] at hz
    obtain ⟨⟨c, rfl⟩, ⟨d, hcd⟩⟩ := hz; rw [Ideal.mem_bot]
    refine eq_zero_of_pow_eq_zero (n := 2) ?_
    calc (a * c) ^ 2 = (a * c) * (b * d) := by rw [sq, hcd]
      _ = (a * b) * (c * d) := by ring
      _ = 0 := by rw [hab, zero_mul]

private lemma regular_of_one_mem_minimalPrimeInter {R : Type*} [CommRing R] [IsReduced R] {c : R}
    (hc : (1 : R) ∈ Ideal.minimalPrimeInter c) : c ∈ nonZeroDivisors R :=
  mem_nonZeroDivisors_iff_right.mpr fun r hrc ↦ by
    simpa using Ideal.mem_minimalPrimeInter_iff_annihilator_le.mp hc r hrc

private lemma one_mem_minimalPrimeInter_of_regular {R : Type*} [CommRing R] [IsReduced R] {c : R}
    (hc : c ∈ nonZeroDivisors R) : (1 : R) ∈ Ideal.minimalPrimeInter c :=
  Ideal.mem_minimalPrimeInter_iff_annihilator_le.mpr fun r hrc ↦ by
    rw [mem_nonZeroDivisors_iff_right.mp hc r hrc, zero_mul]

private lemma elemAnnihilator_sq_add_sq_regular {R : Type*} [CommRing R] [Lattice R]
    [IsReduced R] [Ring.IsFRing R] {c d : R} (hcd : c + d ∈ nonZeroDivisors R) :
    c ^ 2 + d ^ 2 ∈ nonZeroDivisors R := by
  rw [mem_nonZeroDivisors_iff_right] at hcd ⊢; intro r hr
  have hr_ann := mem_elemAnnihilator_iff.mpr hr
  rw [elemAnnihilator_sq_add_sq, Submodule.mem_inf, mem_elemAnnihilator_iff,
    mem_elemAnnihilator_iff] at hr_ann
  exact hcd r (by rw [mul_add, hr_ann.1, hr_ann.2, add_zero])

/-- $C(X, \mathbb{R})$ is a McCoy ring (satisfies Property (A), `Ring.HasPropertyA`) for every
topological space $X$. -/
theorem isMcCoyRing_continuousMap (X : Type*) [TopologicalSpace X] :
    IsMcCoyRing C(X, ℝ) := by
  classical
  rw [isMcCoyRing_iff]; intro I ⟨s, hs⟩ hzd; subst hs
  let g : C(X, ℝ) := ∑ f ∈ s, f ^ 2
  have hg_mem : g ∈ Ideal.span (s : Set C(X, ℝ)) :=
    Submodule.sum_mem _ fun f hf ↦ by rw [sq]; exact Ideal.mul_mem_left _ f (Ideal.subset_span hf)
  obtain ⟨h, hh0, hhg⟩ := hzd hg_mem; intro hbot
  have hh_mem : h ∈ annihilator C(X, ℝ) (Ideal.span (s : Set C(X, ℝ)) : Set C(X, ℝ)) := by
    rw [mem_annihilator_iff]; intro u hu
    refine Submodule.span_induction (fun f hf ↦ ?_) (mul_zero h)
      (fun _ _ _ _ ih₁ ih₂ ↦ by rw [mul_add, ih₁, ih₂, add_zero])
      (fun _ _ _ ih ↦ by rw [smul_eq_mul, mul_left_comm, ih, mul_zero]) hu
    ext x; simp only [ContinuousMap.mul_apply, ContinuousMap.zero_apply]
    by_cases hhx : h x = 0
    · rw [hhx, zero_mul]
    · have h0 := congrArg (fun φ : C(X, ℝ) ↦ φ x) hhg
      simp only [ContinuousMap.mul_apply, ContinuousMap.zero_apply] at h0
      have hsq0 : (f x) ^ 2 = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun φ _ ↦ sq_nonneg (φ x)).mp
        (by simpa [g] using (mul_eq_zero.mp h0).resolve_right hhx) f hf
      rw [sq_eq_zero_iff.mp hsq0, mul_zero]
  rw [hbot, Ideal.mem_bot] at hh_mem; exact hh0 hh_mem

private lemma continuousMap_regular_iff_interior_zeroSet_empty {X : Type*} [TopologicalSpace X]
    [CompletelyRegularSpace X] (r : C(X, ℝ)) :
    r ∈ nonZeroDivisors C(X, ℝ) ↔ interior r.zeroSet = ∅ := by
  refine ⟨fun hr ↦ Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_, fun hint ↦ ?_⟩
  · obtain ⟨φ, _, hφx, _, hφout⟩ :=
      ContinuousMap.exists_mem_eq_one_cozeroSet_subset (X := X) isOpen_interior hx
    have hφr : φ * r = 0 := by
      ext y; simp only [ContinuousMap.mul_apply, ContinuousMap.zero_apply]
      by_cases hy : y ∈ interior r.zeroSet
      · rw [show r y = 0 from interior_subset hy, mul_zero]
      · rw [hφout y hy, zero_mul]
    have h10 := congrArg (fun ψ : C(X, ℝ) ↦ ψ x) ((mem_nonZeroDivisors_iff_right.mp hr) φ hφr)
    simp only [hφx, ContinuousMap.zero_apply] at h10; exact one_ne_zero h10
  · rw [mem_nonZeroDivisors_iff_right]; intro φ hφr; ext x
    simp only [ContinuousMap.zero_apply]; by_contra hφx
    have hsub : (φ.zeroSet)ᶜ ⊆ r.zeroSet := fun y hy ↦ by
      have h0 := congrArg (fun ψ : C(X, ℝ) ↦ ψ y) hφr
      simp only [ContinuousMap.mul_apply, ContinuousMap.zero_apply] at h0
      exact (mul_eq_zero.mp h0).resolve_left hy
    have hx_int := interior_maximal hsub φ.isClosed_zeroSet.isOpen_compl hφx; rwa [hint] at hx_int

private lemma disjoint_interior_zeroSet_of_add_regular {X : Type*} [TopologicalSpace X]
    [CompletelyRegularSpace X] {f₁ f₂ : C(X, ℝ)} (hreg : f₁ + f₂ ∈ nonZeroDivisors C(X, ℝ)) :
    Disjoint (interior f₁.zeroSet) (interior f₂.zeroSet) := by
  rw [Set.disjoint_left]; intro x hx1 hx2
  have hsub : interior f₁.zeroSet ∩ interior f₂.zeroSet ⊆ (f₁ + f₂).zeroSet := fun y hy ↦ by
    simp only [ContinuousMap.mem_zeroSet_iff, ContinuousMap.add_apply]
    rw [show f₁ y = 0 from interior_subset hy.1, show f₂ y = 0 from interior_subset hy.2, add_zero]
  have hx_int := interior_maximal hsub (isOpen_interior.inter isOpen_interior) ⟨hx1, hx2⟩
  rwa [(continuousMap_regular_iff_interior_zeroSet_empty (f₁ + f₂)).mp hreg] at hx_int

private lemma sq_add_sq_regular_of_disjoint_interior_zeroSet {X : Type*} [TopologicalSpace X]
    [CompletelyRegularSpace X] {f₁ f₂ : C(X, ℝ)}
    (hdisj : Disjoint (interior f₁.zeroSet) (interior f₂.zeroSet)) :
    f₁ ^ 2 + f₂ ^ 2 ∈ nonZeroDivisors C(X, ℝ) := by
  rw [continuousMap_regular_iff_interior_zeroSet_empty, Set.eq_empty_iff_forall_notMem]; intro x hx
  have hsub : ∀ {g₁ g₂ : C(X, ℝ)}, interior (g₁ ^ 2 + g₂ ^ 2).zeroSet ⊆ g₁.zeroSet :=
    fun {g₁ g₂} y hy ↦ by
      have h0 : (g₁ y) ^ 2 + (g₂ y) ^ 2 = 0 := interior_subset hy
      exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (g₁ y), sq_nonneg (g₂ y)])
  exact Set.disjoint_left.mp hdisj (interior_maximal hsub isOpen_interior hx)
    (interior_maximal (by simpa [add_comm] using hsub (g₁ := f₂) (g₂ := f₁)) isOpen_interior hx)

private lemma continuousMap_isClopen_indicator {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsClopen K) [DecidablePred (· ∈ K)] :
    Continuous (fun x : X ↦ if x ∈ K then (0 : ℝ) else 1) := by
  rw [continuous_iff_isClosed]; intro s _
  by_cases h0 : (0 : ℝ) ∈ s <;> by_cases h1 : (1 : ℝ) ∈ s
  · convert isClosed_univ; ext x; simp only [Set.mem_preimage, Set.mem_univ]
    split_ifs <;> simp [h0, h1]
  · convert hK.isClosed; ext x; simp only [Set.mem_preimage]
    split_ifs with hx <;> simp [hx, h0, h1]
  · convert hK.isOpen.isClosed_compl; ext x; simp only [Set.mem_preimage, Set.mem_compl_iff]
    split_ifs with hx <;> simp [hx, h0, h1]
  · convert isClosed_empty; ext x; simp only [Set.mem_preimage, Set.mem_empty_iff_false]
    split_ifs <;> simp [h0, h1]

private def vanishOutsideIdeal {X : Type*} [TopologicalSpace X] (U : Set X) : Ideal C(X, ℝ) where
  carrier := {f : C(X, ℝ) | Uᶜ ⊆ f.zeroSet}
  add_mem' hf hg x hx := by
    simp only [ContinuousMap.mem_zeroSet_iff, ContinuousMap.add_apply] at hf hg ⊢
    rw [hf hx, hg hx, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' _ {f} hf x hx := by
    simp only [ContinuousMap.mem_zeroSet_iff, ContinuousMap.mul_apply, smul_eq_mul] at hf ⊢
    rw [show f x = 0 from hf hx, mul_zero]

private lemma vanishOutsideIdeal_inf_eq_bot {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hUV : Disjoint U V) : vanishOutsideIdeal U ⊓ vanishOutsideIdeal V = ⊥ := by
  rw [eq_bot_iff]; intro f hf; rw [Ideal.mem_bot]; ext x; simp only [ContinuousMap.zero_apply]
  by_cases hxU : x ∈ U
  · exact hf.2 (Set.disjoint_left.mp hUV hxU)
  · exact hf.1 hxU

private lemma subset_zeroSet_of_mem_annihilator_vanishOutside {X : Type*} [TopologicalSpace X]
    [CompletelyRegularSpace X] {U : Set X} (hUo : IsOpen U) {f : C(X, ℝ)}
    (hf : f ∈ annihilator C(X, ℝ) (vanishOutsideIdeal U : Set C(X, ℝ))) : U ⊆ f.zeroSet := by
  intro x hxU
  obtain ⟨φ, _, hφx, _, hφout⟩ := ContinuousMap.exists_mem_eq_one_cozeroSet_subset (X := X) hUo hxU
  have h0 := congrArg (fun ψ : C(X, ℝ) ↦ ψ x) ((mem_annihilator_iff.mp hf) φ fun y hy ↦ hφout y hy)
  simp only [ContinuousMap.mul_apply, hφx, mul_one, ContinuousMap.zero_apply] at h0; exact h0

private def idealCozeroUnion {X : Type*} [TopologicalSpace X] (I : Ideal C(X, ℝ)) : Set X :=
  ⋃ f ∈ I, (f.zeroSet)ᶜ

private lemma disjoint_idealCozeroUnion {X : Type*} [TopologicalSpace X] {I J : Ideal C(X, ℝ)}
    (hIJ : I ⊓ J = ⊥) : Disjoint (idealCozeroUnion I) (idealCozeroUnion J) := by
  rw [Set.disjoint_left]; intro x hxI hxJ; rw [idealCozeroUnion, Set.mem_iUnion₂] at hxI hxJ
  obtain ⟨f, hfI, hfx⟩ := hxI; obtain ⟨g, hgJ, hgx⟩ := hxJ
  have hfg : f * g ∈ I ⊓ J := ⟨I.mul_mem_right g hfI, J.mul_mem_left f hgJ⟩
  rw [hIJ, Ideal.mem_bot] at hfg; have h0 := congrArg (fun ψ : C(X, ℝ) ↦ ψ x) hfg
  simp only [ContinuousMap.mul_apply, ContinuousMap.zero_apply, mul_eq_zero] at h0
  exact h0.elim hfx hgx

private lemma mem_annihilator_of_idealCozeroUnion_subset {X : Type*} [TopologicalSpace X]
    {I : Ideal C(X, ℝ)} {f₁ : C(X, ℝ)} (hsub : idealCozeroUnion I ⊆ f₁.zeroSet) :
    f₁ ∈ annihilator C(X, ℝ) (I : Set C(X, ℝ)) := by
  rw [mem_annihilator_iff]; intro f hfI; ext x
  simp only [ContinuousMap.mul_apply, ContinuousMap.zero_apply]
  by_cases hfx : f x = 0
  · rw [hfx, mul_zero]
  · rw [show f₁ x = 0 from hsub (Set.mem_iUnion₂.mpr ⟨f, hfI, hfx⟩), zero_mul]

end BasicHelpers

section Lemma4_2

/-- **Lemma 4.2(1) (part 1)**: In any reduced commutative $f$-ring $R$ (in
particular, in any reduced McCoy commutative $f$-ring), $R$ is a $W$-ring if and only if $R$ is a
$WSA$-ring. -/
theorem isWRing_iff_isWSARing_of_isFRing {R : Type*} [CommRing R] [Lattice R]
    [IsReduced R] [Ring.IsFRing R] : IsWRing R ↔ IsWSARing R := by
  refine ⟨fun hW ↦ ⟨fun I J hIJ ↦ ?_⟩, fun hWSA ↦ ⟨fun I J hIJ ↦ ?_⟩⟩
  · obtain ⟨r, hr_mem, hr_reg⟩ := hW.exists_regular_add_annihilator hIJ
    exact Ideal.eq_top_of_isUnit_mem _
      ((Ideal.isZZeroIdeal_iff_minimalPrimeInter_le.mp (zZeroClosure_isZZeroIdeal _)) r
        (le_zZeroClosure _ hr_mem) (one_mem_minimalPrimeInter_of_regular hr_reg)) isUnit_one
  · let K : Ideal R := annihilator R (I : Set R) ⊔ annihilator R (J : Set R)
    let L : Ideal R := {
      carrier := {x : R | ∃ a ∈ K, x ∈ Ideal.minimalPrimeInter a}
      add_mem' := by
        rintro x y ⟨a, haK, hx⟩ ⟨b, hbK, hy⟩
        refine ⟨a ^ 2 + b ^ 2, K.add_mem (by rw [sq]; exact K.mul_mem_left a haK)
          (by rw [sq]; exact K.mul_mem_left b hbK), ?_⟩
        rw [Ideal.mem_minimalPrimeInter_iff] at hx hy ⊢; intro P hP habP
        obtain ⟨haP, hbP⟩ := (sq_add_sq_mem_minimalPrime_iff hP a b).mp habP
        exact P.add_mem (hx hP haP) (hy hP hbP)
      zero_mem' := ⟨0, K.zero_mem, Ideal.mem_minimalPrimeInter_self 0⟩
      smul_mem' := fun c {x} ⟨a, haK, hx⟩ ↦ ⟨a, haK, (Ideal.minimalPrimeInter a).mul_mem_left c hx⟩
    }
    have hLz : L.IsZZeroIdeal := by
      rw [Ideal.isZZeroIdeal_iff_minimalPrimeInter_le]; rintro x ⟨a, haK, hx⟩ y hy
      exact ⟨a, haK, (Ideal.isZZeroIdeal_iff_minimalPrimeInter_le.mp
        (Ideal.minimalPrimeInter_isZZeroIdeal a) x hx) hy⟩
    have h1 : (1 : R) ∈ zZeroClosure R K := by
      rw [hWSA.zZeroClosure_add_annihilator_eq_top hIJ]; exact Submodule.mem_top
    obtain ⟨c, hcK, hc1⟩ := zZeroClosure_le_of_isZZeroIdeal hLz
      (fun a haK ↦ ⟨a, haK, Ideal.mem_minimalPrimeInter_self a⟩) h1
    exact ⟨c, hcK, regular_of_one_mem_minimalPrimeInter hc1⟩

/-- **Lemma 4.2(4) (part 4)**: For a Tychonoff space $X$, $C(X, \mathbb{R})$ is a
$W$-ring if and only if $X$ is a $WED$-space. -/
theorem isWRing_continuousMap_iff_isWEDSpace {X : Type*} [TopologicalSpace X] [T35Space X] :
    IsWRing C(X, ℝ) ↔ IsWEDSpace X := by
  refine ⟨fun hW ↦ ⟨fun U V hUo hVo hUV ↦ ?_⟩, fun hWED ↦ ⟨fun I J hIJ ↦ ?_⟩⟩
  · obtain ⟨r, hr_mem, hr_reg⟩ :=
      hW.exists_regular_add_annihilator (vanishOutsideIdeal_inf_eq_bot hUV)
    rw [Submodule.mem_sup] at hr_mem; obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := hr_mem
    exact areSetSeparated_iff.mpr ⟨interior f₁.zeroSet,
      mem_zZeroSets_iff.mpr (isZZeroSet_iff.mpr ⟨f₁, rfl⟩),
      interior f₂.zeroSet, mem_zZeroSets_iff.mpr (isZZeroSet_iff.mpr ⟨f₂, rfl⟩),
      disjoint_interior_zeroSet_of_add_regular hr_reg,
      interior_maximal (subset_zeroSet_of_mem_annihilator_vanishOutside hUo hf₁) hUo,
      interior_maximal (subset_zeroSet_of_mem_annihilator_vanishOutside hVo hf₂) hVo⟩
  · obtain ⟨Z₁, hZ₁, Z₂, hZ₂, hZdisj, hUZ₁, hVZ₂⟩ := areSetSeparated_iff.mp (hWED.separated_open
      (isOpen_biUnion fun f _ ↦ f.isClosed_zeroSet.isOpen_compl)
      (isOpen_biUnion fun f _ ↦ f.isClosed_zeroSet.isOpen_compl) (disjoint_idealCozeroUnion hIJ))
    obtain ⟨f₁, rfl⟩ := isZZeroSet_iff.mp (mem_zZeroSets_iff.mp hZ₁)
    obtain ⟨f₂, rfl⟩ := isZZeroSet_iff.mp (mem_zZeroSets_iff.mp hZ₂)
    refine ⟨f₁ ^ 2 + f₂ ^ 2, Submodule.add_mem_sup ?_ ?_,
      sq_add_sq_regular_of_disjoint_interior_zeroSet hZdisj⟩
    · rw [sq]; exact Ideal.mul_mem_left _ f₁
        (mem_annihilator_of_idealCozeroUnion_subset (hUZ₁.trans interior_subset))
    · rw [sq]; exact Ideal.mul_mem_left _ f₂
        (mem_annihilator_of_idealCozeroUnion_subset (hVZ₂.trans interior_subset))

/-- **Lemma 4.2(2) (part 2)**: For a Tychonoff space $X$, $C(X, \mathbb{R})$ is a
$WSA$-ring if and only if $X$ is a $WED$-space. -/
theorem isWSARing_continuousMap_iff_isWEDSpace {X : Type*} [TopologicalSpace X] [T35Space X] :
    IsWSARing C(X, ℝ) ↔ IsWEDSpace X :=
  isWRing_iff_isWSARing_of_isFRing.symm.trans isWRing_continuousMap_iff_isWEDSpace

/-- **Lemma 4.2(3) (part 3)**: For a Tychonoff space $X$, $C(X, \mathbb{R})$ is a
$UW$-ring if and only if $X$ is extremally disconnected. -/
theorem isUWRing_continuousMap_iff_extremallyDisconnected {X : Type*} [TopologicalSpace X]
    [T35Space X] : IsUWRing C(X, ℝ) ↔ ExtremallyDisconnected X := by
  classical
  refine ⟨fun hUW ↦ ⟨fun U hUo ↦ ?_⟩, fun hED ↦ ⟨fun I J hIJ ↦ ?_⟩⟩
  · obtain ⟨u, hu_mem, hu_unit⟩ := hUW.exists_isUnit_add_annihilator
      (vanishOutsideIdeal_inf_eq_bot (Disjoint.mono_left subset_closure disjoint_compl_right))
    rw [Submodule.mem_sup] at hu_mem; obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := hu_mem
    have hu_ne := (ContinuousMap.isUnit_iff_forall_ne_zero _).mp hu_unit
    have hU_sub := subset_zeroSet_of_mem_annihilator_vanishOutside hUo hf₁
    have hV_sub := subset_zeroSet_of_mem_annihilator_vanishOutside isClosed_closure.isOpen_compl hf₂
    have hcl_eq : closure U = (f₂.zeroSet)ᶜ := by
      ext x; simp only [Set.mem_compl_iff, ContinuousMap.mem_zeroSet_iff]
      refine ⟨fun hx_cl hf2x ↦ ?_, fun hf2x ↦ by_contra fun hx_cl ↦ hf2x (hV_sub hx_cl)⟩
      have hf1x : f₁ x = 0 := f₁.isClosed_zeroSet.closure_subset_iff.mpr hU_sub hx_cl
      exact hu_ne x (by simp [hf1x, hf2x])
    rw [hcl_eq]; exact f₂.isClosed_zeroSet.isOpen_compl
  · let U := idealCozeroUnion I
    have hUo : IsOpen U := isOpen_biUnion fun f _ ↦ f.isClosed_zeroSet.isOpen_compl
    have hJo : IsOpen (idealCozeroUnion J) :=
      isOpen_biUnion fun f _ ↦ f.isClosed_zeroSet.isOpen_compl
    have hK : IsClopen (closure U) := ⟨isClosed_closure, hED.open_closure U hUo⟩
    have hKV : Disjoint (closure U) (idealCozeroUnion J) :=
      (disjoint_idealCozeroUnion hIJ).closure_left hJo
    let e : C(X, ℝ) :=
      ⟨fun x ↦ if x ∈ closure U then 0 else 1, continuousMap_isClopen_indicator hK⟩
    refine ⟨e + (1 - e), Submodule.add_mem_sup
      (mem_annihilator_iff.mpr fun f hfI ↦ by
        ext x
        simp only [e, ContinuousMap.mul_apply, ContinuousMap.coe_mk, ContinuousMap.zero_apply]
        by_cases hfx : f x = 0
        · rw [hfx, mul_zero]
        · have hxU : x ∈ closure U := subset_closure (Set.mem_iUnion₂.mpr ⟨f, hfI, hfx⟩)
          rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hxU), zero_mul])
      (mem_annihilator_iff.mpr fun g hgJ ↦ by
        ext x; simp only [e, ContinuousMap.mul_apply, ContinuousMap.sub_apply,
          ContinuousMap.one_apply, ContinuousMap.coe_mk, ContinuousMap.zero_apply]
        by_cases hgx : g x = 0
        · rw [hgx, mul_zero]
        · have hxJ : x ∈ idealCozeroUnion J := Set.mem_iUnion₂.mpr ⟨g, hgJ, hgx⟩
          rw [ite_eq_right_iff.mpr fun hmem ↦ False.elim (Set.disjoint_left.mp hKV hmem hxJ),
            sub_self, zero_mul]),
      (add_sub_cancel e 1).symm ▸ isUnit_one⟩

end Lemma4_2

/-! ### 2. Remark 4.3, Proposition 4.4, and Proposition 4.6 -/

section Remark4_3AndProducts

/-- **Remark 4.3 (1)**: For the family $\mathcal{D}$ of all principal ideals of $R$, $R$ is a
$\mathcal{D}$-$W$-ring if and only if $R$ is a $PW$-ring. -/
theorem isIdealFamilyWRing_principal_iff_isPWRing {R : Type*} [CommRing R] :
    IsIdealFamilyWRing {I : Ideal R | ∃ a : R, I = Ideal.span {a}} ↔ IsPWRing R := by
  rw [isIdealFamilyWRing_def]
  refine ⟨fun h ↦ ⟨fun a b hab ↦ ?_⟩, fun hPW I J ⟨a, ha⟩ ⟨b, hb⟩ hab ↦ ?_⟩
  · obtain ⟨r, hr_mem, hr_reg⟩ := h ⟨a, rfl⟩ ⟨b, rfl⟩ hab
    rw [annihilator_span_singleton, annihilator_span_singleton] at hr_mem; exact ⟨r, hr_mem, hr_reg⟩
  · subst ha hb; rw [annihilator_span_singleton, annihilator_span_singleton]
    exact hPW.exists_regular_add_elemAnnihilator hab

/-- **Remark 4.3 (2)**: For the family $\mathcal{D}$ of all principal ideals of $R$, $R$ is a
$\mathcal{D}$-$UW$-ring if and only if $R$ is a $UPW$-ring. -/
theorem isIdealFamilyUWRing_principal_iff_isUPWRing {R : Type*} [CommRing R] :
    IsIdealFamilyUWRing {I : Ideal R | ∃ a : R, I = Ideal.span {a}} ↔ IsUPWRing R := by
  rw [isIdealFamilyUWRing_def]
  refine ⟨fun h ↦ ⟨fun a b hab ↦ ?_⟩, fun hUPW I J ⟨a, ha⟩ ⟨b, hb⟩ hab ↦ ?_⟩
  · obtain ⟨u, hu_mem, hu_unit⟩ := h ⟨a, rfl⟩ ⟨b, rfl⟩ hab
    rw [annihilator_span_singleton, annihilator_span_singleton] at hu_mem
    exact ⟨u, hu_mem, hu_unit⟩
  · subst ha hb; rw [annihilator_span_singleton, annihilator_span_singleton]
    exact hUPW.exists_isUnit_add_elemAnnihilator hab

/-- **Remark 4.3 (3a)**: Every $W$-ring is a $PW$-ring. -/
theorem IsWRing.isPWRing {R : Type*} [CommRing R] (hW : IsWRing R) : IsPWRing R := by
  refine ⟨fun a b hab ↦ ?_⟩
  obtain ⟨r, hr_mem, hr_reg⟩ := hW.exists_regular_add_annihilator hab
  rw [annihilator_span_singleton, annihilator_span_singleton] at hr_mem; exact ⟨r, hr_mem, hr_reg⟩

/-- **Remark 4.3 (3b)**: Every $UW$-ring is a $W$-ring. -/
theorem IsUWRing.isWRing {R : Type*} [CommRing R] (hUW : IsUWRing R) : IsWRing R := by
  refine ⟨fun I J hIJ ↦ ?_⟩
  obtain ⟨u, hu_mem, hu_unit⟩ := hUW.exists_isUnit_add_annihilator hIJ
  exact ⟨u, hu_mem, hu_unit.mem_nonZeroDivisors⟩

/-- **Remark 4.3 (3c)**: Every $UPW$-ring is a $PW$-ring. -/
theorem IsUPWRing.isPWRing {R : Type*} [CommRing R] (hUPW : IsUPWRing R) : IsPWRing R := by
  refine ⟨fun a b hab ↦ ?_⟩
  obtain ⟨u, hu_mem, hu_unit⟩ := hUPW.exists_isUnit_add_elemAnnihilator hab
  exact ⟨u, hu_mem, hu_unit.mem_nonZeroDivisors⟩

/-- **Remark 4.3 (3d)**: Every $UW$-ring is a $UPW$-ring. -/
theorem IsUWRing.isUPWRing {R : Type*} [CommRing R] (hUW : IsUWRing R) : IsUPWRing R := by
  refine ⟨fun a b hab ↦ ?_⟩
  obtain ⟨u, hu_mem, hu_unit⟩ := hUW.exists_isUnit_add_annihilator hab
  rw [annihilator_span_singleton, annihilator_span_singleton] at hu_mem
  exact ⟨u, hu_mem, hu_unit⟩

private lemma pi_span_comp_inf_eq_bot {Λ : Type*} {R : Λ → Type*} [∀ i, CommRing (R i)]
    {x y : ∀ i, R i} (hxy : Ideal.span {x} ⊓ Ideal.span {y} = ⊥) (i : Λ) :
    Ideal.span {x i} ⊓ Ideal.span {y i} = ⊥ := by
  classical
  rw [eq_bot_iff]; intro z hz
  rw [Submodule.mem_inf, Ideal.mem_span_singleton, Ideal.mem_span_singleton] at hz
  obtain ⟨⟨c, rfl⟩, ⟨d, hcd⟩⟩ := hz
  have hsingle : Pi.single i (x i * c) ∈ Ideal.span {x} ⊓ Ideal.span {y} :=
    ⟨Ideal.mem_span_singleton.mpr ⟨Pi.single i c, by
      ext j; by_cases hji : j = i
      · subst hji; simp
      · simp [hji]⟩,
      Ideal.mem_span_singleton.mpr ⟨Pi.single i d, by
        ext j; by_cases hji : j = i
        · subst hji; simp [hcd]
        · simp [hji]⟩⟩
  rw [hxy, Ideal.mem_bot] at hsingle; simpa using congrFun hsingle i

private lemma pi_span_single_inf_eq_bot {Λ : Type*} [DecidableEq Λ] {R : Λ → Type*}
    [∀ i, CommRing (R i)] {γ : Λ} {a b : R γ} (hab : Ideal.span {a} ⊓ Ideal.span {b} = ⊥) :
    Ideal.span {Pi.single (M := R) γ a} ⊓ Ideal.span {Pi.single (M := R) γ b} = ⊥ := by
  rw [eq_bot_iff]; intro z hz
  rw [Submodule.mem_inf, Ideal.mem_span_singleton, Ideal.mem_span_singleton] at hz
  obtain ⟨⟨c, rfl⟩, ⟨d, hcd⟩⟩ := hz; rw [Ideal.mem_bot]; ext i
  by_cases hi : i = γ
  · subst hi; have hγ : a * c i ∈ Ideal.span {a} ⊓ Ideal.span {b} :=
      ⟨Ideal.mem_span_singleton.mpr ⟨c i, rfl⟩,
        Ideal.mem_span_singleton.mpr ⟨d i, by simpa using congrFun hcd i⟩⟩
    rw [hab, Ideal.mem_bot] at hγ; simpa using hγ
  · simp [hi]

private lemma pi_elemAnnihilator_pred_iff {Λ : Type*} {R : Λ → Type*} [∀ i, CommRing (R i)]
    (P_pi : (∀ i, R i) → Prop) (P_comp : ∀ i, R i → Prop)
    (hP : ∀ x : ∀ i, R i, P_pi x ↔ ∀ i, P_comp i (x i)) :
    (∀ i, ∀ ⦃a b : R i⦄, Ideal.span {a} ⊓ Ideal.span {b} = ⊥ →
      ∃ r ∈ elemAnnihilator (R i) a ⊔ elemAnnihilator (R i) b, P_comp i r) ↔
    (∀ ⦃x y : ∀ i, R i⦄, Ideal.span {x} ⊓ Ideal.span {y} = ⊥ →
      ∃ r ∈ elemAnnihilator (∀ i, R i) x ⊔ elemAnnihilator (∀ i, R i) y, P_pi r) := by
  classical
  refine ⟨fun hall x y hxy ↦ ?_, fun hpi γ a b hab ↦ ?_⟩
  · have hex : ∀ i : Λ, ∃ u v : R i, u ∈ elemAnnihilator (R i) (x i) ∧
        v ∈ elemAnnihilator (R i) (y i) ∧ P_comp i (u + v) := fun i ↦ by
      obtain ⟨r, hr_mem, hrP⟩ := hall i (pi_span_comp_inf_eq_bot hxy i)
      rw [Submodule.mem_sup] at hr_mem; obtain ⟨u, hu, v, hv, rfl⟩ := hr_mem
      exact ⟨u, v, hu, hv, hrP⟩
    refine ⟨(fun i ↦ Classical.choose (hex i)) +
      (fun i ↦ Classical.choose (Classical.choose_spec (hex i))),
      Submodule.add_mem_sup
        (mem_elemAnnihilator_iff.mpr (funext fun i ↦
          mem_elemAnnihilator_iff.mp (Classical.choose_spec (Classical.choose_spec (hex i))).1))
        (mem_elemAnnihilator_iff.mpr (funext fun i ↦
          mem_elemAnnihilator_iff.mp (Classical.choose_spec (Classical.choose_spec (hex i))).2.1)),
      (hP _).mpr fun i ↦ (Classical.choose_spec (Classical.choose_spec (hex i))).2.2⟩
  · obtain ⟨r, hr_mem, hrP⟩ := hpi (pi_span_single_inf_eq_bot hab)
    rw [Submodule.mem_sup] at hr_mem; obtain ⟨u, hu, v, hv, rfl⟩ := hr_mem
    have huγ : u γ ∈ elemAnnihilator (R γ) a := by
      rw [mem_elemAnnihilator_iff] at hu ⊢; simpa using congrFun hu γ
    have hvγ : v γ ∈ elemAnnihilator (R γ) b := by
      rw [mem_elemAnnihilator_iff] at hv ⊢; simpa using congrFun hv γ
    exact ⟨(u + v) γ, Submodule.add_mem_sup huγ hvγ, (hP _).mp hrP γ⟩

/-- **Proposition 4.4(1)**: A direct product $\prod_{\lambda \in \Lambda} R_\lambda$
is a $PW$-ring if and only if each factor $R_\lambda$ is a $PW$-ring. -/
theorem isPWRing_pi_iff {Λ : Type*} {R : Λ → Type*} [∀ i, CommRing (R i)] :
    (∀ i, IsPWRing (R i)) ↔ IsPWRing (∀ i, R i) := by
  simp only [isPWRing_iff]
  exact pi_elemAnnihilator_pred_iff (· ∈ nonZeroDivisors _) (fun i x ↦ x ∈ nonZeroDivisors (R i))
    mem_nonZeroDivisors_pi_iff

/-- **Proposition 4.4(2)**: A direct product $\prod_{\lambda \in \Lambda} R_\lambda$
is a $UPW$-ring if and only if each factor $R_\lambda$ is a $UPW$-ring. -/
theorem isUPWRing_pi_iff {Λ : Type*} {R : Λ → Type*} [∀ i, CommRing (R i)] :
    (∀ i, IsUPWRing (R i)) ↔ IsUPWRing (∀ i, R i) := by
  simp only [isUPWRing_iff]
  exact pi_elemAnnihilator_pred_iff IsUnit (fun _ ↦ IsUnit) isUnit_pi_iff

private def singleIdeal {Λ : Type*} {R : Λ → Type*} [∀ i, CommRing (R i)]
    (γ : Λ) (I : Ideal (R γ)) : Ideal (∀ i, R i) where
  carrier := {x : ∀ i, R i | x γ ∈ I ∧ ∀ i, i ≠ γ → x i = 0}
  add_mem' hx hy := ⟨I.add_mem hx.1 hy.1, fun i hi ↦ by simp [hx.2 i hi, hy.2 i hi]⟩
  zero_mem' := ⟨I.zero_mem, fun _ _ ↦ rfl⟩
  smul_mem' c {x} hx := ⟨I.mul_mem_left (c γ) hx.1, fun i hi ↦ by simp [hx.2 i hi]⟩

private lemma singleIdeal_mem_piFamily {Λ : Type*} {R : Λ → Type*}
    [∀ i, CommRing (R i)] (γ : Λ) (I : Ideal (R γ)) :
    singleIdeal γ I ∈ {K : Ideal (∀ i, R i) | ∃ J : ∀ i, Ideal (R i), K = Ideal.pi J} := by
  classical
  refine ⟨fun i ↦ if h : i = γ then h ▸ I else ⊥, ?_⟩
  ext x; simp only [Ideal.mem_pi]
  change (x γ ∈ I ∧ ∀ i, i ≠ γ → x i = 0) ↔ ∀ i, x i ∈ if h : i = γ then h ▸ I else ⊥
  refine ⟨fun ⟨hγ, hother⟩ i ↦ ?_, fun hall ↦ ⟨by simpa using hall γ, fun i hi ↦ ?_⟩⟩
  · by_cases hi : i = γ
    · subst hi; simpa using hγ
    · simp [hi, hother i hi]
  · simpa [hi] using hall i

private lemma singleIdeal_inf_eq_bot {Λ : Type*} {R : Λ → Type*}
    [∀ i, CommRing (R i)] {γ : Λ} {Iγ Jγ : Ideal (R γ)} (hIJγ : Iγ ⊓ Jγ = ⊥) :
    singleIdeal γ Iγ ⊓ singleIdeal γ Jγ = ⊥ := by
  rw [eq_bot_iff]; intro x hx; rw [Ideal.mem_bot]; ext i
  by_cases hi : i = γ
  · subst hi; have hmem : x i ∈ Iγ ⊓ Jγ := ⟨hx.1.1, hx.2.1⟩; rw [hIJγ, Ideal.mem_bot] at hmem
    exact hmem
  · exact hx.1.2 i hi

private def projIdeal {Λ : Type*} {R : Λ → Type*} [∀ i, CommRing (R i)]
    (I : Ideal (∀ i, R i)) (i : Λ) : Ideal (R i) :=
  I.map (Pi.evalRingHom R i)

private lemma projIdeal_inf_eq_bot {Λ : Type*} {R : Λ → Type*} [∀ i, CommRing (R i)]
    {I J : Ideal (∀ i, R i)} (hIJ : I ⊓ J = ⊥) (i : Λ) :
    projIdeal I i ⊓ projIdeal J i = ⊥ := by
  classical
  rw [eq_bot_iff]; intro a ⟨haI, haJ⟩
  rw [SetLike.mem_coe, projIdeal,
    Ideal.mem_map_iff_of_surjective _ (Function.surjective_eval i)] at haI haJ
  obtain ⟨x, hxI, hxi⟩ := haI; obtain ⟨y, hyJ, hyi⟩ := haJ
  have heq : Pi.single (M := R) i 1 * x = Pi.single (M := R) i 1 * y := by
    ext j; by_cases hji : j = i
    · subst hji; simp only [Pi.mul_apply, Pi.single_eq_same, one_mul]; exact hxi.trans hyi.symm
    · simp [hji]
  have hmem : Pi.single (M := R) i 1 * x ∈ I ⊓ J :=
    ⟨I.mul_mem_left _ hxI, heq ▸ J.mul_mem_left _ hyJ⟩
  rw [hIJ, Ideal.mem_bot] at hmem; have h0 := congrFun hmem i
  simp only [Pi.mul_apply, Pi.single_eq_same, one_mul, Pi.zero_apply] at h0; exact hxi ▸ h0

private lemma pi_ideal_pred_tfae {Λ : Type*} {R : Λ → Type*} [∀ i, CommRing (R i)]
    (P_pi : (∀ i, R i) → Prop) (P_comp : ∀ i, R i → Prop)
    (hP : ∀ x : ∀ i, R i, P_pi x ↔ ∀ i, P_comp i (x i)) :
    List.TFAE
      [∀ ⦃I J : Ideal (∀ i, R i)⦄, I ⊓ J = ⊥ →
        ∃ r ∈ annihilator (∀ i, R i) (I : Set (∀ i, R i)) ⊔
          annihilator (∀ i, R i) (J : Set (∀ i, R i)), P_pi r,
       ∀ ⦃I J : Ideal (∀ i, R i)⦄,
        I ∈ {K : Ideal (∀ i, R i) | ∃ L : ∀ i, Ideal (R i), K = Ideal.pi L} →
        J ∈ {K : Ideal (∀ i, R i) | ∃ L : ∀ i, Ideal (R i), K = Ideal.pi L} →
        I ⊓ J = ⊥ → ∃ r ∈ annihilator (∀ i, R i) (I : Set (∀ i, R i)) ⊔
          annihilator (∀ i, R i) (J : Set (∀ i, R i)), P_pi r,
       ∀ i, ∀ ⦃Iᵢ Jᵢ : Ideal (R i)⦄, Iᵢ ⊓ Jᵢ = ⊥ →
        ∃ r ∈ annihilator (R i) (Iᵢ : Set (R i)) ⊔ annihilator (R i) (Jᵢ : Set (R i)),
          P_comp i r] := by
  classical
  tfae_have 1 → 2 := fun h _ _ _ _ hIJ ↦ h hIJ
  tfae_have 2 → 3 := fun hfam γ Iγ Jγ hIJγ ↦ by
    obtain ⟨r, hr_mem, hrP⟩ := hfam (singleIdeal_mem_piFamily γ Iγ)
      (singleIdeal_mem_piFamily γ Jγ) (singleIdeal_inf_eq_bot hIJγ)
    rw [Submodule.mem_sup] at hr_mem; obtain ⟨u, hu, v, hv, rfl⟩ := hr_mem
    have heval : ∀ {L : Ideal (R γ)} {w : ∀ i, R i},
        w ∈ annihilator (∀ i, R i) (singleIdeal γ L : Set (∀ i, R i)) →
        w γ ∈ annihilator (R γ) (L : Set (R γ)) := fun hw ↦
      mem_annihilator_iff.mpr fun a ha ↦ by
        simpa using congrFun ((mem_annihilator_iff.mp hw) (Pi.single γ a)
          ⟨by simpa using ha, fun j hj ↦ Pi.single_eq_of_ne hj a⟩) γ
    exact ⟨(u + v) γ, Submodule.add_mem_sup (heval hu) (heval hv), (hP _).mp hrP γ⟩
  tfae_have 3 → 1 := fun hall I J hIJ ↦ by
    have hex : ∀ i : Λ, ∃ u v : R i, u ∈ annihilator (R i) (projIdeal I i : Set (R i)) ∧
        v ∈ annihilator (R i) (projIdeal J i : Set (R i)) ∧ P_comp i (u + v) := fun i ↦ by
      obtain ⟨r, hr_mem, hrP⟩ := hall i (projIdeal_inf_eq_bot hIJ i)
      rw [Submodule.mem_sup] at hr_mem; obtain ⟨u, hu, v, hv, rfl⟩ := hr_mem
      exact ⟨u, v, hu, hv, hrP⟩
    have hle : ∀ L : Ideal (∀ i, R i),
        annihilator (∀ i, R i) (Ideal.pi (projIdeal L) : Set (∀ i, R i)) ≤
          annihilator (∀ i, R i) (L : Set (∀ i, R i)) := fun L _ hx ↦
      mem_annihilator_iff.mpr fun y hyL ↦
        (mem_annihilator_iff.mp hx) y fun i ↦ Ideal.mem_map_of_mem _ hyL
    refine ⟨(fun i ↦ Classical.choose (hex i)) +
      (fun i ↦ Classical.choose (Classical.choose_spec (hex i))),
      Submodule.add_mem_sup
        (hle I ((annihilator_pi (projIdeal I) _).mpr
          fun i ↦ (Classical.choose_spec (Classical.choose_spec (hex i))).1))
        (hle J ((annihilator_pi (projIdeal J) _).mpr
          fun i ↦ (Classical.choose_spec (Classical.choose_spec (hex i))).2.1)),
      (hP _).mpr fun i ↦ (Classical.choose_spec (Classical.choose_spec (hex i))).2.2⟩
  tfae_finish

/-- **Proposition 4.6 (part 1a)**: For $\mathcal{D} = \{\prod_{\lambda} I_\lambda\}$,
$\prod_{\lambda} R_\lambda$ is a $W$-ring if and only if it is a $\mathcal{D}$-$W$-ring. -/
theorem isWRing_pi_iff_isIdealFamilyWRing {Λ : Type*} {R : Λ → Type*} [∀ i, CommRing (R i)] :
    IsWRing (∀ i, R i) ↔
      IsIdealFamilyWRing {I : Ideal (∀ i, R i) | ∃ J : ∀ i, Ideal (R i), I = Ideal.pi J} := by
  rw [isWRing_iff, isIdealFamilyWRing_def]
  exact (pi_ideal_pred_tfae (· ∈ nonZeroDivisors _) (fun i x ↦ x ∈ nonZeroDivisors (R i))
    mem_nonZeroDivisors_pi_iff).out 1 2

/-- **Proposition 4.6 (part 1b)**: For $\mathcal{D} = \{\prod_{\lambda} I_\lambda\}$,
$\prod_{\lambda} R_\lambda$ is a $\mathcal{D}$-$W$-ring if and only if each $R_\lambda$ is a
$W$-ring. -/
theorem isIdealFamilyWRing_pi_iff {Λ : Type*} {R : Λ → Type*} [∀ i, CommRing (R i)] :
    IsIdealFamilyWRing {I : Ideal (∀ i, R i) | ∃ J : ∀ i, Ideal (R i), I = Ideal.pi J} ↔
      ∀ i, IsWRing (R i) := by
  simp only [isIdealFamilyWRing_def, isWRing_iff]
  exact (pi_ideal_pred_tfae (· ∈ nonZeroDivisors _) (fun i x ↦ x ∈ nonZeroDivisors (R i))
    mem_nonZeroDivisors_pi_iff).out 2 3

/-- **Proposition 4.6 (part 2a)**: For $\mathcal{D} = \{\prod_{\lambda} I_\lambda\}$,
$\prod_{\lambda} R_\lambda$ is a $UW$-ring if and only if it is a $\mathcal{D}$-$UW$-ring. -/
theorem isUWRing_pi_iff_isIdealFamilyUWRing {Λ : Type*} {R : Λ → Type*} [∀ i, CommRing (R i)] :
    IsUWRing (∀ i, R i) ↔
      IsIdealFamilyUWRing {I : Ideal (∀ i, R i) | ∃ J : ∀ i, Ideal (R i), I = Ideal.pi J} := by
  rw [isUWRing_iff, isIdealFamilyUWRing_def]
  exact (pi_ideal_pred_tfae IsUnit (fun _ ↦ IsUnit) isUnit_pi_iff).out 1 2

/-- **Proposition 4.6 (part 2b)**: For $\mathcal{D} = \{\prod_{\lambda} I_\lambda\}$,
$\prod_{\lambda} R_\lambda$ is a $\mathcal{D}$-$UW$-ring if and only if each $R_\lambda$ is a
$UW$-ring. -/
theorem isIdealFamilyUWRing_pi_iff {Λ : Type*} {R : Λ → Type*} [∀ i, CommRing (R i)] :
    IsIdealFamilyUWRing {I : Ideal (∀ i, R i) | ∃ J : ∀ i, Ideal (R i), I = Ideal.pi J} ↔
      ∀ i, IsUWRing (R i) := by
  simp only [isIdealFamilyUWRing_def, isUWRing_iff]
  exact (pi_ideal_pred_tfae IsUnit (fun _ ↦ IsUnit) isUnit_pi_iff).out 2 3

end Remark4_3AndProducts

/-! ### 3. Formally Real Rings (Lemma 4.7) and Theorem 4.8 -/

section RealRingsAndTheorem4_8

/-- A commutative ring $R$ is formally real if and only if $R$ is $n$-real for every
$n \in \mathbb{N}$. -/
theorem isFormallyReal_iff_forall_isNRealRing {R : Type*} [CommRing R] :
    IsFormallyReal R ↔ ∀ n : ℕ, IsNRealRing R n := by
  simp only [isNRealRing_iff]
  refine ⟨fun hreal n a hsum i ↦ ?_, fun hall ↦ ?_⟩
  · have hs1 : IsSumSq (a i ^ 2) := by rw [sq]; exact IsSumSq.mul_self _
    have hs2 : IsSumSq (∑ j ∈ Finset.univ.erase i, a j ^ 2) :=
      Finset.sum_induction _ IsSumSq (fun _ _ ha hb ↦ ha.add hb) IsSumSq.zero fun j _ ↦ by
        rw [sq]; exact IsSumSq.mul_self _
    have hsplit : a i ^ 2 + ∑ j ∈ Finset.univ.erase i, a j ^ 2 = 0 := by
      rw [Finset.add_sum_erase Finset.univ (fun j ↦ a j ^ 2) (Finset.mem_univ i)]
      exact hsum
    exact eq_zero_of_pow_eq_zero (IsFormallyReal.eq_zero_of_add_right hs1 hs2 hsplit)
  · have hsumSq_fin : ∀ {s : R}, IsSumSq s → ∃ (n : ℕ) (a : Fin n → R), s = ∑ i, a i ^ 2 := by
      intro s hs
      induction hs with
      | zero => exact ⟨0, Fin.elim0, by simp⟩
      | sq_add x _ ih =>
        obtain ⟨m, b, rfl⟩ := ih
        exact ⟨m + 1, Fin.cons x b, by simp [Fin.sum_univ_succ, sq]⟩
    refine IsFormallyReal.of_eq_zero_of_mul_self_of_eq_zero_of_add
      (fun {a} ha ↦ hall 1 (fun _ : Fin 1 ↦ a) (by simpa [sq] using ha) 0)
      (fun {s₁ s₂} hs₁ hs₂ hsum ↦ ?_)
    obtain ⟨n₁, a₁, rfl⟩ := hsumSq_fin hs₁
    obtain ⟨n₂, a₂, rfl⟩ := hsumSq_fin hs₂
    have hcat : (∑ k : Fin (n₁ + n₂), (Fin.append a₁ a₂ k) ^ 2) = 0 := by
      rw [Fin.sum_univ_add]; simpa [Fin.append_left, Fin.append_right] using hsum
    exact Finset.sum_eq_zero fun i _ ↦ by
      have hi0 := hall (n₁ + n₂) (Fin.append a₁ a₂) hcat (Fin.castAdd n₂ i)
      simp only [Fin.append_left] at hi0
      simp [hi0]

/-- **Lemma 4.7**: A commutative ring $R$ is formally real if and only if $R$ is
reduced and $\bigcap_{i=1}^n h_m(a_i) = h_m(\sum_{i=1}^n a_i^2)$ for all $n \in \mathbb{N}$ and
$a_1, \dots, a_n \in R$. -/
theorem isFormallyReal_iff_isReduced_and_hullMin_sum_sq {R : Type*} [CommRing R] :
    IsFormallyReal R ↔ IsReduced R ∧ ∀ (n : ℕ) (a : Fin n → R),
      (⋂ i, hullMin R {a i}) = hullMin R {∑ i, a i ^ 2} := by
  refine ⟨fun hreal ↦ ?_, fun ⟨hred, hhull⟩ ↦ ?_⟩
  · have hred : IsReduced R := inferInstance
    refine ⟨hred, fun n a ↦ ?_⟩
    ext P; simp only [Set.mem_iInter, mem_hullMin_iff R, Set.singleton_subset_iff, SetLike.mem_coe]
    refine ⟨fun hall ↦ P.1.asIdeal.sum_mem fun i _ ↦ ?_, fun hsumP i ↦ ?_⟩
    · rw [sq]; exact P.1.asIdeal.mul_mem_left (a i) (hall i)
    · obtain ⟨c, hcP, hcsum⟩ :=
        (mem_minimalPrimes_iff_forall_mem_exists_notMem_mul_eq_zero P.1.isPrime).mp P.2 _ hsumP
      have hsq0 : (∑ j : Fin n, (c * a j) ^ 2) = 0 := by
        have hrew : (∑ j : Fin n, (c * a j) ^ 2) = c * ((∑ j : Fin n, a j ^ 2) * c) := by
          rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hrew, hcsum, mul_zero]
      have hci : c * a i = 0 :=
        (isNRealRing_iff n).mp (isFormallyReal_iff_forall_isNRealRing.mp hreal n)
          (fun j ↦ c * a j) hsq0 i
      exact (P.1.isPrime.mem_or_mem (hci ▸ P.1.asIdeal.zero_mem)).resolve_left hcP
  · refine isFormallyReal_iff_forall_isNRealRing.mpr
      (fun n ↦ (isNRealRing_iff n).mpr fun a hsum i ↦ ?_)
    have huniv : hullMin R {∑ j, a j ^ 2} = Set.univ := by ext P; simp [mem_hullMin_iff R, hsum]
    have hinter := hhull n a; rw [huniv] at hinter
    have hai_nil : a i ∈ sInf (minimalPrimes R) := Submodule.mem_sInf.mpr fun Q hQ ↦ by
      have hP : (⟨⟨Q, hQ.1.1⟩, hQ⟩ : MinSpec R) ∈ ⋂ j, hullMin R {a j} := by rw [hinter]; trivial
      exact (mem_hullMin_iff R).mp (Set.mem_iInter.mp hP i) rfl
    rw [Ideal.sInf_minimalPrimes, Ideal.radical_bot_of_isReduced] at hai_nil
    exact Ideal.mem_bot.mp hai_nil

private lemma ideal_inf_annihilator_eq_bot {R : Type*} [CommRing R] [IsReduced R] (I : Ideal R) :
    I ⊓ annihilator R (I : Set R) = ⊥ := by
  rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_inf, mem_annihilator_iff] at hx
  rw [Ideal.mem_bot]; exact eq_zero_of_pow_eq_zero (n := 2) (by rw [sq]; exact hx.2 x hx.1)

private lemma annihilator_annihilator_le_of_inf_eq_bot {R : Type*} [CommRing R] {I J : Ideal R}
    (hIJ : I ⊓ J = ⊥) :
    annihilator R (annihilator R (I : Set R) : Set R) ≤ annihilator R (J : Set R) := by
  have hJ_le : J ≤ annihilator R (I : Set R) := fun y hyJ ↦ mem_annihilator_iff.mpr fun x hxI ↦ by
    have hyx : y * x ∈ I ⊓ J := ⟨I.mul_mem_left y hxI, J.mul_mem_right x hyJ⟩
    rw [hIJ, Ideal.mem_bot] at hyx; exact hyx
  intro z hz; rw [mem_annihilator_iff] at hz ⊢; exact fun y hyJ ↦ hz y (hJ_le hyJ)

/-- **Theorem 4.8(1a) (part 1, $W$-ring)**: A reduced commutative ring $R$ is a
$W$-ring if and only if for every ideal $I$ of $R$, $\mathrm{Ann}(I) + \mathrm{Ann}^2(I)$
contains a regular element. -/
theorem isWRing_iff_annihilator_sup_annihilator_annihilator_regular {R : Type*} [CommRing R]
    [IsReduced R] :
    IsWRing R ↔ ∀ I : Ideal R,
      ∃ c ∈ annihilator R (I : Set R) ⊔ annihilator R (annihilator R (I : Set R) : Set R),
        c ∈ nonZeroDivisors R := by
  refine ⟨fun hW I ↦ hW.exists_regular_add_annihilator (ideal_inf_annihilator_eq_bot I),
    fun hall ↦ ⟨fun I J hIJ ↦ ?_⟩⟩
  obtain ⟨c, hc_mem, hc_reg⟩ := hall I
  exact ⟨c, sup_le_sup_left (annihilator_annihilator_le_of_inf_eq_bot hIJ) _ hc_mem, hc_reg⟩

/-- **Theorem 4.8(1b) (part 1, $UW$-ring)**: A reduced commutative ring $R$ is a
$UW$-ring if and only if for every ideal $I$ of $R$, $\mathrm{Ann}(I) + \mathrm{Ann}^2(I)$
contains a unit. -/
theorem isUWRing_iff_annihilator_sup_annihilator_annihilator_unit {R : Type*} [CommRing R]
    [IsReduced R] :
    IsUWRing R ↔ ∀ I : Ideal R,
      ∃ u ∈ annihilator R (I : Set R) ⊔ annihilator R (annihilator R (I : Set R) : Set R),
        IsUnit u := by
  refine ⟨fun hUW I ↦ hUW.exists_isUnit_add_annihilator (ideal_inf_annihilator_eq_bot I),
    fun hall ↦ ⟨fun I J hIJ ↦ ?_⟩⟩
  obtain ⟨u, hu_mem, hu_unit⟩ := hall I
  exact ⟨u, sup_le_sup_left (annihilator_annihilator_le_of_inf_eq_bot hIJ) _ hu_mem, hu_unit⟩

private lemma open_minSpec_eq_biUnion_compl_hullMin {R : Type*} [CommRing R]
    {A : Set (MinSpec R)} (hA : IsOpen A) :
    A = ⋃ a ∈ {a : R | (hullMin R {a})ᶜ ⊆ A}, (hullMin R {a})ᶜ := by
  refine subset_antisymm (fun P hPA ↦ ?_) (Set.iUnion₂_subset fun _ ha ↦ ha)
  rw [isOpen_induced_iff] at hA; obtain ⟨V, hVo, rfl⟩ := hA
  obtain ⟨_, ⟨a, rfl⟩, haP, haV⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hPA hVo
  have haP' : P ∈ (hullMin R {a})ᶜ := by
    rw [Set.mem_compl_iff, mem_hullMin_iff R]; intro hsub
    rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen] at haP; exact haP (hsub rfl)
  refine Set.mem_iUnion₂.mpr ⟨a, fun Q hQa ↦ haV ?_, haP'⟩
  dsimp only; rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
  exact fun haQ ↦ hQa ((mem_hullMin_iff R).mpr (Set.singleton_subset_iff.mpr haQ))

/-- **Theorem 4.8(2) (part 2)**: If $R$ is a reduced $W$-ring, then every two
disjoint open subsets of $\mathrm{Min}(R)$ can be separated by two disjoint basic closed sets
$h_m(a)$ and $h_m(b)$. -/
theorem IsWRing.disjoint_open_minSpec_separated_by_hullMin {R : Type*} [CommRing R]
    [IsReduced R] (hW : IsWRing R) ⦃A B : Set (MinSpec R)⦄
    (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B) :
    ∃ a b : R, A ⊆ hullMin R {a} ∧ B ⊆ hullMin R {b} ∧
      Disjoint (hullMin R {a}) (hullMin R {b}) := by
  let S : Set R := {a : R | (hullMin R {a})ᶜ ⊆ A}; let K : Set R := {b : R | (hullMin R {b})ᶜ ⊆ B}
  have hSK : ∀ a ∈ S, ∀ b ∈ K, a * b = 0 := by
    intro a ha b hb; by_contra hab0
    have hab_nil : a * b ∉ sInf (minimalPrimes R) := by
      rw [Ideal.sInf_minimalPrimes, Ideal.radical_bot_of_isReduced, Ideal.mem_bot]; exact hab0
    rw [Submodule.mem_sInf] at hab_nil; push Not at hab_nil; obtain ⟨Q, hQ, habQ⟩ := hab_nil
    let P : MinSpec R := ⟨⟨Q, hQ.1.1⟩, hQ⟩
    exact Set.disjoint_left.mp hAB
      (ha fun (ha_mem : P ∈ hullMin R {a}) ↦ habQ (Ideal.mul_mem_right b Q
        (show a ∈ Q from (mem_hullMin_iff R).mp ha_mem rfl)))
      (hb fun (hb_mem : P ∈ hullMin R {b}) ↦ habQ (Ideal.mul_mem_left Q a
        (show b ∈ Q from (mem_hullMin_iff R).mp hb_mem rfl)))
  have hIJ : Ideal.span S ⊓ Ideal.span K = ⊥ := by
    rw [eq_bot_iff]; intro z hz; rw [Submodule.mem_inf] at hz; rw [Ideal.mem_bot]
    have hmul0 : ∀ u ∈ Ideal.span S, ∀ v ∈ Ideal.span K, u * v = 0 := fun u hu ↦ by
      refine Submodule.span_induction (fun a ha v hv ↦ ?_) (fun _ _ ↦ zero_mul _)
        (fun _ _ _ _ ih₁ ih₂ v hv ↦ by rw [add_mul, ih₁ v hv, ih₂ v hv, add_zero])
        (fun _ _ _ ih v hv ↦ by rw [smul_eq_mul, mul_assoc, ih v hv, mul_zero]) hu
      exact Submodule.span_induction (fun b hb ↦ hSK a ha b hb) (mul_zero a)
        (fun _ _ _ _ ih₁ ih₂ ↦ by rw [mul_add, ih₁, ih₂, add_zero])
        (fun _ _ _ ih ↦ by rw [smul_eq_mul, mul_left_comm, ih, mul_zero]) hv
    exact eq_zero_of_pow_eq_zero (n := 2) (by rw [sq]; exact hmul0 z hz.1 z hz.2)
  obtain ⟨c, hc_mem, hc_reg⟩ := hW.exists_regular_add_annihilator hIJ
  rw [Submodule.mem_sup] at hc_mem; obtain ⟨x, hx_ann, y, hy_ann, rfl⟩ := hc_mem
  refine ⟨x, y, ?_, ?_, ?_⟩
  · rw [open_minSpec_eq_biUnion_compl_hullMin hA]; refine Set.iUnion₂_subset fun a ha P haP ↦ ?_
    have hxa : x * a = 0 := (mem_annihilator_iff.mp hx_ann) a (Ideal.subset_span ha)
    exact (mem_hullMin_iff R).mpr (Set.singleton_subset_iff.mpr
      ((P.1.isPrime.mem_or_mem (hxa ▸ P.1.asIdeal.zero_mem)).resolve_right
        fun ha_mem ↦ haP ((mem_hullMin_iff R).mpr (Set.singleton_subset_iff.mpr ha_mem))))
  · rw [open_minSpec_eq_biUnion_compl_hullMin hB]; refine Set.iUnion₂_subset fun b hb P hbP ↦ ?_
    have hyb : y * b = 0 := (mem_annihilator_iff.mp hy_ann) b (Ideal.subset_span hb)
    exact (mem_hullMin_iff R).mpr (Set.singleton_subset_iff.mpr
      ((P.1.isPrime.mem_or_mem (hyb ▸ P.1.asIdeal.zero_mem)).resolve_right
        fun hb_mem ↦ hbP ((mem_hullMin_iff R).mpr (Set.singleton_subset_iff.mpr hb_mem))))
  · rw [Set.disjoint_left]; intro P hxP hyP
    obtain ⟨d, hdP, hxyd⟩ :=
      (mem_minimalPrimes_iff_forall_mem_exists_notMem_mul_eq_zero P.1.isPrime).mp P.2 _
        (P.1.asIdeal.add_mem (((mem_hullMin_iff R).mp hxP) rfl) (((mem_hullMin_iff R).mp hyP) rfl))
    rw [mem_nonZeroDivisors_iff_right] at hc_reg
    exact hdP ((hc_reg d (by rw [mul_comm, hxyd])) ▸ P.1.asIdeal.zero_mem)

/-- **Theorem 4.8(3) (part 3)**: Conversely, if $R$ is a reduced $2$-real ring in
which every two disjoint open subsets of $\mathrm{Min}(R)$ are separated by disjoint basic closed
sets $h_m(a)$ and $h_m(b)$, then $R$ is a $W$-ring. -/
theorem isWRing_of_isNRealRing_two_of_disjoint_open_minSpec_separated_by_hullMin
    {R : Type*} [CommRing R] [IsReduced R] (h2 : IsNRealRing R 2)
    (hsep : ∀ ⦃A B : Set (MinSpec R)⦄, IsOpen A → IsOpen B → Disjoint A B →
      ∃ a b : R, A ⊆ hullMin R {a} ∧ B ⊆ hullMin R {b} ∧
        Disjoint (hullMin R {a}) (hullMin R {b})) :
    IsWRing R := by
  refine ⟨fun I J hIJ ↦ ?_⟩
  have hopen : ∀ L : Ideal R, IsOpen (hullMin R (L : Set R))ᶜ := fun L ↦ by
    have heq : hullMin R (L : Set R) = Subtype.val ⁻¹' (PrimeSpectrum.zeroLocus (L : Set R)) := by
      ext P; simp only [mem_hullMin_iff R, Set.mem_preimage, PrimeSpectrum.mem_zeroLocus,
        SetLike.coe_subset_coe]
    rw [heq]
    exact ((PrimeSpectrum.isClosed_zeroLocus _).preimage continuous_subtype_val).isOpen_compl
  have hAB : Disjoint (hullMin R (I : Set R))ᶜ (hullMin R (J : Set R))ᶜ := by
    rw [Set.disjoint_left]; intro P hPA hPB
    have hPA' : ¬ (I : Set R) ⊆ (P.1.asIdeal : Set R) := fun h ↦ hPA ((mem_hullMin_iff R).mpr h)
    have hPB' : ¬ (J : Set R) ⊆ (P.1.asIdeal : Set R) := fun h ↦ hPB ((mem_hullMin_iff R).mpr h)
    rw [Set.not_subset] at hPA' hPB'
    obtain ⟨u, huI, huP⟩ := hPA'; obtain ⟨v, hvJ, hvP⟩ := hPB'
    have huv : u * v ∈ I ⊓ J := ⟨I.mul_mem_right v huI, J.mul_mem_left u hvJ⟩
    rw [hIJ, Ideal.mem_bot] at huv
    exact (P.1.isPrime.mem_or_mem (huv ▸ P.1.asIdeal.zero_mem)).elim huP hvP
  obtain ⟨a, b, hAa, hBb, hab_disj⟩ := hsep (hopen I) (hopen J) hAB
  have hann : ∀ {L : Ideal R} {x : R},
      (hullMin R (L : Set R))ᶜ ⊆ hullMin R {x} → x ∈ annihilator R (L : Set R) :=
    fun {L x} hLx ↦ mem_annihilator_iff.mpr fun u huL ↦ by
      have hxu_nil : x * u ∈ sInf (minimalPrimes R) := Submodule.mem_sInf.mpr fun Q hQ ↦ by
        by_cases huQ : u ∈ Q
        · exact Ideal.mul_mem_left Q x huQ
        · let P : MinSpec R := ⟨⟨Q, hQ.1.1⟩, hQ⟩
          have hP : P ∈ (hullMin R (L : Set R))ᶜ :=
            fun hsub ↦ huQ ((mem_hullMin_iff R).mp hsub huL)
          exact Ideal.mul_mem_right u Q (show x ∈ Q from (mem_hullMin_iff R).mp (hLx hP) rfl)
      rw [Ideal.sInf_minimalPrimes, Ideal.radical_bot_of_isReduced] at hxu_nil
      exact Ideal.mem_bot.mp hxu_nil
  refine ⟨a ^ 2 + b ^ 2, Submodule.add_mem_sup
    (by rw [sq]; exact Ideal.mul_mem_left _ a (hann hAa))
    (by rw [sq]; exact Ideal.mul_mem_left _ b (hann hBb)), ?_⟩
  rw [mem_nonZeroDivisors_iff_right]; intro c hc
  have hsum_fin : (∑ i : Fin 2, (![c * a, c * b] i) ^ 2) = 0 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (c * a) ^ 2 + (c * b) ^ 2 = (c * (a ^ 2 + b ^ 2)) * c by ring, hc, zero_mul]
  have hca : c * a = 0 := ((isNRealRing_iff 2).mp h2) ![c * a, c * b] hsum_fin 0
  have hcb : c * b = 0 := ((isNRealRing_iff 2).mp h2) ![c * a, c * b] hsum_fin 1
  have hc_nil : c ∈ sInf (minimalPrimes R) := Submodule.mem_sInf.mpr fun Q hQ ↦ by
    let P : MinSpec R := ⟨⟨Q, hQ.1.1⟩, hQ⟩
    by_cases haQ : a ∈ Q
    · have hbQ : b ∉ Q := fun hbQ ↦ Set.disjoint_left.mp hab_disj
        ((@mem_hullMin_iff R _ {a} P).mpr (Set.singleton_subset_iff.mpr haQ))
        ((@mem_hullMin_iff R _ {b} P).mpr (Set.singleton_subset_iff.mpr hbQ))
      exact (hQ.1.1.mem_or_mem (hcb ▸ Q.zero_mem)).resolve_right hbQ
    · exact (hQ.1.1.mem_or_mem (hca ▸ Q.zero_mem)).resolve_right haQ
  rw [Ideal.sInf_minimalPrimes, Ideal.radical_bot_of_isReduced] at hc_nil
  exact Ideal.mem_bot.mp hc_nil

end RealRingsAndTheorem4_8

/-! ### 4. Reduced $UPW$-Rings (Proposition 4.9), Corollary 4.10, and Proposition 4.11 -/

section Proposition4_9To4_11

/-- **Proposition 4.9(1) (parts 1 & 2, sharp reduced version)**: In a reduced
commutative ring $R$, $R$ is a $UPW$-ring if and only if
$\mathrm{Ann}(a) + \mathrm{Ann}(b) = \mathrm{Ann}(ab)$ for all $a, b \in R$. -/
theorem isUPWRing_iff_annihilator_mul {R : Type*} [CommRing R] [IsReduced R] :
    IsUPWRing R ↔ ∀ a b : R,
      annihilator R {a} ⊔ annihilator R {b} = annihilator R {a * b} := by
  refine ⟨fun hUPW a b ↦ le_antisymm (sup_le ?_ ?_) ?_, fun hall ↦ ⟨fun a b hab ↦ ?_⟩⟩
  · intro r hr; rw [mem_annihilator_iff] at hr ⊢
    intro s hs; obtain rfl := Set.mem_singleton_iff.mp hs
    rw [← mul_assoc, hr _ rfl, zero_mul]
  · intro r hr; rw [mem_annihilator_iff] at hr ⊢
    intro s hs; obtain rfl := Set.mem_singleton_iff.mp hs
    rw [mul_left_comm, hr _ rfl, mul_zero]
  · intro x hx; rw [mem_annihilator_iff] at hx
    have hdisj : Ideal.span {a * x} ⊓ Ideal.span {b} = ⊥ := by
      rw [span_singleton_inf_eq_bot_iff_mul_eq_zero,
        show a * x * b = x * (a * b) by ring, hx (a * b) rfl]
    obtain ⟨r, hr_mem, hr_unit⟩ := hUPW.exists_isUnit_add_elemAnnihilator hdisj
    rw [Submodule.mem_sup] at hr_mem
    obtain ⟨y, hy, z, hz, hyz⟩ := hr_mem; obtain ⟨u, hu⟩ := hr_unit
    have h1 : (u⁻¹ : Rˣ).1 * y + (u⁻¹ : Rˣ).1 * z = 1 := by
      rw [← mul_add, hyz, ← hu, u.inv_mul]
    have hyx : ((u⁻¹ : Rˣ).1 * y * x) ∈ annihilator R {a} := by
      rw [mem_annihilator_iff]; intro s hs; obtain rfl := Set.mem_singleton_iff.mp hs
      rw [show (u⁻¹ : Rˣ).1 * y * x * s = (u⁻¹ : Rˣ).1 * (y * (s * x)) by ring,
        mem_elemAnnihilator_iff.mp hy, mul_zero]
    have hzx : ((u⁻¹ : Rˣ).1 * z * x) ∈ annihilator R {b} := by
      rw [mem_annihilator_iff]; intro s hs; obtain rfl := Set.mem_singleton_iff.mp hs
      rw [show (u⁻¹ : Rˣ).1 * z * x * s = (u⁻¹ : Rˣ).1 * x * (z * s) by ring,
        mem_elemAnnihilator_iff.mp hz, mul_zero]
    rw [show x = (u⁻¹ : Rˣ).1 * y * x + (u⁻¹ : Rˣ).1 * z * x by
      rw [← add_mul, h1, one_mul]]
    exact Submodule.add_mem_sup hyx hzx
  · have hab0 : a * b = 0 := (span_singleton_inf_eq_bot_iff_mul_eq_zero a b).mp hab
    have htop : elemAnnihilator R a ⊔ elemAnnihilator R b = ⊤ := by
      rw [elemAnnihilator_def, elemAnnihilator_def, hall a b, hab0]; ext r; simp
    refine ⟨1, ?_, isUnit_one⟩; rw [htop]; exact Submodule.mem_top

private lemma closure_basicOpen_eq_zeroLocus_elemAnnihilator {R : Type*} [CommRing R]
    [IsReduced R] (a : R) :
    closure (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R)) =
      PrimeSpectrum.zeroLocus (elemAnnihilator R a : Set R) := by
  refine subset_antisymm ((PrimeSpectrum.isClosed_zeroLocus _).closure_subset_iff.mpr ?_) ?_
  · intro P hPa r hr
    rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen] at hPa
    rw [SetLike.mem_coe, mem_elemAnnihilator_iff] at hr
    exact (P.isPrime.mem_or_mem (hr ▸ P.asIdeal.zero_mem)).resolve_right hPa
  · intro P hP; rw [mem_closure_iff]; intro U hUo hPU
    obtain ⟨_, ⟨c, rfl⟩, hcP, hcU⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hPU hUo
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hca_nil : c * a ∈ sInf (minimalPrimes R) := Submodule.mem_sInf.mpr fun Q hQ ↦ by
      by_contra hcaQ
      have hQ_mem : ⟨Q, hQ.1.1⟩ ∈ U ∩ (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R)) :=
        ⟨hcU (fun hcQ ↦ hcaQ (Ideal.mul_mem_right a Q hcQ)),
          fun haQ ↦ hcaQ (Ideal.mul_mem_left Q c haQ)⟩
      rw [hemp] at hQ_mem; exact hQ_mem
    rw [Ideal.sInf_minimalPrimes, Ideal.radical_bot_of_isReduced, Ideal.mem_bot] at hca_nil
    exact hcP (hP (mem_elemAnnihilator_iff.mpr hca_nil))

/-- **Proposition 4.9(2) (part 3, sharp reduced version)**: A reduced commutative
ring $R$ is a $UPW$-ring if and only if any two disjoint basic open subsets of $\mathrm{Spec}(R)$
have disjoint closures. -/
theorem isUPWRing_iff_disjoint_basicOpen_disjoint_closure {R : Type*} [CommRing R] [IsReduced R] :
    IsUPWRing R ↔ ∀ a b : R,
      Disjoint (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R)) (PrimeSpectrum.basicOpen b) →
      Disjoint (closure (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R)))
        (closure (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum R))) := by
  have hdisj_iff : ∀ a b : R,
      Disjoint (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R))
        (PrimeSpectrum.basicOpen b) ↔ a * b = 0 := fun a b ↦ by
    refine ⟨fun hdisj ↦ ?_, fun hab0 ↦ Set.disjoint_left.mpr fun P haP hbP ↦
      (P.isPrime.mem_or_mem (hab0 ▸ P.asIdeal.zero_mem)).elim haP hbP⟩
    have hab_nil : a * b ∈ sInf (minimalPrimes R) := Submodule.mem_sInf.mpr fun Q hQ ↦ by
      by_contra habQ
      exact Set.disjoint_left.mp hdisj
        (show (⟨Q, hQ.1.1⟩ : PrimeSpectrum R) ∈ PrimeSpectrum.basicOpen a from
          fun haQ ↦ habQ (Ideal.mul_mem_right b Q haQ))
        (show (⟨Q, hQ.1.1⟩ : PrimeSpectrum R) ∈ PrimeSpectrum.basicOpen b from
          fun hbQ ↦ habQ (Ideal.mul_mem_left Q a hbQ))
    rw [Ideal.sInf_minimalPrimes, Ideal.radical_bot_of_isReduced, Ideal.mem_bot] at hab_nil
    exact hab_nil
  have hcl_iff : ∀ a b : R,
      Disjoint (closure (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R)))
        (closure (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum R))) ↔
      elemAnnihilator R a ⊔ elemAnnihilator R b = ⊤ := fun a b ↦ by
    rw [closure_basicOpen_eq_zeroLocus_elemAnnihilator,
      closure_basicOpen_eq_zeroLocus_elemAnnihilator]
    refine ⟨fun hdisj ↦ ?_, fun htop ↦ Set.disjoint_left.mpr fun P hPa hPb ↦ ?_⟩
    · by_contra hne
      obtain ⟨M, hM_max, hM_le⟩ := Ideal.exists_le_maximal _ hne
      exact Set.disjoint_left.mp hdisj
        (show (⟨M, hM_max.isPrime⟩ : PrimeSpectrum R) ∈ _ from le_sup_left.trans hM_le)
        (show (⟨M, hM_max.isPrime⟩ : PrimeSpectrum R) ∈ _ from le_sup_right.trans hM_le)
    · have hle : elemAnnihilator R a ⊔ elemAnnihilator R b ≤ P.asIdeal := sup_le hPa hPb
      rw [htop, top_le_iff] at hle; exact P.isPrime.ne_top hle
  refine ⟨fun hUPW a b hdisj ↦ ?_, fun hall ↦ ⟨fun a b hab ↦ ?_⟩⟩
  · rw [hcl_iff]
    obtain ⟨u, hu_mem, hu_unit⟩ := hUPW.exists_isUnit_add_elemAnnihilator
      ((span_singleton_inf_eq_bot_iff_mul_eq_zero a b).mpr ((hdisj_iff a b).mp hdisj))
    exact Ideal.eq_top_of_isUnit_mem _ hu_mem hu_unit
  · have htop := (hcl_iff a b).mp
      (hall a b ((hdisj_iff a b).mpr ((span_singleton_inf_eq_bot_iff_mul_eq_zero a b).mp hab)))
    refine ⟨1, ?_, isUnit_one⟩; rw [htop]; exact Submodule.mem_top

private lemma isReduced_of_annihilator_mul {R : Type*} [CommRing R]
    (h : ∀ a b : R, annihilator R {a} ⊔ annihilator R {b} = annihilator R {a * b}) :
    IsReduced R := by
  have hsq : ∀ a : R, a ^ 2 = 0 → a = 0 := fun a ha ↦ by
    have heq := h a a
    rw [sup_idem, ← sq, ha] at heq
    have h1 : (1 : R) ∈ annihilator R {a} := by
      rw [heq, mem_annihilator_iff]; intro s hs; obtain rfl :=
        Set.mem_singleton_iff.mp hs; exact mul_zero 1
    simpa using mem_annihilator_iff.mp h1 a rfl
  have hpow : ∀ m : ℕ, ∀ x : R, x ^ m = 0 → x = 0 := by
    intro m; induction m with
    | zero =>
      intro x hx; simp only [pow_zero] at hx
      have : Subsingleton R := subsingleton_of_zero_eq_one hx.symm
      exact Subsingleton.elim x 0
    | succ m ih =>
      intro x hx; cases m with
      | zero => simpa using hx
      | succ k =>
        have h2 : (x ^ (k + 1)) ^ 2 = 0 := by
          calc (x ^ (k + 1)) ^ 2 = x ^ (k + 1 + 1) * x ^ k := by
                rw [sq, ← pow_add, show k + 1 + (k + 1) = k + 1 + 1 + k by omega, pow_add]
            _ = 0 := by rw [hx, zero_mul]
        exact ih x (hsq (x ^ (k + 1)) h2)
  refine ⟨fun a ⟨n, hn⟩ ↦ hpow n a hn⟩

/-- **Proposition 4.9 (unguarded TFAE)**: For any commutative ring $R$, the
following are equivalent:
1. $R$ is reduced and a $UPW$-ring;
2. $\mathrm{Ann}(a) + \mathrm{Ann}(b) = \mathrm{Ann}(ab)$ for all $a, b \in R$;
3. $R$ is reduced and any two disjoint basic open subsets of $\mathrm{Spec}(R)$ have disjoint
   closures. -/
theorem isReduced_and_isUPWRing_tfae {R : Type*} [CommRing R] :
    List.TFAE
      [IsReduced R ∧ IsUPWRing R,
       ∀ a b : R, annihilator R {a} ⊔ annihilator R {b} = annihilator R {a * b},
       IsReduced R ∧ ∀ a b : R,
         Disjoint (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R))
           (PrimeSpectrum.basicOpen b) →
         Disjoint (closure (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R)))
           (closure (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum R)))] := by
  tfae_have 1 → 2 := fun ⟨hred, hUPW⟩ ↦
    (@isUPWRing_iff_annihilator_mul R _ hred).mp hUPW
  tfae_have 2 → 1 := fun hall ↦ by
    have hred : IsReduced R := isReduced_of_annihilator_mul hall
    exact ⟨hred, (@isUPWRing_iff_annihilator_mul R _ hred).mpr hall⟩
  tfae_have 1 → 3 := fun ⟨hred, hUPW⟩ ↦
    ⟨hred, (@isUPWRing_iff_disjoint_basicOpen_disjoint_closure R _ hred).mp hUPW⟩
  tfae_have 3 → 1 := fun ⟨hred, hdisj⟩ ↦
    ⟨hred, (@isUPWRing_iff_disjoint_basicOpen_disjoint_closure R _ hred).mpr hdisj⟩
  tfae_finish

/-- **Proposition 4.9 ($(2) \iff (3)$)**: In any commutative ring $R$,
$\mathrm{Ann}(a) + \mathrm{Ann}(b) = \mathrm{Ann}(ab)$ for all $a, b \in R$ if and only if $R$ is
reduced and any two disjoint basic open subsets of $\mathrm{Spec}(R)$ have disjoint closures. -/
theorem annihilator_add_eq_annihilator_mul_iff_disjoint_basicOpen_disjoint_closure
    {R : Type*} [CommRing R] :
    (∀ a b : R, annihilator R {a} ⊔ annihilator R {b} = annihilator R {a * b}) ↔
      (IsReduced R ∧ ∀ a b : R,
        Disjoint (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R))
          (PrimeSpectrum.basicOpen b) →
        Disjoint (closure (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R)))
          (closure (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum R)))) :=
  (isReduced_and_isUPWRing_tfae (R := R)).out 2 3

/-- **Counterexample to unguarded Proposition 4.9**:
In $R = \mathbb{Z}/4\mathbb{Z}$, $R$ is a $UPW$-ring, yet $R$ is not reduced and
$\mathrm{Ann}(2) + \mathrm{Ann}(2) \ne \mathrm{Ann}(2 \cdot 2)$. -/
theorem exists_isUPWRing_not_isReduced :
    ∃ (R : Type) (_ : CommRing R), IsUPWRing R ∧ ¬ IsReduced R ∧
      ∃ a b : R, annihilator R {a} ⊔ annihilator R {b} ≠ annihilator R {a * b} := by
  refine ⟨ZMod 4, inferInstance, ⟨fun a b hab ↦ ?_⟩, fun hred ↦ ?_, 2, 2, fun heq ↦ ?_⟩
  · have h2mem : ∀ x : ZMod 4, x ≠ 0 → (2 : ZMod 4) ∈ Ideal.span ({x} : Set (ZMod 4)) :=
      fun x hx ↦ by
        fin_cases x
        · exact False.elim (hx rfl)
        · exact Ideal.mem_span_singleton.mpr ⟨2, by decide⟩
        · exact Ideal.mem_span_singleton.mpr ⟨1, by decide⟩
        · exact Ideal.mem_span_singleton.mpr ⟨2, by decide⟩
    have ha0 : a = 0 ∨ b = 0 := by
      by_contra hne; push Not at hne
      have h2 : (2 : ZMod 4) ∈ Ideal.span ({a} : Set (ZMod 4)) ⊓ Ideal.span ({b} : Set (ZMod 4)) :=
        ⟨h2mem a hne.1, h2mem b hne.2⟩
      rw [hab, Ideal.mem_bot] at h2; revert h2; decide
    rcases ha0 with rfl | rfl
    · exact ⟨1, Submodule.mem_sup_left (mem_elemAnnihilator_iff.mpr (mul_zero _)), isUnit_one⟩
    · exact ⟨1, Submodule.mem_sup_right (mem_elemAnnihilator_iff.mpr (mul_zero _)), isUnit_one⟩
  · have h2 : (2 : ZMod 4) = 0 :=
      eq_zero_of_pow_eq_zero (n := 2) (by decide : (2 : ZMod 4) ^ 2 = 0)
    contradiction
  · have h1 : (1 : ZMod 4) ∈ annihilator (ZMod 4) {(2 : ZMod 4) * 2} := by
      rw [mem_annihilator_iff]; rintro s rfl; decide
    rw [← heq, Submodule.mem_sup] at h1; obtain ⟨x, hx, y, hy, hxy⟩ := h1
    rw [mem_annihilator_iff] at hx hy
    have hx2 : x * 2 = 0 := hx 2 rfl; have hy2 : y * 2 = 0 := hy 2 rfl
    fin_cases x <;> fin_cases y <;> revert hx2 hy2 hxy <;> decide

private lemma continuousMap_sep_of_isUPWRing {X : Type*} [TopologicalSpace X]
    (hUPW : IsUPWRing C(X, ℝ)) {φ₁ φ₂ : C(X, ℝ)} (hφ : φ₁ * φ₂ = 0) :
    ∃ u : C(X, ℝ), (∀ x, 0 ≤ u x ∧ u x ≤ 1) ∧
      (∀ x, φ₁ x ≠ 0 → u x = 0) ∧ (∀ x, φ₂ x ≠ 0 → u x = 1) := by
  obtain ⟨r, hr_mem, hr_unit⟩ := hUPW.exists_isUnit_add_elemAnnihilator
    ((span_singleton_inf_eq_bot_iff_mul_eq_zero φ₁ φ₂).mpr hφ)
  rw [Submodule.mem_sup] at hr_mem; obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := hr_mem
  have hu_ne := (ContinuousMap.isUnit_iff_forall_ne_zero _).mp hr_unit
  have hpos : ∀ x : X, 0 < (h₁ x) ^ 2 + (h₂ x) ^ 2 := fun x ↦
    lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) fun h0 ↦ hu_ne x (by
      have hh1x : h₁ x = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (h₁ x), sq_nonneg (h₂ x)])
      have hh2x : h₂ x = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (h₁ x), sq_nonneg (h₂ x)])
      simp [hh1x, hh2x])
  refine ⟨⟨fun x ↦ (h₁ x) ^ 2 / ((h₁ x) ^ 2 + (h₂ x) ^ 2),
    (h₁.continuous.pow 2).div ((h₁.continuous.pow 2).add (h₂.continuous.pow 2))
      fun x ↦ (hpos x).ne'⟩,
    fun x ↦ ⟨div_nonneg (sq_nonneg _) (hpos x).le,
      (div_le_one (hpos x)).mpr (le_add_of_nonneg_right (sq_nonneg _))⟩,
    fun x h1x ↦ ?_, fun x h2x ↦ ?_⟩
  · have hh1x : h₁ x = 0 := (mul_eq_zero.mp (congrArg (fun ψ : C(X, ℝ) ↦ ψ x)
      (mem_elemAnnihilator_iff.mp hh₁))).resolve_right h1x
    change (h₁ x) ^ 2 / ((h₁ x) ^ 2 + (h₂ x) ^ 2) = 0; rw [hh1x, zero_pow two_ne_zero, zero_div]
  · have hh2x : h₂ x = 0 := (mul_eq_zero.mp (congrArg (fun ψ : C(X, ℝ) ↦ ψ x)
      (mem_elemAnnihilator_iff.mp hh₂))).resolve_right h2x
    have hh1x : h₁ x ≠ 0 := fun h1 ↦ hu_ne x (by simp [h1, hh2x])
    change (h₁ x) ^ 2 / ((h₁ x) ^ 2 + (h₂ x) ^ 2) = 1
    rw [hh2x, zero_pow two_ne_zero, add_zero, div_self (pow_ne_zero 2 hh1x)]

/-- **Corollary 4.10**: For any topological space $X$, $C(X, \mathbb{R})$ is a
$UPW$-ring if and only if $X$ is an $F$-space. -/
theorem isUPWRing_continuousMap_iff_isFSpace {X : Type*} [TopologicalSpace X] :
    IsUPWRing C(X, ℝ) ↔ TopologicalSpace.IsFSpace X := by
  rw [isFSpace_iff_disjoint_cozero_completelySeparated]
  refine ⟨fun hUPW A B hA hB hdisj ↦ ?_, fun hsep ↦ ⟨fun f g hab ↦ ?_⟩⟩
  · obtain ⟨f, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hA
    obtain ⟨g, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hB
    have hfg : f * g = 0 := by
      ext x
      simp only [ContinuousMap.mul_apply, ContinuousMap.zero_apply]
      by_cases hfx : f x = 0
      · rw [hfx, zero_mul]
      · have hgx : g x = 0 := by
          by_contra hgx
          exact Set.disjoint_left.mp hdisj hfx hgx
        rw [hgx, mul_zero]
    exact (@areCompletelySeparated_iff X _ _ _).mpr (continuousMap_sep_of_isUPWRing hUPW hfg)
  · have hfg : f * g = 0 := (span_singleton_inf_eq_bot_iff_mul_eq_zero f g).mp hab
    have hdisj : Disjoint f.zeroSetᶜ g.zeroSetᶜ := by
      rw [Set.disjoint_left]
      intro x hfx hgx
      have h0 : f x * g x = 0 := congrArg (fun φ : C(X, ℝ) ↦ φ x) hfg
      rcases mul_eq_zero.mp h0 with h1 | h2
      · exact hfx h1
      · exact hgx h2
    obtain ⟨u, _, huA, huB⟩ := (@areCompletelySeparated_iff X _ _ _).mp (hsep
      (TopologicalSpace.mem_cozeroSets_iff.mpr ⟨f, rfl⟩)
      (TopologicalSpace.mem_cozeroSets_iff.mpr ⟨g, rfl⟩) hdisj)
    refine ⟨u + (1 - u), Submodule.add_mem_sup
      (mem_elemAnnihilator_iff.mpr (by
        ext x
        simp only [ContinuousMap.mul_apply, ContinuousMap.zero_apply]
        by_cases hfx : f x = 0
        · rw [hfx, mul_zero]
        · rw [huA x hfx, zero_mul]))
      (mem_elemAnnihilator_iff.mpr (by
        ext x
        simp only [ContinuousMap.mul_apply, ContinuousMap.sub_apply, ContinuousMap.one_apply,
          ContinuousMap.zero_apply]
        by_cases hgx : g x = 0
        · rw [hgx, mul_zero]
        · rw [huB x hgx, sub_self, zero_mul])),
      (add_sub_cancel u 1).symm ▸ isUnit_one⟩

/-- **Proposition 4.11(1)**: Every reduced $WSA$-ring satisfying the strong annihilator condition
($s.a.c.$) is a $PW$-ring. -/
theorem IsWSARing.isPWRing {R : Type*} [CommRing R] [IsReduced R]
    [HasStrongAnnihilatorCond R] (hWSA : IsWSARing R) : IsPWRing R := by
  classical
  refine ⟨fun a b hab ↦ ?_⟩
  let K : Ideal R := elemAnnihilator R a ⊔ elemAnnihilator R b
  let L : Ideal R := {
    carrier := {x : R | ∃ d ∈ K, x ∈ Ideal.minimalPrimeInter d}
    add_mem' := by
      rintro x y ⟨d₁, hd₁K, hx⟩ ⟨d₂, hd₂K, hy⟩
      have hfg : (Ideal.span ({d₁, d₂} : Set R)).FG := ⟨({d₁, d₂} : Finset R), by simp⟩
      obtain ⟨d, hd_span, hd_ann⟩ :=
        HasStrongAnnihilatorCond.exists_annihilator_eq (Ideal.span ({d₁, d₂} : Set R)) hfg
      have hdK : d ∈ K := Ideal.span_le.mpr (by rintro z (rfl | rfl) <;> assumption) hd_span
      refine ⟨d, hdK, ?_⟩
      rw [Ideal.mem_minimalPrimeInter_iff_annihilator_le] at hx hy ⊢; intro r hrd
      have hr_span := mem_annihilator_iff.mp
        (hd_ann ▸ mem_elemAnnihilator_iff.mpr hrd :
          r ∈ annihilator R (Ideal.span ({d₁, d₂} : Set R) : Set R))
      rw [mul_add, hx r (hr_span d₁ (Ideal.subset_span (by simp))),
        hy r (hr_span d₂ (Ideal.subset_span (by simp))), add_zero]
    zero_mem' := ⟨0, K.zero_mem, Ideal.mem_minimalPrimeInter_self 0⟩
    smul_mem' := fun c {x} ⟨d, hdK, hx⟩ ↦ ⟨d, hdK, (Ideal.minimalPrimeInter d).mul_mem_left c hx⟩
  }
  have hLz : L.IsZZeroIdeal := by
    rw [Ideal.isZZeroIdeal_iff_minimalPrimeInter_le]; rintro x ⟨d, hdK, hx⟩ y hy
    exact ⟨d, hdK, (Ideal.isZZeroIdeal_iff_minimalPrimeInter_le.mp
      (Ideal.minimalPrimeInter_isZZeroIdeal d) x hx) hy⟩
  have hK_eq : K =
      annihilator R (Ideal.span {a} : Set R) ⊔ annihilator R (Ideal.span {b} : Set R) := by
    rw [annihilator_span_singleton, annihilator_span_singleton]
  have h1 : (1 : R) ∈ zZeroClosure R K := by
    rw [hK_eq, hWSA.zZeroClosure_add_annihilator_eq_top hab]; exact Submodule.mem_top
  obtain ⟨c, hcK, hc1⟩ := zZeroClosure_le_of_isZZeroIdeal hLz
    (fun d hdK ↦ ⟨d, hdK, Ideal.mem_minimalPrimeInter_self d⟩) h1
  exact ⟨c, hcK, regular_of_one_mem_minimalPrimeInter hc1⟩

/-- **Counterexample to unguarded Proposition 4.11(1)**: In the trivial square-zero extension
$R = \mathbb{Z} \ltimes \mathbb{Z}/2\mathbb{Z}$, $R$ is a $WSA$-ring satisfying the strong
annihilator condition ($s.a.c.$), yet $R$ is not a $PW$-ring. -/
theorem exists_isWSARing_sac_not_isPWRing :
    ∃ (R : Type) (_ : CommRing R),
      IsWSARing R ∧ HasStrongAnnihilatorCond R ∧ ¬ IsPWRing R := by
  let _ : Module ℤᵐᵒᵖ (ZMod 2) :=
    { smul := fun r m ↦ r.unop • m
      one_smul := fun _ ↦ one_smul ℤ _
      mul_smul := fun r s m ↦ by
        change (s.unop * r.unop) • m = r.unop • s.unop • m; rw [mul_comm, mul_smul]
      smul_zero := fun r ↦ smul_zero r.unop
      smul_add := fun r m n ↦ smul_add r.unop m n
      add_smul := fun r s m ↦ add_smul r.unop s.unop m
      zero_smul := fun m ↦ zero_smul ℤ m }
  have _ : IsCentralScalar ℤ (ZMod 2) := ⟨fun _ _ ↦ rfl⟩
  have hfst_mul : ∀ x y : TrivSqZeroExt ℤ (ZMod 2), (x * y).fst = x.fst * y.fst := fun _ _ ↦ rfl
  have hsnd_mul : ∀ x y : TrivSqZeroExt ℤ (ZMod 2),
      (x * y).snd = x.fst • y.snd + y.fst • x.snd := fun _ _ ↦ rfl
  have h2_eq : (2 : TrivSqZeroExt ℤ (ZMod 2)) = TrivSqZeroExt.inl 2 := by ext <;> decide
  have hzmod2 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := fun u ↦ by
    fin_cases u
    · left; rfl
    · right; rfl
  have htwo_zmod2 : ∀ u : ZMod 2, (2 : ℤ) • u = 0 := fun u ↦ by
    rcases hzmod2 u with rfl | rfl <;> decide
  let P₀ : Ideal (TrivSqZeroExt ℤ (ZMod 2)) :=
    RingHom.ker (TrivSqZeroExt.fstHom ℤ ℤ (ZMod 2))
  have hP₀_prime : P₀.IsPrime := RingHom.ker_isPrime _
  have hP₀_mem_iff : ∀ x : TrivSqZeroExt ℤ (ZMod 2), x ∈ P₀ ↔ x.fst = 0 := fun _ ↦ Iff.rfl
  have hP₀_le : ∀ Q : Ideal (TrivSqZeroExt ℤ (ZMod 2)), Q.IsPrime → P₀ ≤ Q := fun Q hQ x hx ↦ by
    have hx0 : x.fst = 0 := (hP₀_mem_iff x).mp hx
    have hx2 : x ^ 2 = 0 := by ext <;> simp [sq, hfst_mul, hsnd_mul, hx0]
    exact hQ.mem_of_pow_mem 2 (hx2 ▸ Q.zero_mem)
  have hmin_eq : minimalPrimes (TrivSqZeroExt ℤ (ZMod 2)) = {P₀} := by
    ext Q; simp only [Set.mem_singleton_iff]
    refine ⟨fun hQ ↦ le_antisymm (hQ.2 ⟨hP₀_prime, bot_le⟩ (hP₀_le Q hQ.1.1)) (hP₀_le Q hQ.1.1), ?_⟩
    rintro rfl; exact ⟨⟨hP₀_prime, bot_le⟩, fun Q hQ _ ↦ hP₀_le Q hQ.1⟩
  have h2_notMem_P₀ : (2 : TrivSqZeroExt ℤ (ZMod 2)) ∉ P₀ := by
    rw [hP₀_mem_iff, h2_eq]; decide
  have h2_zZero : ∀ K : Ideal (TrivSqZeroExt ℤ (ZMod 2)),
      (2 : TrivSqZeroExt ℤ (ZMod 2)) ∈ K → zZeroClosure (TrivSqZeroExt ℤ (ZMod 2)) K = ⊤ :=
    fun K h2K ↦ by
      have hmin2 : Ideal.minimalPrimeInter (2 : TrivSqZeroExt ℤ (ZMod 2)) = ⊤ := by
        rw [Ideal.minimalPrimeInter_def, eq_top_iff]; intro _ _; rw [Submodule.mem_sInf]
        rintro Q ⟨hQmin, h2Q⟩; rw [hmin_eq, Set.mem_singleton_iff] at hQmin
        exact False.elim (h2_notMem_P₀ (hQmin ▸ h2Q))
      rw [zZeroClosure_def, eq_top_iff]; intro _ _; rw [Submodule.mem_sInf]; intro J hJ
      exact (Ideal.isZZeroIdeal_iff_minimalPrimeInter_le.mp hJ.1 _ (hJ.2 h2K))
        (hmin2 ▸ Submodule.mem_top)
  have h2_mul_P₀ : ∀ L : Ideal (TrivSqZeroExt ℤ (ZMod 2)),
      L ≤ P₀ → (2 : TrivSqZeroExt ℤ (ZMod 2)) ∈ annihilator (TrivSqZeroExt ℤ (ZMod 2)) (L : Set _)
        :=
    fun L hL ↦ by
      rw [mem_annihilator_iff]; intro s hs
      have hs0 : s.fst = 0 := (hP₀_mem_iff s).mp (hL hs)
      ext
      · simp [hfst_mul, hs0]
      · simp only [hsnd_mul, h2_eq, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
          TrivSqZeroExt.snd_zero, hs0, smul_zero, add_zero]
        exact htwo_zmod2 s.snd
  refine ⟨TrivSqZeroExt ℤ (ZMod 2), inferInstance, ⟨fun I J hIJ ↦ ?_⟩, ⟨fun I _ ↦ ?_⟩, fun hPW ↦ ?_⟩
  · have hle : I ≤ P₀ ∨ J ≤ P₀ := by
      by_contra hnot; rw [not_or] at hnot
      have hx_ex : ∃ x ∈ I, x ∉ P₀ := by
        by_contra hall; push Not at hall; exact hnot.1 fun x hx ↦ hall x hx
      have hy_ex : ∃ y ∈ J, y ∉ P₀ := by
        by_contra hall; push Not at hall; exact hnot.2 fun y hy ↦ hall y hy
      obtain ⟨x, hxI, hxP⟩ := hx_ex; obtain ⟨y, hyJ, hyP⟩ := hy_ex
      rw [hP₀_mem_iff] at hxP hyP
      let z := TrivSqZeroExt.inl (2 * y.fst) * x
      have hz_eq : z = TrivSqZeroExt.inl (2 * x.fst) * y := by
        ext
        · simp [z, hfst_mul]; ring
        · simp only [z, hsnd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, smul_zero, add_zero,
            mul_comm (2 : ℤ), mul_smul, htwo_zmod2]
      have hz0 : z = 0 :=
        Ideal.mem_bot.mp (hIJ ▸ (⟨I.mul_mem_left _ hxI, hz_eq ▸ J.mul_mem_left _ hyJ⟩ : z ∈ I ⊓ J))
      have hfst0 : (2 * y.fst) * x.fst = 0 := by
        simpa [z, hfst_mul] using congrArg TrivSqZeroExt.fst hz0
      exact (mul_eq_zero.mp hfst0).elim (mul_ne_zero (by decide : (2 : ℤ) ≠ 0) hyP) hxP
    rcases hle with hI | hJ
    · exact h2_zZero _ (Submodule.mem_sup_left (h2_mul_P₀ I hI))
    · exact h2_zZero _ (Submodule.mem_sup_right (h2_mul_P₀ J hJ))
  · by_cases hIbot : I = ⊥
    · subst hIbot; exact ⟨0, Ideal.zero_mem _, by ext r; simp⟩
    · by_cases hIP₀ : I ≤ P₀
      · have hIeq : I = P₀ := by
          refine le_antisymm hIP₀ fun x hx ↦ ?_
          have hx0 : x.fst = 0 := (hP₀_mem_iff x).mp hx
          have hne : ∃ y ∈ I, y ≠ 0 := by
            by_contra hall; push Not at hall
            exact hIbot (eq_bot_iff.mpr fun y hy ↦ Ideal.mem_bot.mpr (hall y hy))
          obtain ⟨y, hyI, hy0⟩ := hne
          have hy_fst : y.fst = 0 := (hP₀_mem_iff y).mp (hIP₀ hyI)
          have hy_snd : y.snd = 1 := by
            rcases hzmod2 y.snd with h0 | h1
            · exact False.elim (hy0 (TrivSqZeroExt.ext hy_fst h0))
            · exact h1
          rcases hzmod2 x.snd with hx1 | hx1
          · exact (TrivSqZeroExt.ext (hx0.trans TrivSqZeroExt.fst_zero.symm)
              (hx1.trans TrivSqZeroExt.snd_zero.symm)).symm ▸ I.zero_mem
          · exact (TrivSqZeroExt.ext (hx0.trans hy_fst.symm) (hx1.trans hy_snd.symm)).symm ▸ hyI
        subst hIeq
        refine ⟨TrivSqZeroExt.inr 1, by simp [P₀], ?_⟩
        ext r; rw [mem_annihilator_iff, mem_elemAnnihilator_iff]
        refine ⟨fun h ↦ h _ (by simp [P₀]), fun hr1 s hs ↦ ?_⟩
        have hs0 : s.fst = 0 := (hP₀_mem_iff s).mp hs
        have hr_even : r.fst • (1 : ZMod 2) = 0 := by
          simpa [hsnd_mul] using congrArg TrivSqZeroExt.snd hr1
        ext
        · simp [hfst_mul, hs0]
        · simp only [hsnd_mul, hs0]
          rcases hzmod2 s.snd with hs1 | hs1
          · simp [hs1]
          · simp [hs1, hr_even]
      · by_cases hodd : ∃ b ∈ I, b.fst % 2 ≠ 0
        · obtain ⟨b, hbI, hb_odd⟩ := hodd
          have hann_bot : elemAnnihilator (TrivSqZeroExt ℤ (ZMod 2)) b = ⊥ := by
            rw [eq_bot_iff]; intro r hr; rw [mem_elemAnnihilator_iff] at hr
            have hrfst : r.fst = 0 :=
              (mul_eq_zero.mp (by
                simpa [hfst_mul] using congrArg TrivSqZeroExt.fst hr)).resolve_right (by omega)
            have hsnd : b.fst • r.snd = 0 := by
              simpa [hsnd_mul, hrfst] using congrArg TrivSqZeroExt.snd hr
            rcases hzmod2 r.snd with hr0 | hr1
            · exact Ideal.mem_bot.mpr (TrivSqZeroExt.ext hrfst hr0)
            · exfalso
              have hmod : b.fst % 2 = 1 ∨ b.fst % 2 = -1 := by omega
              have h2z : (2 : ZMod 2) = 0 := rfl
              have hcast : (b.fst : ZMod 2) = 1 := by
                rw [← Int.emod_add_mul_ediv b.fst 2]
                push_cast
                rw [h2z, zero_mul, add_zero]
                rcases hmod with h1 | hm1
                · simp [h1]
                · rw [hm1]; decide
              have hsmul : b.fst • (1 : ZMod 2) = 1 := by rw [zsmul_eq_mul, mul_one, hcast]
              exact one_ne_zero (hsmul.symm.trans (hr1 ▸ hsnd))
          refine ⟨b, hbI, ?_⟩
          rw [hann_bot, eq_bot_iff]
          intro r hr
          rw [← hann_bot]
          exact mem_elemAnnihilator_iff.mpr ((mem_annihilator_iff.mp hr) b hbI)
        · push Not at hodd
          have hb_ex : ∃ b ∈ I, b ∉ P₀ := by
            by_contra hall; push Not at hall; exact hIP₀ fun b hb ↦ hall b hb
          obtain ⟨b, hbI, hbP₀⟩ := hb_ex
          have hbfst : b.fst ≠ 0 := (hP₀_mem_iff b).not.mp hbP₀
          refine ⟨b, hbI, le_antisymm (fun r hr ↦ ?_) (fun r hr ↦ ?_)⟩
          · have hrb : r * b = 0 := (mem_annihilator_iff.mp hr) b hbI
            have hrfst : r.fst = 0 :=
              (mul_eq_zero.mp (by
                simpa [hfst_mul] using congrArg TrivSqZeroExt.fst hrb)).resolve_right hbfst
            rw [mem_elemAnnihilator_iff]; ext
            · simp [hfst_mul, hrfst]
            · obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero (hodd b hbI)
              simp only [hsnd_mul, hrfst, zero_smul, zero_add, hk, mul_comm 2 k, mul_smul,
                htwo_zmod2, smul_zero, TrivSqZeroExt.snd_zero]
          · rw [mem_elemAnnihilator_iff] at hr
            have hrfst : r.fst = 0 :=
              (mul_eq_zero.mp (by
                simpa [hfst_mul] using congrArg TrivSqZeroExt.fst hr)).resolve_right hbfst
            rw [mem_annihilator_iff]; intro s hsI
            obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero (hodd s hsI)
            ext
            · simp [hfst_mul, hrfst]
            · simp only [hsnd_mul, hrfst, zero_smul, zero_add, hk, mul_comm 2 k, mul_smul,
                htwo_zmod2, smul_zero, TrivSqZeroExt.snd_zero]
  · let a : TrivSqZeroExt ℤ (ZMod 2) := 2
    let b : TrivSqZeroExt ℤ (ZMod 2) := TrivSqZeroExt.inr 1
    have hab : Ideal.span {a} ⊓ Ideal.span {b} = ⊥ := by
      rw [eq_bot_iff]; intro z hz
      rw [Submodule.mem_inf, Ideal.mem_span_singleton, Ideal.mem_span_singleton] at hz
      obtain ⟨⟨c, rfl⟩, ⟨d, hcd⟩⟩ := hz
      have hfst : (a * c).fst = 0 := by
        have h1 := congrArg TrivSqZeroExt.fst hcd
        simpa [b, hfst_mul] using h1
      have hcfst : c.fst = 0 := by
        have h2 : 2 * c.fst = 0 := by simpa [a, hfst_mul, h2_eq] using hfst
        omega
      rw [Ideal.mem_bot]; ext
      · exact hfst
      · simp only [a, hsnd_mul, h2_eq, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
          TrivSqZeroExt.snd_zero, hcfst, smul_zero, add_zero, htwo_zmod2]
    obtain ⟨r, hr_mem, hr_reg⟩ := hPW.exists_regular_add_elemAnnihilator hab
    rw [Submodule.mem_sup] at hr_mem; obtain ⟨u, hu, v, hv, rfl⟩ := hr_mem
    rw [mem_elemAnnihilator_iff] at hu hv
    have hufst : u.fst = 0 := by
      have h1 : u.fst * 2 = 0 := by simpa [a, hfst_mul, h2_eq] using congrArg TrivSqZeroExt.fst hu
      omega
    have hvsnd : v.fst • (1 : ZMod 2) = 0 := by
      simpa [b, hsnd_mul] using congrArg TrivSqZeroExt.snd hv
    have hbr : b * (u + v) = 0 := by
      ext
      · simp [b, hfst_mul]
      · simp only [b, hsnd_mul, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
          TrivSqZeroExt.fst_add, hufst, zero_add, zero_smul, TrivSqZeroExt.snd_zero]
        exact hvsnd
    have hb0 : b = 0 := (mem_nonZeroDivisors_iff_right.mp hr_reg) b hbr
    have h10 : (1 : ZMod 2) = 0 := by simpa [b] using congrArg TrivSqZeroExt.snd hb0
    exact one_ne_zero h10

/-- **Proposition 4.11(2)**: Every commutative left $PP$-ring is a $UPW$-ring. -/
theorem isUPWRing_of_isLeftPP {R : Type*} [CommRing R] (hPP : Ring.IsLeftPP R) :
    IsUPWRing R := by
  refine ⟨fun a b hab ↦ ?_⟩
  obtain ⟨e, he_idem, he_ann⟩ := Ring.isLeftPP_iff.mp hPP a
  obtain ⟨f, hf_idem, hf_ann⟩ := Ring.isLeftPP_iff.mp hPP b
  have hab0 : a * b = 0 := by
    have hm : a * b ∈ Ideal.span {a} ⊓ Ideal.span {b} :=
      ⟨Ideal.mem_span_singleton.mpr ⟨b, rfl⟩, Ideal.mem_span_singleton.mpr ⟨a, mul_comm a b⟩⟩
    rwa [hab, Ideal.mem_bot] at hm
  have hb_span : b ∈ Ideal.span {e} := by
    rw [← he_ann, Ring.mem_leftAnnihilator]; intro s hs
    obtain rfl := Set.mem_singleton_iff.mp hs; rw [mul_comm]; exact hab0
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hb_span
  have hbe : (e * r) * e = e * r := by rw [mul_right_comm, he_idem.eq]
  let u : R := e + f - e * f
  have hu_mem : u ∈ elemAnnihilator R a ⊔ elemAnnihilator R (e * r) := by
    change u ∈ Ring.leftAnnihilator {a} ⊔ Ring.leftAnnihilator {e * r}
    rw [he_ann, hf_ann, show u = e + (1 - e) * f by dsimp only [u]; ring]
    exact Submodule.add_mem_sup (Ideal.mem_span_singleton_self e)
      (Ideal.mem_span_singleton.mpr ⟨1 - e, mul_comm _ _⟩)
  have h1u_ann : 1 - u ∈ Ring.leftAnnihilator {e * r} := by
    rw [Ring.mem_leftAnnihilator]; intro s hs; obtain rfl := Set.mem_singleton_iff.mp hs
    rw [show (1 - u) * (e * r) = (1 - f) * (e * r - (e * r) * e) by dsimp only [u]; ring,
      hbe, sub_self, mul_zero]
  rw [hf_ann, Ideal.mem_span_singleton] at h1u_ann; obtain ⟨s, hs⟩ := h1u_ann
  have h1u_eq0 : 1 - u = 0 := by
    calc 1 - u = f * s := hs
      _ = (f * f) * s := by rw [hf_idem.eq]
      _ = f * (1 - u) := by rw [mul_assoc, ← hs]
      _ = (1 - e) * (f - f * f) := by dsimp only [u]; ring
      _ = 0 := by rw [hf_idem.eq, sub_self, mul_zero]
  exact ⟨u, hu_mem, (sub_eq_zero.mp h1u_eq0) ▸ isUnit_one⟩

/-- **Proposition 4.11(3a)**: Every commutative Baer ring is an Ikeda--Nakayama ring
($IN$-ring). -/
theorem isINRing_of_isBaer {R : Type*} [CommRing R] (hBaer : Ring.IsBaer R) : IsINRing R := by
  rw [isINRing_iff]; intro I J
  refine le_antisymm (fun x hx ↦ ?_) (sup_le ?_ ?_)
  · obtain ⟨f, hf_idem, hf_ann⟩ :=
      Ring.IsBaer.exists_isIdempotentElem_leftAnnihilator {y : R | ∃ a ∈ I, y = x * a}
    have hfx : f * x ∈ annihilator R (I : Set R) := by
      rw [mem_annihilator_iff]; intro a haI
      have hf_mem : f ∈ Ring.leftAnnihilator {y : R | ∃ a ∈ I, y = x * a} :=
        hf_ann ▸ Ideal.subset_span (Set.mem_singleton f)
      rw [mul_assoc]; exact Ring.mem_leftAnnihilator.mp hf_mem (x * a) ⟨a, haI, rfl⟩
    have h1fx : (1 - f) * x ∈ annihilator R (J : Set R) := by
      rw [mem_annihilator_iff]; intro b hbJ
      have hb_ann : b ∈ Ring.leftAnnihilator {y : R | ∃ a ∈ I, y = x * a} := by
        rw [Ring.mem_leftAnnihilator]; rintro _ ⟨a, haI, rfl⟩
        rw [show b * (x * a) = x * (b * a) by ring]
        exact (mem_annihilator_iff.mp hx) (b * a) ⟨I.mul_mem_left b haI, J.mul_mem_right a hbJ⟩
      rw [hf_ann, Ideal.mem_span_singleton] at hb_ann; obtain ⟨r, rfl⟩ := hb_ann
      calc ((1 - f) * x) * (f * r) = r * ((f - f * f) * x) := by ring
        _ = 0 := by rw [hf_idem.eq, sub_self, zero_mul, mul_zero]
    rw [show x = f * x + (1 - f) * x by ring]
    exact Submodule.add_mem_sup hfx h1fx
  · intro x hx; rw [mem_annihilator_iff] at hx ⊢; exact fun y hy ↦ hx y hy.1
  · intro x hx; rw [mem_annihilator_iff] at hx ⊢; exact fun y hy ↦ hx y hy.2

/-- **Proposition 4.11(3b)**: Every commutative $IN$-ring is a $UW$-ring (in particular, every
reduced $IN$-ring is a $UW$-ring). -/
theorem IsINRing.isUWRing {R : Type*} [CommRing R] (hIN : IsINRing R) : IsUWRing R := by
  refine ⟨fun I J hIJ ↦ ?_⟩
  have htop : annihilator R (I : Set R) ⊔ annihilator R (J : Set R) = ⊤ := by
    rw [← hIN.annihilator_inf I J, hIJ]; ext r; simp
  refine ⟨1, ?_, isUnit_one⟩; rw [htop]; exact Submodule.mem_top

/-- **Proposition 4.11(3c)**: Every commutative $IN$-ring is a $UPW$-ring (in particular, every
reduced $IN$-ring is a $UPW$-ring). -/
theorem IsINRing.isUPWRing {R : Type*} [CommRing R] (hIN : IsINRing R) : IsUPWRing R :=
  hIN.isUWRing.isUPWRing

/-- **Proposition 4.11(3d)**: Every commutative Baer ring is a $UW$-ring. -/
theorem isUWRing_of_isBaer {R : Type*} [CommRing R] (hBaer : Ring.IsBaer R) : IsUWRing R :=
  (isINRing_of_isBaer hBaer).isUWRing

/-- **Proposition 4.11(3e)**: Every commutative Baer ring is a $UPW$-ring. -/
theorem isUPWRing_of_isBaer {R : Type*} [CommRing R] (hBaer : Ring.IsBaer R) : IsUPWRing R :=
  (isINRing_of_isBaer hBaer).isUPWRing

end Proposition4_9To4_11

end Papers.arxiv_2509_07830
