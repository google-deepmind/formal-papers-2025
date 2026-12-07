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

public import Papers.arxiv_2509_07830.Examples
public import Papers.arxiv_2509_07830.Rings
public import Papers.arxiv_2509_07830.SingleNonIsolated

/-!
# Bounded Subrings, Co-Normal Lattices, and Separating Examples (Section 4)

This module completes the formalization of Section 4 of A. R. Aliabad and A. Taherifar,
*An extension of $F$-spaces and its applications* (`arXiv:2509.07830`):

- **Proposition 4.12**: transfer of $PW$ and $UPW$ between a reduced commutative
  $f$-ring $R$ with bounded inversion and its bounded subring $R^*$ (`isPWRing_iff_boundedPart`,
  `isUPWRing_iff_boundedPart`),
- **Theorem 4.13**: $C(X, \mathbb{R})$ is a $PW$-ring if and only if $X$ is a
  $WCF$-space if and only if $C^*(X, \mathbb{R})$ is a $PW$-ring
  (`isPWRing_continuousMap_iff_isWCFSpace`, `isPWRing_boundedSubring_iff_isWCFSpace`),
- **Propositions 4.14 & 4.15 and Corollary 4.16**: co-normality of
  the lattices $BZ^\circ(R)$ and $BZ(R)$ and their specializations to $C(X, \mathbb{R})$,
- **Example 4.17**: explicit separating examples distinguishing $W$-, $UW$-, $PW$-, and $UPW$-rings.

## Source correspondence

- `AN_EXTENSION_OF_F-SP.new.tex`: Proposition 4.12, Theorem 4.13, Propositions 4.14 & 4.15,
  Corollary 4.16, and Example 4.17.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2509_07830

open Filter Set Topology
open scoped BoundedContinuousFunction Papers.arxiv_2509_07830

/-! ### 5. Bounded Subring Transfer (Proposition 4.12) and Theorem 4.13 -/

section Proposition4_12AndTheorem4_13

section BoundedPartHelpers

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

section FRingBoundedHelpers

variable {R : Type*} [CommRing R] [Lattice R] [Ring.IsFRing R]

private lemma elemAnnihilator_sq_add_sq_regular [IsReduced R] {c d : R}
    (hcd : c + d ∈ nonZeroDivisors R) : c ^ 2 + d ^ 2 ∈ nonZeroDivisors R := by
  rw [mem_nonZeroDivisors_iff_right] at hcd ⊢; intro r hr
  have hr_ann := mem_elemAnnihilator_iff.mpr hr
  rw [elemAnnihilator_sq_add_sq, Submodule.mem_inf, mem_elemAnnihilator_iff,
    mem_elemAnnihilator_iff] at hr_ann
  exact hcd r (by rw [mul_add, hr_ann.1, hr_ann.2, add_zero])

private lemma mul_inv_mem_boundedPart_of_abs_le {x a : R} (ha : 1 ≤ a)
    (hxa : |x| ≤ a) (u : Rˣ) (hu : (u : R) = a) : x * (u⁻¹ : Rˣ).1 ∈ boundedPart R := by
  have hinv : 0 ≤ (u⁻¹ : Rˣ).1 := by
    have hmul : (u⁻¹ : Rˣ).1 = a * ((u⁻¹ : Rˣ).1) ^ 2 := by
      rw [← hu, sq, ← mul_assoc, u.mul_inv, one_mul]
    rw [hmul]; exact mul_nonneg (zero_le_one.trans ha) (Ring.IsFRing.sq_nonneg _)
  have hle1 : x * (u⁻¹ : Rˣ).1 ≤ 1 := by
    rw [mul_comm]; exact (mul_le_mul_of_nonneg_left ((le_abs_self x).trans hxa) hinv).trans
      (by rw [← hu, mul_comm, u.mul_inv])
  have hle2 : -(x * (u⁻¹ : Rˣ).1) ≤ 1 := by
    rw [show -(x * (u⁻¹ : Rˣ).1) = (u⁻¹ : Rˣ).1 * (-x) by ring]
    exact (mul_le_mul_of_nonneg_left ((neg_le_abs x).trans hxa) hinv).trans
      (by rw [← hu, mul_comm, u.mul_inv])
  exact mem_boundedPart_iff.mpr ⟨1, by rw [Nat.cast_one]; exact sup_le hle1 hle2⟩

private noncomputable def unitOneAddAbs [HasBoundedInversion R] (x : R) : Rˣ :=
  Classical.choose (HasBoundedInversion.isUnit_of_one_le (1 + |x|)
    (le_add_of_nonneg_right (abs_nonneg x)))

private lemma unitOneAddAbs_spec [HasBoundedInversion R] (x : R) :
    ((unitOneAddAbs x : Rˣ) : R) = 1 + |x| :=
  Classical.choose_spec (HasBoundedInversion.isUnit_of_one_le (1 + |x|)
    (le_add_of_nonneg_right (abs_nonneg x)))

private noncomputable def divOneAddAbs [HasBoundedInversion R] (x : R) : boundedPart R :=
  ⟨x * ((unitOneAddAbs x)⁻¹ : Rˣ).1,
    mul_inv_mem_boundedPart_of_abs_le (le_add_of_nonneg_right (abs_nonneg x))
      (le_add_of_nonneg_left zero_le_one)
      (unitOneAddAbs x) (unitOneAddAbs_spec x)⟩

private lemma coe_divOneAddAbs_mul [HasBoundedInversion R] (x : R) :
    (1 + |x|) * (divOneAddAbs x : R) = x := by
  change (1 + |x|) * (x * ((unitOneAddAbs x)⁻¹ : Rˣ).1) = x
  rw [← unitOneAddAbs_spec, mul_left_comm, Units.mul_inv, mul_one]

private lemma divOneAddAbs_mul_eq_zero_of_mul_eq_zero [HasBoundedInversion R] {a b : R}
    (hab0 : a * b = 0) : divOneAddAbs a * divOneAddAbs b = 0 := by
  apply Subtype.ext; change (divOneAddAbs a : R) * (divOneAddAbs b : R) = 0
  have hmul : ((unitOneAddAbs a : Rˣ) : R) * ((unitOneAddAbs b : Rˣ) : R) *
      ((divOneAddAbs a : R) * (divOneAddAbs b : R)) = 0 := by
    rw [unitOneAddAbs_spec, unitOneAddAbs_spec,
      show (1 + |a|) * (1 + |b|) * ((divOneAddAbs a : R) * (divOneAddAbs b : R)) =
        ((1 + |a|) * (divOneAddAbs a : R)) * ((1 + |b|) * (divOneAddAbs b : R)) by ring,
      coe_divOneAddAbs_mul, coe_divOneAddAbs_mul, hab0]
  have h1 := congrArg (((unitOneAddAbs a)⁻¹ : Rˣ).1 * ((unitOneAddAbs b)⁻¹ : Rˣ).1 * ·) hmul
  rw [mul_zero, show ((unitOneAddAbs a)⁻¹ : Rˣ).1 * ((unitOneAddAbs b)⁻¹ : Rˣ).1 *
      (((unitOneAddAbs a : Rˣ) : R) * ((unitOneAddAbs b : Rˣ) : R) *
        ((divOneAddAbs a : R) * (divOneAddAbs b : R))) =
      (((unitOneAddAbs a)⁻¹ : Rˣ).1 * (unitOneAddAbs a : Rˣ)) *
      (((unitOneAddAbs b)⁻¹ : Rˣ).1 * (unitOneAddAbs b : Rˣ)) *
      ((divOneAddAbs a : R) * (divOneAddAbs b : R)) by ring,
    (unitOneAddAbs a).inv_mul, (unitOneAddAbs b).inv_mul, one_mul, one_mul] at h1
  exact h1

private lemma coe_mem_elemAnnihilator_of_divOneAddAbs [HasBoundedInversion R] {h' : boundedPart R}
    {a : R} (hh' : h' ∈ elemAnnihilator (boundedPart R) (divOneAddAbs a)) :
    (h' : R) ∈ elemAnnihilator R a := by
  have h0 : (h' : R) * (divOneAddAbs a : R) = 0 :=
    congrArg Subtype.val (mem_elemAnnihilator_iff.mp hh')
  rw [mem_elemAnnihilator_iff, ← coe_divOneAddAbs_mul a,
    show (h' : R) * ((1 + |a|) * (divOneAddAbs a : R)) =
      ((h' : R) * (divOneAddAbs a : R)) * (1 + |a|) by ring, h0, zero_mul]

private lemma mem_nonZeroDivisors_boundedPart_iff [HasBoundedInversion R]
    (c : boundedPart R) :
    c ∈ nonZeroDivisors (boundedPart R) ↔ (c : R) ∈ nonZeroDivisors R := by
  rw [mem_nonZeroDivisors_iff_right, mem_nonZeroDivisors_iff_right]
  refine ⟨fun hc r hr ↦ ?_, fun hc r hr ↦ Subtype.ext (hc (r : R) (congrArg Subtype.val hr))⟩
  have hrc' : divOneAddAbs r * c = 0 := by
    apply Subtype.ext; change (divOneAddAbs r : R) * (c : R) = 0
    have h1 : ((unitOneAddAbs r : Rˣ) : R) * ((divOneAddAbs r : R) * (c : R)) = 0 := by
      rw [unitOneAddAbs_spec, ← mul_assoc, coe_divOneAddAbs_mul, hr]
    have h2 := congrArg (((unitOneAddAbs r)⁻¹ : Rˣ).1 * ·) h1
    rw [mul_zero, ← mul_assoc, (unitOneAddAbs r).inv_mul, one_mul] at h2
    exact h2
  have hr'0 : (divOneAddAbs r : R) = 0 := congrArg Subtype.val (hc (divOneAddAbs r) hrc')
  rw [← coe_divOneAddAbs_mul r, hr'0, mul_zero]

end FRingBoundedHelpers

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

end BoundedPartHelpers

/-- **Proposition 4.12(1) (part 1)**: For a reduced commutative $f$-ring $R$ with
bounded inversion, $R$ is a $PW$-ring if and only if its bounded subring $R^*$ is a $PW$-ring. -/
theorem isPWRing_iff_boundedPart {R : Type*} [CommRing R] [Lattice R] [IsReduced R]
    [Ring.IsFRing R] [HasBoundedInversion R] :
    IsPWRing R ↔ IsPWRing (boundedPart R) := by
  have : IsReduced (boundedPart R) :=
    ⟨fun x ⟨k, hk⟩ ↦ Subtype.ext (eq_zero_of_pow_eq_zero (congrArg Subtype.val hk))⟩
  refine ⟨fun hPW ↦ ⟨fun a' b' hab' ↦ ?_⟩, fun hPW' ↦ ⟨fun a b hab ↦ ?_⟩⟩
  · have hab0 : (a' : R) * (b' : R) = 0 :=
      congrArg Subtype.val ((span_singleton_inf_eq_bot_iff_mul_eq_zero a' b').mp hab')
    obtain ⟨r, hr_mem, hr_reg⟩ := hPW.exists_regular_add_elemAnnihilator
      ((span_singleton_inf_eq_bot_iff_mul_eq_zero (a' : R) (b' : R)).mpr hab0)
    rw [Submodule.mem_sup] at hr_mem; obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := hr_mem
    have hsq_reg : h₁ ^ 2 + h₂ ^ 2 ∈ nonZeroDivisors R := elemAnnihilator_sq_add_sq_regular hr_reg
    let w : R := 1 + (h₁ ^ 2 + h₂ ^ 2)
    have hw_ge : 1 ≤ w := le_add_of_nonneg_right
      (add_nonneg (Ring.IsFRing.sq_nonneg h₁) (Ring.IsFRing.sq_nonneg h₂))
    obtain ⟨uw, huw⟩ := HasBoundedInversion.isUnit_of_one_le w hw_ge
    let k₁ : boundedPart R := ⟨h₁ ^ 2 * (uw⁻¹ : Rˣ).1,
      mul_inv_mem_boundedPart_of_abs_le hw_ge
        (by rw [abs_of_nonneg (Ring.IsFRing.sq_nonneg h₁)]
            exact (le_add_of_nonneg_right (Ring.IsFRing.sq_nonneg h₂)).trans
              (le_add_of_nonneg_left zero_le_one)) uw huw⟩
    let k₂ : boundedPart R := ⟨h₂ ^ 2 * (uw⁻¹ : Rˣ).1,
      mul_inv_mem_boundedPart_of_abs_le hw_ge
        (by rw [abs_of_nonneg (Ring.IsFRing.sq_nonneg h₂)]
            exact (le_add_of_nonneg_left (Ring.IsFRing.sq_nonneg h₁)).trans
              (le_add_of_nonneg_left zero_le_one)) uw huw⟩
    have hk₁_ann : k₁ ∈ elemAnnihilator (boundedPart R) a' := mem_elemAnnihilator_iff.mpr (by
      apply Subtype.ext; change (h₁ ^ 2 * (uw⁻¹ : Rˣ).1) * (a' : R) = 0
      rw [show (h₁ ^ 2 * (uw⁻¹ : Rˣ).1) * (a' : R) = (h₁ * (a' : R)) * (h₁ * (uw⁻¹ : Rˣ).1) by ring,
        mem_elemAnnihilator_iff.mp hh₁, zero_mul])
    have hk₂_ann : k₂ ∈ elemAnnihilator (boundedPart R) b' := mem_elemAnnihilator_iff.mpr (by
      apply Subtype.ext; change (h₂ ^ 2 * (uw⁻¹ : Rˣ).1) * (b' : R) = 0
      rw [show (h₂ ^ 2 * (uw⁻¹ : Rˣ).1) * (b' : R) = (h₂ * (b' : R)) * (h₂ * (uw⁻¹ : Rˣ).1) by ring,
        mem_elemAnnihilator_iff.mp hh₂, zero_mul])
    refine ⟨k₁ + k₂, Submodule.add_mem_sup hk₁_ann hk₂_ann, ?_⟩
    rw [mem_nonZeroDivisors_boundedPart_iff, mem_nonZeroDivisors_iff_right]; intro c hc
    change c * (h₁ ^ 2 * (uw⁻¹ : Rˣ).1 + h₂ ^ 2 * (uw⁻¹ : Rˣ).1) = 0 at hc
    have hmul_uw : c * (h₁ ^ 2 + h₂ ^ 2) = 0 := by
      have h0 := congrArg (· * (uw : Rˣ).1) hc
      rw [zero_mul, show c * (h₁ ^ 2 * (uw⁻¹ : Rˣ).1 + h₂ ^ 2 * (uw⁻¹ : Rˣ).1) * (uw : Rˣ).1 =
        c * (h₁ ^ 2 + h₂ ^ 2) * ((uw⁻¹ : Rˣ).1 * (uw : Rˣ)) by ring, uw.inv_mul, mul_one] at h0
      exact h0
    exact (mem_nonZeroDivisors_iff_right.mp hsq_reg) c hmul_uw
  · obtain ⟨r', hr'_mem, hr'_reg⟩ := hPW'.exists_regular_add_elemAnnihilator
      ((span_singleton_inf_eq_bot_iff_mul_eq_zero _ _).mpr
        (divOneAddAbs_mul_eq_zero_of_mul_eq_zero
          ((span_singleton_inf_eq_bot_iff_mul_eq_zero a b).mp hab)))
    rw [Submodule.mem_sup] at hr'_mem; obtain ⟨h₁', hh₁', h₂', hh₂', rfl⟩ := hr'_mem
    exact ⟨(h₁' : R) + (h₂' : R), Submodule.add_mem_sup
      (coe_mem_elemAnnihilator_of_divOneAddAbs hh₁')
      (coe_mem_elemAnnihilator_of_divOneAddAbs hh₂'),
      (mem_nonZeroDivisors_boundedPart_iff (h₁' + h₂')).mp hr'_reg⟩

/-- **Proposition 4.12(2) (part 2)**: For a reduced commutative $f$-ring $R$ with
bounded inversion, $R$ is a $UPW$-ring if and only if its bounded subring $R^*$ is a $UPW$-ring. -/
theorem isUPWRing_iff_boundedPart {R : Type*} [CommRing R] [Lattice R] [IsReduced R]
    [Ring.IsFRing R] [HasBoundedInversion R] :
    IsUPWRing R ↔ IsUPWRing (boundedPart R) := by
  have : IsReduced (boundedPart R) :=
    ⟨fun x ⟨k, hk⟩ ↦ Subtype.ext (eq_zero_of_pow_eq_zero (congrArg Subtype.val hk))⟩
  have : Ring.IsFRing (boundedPart R) := isFRing_boundedPart
  have : HasBoundedInversion (boundedPart R) := hasBoundedInversion_boundedPart
  refine ⟨fun hUPW ↦ ⟨fun a' b' hab' ↦ ?_⟩, fun hUPW' ↦ ⟨fun a b hab ↦ ?_⟩⟩
  · have hab0 : (a' : R) * (b' : R) = 0 :=
      congrArg Subtype.val ((span_singleton_inf_eq_bot_iff_mul_eq_zero a' b').mp hab')
    obtain ⟨r, hr_mem, hr_unit⟩ := hUPW.exists_isUnit_add_elemAnnihilator
      ((span_singleton_inf_eq_bot_iff_mul_eq_zero (a' : R) (b' : R)).mpr hab0)
    rw [Submodule.mem_sup] at hr_mem; obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := hr_mem
    obtain ⟨u, hu⟩ := hr_unit
    let e₁ : R := h₁ * (u⁻¹ : Rˣ).1; let e₂ : R := h₂ * (u⁻¹ : Rˣ).1
    have he12 : e₁ + e₂ = 1 := by
      dsimp only [e₁, e₂]; rw [← add_mul, ← hu, u.mul_inv]
    let p₁ : R := e₁⁺ ⊓ 1; let p₂ : R := e₂⁺ ⊓ 1
    have hp₁_nonneg : 0 ≤ p₁ := le_inf (posPart_nonneg e₁) zero_le_one
    have hp₂_nonneg : 0 ≤ p₂ := le_inf (posPart_nonneg e₂) zero_le_one
    have hp₁_mem : p₁ ∈ boundedPart R := by
      refine mem_boundedPart_iff.mpr ⟨1, ?_⟩
      rw [Nat.cast_one, abs_of_nonneg hp₁_nonneg]
      exact inf_le_right
    have hp₂_mem : p₂ ∈ boundedPart R := by
      refine mem_boundedPart_iff.mpr ⟨1, ?_⟩
      rw [Nat.cast_one, abs_of_nonneg hp₂_nonneg]
      exact inf_le_right
    have hp₁_abs_le : |p₁| ≤ |e₁| := by
      rw [abs_of_nonneg hp₁_nonneg]
      exact inf_le_left.trans (posPart_add_negPart e₁ ▸ le_add_of_nonneg_right (negPart_nonneg e₁))
    have hp₂_abs_le : |p₂| ≤ |e₂| := by
      rw [abs_of_nonneg hp₂_nonneg]
      exact inf_le_left.trans (posPart_add_negPart e₂ ▸ le_add_of_nonneg_right (negPart_nonneg e₂))
    have hp₁_ann : (⟨p₁, hp₁_mem⟩ : boundedPart R) ∈ elemAnnihilator (boundedPart R) a' :=
      mem_elemAnnihilator_iff.mpr (by
        apply Subtype.ext; change p₁ * (a' : R) = 0; rw [mul_comm]
        have ha_e1 : (a' : R) ∈ elemAnnihilator R e₁ := mem_elemAnnihilator_iff.mpr (by
          dsimp only [e₁]; rw [← mul_assoc, mul_comm (a' : R) h₁,
            mem_elemAnnihilator_iff.mp hh₁, zero_mul])
        exact mem_elemAnnihilator_iff.mp (elemAnnihilator_anti_of_abs_le hp₁_abs_le ha_e1))
    have hp₂_ann : (⟨p₂, hp₂_mem⟩ : boundedPart R) ∈ elemAnnihilator (boundedPart R) b' :=
      mem_elemAnnihilator_iff.mpr (by
        apply Subtype.ext; change p₂ * (b' : R) = 0; rw [mul_comm]
        have hb_e2 : (b' : R) ∈ elemAnnihilator R e₂ := mem_elemAnnihilator_iff.mpr (by
          dsimp only [e₂]; rw [← mul_assoc, mul_comm (b' : R) h₂,
            mem_elemAnnihilator_iff.mp hh₂, zero_mul])
        exact mem_elemAnnihilator_iff.mp (elemAnnihilator_anti_of_abs_le hp₂_abs_le hb_e2))
    have hleR : (1 : R) ≤ p₁ + p₂ := by
      dsimp only [p₁, p₂]; rw [inf_add, add_inf, add_inf]
      refine le_inf (le_inf (he12 ▸ add_le_add (le_posPart e₁) (le_posPart e₂))
        (le_add_of_nonneg_left (posPart_nonneg e₁)))
        (le_inf (le_add_of_nonneg_right (posPart_nonneg e₂))
          (le_add_of_nonneg_right zero_le_one))
    obtain ⟨u_sum, hu_sum⟩ := HasBoundedInversion.isUnit_of_one_le (p₁ + p₂) hleR
    have hinv_mem : (u_sum⁻¹ : Rˣ).1 ∈ boundedPart R := by
      refine mem_boundedPart_iff.mpr ⟨1, ?_⟩
      have hpos : 0 ≤ (u_sum⁻¹ : Rˣ).1 := by
        have hmul : (u_sum⁻¹ : Rˣ).1 = (p₁ + p₂) * ((u_sum⁻¹ : Rˣ).1) ^ 2 := by
          rw [← hu_sum, sq, ← mul_assoc, u_sum.mul_inv, one_mul]
        rw [hmul]; exact mul_nonneg (zero_le_one.trans hleR) (Ring.IsFRing.sq_nonneg _)
      rw [Nat.cast_one, abs_of_nonneg hpos]
      have hle2 : (u_sum⁻¹ : Rˣ).1 ≤ (p₁ + p₂) * (u_sum⁻¹ : Rˣ).1 := by
        calc (u_sum⁻¹ : Rˣ).1 = (u_sum⁻¹ : Rˣ).1 * 1 := (mul_one _).symm
          _ ≤ (u_sum⁻¹ : Rˣ).1 * (p₁ + p₂) := mul_le_mul_of_nonneg_left hleR hpos
          _ = (p₁ + p₂) * (u_sum⁻¹ : Rˣ).1 := mul_comm _ _
      exact hle2.trans (by rw [← hu_sum, u_sum.mul_inv])
    have hu_bp : IsUnit (⟨p₁, hp₁_mem⟩ + ⟨p₂, hp₂_mem⟩ : boundedPart R) :=
      ⟨⟨⟨p₁, hp₁_mem⟩ + ⟨p₂, hp₂_mem⟩, ⟨(u_sum⁻¹ : Rˣ).1, hinv_mem⟩,
        Subtype.ext (by change (p₁ + p₂) * (u_sum⁻¹ : Rˣ).1 = 1; rw [← hu_sum, u_sum.mul_inv]),
        Subtype.ext (by change (u_sum⁻¹ : Rˣ).1 * (p₁ + p₂) = 1; rw [← hu_sum, u_sum.inv_mul])⟩,
        rfl⟩
    exact ⟨⟨p₁, hp₁_mem⟩ + ⟨p₂, hp₂_mem⟩, Submodule.add_mem_sup hp₁_ann hp₂_ann, hu_bp⟩
  · obtain ⟨r', hr'_mem, hr'_unit⟩ := hUPW'.exists_isUnit_add_elemAnnihilator
      ((span_singleton_inf_eq_bot_iff_mul_eq_zero _ _).mpr
        (divOneAddAbs_mul_eq_zero_of_mul_eq_zero
          ((span_singleton_inf_eq_bot_iff_mul_eq_zero a b).mp hab)))
    rw [Submodule.mem_sup] at hr'_mem; obtain ⟨h₁', hh₁', h₂', hh₂', rfl⟩ := hr'_mem
    exact ⟨(h₁' : R) + (h₂' : R), Submodule.add_mem_sup
      (coe_mem_elemAnnihilator_of_divOneAddAbs hh₁')
      (coe_mem_elemAnnihilator_of_divOneAddAbs hh₂'),
      hr'_unit.map (boundedPart R).subtype⟩

private lemma boundedSubring_eq_boundedPart (X : Type*) [TopologicalSpace X] :
    ContinuousMap.boundedSubring X = boundedPart C(X, ℝ) := by
  ext f
  simp only [ContinuousMap.mem_boundedSubring_iff, mem_boundedPart_iff]
  refine ⟨fun ⟨C, hC⟩ ↦ ?_, fun ⟨n, hn⟩ ↦ ⟨(n : ℝ), fun x ↦ hn x⟩⟩
  obtain ⟨n, hn⟩ := exists_nat_ge C; exact ⟨n, fun x ↦ (hC x).trans hn⟩

private lemma isPWRing_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (hR : IsPWRing R) : IsPWRing S := by
  refine ⟨fun a b hab ↦ ?_⟩
  have hab' : Ideal.span {e.symm a} ⊓ Ideal.span {e.symm b} = ⊥ := by
    rw [eq_bot_iff]; intro z hz
    rw [Submodule.mem_inf, Ideal.mem_span_singleton, Ideal.mem_span_singleton] at hz
    obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := hz
    have hmem : e z ∈ Ideal.span {a} ⊓ Ideal.span {b} :=
      ⟨Ideal.mem_span_singleton.mpr ⟨e c, by simpa using congrArg e hc⟩,
        Ideal.mem_span_singleton.mpr ⟨e d, by simpa using congrArg e hd⟩⟩
    rw [hab, Ideal.mem_bot] at hmem; rw [Ideal.mem_bot]; exact e.injective (by simpa using hmem)
  obtain ⟨r, hr_mem, hr_reg⟩ := hR.exists_regular_add_elemAnnihilator hab'
  rw [Submodule.mem_sup] at hr_mem; obtain ⟨u, hu, v, hv, rfl⟩ := hr_mem
  refine ⟨e (u + v), by
    rw [map_add]; exact Submodule.add_mem_sup
      (mem_elemAnnihilator_iff.mpr (by simpa using congrArg e (mem_elemAnnihilator_iff.mp hu)))
      (mem_elemAnnihilator_iff.mpr (by simpa using congrArg e (mem_elemAnnihilator_iff.mp hv))),
    mem_nonZeroDivisors_iff_right.mpr fun s hs ↦ e.symm.injective (by
      simpa using (mem_nonZeroDivisors_iff_right.mp hr_reg) (e.symm s)
        (e.injective (by simpa using hs)))⟩

/-- **Theorem 4.13(1) (parts 1 & 2)**: For a Tychonoff space $X$,
$C(X, \mathbb{R})$ is a $PW$-ring if and only if $X$ is a $WCF$-space. -/
theorem isPWRing_continuousMap_iff_isWCFSpace {X : Type*} [TopologicalSpace X] [T35Space X] :
    IsPWRing C(X, ℝ) ↔ IsWCFSpace X := by
  refine ⟨fun hPW ↦ ⟨fun A B hA hB hAB ↦ ?_⟩, fun hWCF ↦ ⟨fun f g hab ↦ ?_⟩⟩
  · obtain ⟨f, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hA
    obtain ⟨g, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hB
    have hfg : f * g = 0 := by
      ext x; simp only [ContinuousMap.mul_apply, ContinuousMap.zero_apply]
      by_cases hfx : f x = 0
      · rw [hfx, zero_mul]
      · have hgx : g x = 0 := by by_contra hgx; exact Set.disjoint_left.mp hAB hfx hgx
        rw [hgx, mul_zero]
    obtain ⟨h, hh_mem, hh_reg⟩ := hPW.exists_regular_add_elemAnnihilator
      ((span_singleton_inf_eq_bot_iff_mul_eq_zero f g).mpr hfg)
    rw [Submodule.mem_sup] at hh_mem; obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := hh_mem
    refine areSetSeparated_iff.mpr ⟨interior h₁.zeroSet,
      mem_zZeroSets_iff.mpr (isZZeroSet_iff.mpr ⟨h₁, rfl⟩),
      interior h₂.zeroSet, mem_zZeroSets_iff.mpr (isZZeroSet_iff.mpr ⟨h₂, rfl⟩),
      disjoint_interior_zeroSet_of_add_regular hh_reg, ?_, ?_⟩
    · refine interior_maximal (fun x hx ↦ ?_) f.isClosed_zeroSet.isOpen_compl
      have h0 := congrArg (fun ψ : C(X, ℝ) ↦ ψ x) (mem_elemAnnihilator_iff.mp hh₁)
      simp only [ContinuousMap.mul_apply, ContinuousMap.zero_apply] at h0
      exact (mul_eq_zero.mp h0).resolve_right hx
    · refine interior_maximal (fun x hx ↦ ?_) g.isClosed_zeroSet.isOpen_compl
      have h0 := congrArg (fun ψ : C(X, ℝ) ↦ ψ x) (mem_elemAnnihilator_iff.mp hh₂)
      simp only [ContinuousMap.mul_apply, ContinuousMap.zero_apply] at h0
      exact (mul_eq_zero.mp h0).resolve_right hx
  · have hfg : f * g = 0 := (span_singleton_inf_eq_bot_iff_mul_eq_zero f g).mp hab
    have hdisj : Disjoint (f.zeroSet)ᶜ (g.zeroSet)ᶜ := Set.disjoint_left.mpr fun x hfx hgx ↦ by
      have h0 := congrArg (fun ψ : C(X, ℝ) ↦ ψ x) hfg
      simp only [ContinuousMap.mul_apply, ContinuousMap.zero_apply, mul_eq_zero] at h0
      exact h0.elim hfx hgx
    obtain ⟨Z₁, hZ₁, Z₂, hZ₂, hZdisj, hfZ₁, hgZ₂⟩ := areSetSeparated_iff.mp (hWCF.separated_cozero
      (TopologicalSpace.mem_cozeroSets_iff.mpr ⟨f, rfl⟩)
      (TopologicalSpace.mem_cozeroSets_iff.mpr ⟨g, rfl⟩) hdisj)
    obtain ⟨f₁, rfl⟩ := isZZeroSet_iff.mp (mem_zZeroSets_iff.mp hZ₁)
    obtain ⟨g₁, rfl⟩ := isZZeroSet_iff.mp (mem_zZeroSets_iff.mp hZ₂)
    exact ⟨f₁ ^ 2 + g₁ ^ 2, Submodule.add_mem_sup
      (by rw [sq]; exact Ideal.mul_mem_left _ f₁ (mem_elemAnnihilator_iff.mpr (by
        ext x; simp only [ContinuousMap.mul_apply, ContinuousMap.zero_apply]
        by_cases hfx : f x = 0
        · rw [hfx, mul_zero]
        · rw [show f₁ x = 0 from interior_subset (hfZ₁ hfx), zero_mul])))
      (by rw [sq]; exact Ideal.mul_mem_left _ g₁ (mem_elemAnnihilator_iff.mpr (by
        ext x; simp only [ContinuousMap.mul_apply, ContinuousMap.zero_apply]
        by_cases hgx : g x = 0
        · rw [hgx, mul_zero]
        · rw [show g₁ x = 0 from interior_subset (hgZ₂ hgx), zero_mul]))),
      sq_add_sq_regular_of_disjoint_interior_zeroSet hZdisj⟩

/-- **Theorem 4.13(2) (parts 2 & 3)**: For a Tychonoff space $X$, the bounded
subring $C^*(X, \mathbb{R})$ is a $PW$-ring if and only if $X$ is a $WCF$-space. -/
theorem isPWRing_boundedSubring_iff_isWCFSpace {X : Type*} [TopologicalSpace X] [T35Space X] :
    IsPWRing (ContinuousMap.boundedSubring X) ↔ IsWCFSpace X := by
  let e := RingEquiv.subringCongr (boundedSubring_eq_boundedPart X)
  exact ⟨fun h ↦ isPWRing_continuousMap_iff_isWCFSpace.mp
      (isPWRing_iff_boundedPart.mpr (isPWRing_of_ringEquiv e h)),
    fun h ↦ isPWRing_of_ringEquiv e.symm
      (isPWRing_iff_boundedPart.mp (isPWRing_continuousMap_iff_isWCFSpace.mpr h))⟩

end Proposition4_12AndTheorem4_13

/-! ### 6. Co-Normality of $BZ^\circ(R)$ and $BZ(R)$ (Propositions 4.14–4.15 & Corollary 4.16) -/

section CoNormalLattices

private def bzZZeroElem {R : Type*} [CommRing R] (a : R) : BZZZeroIdeal R :=
  ⟨Ideal.minimalPrimeInter a, ⟨a, rfl⟩⟩

private lemma minimalPrimeInter_zero_eq_bot {R : Type*} [CommRing R] [IsReduced R] :
    Ideal.minimalPrimeInter (0 : R) = ⊥ := by
  ext y; simp only [Ideal.mem_minimalPrimeInter_iff, Ideal.mem_bot]
  refine ⟨fun hy ↦ ?_, fun hy P _ _ ↦ hy ▸ P.zero_mem⟩
  have hnil : y ∈ sInf (minimalPrimes R) := Submodule.mem_sInf.mpr fun P hP ↦ hy hP P.zero_mem
  rw [Ideal.sInf_minimalPrimes, Ideal.radical_bot_of_isReduced] at hnil; exact Ideal.mem_bot.mp hnil

private lemma bzZZeroIdeal_bot_eq {R : Type*} [CommRing R] [Lattice R] [IsReduced R]
    [Ring.IsFRing R] : (⊥ : BZZZeroIdeal R) = bzZZeroElem 0 :=
  Subtype.ext bzZZeroIdeal_bot_val

private lemma bzZZeroIdeal_top_eq {R : Type*} [CommRing R] [Lattice R] [IsReduced R]
    [Ring.IsFRing R] : (⊤ : BZZZeroIdeal R) = bzZZeroElem 1 :=
  Subtype.ext bzZZeroIdeal_top_val

private lemma bzZZeroElem_eq_bot_iff {R : Type*} [CommRing R] [Lattice R] [IsReduced R]
    [Ring.IsFRing R] (a : R) : bzZZeroElem a = ⊥ ↔ a = 0 := by
  rw [bzZZeroIdeal_bot_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hmem : a ∈ (bzZZeroElem a).1 := Ideal.mem_minimalPrimeInter_self a
  rw [h] at hmem; change a ∈ Ideal.minimalPrimeInter (0 : R) at hmem
  rw [minimalPrimeInter_zero_eq_bot, Ideal.mem_bot] at hmem; exact hmem

private lemma bzZZeroElem_eq_top_iff {R : Type*} [CommRing R] [Lattice R] [IsReduced R]
    [Ring.IsFRing R] (a : R) : bzZZeroElem a = ⊤ ↔ a ∈ nonZeroDivisors R := by
  rw [bzZZeroIdeal_top_eq]
  refine ⟨fun h ↦ regular_of_one_mem_minimalPrimeInter
      (by
        have h1 := Ideal.mem_minimalPrimeInter_self (1 : R)
        have hval := congrArg Subtype.val h
        change (bzZZeroElem a).1 = Ideal.minimalPrimeInter (1 : R) at hval
        change (1 : R) ∈ (bzZZeroElem a).1
        rw [hval]; exact h1),
    fun ha ↦ Subtype.ext (le_antisymm
      (fun x _ ↦ Ideal.mem_minimalPrimeInter_iff.mpr fun P hP h1P ↦
        False.elim (hP.1.1.ne_top (Ideal.eq_top_of_isUnit_mem P h1P isUnit_one)))
      (fun x _ ↦ Ideal.mem_minimalPrimeInter_iff.mpr fun P hP haP ↦ by
        obtain ⟨c, hcP, hac⟩ :=
          (mem_minimalPrimes_iff_forall_mem_exists_notMem_mul_eq_zero hP.1.1).mp hP a haP
        exact False.elim (hcP (((mem_nonZeroDivisors_iff_right.mp ha) c
          (by rw [mul_comm, hac])) ▸ P.zero_mem))))⟩

private lemma bzZZeroElem_inf {R : Type*} [CommRing R] [Lattice R] [IsReduced R]
    [Ring.IsFRing R] (a b : R) : bzZZeroElem a ⊓ bzZZeroElem b = bzZZeroElem (a * b) := by
  apply Subtype.ext; rw [bzZZeroIdeal_inf_val]
  ext x; simp only [bzZZeroElem, Submodule.mem_inf, Ideal.mem_minimalPrimeInter_iff]
  exact ⟨fun ⟨hax, hbx⟩ P hP habP ↦ (hP.1.1.mem_or_mem habP).elim (hax hP) (hbx hP),
    fun habx ↦ ⟨fun P hP haP ↦ habx hP (P.mul_mem_right b haP),
      fun P hP hbP ↦ habx hP (P.mul_mem_left a hbP)⟩⟩

private lemma bzZZeroElem_sup {R : Type*} [CommRing R] [Lattice R] [IsReduced R]
    [Ring.IsFRing R] (a b : R) : bzZZeroElem a ⊔ bzZZeroElem b = bzZZeroElem (a ^ 2 + b ^ 2) :=
  bzZZeroIdeal_sup_eq a b

/-- **Proposition 4.14**: For a reduced commutative $f$-ring $R$, the lattice
$BZ^\circ(R)$ is co-normal if and only if $R$ is a $PW$-ring (covering in particular reduced
$f$-rings with bounded inversion). -/
theorem isCoNormalLattice_bzZZeroIdeal_iff_isPWRing {R : Type*} [CommRing R] [Lattice R]
    [IsReduced R] [Ring.IsFRing R] :
    IsCoNormalLattice (BZZZeroIdeal R) ↔ IsPWRing R := by
  rw [isCoNormalLattice_iff]
  refine ⟨fun hco ↦ ⟨fun a b hab ↦ ?_⟩, fun hPW I J hIJ ↦ ?_⟩
  · have hab0 := (span_singleton_inf_eq_bot_iff_mul_eq_zero a b).mp hab
    obtain ⟨X, Y, hXY_top, hXa_bot, hYb_bot⟩ :=
      hco (by rw [bzZZeroElem_inf, hab0, bzZZeroElem_eq_bot_iff])
    obtain ⟨c, hc⟩ := X.2; obtain ⟨d, hd⟩ := Y.2
    rw [show X = bzZZeroElem c from Subtype.ext hc] at hXY_top hXa_bot
    rw [show Y = bzZZeroElem d from Subtype.ext hd] at hXY_top hYb_bot
    have hca := (bzZZeroElem_eq_bot_iff (c * a)).mp (by rwa [← bzZZeroElem_inf])
    have hdb := (bzZZeroElem_eq_bot_iff (d * b)).mp (by rwa [← bzZZeroElem_inf])
    refine ⟨c ^ 2 + d ^ 2, Submodule.add_mem_sup
      (mem_elemAnnihilator_iff.mpr (by rw [sq, mul_assoc, hca, mul_zero]))
      (mem_elemAnnihilator_iff.mpr (by rw [sq, mul_assoc, hdb, mul_zero])),
      (bzZZeroElem_eq_top_iff (c ^ 2 + d ^ 2)).mp (by rwa [← bzZZeroElem_sup])⟩
  · obtain ⟨a, ha⟩ := I.2; obtain ⟨b, hb⟩ := J.2
    rw [show I = bzZZeroElem a from Subtype.ext ha,
      show J = bzZZeroElem b from Subtype.ext hb] at hIJ ⊢
    have hab0 := (bzZZeroElem_eq_bot_iff (a * b)).mp (by rwa [← bzZZeroElem_inf])
    obtain ⟨r, hr_mem, hr_reg⟩ := hPW.exists_regular_add_elemAnnihilator
      ((span_singleton_inf_eq_bot_iff_mul_eq_zero a b).mpr hab0)
    rw [Submodule.mem_sup] at hr_mem; obtain ⟨c, hc_ann, d, hd_ann, rfl⟩ := hr_mem
    refine ⟨bzZZeroElem c, bzZZeroElem d, ?_, ?_, ?_⟩
    · rw [bzZZeroElem_sup, bzZZeroElem_eq_top_iff]; exact elemAnnihilator_sq_add_sq_regular hr_reg
    · rw [bzZZeroElem_inf, bzZZeroElem_eq_bot_iff]; exact mem_elemAnnihilator_iff.mp hc_ann
    · rw [bzZZeroElem_inf, bzZZeroElem_eq_bot_iff]; exact mem_elemAnnihilator_iff.mp hd_ann

private def bzElem {R : Type*} [CommRing R] (a : R) : BZIdeal R :=
  ⟨Ideal.maximalIdealInter a, ⟨a, rfl⟩⟩

private lemma isReduced_of_isSemiprimitive {R : Type*} [CommRing R] [IsSemiprimitive R] :
    IsReduced R :=
  ⟨fun x ⟨k, hk⟩ ↦ by
    have hmem : x ∈ Ideal.jacobson (⊥ : Ideal R) :=
      Ideal.mem_sInf.mpr fun M hM ↦ hM.2.isPrime.mem_of_pow_mem k (hk ▸ M.zero_mem)
    rw [IsSemiprimitive.jacobson_bot, Ideal.mem_bot] at hmem; exact hmem⟩

private lemma maximalIdealInter_zero_eq_bot {R : Type*} [CommRing R] [IsSemiprimitive R] :
    Ideal.maximalIdealInter (0 : R) = ⊥ := by
  rw [Ideal.maximalIdealInter_eq_jacobson_span, Ideal.span_singleton_zero,
    IsSemiprimitive.jacobson_bot]

private lemma bzIdeal_bot_eq {R : Type*} [CommRing R] [Lattice R]
    [Ring.IsFRing R] [HasBoundedInversion R] : (⊥ : BZIdeal R) = bzElem 0 :=
  Subtype.ext bzIdeal_bot_val

private lemma bzIdeal_top_eq {R : Type*} [CommRing R] [Lattice R]
    [Ring.IsFRing R] [HasBoundedInversion R] :
    (⊤ : BZIdeal R) = bzElem 1 :=
  Subtype.ext bzIdeal_top_val

private lemma bzElem_eq_bot_iff {R : Type*} [CommRing R] [Lattice R] [IsSemiprimitive R]
    [Ring.IsFRing R] [HasBoundedInversion R] (a : R) : bzElem a = ⊥ ↔ a = 0 := by
  rw [bzIdeal_bot_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hmem : a ∈ (bzElem a).1 := Ideal.mem_maximalIdealInter_self a
  rw [h] at hmem; change a ∈ Ideal.maximalIdealInter (0 : R) at hmem
  rw [maximalIdealInter_zero_eq_bot, Ideal.mem_bot] at hmem; exact hmem

private lemma bzElem_eq_top_iff {R : Type*} [CommRing R] [Lattice R]
    [Ring.IsFRing R] [HasBoundedInversion R] (a : R) :
    bzElem a = ⊤ ↔ IsUnit a := by
  rw [bzIdeal_top_eq]
  refine ⟨fun h ↦ ?_, fun ha ↦ Subtype.ext (le_antisymm
    (fun x _ ↦ Ideal.mem_maximalIdealInter_iff.mpr fun M hM h1M ↦
      False.elim (hM.ne_top (Ideal.eq_top_of_isUnit_mem M h1M isUnit_one)))
    (fun x _ ↦ Ideal.mem_maximalIdealInter_iff.mpr fun M hM haM ↦
      False.elim (hM.ne_top (Ideal.eq_top_of_isUnit_mem M haM ha))))⟩
  have h1 : (1 : R) ∈ (bzElem a).1 := by
    have h1' := Ideal.mem_maximalIdealInter_self (1 : R)
    have hval := congrArg Subtype.val h
    change (bzElem a).1 = Ideal.maximalIdealInter (1 : R) at hval
    rw [hval]; exact h1'
  by_contra hnu
  obtain ⟨M, hM_max, hM_le⟩ :=
    Ideal.exists_le_maximal _ fun htop ↦ hnu (Ideal.span_singleton_eq_top.mp htop)
  exact hM_max.ne_top (Ideal.eq_top_of_isUnit_mem M
    ((Ideal.mem_maximalIdealInter_iff.mp h1) hM_max (hM_le (Ideal.mem_span_singleton_self a)))
    isUnit_one)

private lemma bzElem_inf {R : Type*} [CommRing R] [Lattice R]
    [Ring.IsFRing R] [HasBoundedInversion R] (a b : R) : bzElem a ⊓ bzElem b = bzElem (a * b) := by
  apply Subtype.ext; rw [bzIdeal_inf_val]
  ext x; simp only [bzElem, Submodule.mem_inf, Ideal.mem_maximalIdealInter_iff]
  exact ⟨fun ⟨hax, hbx⟩ M hM habM ↦ (hM.isPrime.mem_or_mem habM).elim (hax hM) (hbx hM),
    fun habx ↦ ⟨fun M hM haM ↦ habx hM (M.mul_mem_right b haM),
      fun M hM hbM ↦ habx hM (M.mul_mem_left a hbM)⟩⟩

private lemma bzElem_sup {R : Type*} [CommRing R] [Lattice R]
    [Ring.IsFRing R] [HasBoundedInversion R] (a b : R) :
    bzElem a ⊔ bzElem b = bzElem (a ^ 2 + b ^ 2) :=
  bzIdeal_sup_eq a b

/-- **Proposition 4.15**: For a semiprimitive commutative $f$-ring $R$ with
bounded inversion, the lattice $BZ(R)$ is co-normal if and only if $R$ is a $UPW$-ring. -/
theorem isCoNormalLattice_bzIdeal_iff_isUPWRing {R : Type*} [CommRing R] [Lattice R]
    [IsSemiprimitive R] [Ring.IsFRing R] [HasBoundedInversion R] :
    IsCoNormalLattice (BZIdeal R) ↔ IsUPWRing R := by
  have : IsReduced R := isReduced_of_isSemiprimitive
  rw [isCoNormalLattice_iff]
  refine ⟨fun hco ↦ ⟨fun a b hab ↦ ?_⟩, fun hUPW I J hIJ ↦ ?_⟩
  · have hab0 := (span_singleton_inf_eq_bot_iff_mul_eq_zero a b).mp hab
    obtain ⟨X, Y, hXY_top, hXa_bot, hYb_bot⟩ :=
      hco (by rw [bzElem_inf, hab0, bzElem_eq_bot_iff])
    obtain ⟨c, hc⟩ := X.2; obtain ⟨d, hd⟩ := Y.2
    rw [show X = bzElem c from Subtype.ext hc] at hXY_top hXa_bot
    rw [show Y = bzElem d from Subtype.ext hd] at hXY_top hYb_bot
    have hca := (bzElem_eq_bot_iff (c * a)).mp (by rwa [← bzElem_inf])
    have hdb := (bzElem_eq_bot_iff (d * b)).mp (by rwa [← bzElem_inf])
    refine ⟨c ^ 2 + d ^ 2, Submodule.add_mem_sup
      (mem_elemAnnihilator_iff.mpr (by rw [sq, mul_assoc, hca, mul_zero]))
      (mem_elemAnnihilator_iff.mpr (by rw [sq, mul_assoc, hdb, mul_zero])),
      (bzElem_eq_top_iff (c ^ 2 + d ^ 2)).mp (by rwa [← bzElem_sup])⟩
  · obtain ⟨a, ha⟩ := I.2; obtain ⟨b, hb⟩ := J.2
    rw [show I = bzElem a from Subtype.ext ha,
      show J = bzElem b from Subtype.ext hb] at hIJ ⊢
    have hab0 := (bzElem_eq_bot_iff (a * b)).mp (by rwa [← bzElem_inf])
    obtain ⟨r, hr_mem, hr_unit⟩ := hUPW.exists_isUnit_add_elemAnnihilator
      ((span_singleton_inf_eq_bot_iff_mul_eq_zero a b).mpr hab0)
    rw [Submodule.mem_sup] at hr_mem; obtain ⟨c, hc_ann, d, hd_ann, rfl⟩ := hr_mem
    refine ⟨bzElem c, bzElem d, ?_, ?_, ?_⟩
    · rw [bzElem_sup, bzElem_eq_top_iff]
      by_contra hnu
      obtain ⟨M, hM_max, hM_le⟩ :=
        Ideal.exists_le_maximal _ fun htop ↦ hnu (Ideal.span_singleton_eq_top.mp htop)
      obtain ⟨hcM, hdM⟩ :=
        (sq_add_sq_mem_maximal_iff hM_max c d).mp (hM_le (Ideal.mem_span_singleton_self _))
      exact hM_max.ne_top (Ideal.eq_top_of_isUnit_mem M (M.add_mem hcM hdM) hr_unit)
    · rw [bzElem_inf, bzElem_eq_bot_iff]; exact mem_elemAnnihilator_iff.mp hc_ann
    · rw [bzElem_inf, bzElem_eq_bot_iff]; exact mem_elemAnnihilator_iff.mp hd_ann

/-- **Corollary 4.16(1)**: For a Tychonoff space $X$, the lattice $BZ^\circ(C(X, \mathbb{R}))$
is co-normal if and only if $X$ is a $WCF$-space. -/
theorem isCoNormalLattice_bzZZeroIdeal_continuousMap_iff {X : Type*} [TopologicalSpace X]
    [T35Space X] :
    IsCoNormalLattice (BZZZeroIdeal C(X, ℝ)) ↔ IsWCFSpace X :=
  isCoNormalLattice_bzZZeroIdeal_iff_isPWRing.trans isPWRing_continuousMap_iff_isWCFSpace

/-- **Corollary 4.16(2)**: For a topological space $X$ (in particular, any Tychonoff space), the
lattice $BZ(C(X, \mathbb{R}))$ is co-normal if and only if $X$ is an $F$-space. -/
theorem isCoNormalLattice_bzIdeal_continuousMap_iff {X : Type*} [TopologicalSpace X] :
    IsCoNormalLattice (BZIdeal C(X, ℝ)) ↔ TopologicalSpace.IsFSpace X :=
  isCoNormalLattice_bzIdeal_iff_isUPWRing.trans isUPWRing_continuousMap_iff_isFSpace

end CoNormalLattices

/-! ### 7. Separating Examples for $W$-, $UW$-, $PW$-, and $UPW$-Rings (Example 4.17) -/

section Example4_17

/-- **Example 4.17(1)**: $C(\mathbb{R}, \mathbb{R})$ is a $W$-ring that is not a $UW$-ring. -/
theorem exists_isWRing_not_isUWRing :
    ∃ (R : Type) (_ : CommRing R), IsWRing R ∧ ¬ IsUWRing R := by
  refine ⟨C(ℝ, ℝ), inferInstance, ?_, ?_⟩
  · exact isWRing_continuousMap_iff_isWEDSpace.mpr isWEDSpace_of_pseudoMetrizable
  · rw [isUWRing_continuousMap_iff_extremallyDisconnected]
    intro hED
    have hclopen : IsClopen (Set.Ici (0 : ℝ)) := by
      have hopen : IsOpen (closure (Set.Ioi (0 : ℝ))) := hED.open_closure _ isOpen_Ioi
      rw [closure_Ioi] at hopen
      exact ⟨isClosed_Ici, hopen⟩
    rcases isClopen_iff.mp hclopen with hemp | huniv
    · have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
      rw [hemp] at h0
      exact h0
    · have hm1 : (-1 : ℝ) ∈ Set.Ici (0 : ℝ) := huniv ▸ Set.mem_univ (-1 : ℝ)
      simp only [Set.mem_Ici] at hm1
      linarith

/-- **Example 4.17(2)**: $C(L(\mathbb{R}), \mathbb{R})$ is a $PW$-ring that is not a $W$-ring. -/
theorem exists_isPWRing_not_isWRing :
    ∃ (R : Type) (_ : CommRing R), IsPWRing R ∧ ¬ IsWRing R := by
  refine ⟨C(TopologicalSpace.OnePointLindelof ℝ, ℝ), inferInstance, ?_, ?_⟩
  · exact isPWRing_continuousMap_iff_isWCFSpace.mpr (isWCFSpace_onePointLindelof ℝ)
  · rw [isWRing_continuousMap_iff_isWEDSpace]
    exact not_isWEDSpace_onePointLindelof_real

/-- **Example 4.17(3)**: $C([0, 1], \mathbb{R})$ is a $PW$-ring that is not a $UPW$-ring. -/
theorem exists_isPWRing_not_isUPWRing :
    ∃ (R : Type) (_ : CommRing R), IsPWRing R ∧ ¬ IsUPWRing R := by
  refine ⟨C(Set.Icc (0 : ℝ) 1, ℝ), inferInstance, ?_, ?_⟩
  · exact isPWRing_continuousMap_iff_isWCFSpace.mpr
      (isWEDSpace_of_pseudoMetrizable (X := Set.Icc (0 : ℝ) 1)).isWCFSpace
  · rw [isUPWRing_continuousMap_iff_isFSpace]
    exact TopologicalSpace.not_isFSpace_Icc_zero_one

/-- Nontrivial witness inhabiting the Baer, left p.p., $IN$-ring, $UW$-ring, and $UPW$-ring
classes on $R = \mathbb{R}$. -/
theorem exists_nontrivial_baer_inRing_uwRing_upwRing :
    ∃ (R : Type) (_ : CommRing R),
      Nontrivial R ∧ Ring.IsBaer R ∧ Ring.IsLeftPP R ∧
        IsINRing R ∧ IsUWRing R ∧ IsUPWRing R := by
  have hBaer : Ring.IsBaer ℝ := Ring.IsBaer.of_isDomain
  have hPP : Ring.IsLeftPP ℝ := Ring.IsLeftPP.of_isDomain
  have hIN : IsINRing ℝ := isINRing_of_isBaer hBaer
  exact ⟨ℝ, inferInstance, inferInstance, hBaer, hPP, hIN, hIN.isUWRing, hIN.isUPWRing⟩

/-- `ℝ` satisfies the strong annihilator condition ($s.a.c.$). -/
instance hasStrongAnnihilatorCond_real : HasStrongAnnihilatorCond ℝ where
  exists_annihilator_eq I _ := by
    rcases Ideal.eq_bot_or_top I with rfl | rfl
    · exact ⟨0, Ideal.zero_mem _, by ext r; simp⟩
    · exact ⟨1, Submodule.mem_top, by ext r; simp⟩

/-- Witness that `IsIdealFamilyWRing` and `IsIdealFamilyUWRing` hold on nontrivial ideal
families with proper disjoint ideals (e.g., all ideals of `ℝ × ℝ`). -/
theorem exists_nontrivial_isIdealFamilyWRing_isIdealFamilyUWRing :
    ∃ (R : Type) (_ : CommRing R) (𝒟 : Set (Ideal R)),
      Nontrivial R ∧ (∃ I ∈ 𝒟, I ≠ ⊥ ∧ I ≠ ⊤) ∧
        IsIdealFamilyWRing 𝒟 ∧ IsIdealFamilyUWRing 𝒟 := by
  let I₀ : Ideal (ℝ × ℝ) := RingHom.ker (RingHom.fst ℝ ℝ)
  have hI₀_ne_bot : I₀ ≠ ⊥ := by
    intro h
    have hmem : ((0, 1) : ℝ × ℝ) ∈ I₀ := rfl
    rw [h, Ideal.mem_bot] at hmem
    exact one_ne_zero (congrArg Prod.snd hmem)
  have hI₀_ne_top : I₀ ≠ ⊤ := by
    intro h
    have hmem : ((1, 0) : ℝ × ℝ) ∈ I₀ := h ▸ Submodule.mem_top
    exact one_ne_zero (hmem : (1 : ℝ) = 0)
  have hdisj_ann : ∀ I J : Ideal (ℝ × ℝ), I ⊓ J = ⊥ →
      (1 : ℝ × ℝ) ∈ annihilator (ℝ × ℝ) (I : Set (ℝ × ℝ)) ⊔
        annihilator (ℝ × ℝ) (J : Set (ℝ × ℝ)) := by
    intro I J hIJ
    have hfst : (∀ x ∈ I, x.1 = 0) ∨ (∀ y ∈ J, y.1 = 0) := by
      by_contra hnot
      rw [not_or] at hnot
      have hx : ∃ x ∈ I, x.1 ≠ 0 := by
        by_contra hall; push Not at hall; exact hnot.1 hall
      have hy : ∃ y ∈ J, y.1 ≠ 0 := by
        by_contra hall; push Not at hall; exact hnot.2 hall
      obtain ⟨x, hxI, hx1⟩ := hx
      obtain ⟨y, hyJ, hy1⟩ := hy
      have hxy : ((x.1 * y.1, 0) : ℝ × ℝ) ∈ I ⊓ J := by
        have hx' : ((x.1 * y.1, 0) : ℝ × ℝ) = (y.1, 0) * x := by ext <;> simp [mul_comm]
        have hy' : ((x.1 * y.1, 0) : ℝ × ℝ) = (x.1, 0) * y := by ext <;> simp
        exact ⟨hx' ▸ I.mul_mem_left _ hxI, hy' ▸ J.mul_mem_left _ hyJ⟩
      rw [hIJ, Ideal.mem_bot] at hxy
      exact mul_ne_zero hx1 hy1 (congrArg Prod.fst hxy)
    have hsnd : (∀ x ∈ I, x.2 = 0) ∨ (∀ y ∈ J, y.2 = 0) := by
      by_contra hnot
      rw [not_or] at hnot
      have hx : ∃ x ∈ I, x.2 ≠ 0 := by
        by_contra hall; push Not at hall; exact hnot.1 hall
      have hy : ∃ y ∈ J, y.2 ≠ 0 := by
        by_contra hall; push Not at hall; exact hnot.2 hall
      obtain ⟨x, hxI, hx2⟩ := hx
      obtain ⟨y, hyJ, hy2⟩ := hy
      have hxy : ((0, x.2 * y.2) : ℝ × ℝ) ∈ I ⊓ J := by
        have hx' : ((0, x.2 * y.2) : ℝ × ℝ) = (0, y.2) * x := by ext <;> simp [mul_comm]
        have hy' : ((0, x.2 * y.2) : ℝ × ℝ) = (0, x.2) * y := by ext <;> simp
        exact ⟨hx' ▸ I.mul_mem_left _ hxI, hy' ▸ J.mul_mem_left _ hyJ⟩
      rw [hIJ, Ideal.mem_bot] at hxy
      exact mul_ne_zero hx2 hy2 (congrArg Prod.snd hxy)
    rcases hfst with hI1 | hJ1 <;> rcases hsnd with hI2 | hJ2
    · exact Submodule.mem_sup_left (mem_annihilator_iff.mpr fun x hx ↦ by
        ext <;> simp [hI1 x hx, hI2 x hx])
    · have he1 : ((1, 0) : ℝ × ℝ) ∈ annihilator (ℝ × ℝ) (I : Set (ℝ × ℝ)) :=
        mem_annihilator_iff.mpr fun x hx ↦ by ext <;> simp [hI1 x hx]
      have he2 : ((0, 1) : ℝ × ℝ) ∈ annihilator (ℝ × ℝ) (J : Set (ℝ × ℝ)) :=
        mem_annihilator_iff.mpr fun y hy ↦ by ext <;> simp [hJ2 y hy]
      rw [show (1 : ℝ × ℝ) = (1, 0) + (0, 1) by ext <;> simp]
      exact Submodule.add_mem_sup he1 he2
    · have he1 : ((0, 1) : ℝ × ℝ) ∈ annihilator (ℝ × ℝ) (I : Set (ℝ × ℝ)) :=
        mem_annihilator_iff.mpr fun x hx ↦ by ext <;> simp [hI2 x hx]
      have he2 : ((1, 0) : ℝ × ℝ) ∈ annihilator (ℝ × ℝ) (J : Set (ℝ × ℝ)) :=
        mem_annihilator_iff.mpr fun y hy ↦ by ext <;> simp [hJ1 y hy]
      rw [show (1 : ℝ × ℝ) = (0, 1) + (1, 0) by ext <;> simp]
      exact Submodule.add_mem_sup he1 he2
    · exact Submodule.mem_sup_right (mem_annihilator_iff.mpr fun y hy ↦ by
        ext <;> simp [hJ1 y hy, hJ2 y hy])
  refine ⟨ℝ × ℝ, inferInstance, Set.univ, inferInstance, ⟨I₀, Set.mem_univ _, hI₀_ne_bot,
    hI₀_ne_top⟩,
    ?_, ?_⟩
  · rw [isIdealFamilyWRing_def]
    intro I J _ _ hIJ
    exact ⟨1, hdisj_ann I J hIJ, isUnit_one.mem_nonZeroDivisors⟩
  · rw [isIdealFamilyUWRing_def]
    intro I J _ _ hIJ
    exact ⟨1, hdisj_ann I J hIJ, isUnit_one⟩

end Example4_17

end Papers.arxiv_2509_07830
