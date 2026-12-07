module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nunzio Dimola, Nicola Rares Franco, Paolo
   Zunino, "Numerical Solution of Mixed-Dimensional PDEs Using a Neural Preconditioner",
   arXiv:2505.08491 (v1), https://arxiv.org/abs/2505.08491. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Operator Norm Supremum and Banach Space Inversion

This module formalizes the functional-analytic operator notation from Section 3 and the
Banach-space operator inversion theorem together with its quantitative Neumann-series
perturbation theory from Appendix A (Lemma A.1) of Dimola, Franco, and Zunino
(`arXiv:2505.08491v1`).

For real normed and Banach spaces $V$ and $W$, we establish:
1. The characterization of the operator norm $\|A\|_{\mathcal{L}(V, W)}$ as the supremum of the
   nonzero norm quotients $\|A v\|_W / \|v\|_V$ over $v \in V \setminus \{0\}$.
2. The set $\mathcal{GL}(V, W)$ of two-sided continuously invertible linear maps in
   $\mathcal{L}(V, W)$, its equivalence with `ContinuousLinearMap.IsInvertible`, and, when $V$ and
   $W$ are Banach spaces, its equivalence with `Function.Bijective` via Banach's open mapping
   theorem, together with a concrete non-scalar benchmark operator on $\mathbb{R}^2$.
3. Openness of $\mathcal{GL}(V, W)$ in the operator norm topology, existence and uniqueness of the
   two-sided inverse $A^{-1} \in \mathcal{GL}(W, V)$ for every $A \in \mathcal{GL}(V, W)$, and
   continuity of the inversion map $\mathscr{I} : \mathcal{GL}(V, W) \to \mathcal{GL}(W, V)$
   (upgraded to an involutive homeomorphism).
4. Quantitative Neumann-series invertibility and norm-perturbation bounds on the open ball
   $\|A^{-1}\| \cdot \|A - B\| < 1$, together with concrete two-dimensional counterexamples on
   `EuclideanSpace ℝ (Fin 2)` documenting typographical slips in intermediate proof estimates.

## Main declarations

* `Papers.arxiv_2505_08491.opNormQuotientSet`: the set of norm quotients `‖A v‖ / ‖v‖` for
  `v ≠ 0`.
* `Papers.arxiv_2505_08491.norm_eq_sSup_opNormQuotientSet`: `‖A‖ = sSup (opNormQuotientSet A)`.
* `Papers.arxiv_2505_08491.generalLinearSet`: the set $\mathcal{GL}(V, W)$ of continuous linear
  maps admitting a two-sided continuous linear inverse.
* `Papers.arxiv_2505_08491.mem_generalLinearSet_iff_isInvertible`: equivalence with
  `ContinuousLinearMap.IsInvertible`.
* `Papers.arxiv_2505_08491.mem_generalLinearSet_iff_bijective`: equivalence with
  `Function.Bijective` between Banach spaces.
* `Papers.arxiv_2505_08491.isOpen_generalLinearSet`: openness of $\mathcal{GL}(V, W)$ in the
  operator norm topology when $V$ is a Banach space.
* `Papers.arxiv_2505_08491.existsUnique_inverse_of_mem_generalLinearSet`: unique existence of the
  two-sided inverse in $\mathcal{L}(W, V)$.
* `Papers.arxiv_2505_08491.inverse_mem_generalLinearSet`: membership
  $A^{-1} \in \mathcal{GL}(W, V)$.
* `Papers.arxiv_2505_08491.generalLinearInversion`: the restricted inversion map
  $\mathscr{I} : \mathcal{GL}(V, W) \to \mathcal{GL}(W, V)$.
* `Papers.arxiv_2505_08491.continuous_generalLinearInversion`: continuity of
  `generalLinearInversion`.
* `Papers.arxiv_2505_08491.generalLinearInversionHomeomorph`: the involutive homeomorphism
  $\mathcal{GL}(V, W) \simeq_t \mathcal{GL}(W, V)$.
* `Papers.arxiv_2505_08491.banach_generalLinear_inversion`: combined statement packaging
  openness, unique two-sided invertibility, and continuity/homeomorphism of inversion between
  Banach spaces.
* `Papers.arxiv_2505_08491.mem_generalLinearSet_of_norm_inverse_mul_sub_lt_one`: quantitative
  Neumann-series perturbation theorem and inverse error bounds under `‖A.inverse‖ * ‖A - B‖ < 1`.
* `Papers.arxiv_2505_08491.exists_neumann_proof_step_counterexample_fin_two`,
  `Papers.arxiv_2505_08491.exists_threshold_one_div_norm_counterexample_fin_two`, and
  `Papers.arxiv_2505_08491.exists_invertible_threshold_one_div_norm_counterexample_fin_two`:
  two-dimensional counterexamples on `EuclideanSpace ℝ (Fin 2)` to the unscaled intermediate
  bounds in the printed proof of continuity of inversion.
* `Papers.arxiv_2505_08491.upperTriangularFinTwo`: non-scalar invertible benchmark operator on
  `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

* Section 3 (`preprint.tex`, lines 313–320) & Appendix A (`appendix.tex`, lines 8–9):
  `opNormQuotientSet`, `norm_eq_sSup_opNormQuotientSet`, `generalLinearSet`.
* Appendix A, Lemma A.1 (`appendix.tex`, lines 6–16):
  - Part 1: `isOpen_generalLinearSet`.
  - Part 2: `existsUnique_inverse_of_mem_generalLinearSet`, `inverse_mem_generalLinearSet`.
  - Part 3: `continuous_generalLinearInversion`, `continuousOn_inverse_generalLinearSet`,
    `generalLinearInversionHomeomorph`.
  - Combined statement: `banach_generalLinear_inversion`.
* Appendix A, proof of Lemma A.1 (`appendix.tex`, lines 21–40 and 46–65):
  `mem_generalLinearSet_of_norm_inverse_mul_sub_lt_one`,
  `mem_generalLinearSet_of_norm_sub_lt_one_div_norm_inverse`.
-/

public section

namespace Papers.arxiv_2505_08491

open ContinuousLinearMap

/-! ### Operator norm as supremum of nonzero norm quotients (`preprint.tex` l. 314) -/

section OpNormQuotientSet

variable {V W : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup W] [NormedSpace ℝ W]

/-- The set of norm quotients `‖A v‖ / ‖v‖` as `v` ranges over nonzero vectors in `V`, for a
continuous `ℝ`-linear operator `A : V →L[ℝ] W` between seminormed spaces. -/
noncomputable def opNormQuotientSet (A : V →L[ℝ] W) : Set ℝ :=
  (fun v : V ↦ ‖A v‖ / ‖v‖) '' (Set.univ \ {0})

/-- Unfolding identity for `opNormQuotientSet`. -/
theorem opNormQuotientSet_def (A : V →L[ℝ] W) :
    opNormQuotientSet A = (fun v : V ↦ ‖A v‖ / ‖v‖) '' (Set.univ \ {0}) := by
  rfl

@[simp, grind =]
theorem mem_opNormQuotientSet_iff {A : V →L[ℝ] W} {r : ℝ} :
    r ∈ opNormQuotientSet A ↔ ∃ v : V, v ≠ 0 ∧ ‖A v‖ / ‖v‖ = r := by
  simp [opNormQuotientSet]

@[simp]
theorem opNormQuotientSet_eq_empty [Subsingleton V] (A : V →L[ℝ] W) :
    opNormQuotientSet A = ∅ := by
  ext r
  simp [Subsingleton.elim _ (0 : V)]

/-- On a nontrivial real seminormed domain, the norm-quotient set of `A` is nonempty. -/
theorem opNormQuotientSet_nonempty [Nontrivial V] (A : V →L[ℝ] W) :
    (opNormQuotientSet A).Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact ⟨‖A v‖ / ‖v‖, mem_opNormQuotientSet_iff.mpr ⟨v, hv, rfl⟩⟩

/-- Every norm quotient `‖A v‖ / ‖v‖` is bounded above by the operator norm `‖A‖`. -/
theorem opNormQuotientSet_bddAbove (A : V →L[ℝ] W) : BddAbove (opNormQuotientSet A) := by
  refine ⟨‖A‖, ?_⟩
  rintro _ ⟨v, -, rfl⟩
  exact A.ratio_le_opNorm v

/-- The operator norm of a continuous `ℝ`-linear map `A : V →L[ℝ] W` coincides unconditionally with
the supremum of `‖A v‖ / ‖v‖` over all nonzero vectors `v : V`. -/
theorem norm_eq_sSup_opNormQuotientSet (A : V →L[ℝ] W) :
    ‖A‖ = sSup (opNormQuotientSet A) := by
  by_cases hzero : ∀ v : V, ‖v‖ = 0
  · have hAnorm : ‖A‖ = 0 :=
      le_antisymm
        (A.opNorm_le_bound le_rfl fun v ↦ by
          simp [norm_image_of_norm_eq_zero A A.continuous (hzero v)])
        (opNorm_nonneg A)
    rw [hAnorm]
    rcases subsingleton_or_nontrivial V with hsub | hnontriv
    · simp
    · have hsing : opNormQuotientSet A = {0} := by
        ext r
        constructor
        · rintro ⟨v, -, rfl⟩
          simp [hzero v]
        · rintro rfl
          obtain ⟨v, hv⟩ := exists_ne (0 : V)
          exact mem_opNormQuotientSet_iff.mpr ⟨v, hv, by simp [hzero v]⟩
      rw [hsing, csSup_singleton]
  · push Not at hzero
    obtain ⟨v₀, hv₀⟩ := hzero
    have hv₀_ne : v₀ ≠ 0 := fun h ↦ hv₀ (by simp [h])
    have hmem₀ : ‖A v₀‖ / ‖v₀‖ ∈ opNormQuotientSet A :=
      mem_opNormQuotientSet_iff.mpr ⟨v₀, hv₀_ne, rfl⟩
    have hne : (opNormQuotientSet A).Nonempty := ⟨_, hmem₀⟩
    have hsSup_le : sSup (opNormQuotientSet A) ≤ ‖A‖ := by
      refine csSup_le hne ?_
      rintro _ ⟨v, -, rfl⟩
      exact A.ratio_le_opNorm v
    have hsSup_nonneg : 0 ≤ sSup (opNormQuotientSet A) :=
      (div_nonneg (norm_nonneg _) (norm_nonneg _)).trans
        (le_csSup (opNormQuotientSet_bddAbove A) hmem₀)
    refine le_antisymm ?_ hsSup_le
    refine A.opNorm_le_bound' hsSup_nonneg fun v hv ↦ ?_
    have hv_ne : v ≠ 0 := fun h ↦ hv (by simp [h])
    have hv_pos : 0 < ‖v‖ := (norm_nonneg v).lt_of_ne' hv
    exact (div_le_iff₀ hv_pos).mp
      (le_csSup (opNormQuotientSet_bddAbove A) (mem_opNormQuotientSet_iff.mpr ⟨v, hv_ne, rfl⟩))

end OpNormQuotientSet

/-! ### The general linear set $\mathcal{GL}(V, W)$ (`preprint.tex` l. 317, `appendix.tex` l. 8) -/

section GeneralLinearSet

variable {V W : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup W] [NormedSpace ℝ W]

variable (V W) in
/-- The general linear set $\mathcal{GL}(V, W)$ of continuous `ℝ`-linear operators from `V` to `W`
that admit a two-sided continuous `ℝ`-linear inverse from `W` to `V`. -/
def generalLinearSet : Set (V →L[ℝ] W) :=
  {A : V →L[ℝ] W | ∃ B : W →L[ℝ] V, B.comp A = .id ℝ V ∧ A.comp B = .id ℝ W}

variable (V W) in
/-- Unfolding identity for `generalLinearSet`. -/
theorem generalLinearSet_def :
    generalLinearSet V W =
      {A : V →L[ℝ] W | ∃ B : W →L[ℝ] V, B.comp A = .id ℝ V ∧ A.comp B = .id ℝ W} := by
  rfl

/-- Characterization of membership in `generalLinearSet` by existence of a two-sided continuous
linear inverse. -/
@[grind =]
theorem mem_generalLinearSet_iff {A : V →L[ℝ] W} :
    A ∈ generalLinearSet V W ↔
      ∃ B : W →L[ℝ] V, B.comp A = .id ℝ V ∧ A.comp B = .id ℝ W := by
  rfl

/-- Membership in `generalLinearSet V W` is equivalent to `ContinuousLinearMap.IsInvertible`. -/
theorem mem_generalLinearSet_iff_isInvertible {A : V →L[ℝ] W} :
    A ∈ generalLinearSet V W ↔ A.IsInvertible := by
  constructor
  · rintro ⟨B, hBA, hAB⟩
    exact .of_inverse hAB hBA
  · intro hA
    exact ⟨A.inverse, hA.inverse_comp_self, hA.self_comp_inverse⟩

@[simp]
theorem id_mem_generalLinearSet : ContinuousLinearMap.id ℝ V ∈ generalLinearSet V V :=
  ⟨.id ℝ V, comp_id _, comp_id _⟩

@[simp]
theorem equiv_mem_generalLinearSet (e : V ≃L[ℝ] W) :
    (e : V →L[ℝ] W) ∈ generalLinearSet V W := by
  rw [mem_generalLinearSet_iff_isInvertible]
  exact isInvertible_equiv

variable {U : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U] in
/-- The general linear sets are closed under operator composition. -/
theorem comp_mem_generalLinearSet {B : W →L[ℝ] U} {A : V →L[ℝ] W}
    (hB : B ∈ generalLinearSet W U) (hA : A ∈ generalLinearSet V W) :
    B.comp A ∈ generalLinearSet V U := by
  rw [mem_generalLinearSet_iff_isInvertible] at hA hB ⊢
  exact hB.comp hA

/-! ### Uniqueness and algebraic properties of the inverse (`appendix.tex` l. 13, 42–44) -/

/-- Left-inverse identity `A.inverse.comp A = id` for `A ∈ generalLinearSet V W`. -/
theorem inverse_comp_self_of_mem_generalLinearSet {A : V →L[ℝ] W}
    (hA : A ∈ generalLinearSet V W) : A.inverse.comp A = .id ℝ V :=
  (mem_generalLinearSet_iff_isInvertible.mp hA).inverse_comp_self

/-- Right-inverse identity `A.comp A.inverse = id` for `A ∈ generalLinearSet V W`. -/
theorem self_comp_inverse_of_mem_generalLinearSet {A : V →L[ℝ] W}
    (hA : A ∈ generalLinearSet V W) : A.comp A.inverse = .id ℝ W :=
  (mem_generalLinearSet_iff_isInvertible.mp hA).self_comp_inverse

/-- Pointwise left-inverse identity `A.inverse (A v) = v` for `A ∈ generalLinearSet V W`. -/
theorem inverse_apply_self_of_mem_generalLinearSet {A : V →L[ℝ] W}
    (hA : A ∈ generalLinearSet V W) (v : V) : A.inverse (A v) = v :=
  (mem_generalLinearSet_iff_isInvertible.mp hA).inverse_apply_self v

/-- Pointwise right-inverse identity `A (A.inverse w) = w` for `A ∈ generalLinearSet V W`. -/
theorem self_apply_inverse_of_mem_generalLinearSet {A : V →L[ℝ] W}
    (hA : A ∈ generalLinearSet V W) (w : W) : A (A.inverse w) = w :=
  (mem_generalLinearSet_iff_isInvertible.mp hA).self_apply_inverse w

/-- Any two-sided continuous linear inverse of `A` coincides with `A.inverse`. -/
theorem eq_inverse_of_comp_eq_id {A : V →L[ℝ] W} {B : W →L[ℝ] V}
    (hBA : B.comp A = .id ℝ V) (hAB : A.comp B = .id ℝ W) : B = A.inverse :=
  (inverse_eq hAB hBA).symm

/-- Every `A ∈ generalLinearSet V W` admits a unique two-sided continuous linear inverse
`B : W →L[ℝ] V`. -/
theorem existsUnique_inverse_of_mem_generalLinearSet {A : V →L[ℝ] W}
    (hA : A ∈ generalLinearSet V W) :
    ∃! B : W →L[ℝ] V, B.comp A = .id ℝ V ∧ A.comp B = .id ℝ W := by
  refine ⟨A.inverse, ⟨inverse_comp_self_of_mem_generalLinearSet hA,
    self_comp_inverse_of_mem_generalLinearSet hA⟩, ?_⟩
  rintro B ⟨hBA, hAB⟩
  exact eq_inverse_of_comp_eq_id hBA hAB

/-- If `A ∈ generalLinearSet V W`, then `A.inverse ∈ generalLinearSet W V`. -/
theorem inverse_mem_generalLinearSet {A : V →L[ℝ] W} (hA : A ∈ generalLinearSet V W) :
    A.inverse ∈ generalLinearSet W V := by
  rw [mem_generalLinearSet_iff_isInvertible] at hA ⊢
  exact hA.inverse

@[simp]
theorem inverse_mem_generalLinearSet_iff {A : V →L[ℝ] W} :
    A.inverse ∈ generalLinearSet W V ↔ A ∈ generalLinearSet V W := by
  simp [mem_generalLinearSet_iff_isInvertible]

/-- Double-inverse identity `A.inverse.inverse = A` for `A ∈ generalLinearSet V W`. -/
theorem inverse_inverse_of_mem_generalLinearSet {A : V →L[ℝ] W}
    (hA : A ∈ generalLinearSet V W) : A.inverse.inverse = A :=
  (mem_generalLinearSet_iff_isInvertible.mp hA).inverse_inverse

/-- The restricted inversion map $\mathscr{I} : \mathcal{GL}(V, W) \to \mathcal{GL}(W, V)$ sending
each invertible continuous linear operator to its two-sided continuous linear inverse. -/
noncomputable def generalLinearInversion :
    ↥(generalLinearSet V W) → ↥(generalLinearSet W V) :=
  fun A ↦ ⟨A.1.inverse, inverse_mem_generalLinearSet A.2⟩

/-- Unfolding identity for `generalLinearInversion`. -/
theorem generalLinearInversion_def (A : ↥(generalLinearSet V W)) :
    generalLinearInversion A = ⟨A.1.inverse, inverse_mem_generalLinearSet A.2⟩ := by
  rfl

@[simp, grind =]
theorem coe_generalLinearInversion_apply (A : ↥(generalLinearSet V W)) :
    (generalLinearInversion A : W →L[ℝ] V) = A.1.inverse := by
  rfl

@[simp]
theorem generalLinearInversion_involutive (A : ↥(generalLinearSet V W)) :
    generalLinearInversion (generalLinearInversion A) = A := by
  ext1
  exact inverse_inverse_of_mem_generalLinearSet A.2

end GeneralLinearSet

/-! ### Banach-space characterization, openness, and continuity of inversion (`appendix.tex`) -/

section CompleteDomain

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [SeminormedAddCommGroup W] [NormedSpace ℝ W]

variable (V W) in
/-- The set `generalLinearSet V W` of invertible bounded linear operators is open in `V →L[ℝ] W`
equipped with the operator norm topology whenever `V` is a Banach space. -/
theorem isOpen_generalLinearSet : IsOpen (generalLinearSet V W) := by
  have hset : generalLinearSet V W = {A : V →L[ℝ] W | A.IsInvertible} := by
    ext A
    exact mem_generalLinearSet_iff_isInvertible
  rw [hset]
  exact isOpen_setOfPred_isInvertible

end CompleteDomain

section CompleteDomainNormedCodomain

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The operator inversion map `ContinuousLinearMap.inverse` is continuous on
`generalLinearSet V W` when `V` is a Banach space and `W` is a normed space. -/
theorem continuousOn_inverse_generalLinearSet :
    ContinuousOn (ContinuousLinearMap.inverse : (V →L[ℝ] W) → W →L[ℝ] V)
      (generalLinearSet V W) := by
  intro A hA
  have hA_inv : A.IsInvertible := mem_generalLinearSet_iff_isInvertible.mp hA
  exact ((hA_inv.contDiffAt_map_inverse (𝕜 := ℝ) (n := 0)).continuousAt).continuousWithinAt

/-- The restricted inversion map $\mathscr{I} : \mathcal{GL}(V, W) \to \mathcal{GL}(W, V)$ is
continuous with respect to the induced operator norm topologies when `V` is a Banach space and
`W` is a normed space. -/
@[continuity, fun_prop]
theorem continuous_generalLinearInversion :
    Continuous (generalLinearInversion (V := V) (W := W)) := by
  refine Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun A ↦ ?_) _
  have hA_inv : A.1.IsInvertible := mem_generalLinearSet_iff_isInvertible.mp A.2
  exact ((hA_inv.contDiffAt_map_inverse (𝕜 := ℝ) (n := 0)).continuousAt).comp
    continuous_subtype_val.continuousAt

end CompleteDomainNormedCodomain

section BanachPair

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- Between real Banach spaces, a continuous linear map belongs to `generalLinearSet V W` if and
only if it is bijective, by Banach's open mapping theorem. -/
theorem mem_generalLinearSet_iff_bijective {A : V →L[ℝ] W} :
    A ∈ generalLinearSet V W ↔ Function.Bijective A := by
  rw [mem_generalLinearSet_iff_isInvertible]
  constructor
  · exact IsInvertible.bijective
  · intro hbij
    refine ⟨ContinuousLinearEquiv.ofBijective A ?_ ?_,
      ContinuousLinearEquiv.coe_ofBijective A _ _⟩
    · exact LinearMap.ker_eq_bot.mpr hbij.injective
    · exact LinearMap.range_eq_top.mpr hbij.surjective

/-- Operator inversion as an involutive homeomorphism between `generalLinearSet V W` and
`generalLinearSet W V` for real Banach spaces `V` and `W`. -/
noncomputable def generalLinearInversionHomeomorph :
    ↥(generalLinearSet V W) ≃ₜ ↥(generalLinearSet W V) where
  toFun := generalLinearInversion
  invFun := generalLinearInversion
  left_inv := generalLinearInversion_involutive
  right_inv := generalLinearInversion_involutive
  continuous_toFun := continuous_generalLinearInversion
  continuous_invFun := continuous_generalLinearInversion

@[simp]
theorem generalLinearInversionHomeomorph_apply (A : ↥(generalLinearSet V W)) :
    generalLinearInversionHomeomorph A = generalLinearInversion A := by
  rfl

@[simp]
theorem generalLinearInversionHomeomorph_symm :
    (generalLinearInversionHomeomorph (V := V) (W := W)).symm =
      generalLinearInversionHomeomorph (V := W) (W := V) := by
  rfl

variable (V W) in
/-- Combined operator-inversion theorem for real Banach spaces `V` and `W`: `generalLinearSet V W`
is open in the operator norm topology, every `A ∈ generalLinearSet V W` admits a unique two-sided
continuous linear inverse `A.inverse ∈ generalLinearSet W V`, and the restricted inversion map
`generalLinearInversion` is continuous (and in fact a homeomorphism). -/
theorem banach_generalLinear_inversion :
    IsOpen (generalLinearSet V W) ∧
      (∀ A ∈ generalLinearSet V W,
        (∃! B : W →L[ℝ] V, B.comp A = .id ℝ V ∧ A.comp B = .id ℝ W) ∧
          A.inverse ∈ generalLinearSet W V) ∧
      Continuous (generalLinearInversion (V := V) (W := W)) ∧
      IsHomeomorph (generalLinearInversion (V := V) (W := W)) :=
  ⟨isOpen_generalLinearSet V W,
    fun _ hA ↦ ⟨existsUnique_inverse_of_mem_generalLinearSet hA, inverse_mem_generalLinearSet hA⟩,
    continuous_generalLinearInversion,
    (generalLinearInversionHomeomorph (V := V) (W := W)).isHomeomorph⟩

end BanachPair

/-! ### Quantitative Neumann-series perturbation (`appendix.tex` l. 21–40, 46–65) -/

section NeumannPerturbation

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Quantitative Neumann-series perturbation theorem: if `A ∈ generalLinearSet V W` on a Banach
space `V` and `‖A.inverse‖ * ‖A - B‖ < 1`, then `B ∈ generalLinearSet V W`, and both the relative
residual `‖id - B.inverse.comp A‖` and the inverse perturbation `‖A.inverse - B.inverse‖` obey
sharp geometric-series bounds. -/
theorem mem_generalLinearSet_of_norm_inverse_mul_sub_lt_one
    {A B : V →L[ℝ] W} (hA : A ∈ generalLinearSet V W)
    (hAB : ‖A.inverse‖ * ‖A - B‖ < 1) :
    B ∈ generalLinearSet V W ∧
      ‖ContinuousLinearMap.id ℝ V - B.inverse.comp A‖ ≤
        (‖A.inverse‖ * ‖A - B‖) / (1 - ‖A.inverse‖ * ‖A - B‖) ∧
      ‖A.inverse - B.inverse‖ ≤
        (‖A.inverse‖ ^ 2 * ‖A - B‖) / (1 - ‖A.inverse‖ * ‖A - B‖) := by
  let C : V →L[ℝ] V := .id ℝ V - A.inverse.comp B
  have hC_eq : C = A.inverse.comp (A - B) := by
    rw [comp_sub, inverse_comp_self_of_mem_generalLinearSet hA]
  have hC_le : ‖C‖ ≤ ‖A.inverse‖ * ‖A - B‖ := by
    rw [hC_eq]
    exact A.inverse.opNorm_comp_le (A - B)
  have hC_lt : ‖C‖ < 1 := hC_le.trans_lt hAB
  let u : (V →L[ℝ] V)ˣ := Units.oneSub C hC_lt
  have hu_val : (u : V →L[ℝ] V) = A.inverse.comp B := by
    change (1 : V →L[ℝ] V) - (.id ℝ V - A.inverse.comp B) = A.inverse.comp B
    exact sub_sub_self (.id ℝ V) (A.inverse.comp B)
  let D : V →L[ℝ] V := ↑u⁻¹
  have hD_left : D.comp (A.inverse.comp B) = .id ℝ V := by
    rw [← hu_val]
    exact u.inv_mul
  have hD_right : (A.inverse.comp B).comp D = .id ℝ V := by
    rw [← hu_val]
    exact u.mul_inv
  let Binv : W →L[ℝ] V := D.comp A.inverse
  have hB_left : Binv.comp B = .id ℝ V := by
    simpa [Binv, comp_assoc] using hD_left
  have hB_right : B.comp Binv = .id ℝ W := by
    have h1 : A.inverse.comp (B.comp Binv) = A.inverse := by
      calc
        A.inverse.comp (B.comp Binv)
            = ((A.inverse.comp B).comp D).comp A.inverse := by simp [Binv, comp_assoc]
        _ = (ContinuousLinearMap.id ℝ V).comp A.inverse := by rw [hD_right]
        _ = A.inverse := id_comp _
    calc
      B.comp Binv = (ContinuousLinearMap.id ℝ W).comp (B.comp Binv) := (id_comp _).symm
      _ = (A.comp A.inverse).comp (B.comp Binv) := by
            rw [self_comp_inverse_of_mem_generalLinearSet hA]
      _ = A.comp (A.inverse.comp (B.comp Binv)) := comp_assoc _ _ _
      _ = A.comp A.inverse := by rw [h1]
      _ = .id ℝ W := self_comp_inverse_of_mem_generalLinearSet hA
  have hB_mem : B ∈ generalLinearSet V W := ⟨Binv, hB_left, hB_right⟩
  have hB_inv_eq : B.inverse = Binv := inverse_eq hB_right hB_left
  have hBinv_comp_A : B.inverse.comp A = D := by
    rw [hB_inv_eq]
    calc
      (D.comp A.inverse).comp A = D.comp (A.inverse.comp A) := comp_assoc _ _ _
      _ = D.comp (.id ℝ V) := by rw [inverse_comp_self_of_mem_generalLinearSet hA]
      _ = D := comp_id _
  have hD_tsum : D = ∑' k : ℕ, C ^ k := by
    dsimp [D, u]
    rw [← NormedRing.inverse_one_sub C hC_lt, ← geom_series_eq_inverse C hC_lt]
  have h_id_sub_D : ContinuousLinearMap.id ℝ V - D = -∑' k : ℕ, C ^ (k + 1) := by
    rw [hD_tsum, geom_series_succ C hC_lt]
    change (1 : V →L[ℝ] V) - ∑' k : ℕ, C ^ k = -(∑' k : ℕ, C ^ k - 1)
    abel
  have h_rel_bound :
      ‖ContinuousLinearMap.id ℝ V - B.inverse.comp A‖ ≤
        (‖A.inverse‖ * ‖A - B‖) / (1 - ‖A.inverse‖ * ‖A - B‖) := by
    rw [hBinv_comp_A, h_id_sub_D, norm_neg]
    have h_iter : (∑' k : ℕ, C ^ (k + 1)) = ∑' k : ℕ, (· * C)^[k] C := by
      simp_rw [mul_right_iterate_apply_self]
    rw [h_iter]
    refine (tsum_iterate_mul_le_of_norm_lt_one C hC_lt).trans ?_
    rw [div_le_div_iff₀ (sub_pos.mpr hC_lt) (sub_pos.mpr hAB)]
    nlinarith
  have h_diff_eq :
      A.inverse - B.inverse = (ContinuousLinearMap.id ℝ V - B.inverse.comp A).comp A.inverse := by
    rw [sub_comp, id_comp, comp_assoc, self_comp_inverse_of_mem_generalLinearSet hA, comp_id]
  have h_inv_bound :
      ‖A.inverse - B.inverse‖ ≤
        (‖A.inverse‖ ^ 2 * ‖A - B‖) / (1 - ‖A.inverse‖ * ‖A - B‖) := by
    rw [h_diff_eq]
    calc
      ‖(ContinuousLinearMap.id ℝ V - B.inverse.comp A).comp A.inverse‖
          ≤ ‖ContinuousLinearMap.id ℝ V - B.inverse.comp A‖ * ‖A.inverse‖ :=
            opNorm_comp_le _ _
      _ ≤ ((‖A.inverse‖ * ‖A - B‖) / (1 - ‖A.inverse‖ * ‖A - B‖)) * ‖A.inverse‖ :=
            mul_le_mul_of_nonneg_right h_rel_bound (norm_nonneg _)
      _ = (‖A.inverse‖ ^ 2 * ‖A - B‖) / (1 - ‖A.inverse‖ * ‖A - B‖) := by ring
  exact ⟨hB_mem, h_rel_bound, h_inv_bound⟩

/-- Open-ball corollary in reciprocal-norm form: if `‖A - B‖ < 1 / ‖A.inverse‖` for
`A ∈ generalLinearSet V W`, then `B ∈ generalLinearSet V W`. -/
theorem mem_generalLinearSet_of_norm_sub_lt_one_div_norm_inverse
    {A B : V →L[ℝ] W} (hA : A ∈ generalLinearSet V W)
    (hAB : ‖A - B‖ < 1 / ‖A.inverse‖) :
    B ∈ generalLinearSet V W := by
  have hpos_inv : 0 < 1 / ‖A.inverse‖ := (norm_nonneg (A - B)).trans_lt hAB
  have hpos : 0 < ‖A.inverse‖ := one_div_pos.mp hpos_inv
  have hmul : ‖A.inverse‖ * ‖A - B‖ < 1 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hpos).mp hAB
  exact (mem_generalLinearSet_of_norm_inverse_mul_sub_lt_one hA hmul).1

end NeumannPerturbation

/-! ### Benchmark 2D operator and proof-step counterexamples on `EuclideanSpace ℝ (Fin 2)` -/

section CounterexamplesAndBenchmarks

/-- Concrete non-scalar invertible upper-triangular operator on `EuclideanSpace ℝ (Fin 2)` given in
standard coordinates by $(x_0, x_1) \mapsto (2 x_0 + x_1, 3 x_1)$. -/
noncomputable def upperTriangularFinTwo :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi
      ![(2 : ℝ) • EuclideanSpace.proj 0 + EuclideanSpace.proj 1,
        (3 : ℝ) • EuclideanSpace.proj 1])

/-- Explicit two-sided inverse of `upperTriangularFinTwo` on `EuclideanSpace ℝ (Fin 2)`, given in
standard coordinates by
$(y_0, y_1) \mapsto (\tfrac{1}{2} y_0 - \tfrac{1}{6} y_1, \tfrac{1}{3} y_1)$. -/
noncomputable def upperTriangularFinTwoInv :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi
      ![(1 / 2 : ℝ) • EuclideanSpace.proj 0 - (1 / 6 : ℝ) • EuclideanSpace.proj 1,
        (1 / 3 : ℝ) • EuclideanSpace.proj 1])

@[simp]
theorem upperTriangularFinTwo_apply_zero (v : EuclideanSpace ℝ (Fin 2)) :
    upperTriangularFinTwo v 0 = 2 * v 0 + v 1 := by
  simp [upperTriangularFinTwo]

@[simp]
theorem upperTriangularFinTwo_apply_one (v : EuclideanSpace ℝ (Fin 2)) :
    upperTriangularFinTwo v 1 = 3 * v 1 := by
  simp [upperTriangularFinTwo]

@[simp]
theorem upperTriangularFinTwoInv_apply_zero (v : EuclideanSpace ℝ (Fin 2)) :
    upperTriangularFinTwoInv v 0 = 1 / 2 * v 0 - 1 / 6 * v 1 := by
  simp [upperTriangularFinTwoInv]

@[simp]
theorem upperTriangularFinTwoInv_apply_one (v : EuclideanSpace ℝ (Fin 2)) :
    upperTriangularFinTwoInv v 1 = 1 / 3 * v 1 := by
  simp [upperTriangularFinTwoInv]

/-- The non-scalar upper-triangular operator `upperTriangularFinTwo` belongs to
`generalLinearSet (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))`. -/
theorem upperTriangularFinTwo_mem_generalLinearSet :
    upperTriangularFinTwo ∈
      generalLinearSet (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) := by
  refine ⟨upperTriangularFinTwoInv, ?_, ?_⟩
  · ext v i
    (fin_cases i <;> simp); ring
  · ext v i
    (fin_cases i <;> simp); ring

/-- `upperTriangularFinTwo` is genuinely non-scalar: it is not a real multiple of the identity
operator on `EuclideanSpace ℝ (Fin 2)`. -/
theorem upperTriangularFinTwo_ne_smul_id (c : ℝ) :
    upperTriangularFinTwo ≠ c • .id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  intro h
  have hval := congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
    T (EuclideanSpace.single 1 1) 0) h
  simp at hval

/-- There exists a non-scalar invertible bounded linear operator inhabiting
`generalLinearSet (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))`. -/
theorem exists_nonScalar_mem_generalLinearSet_fin_two :
    ∃ T ∈ generalLinearSet (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
      ∀ c : ℝ, T ≠ c • .id ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨upperTriangularFinTwo, upperTriangularFinTwo_mem_generalLinearSet,
    upperTriangularFinTwo_ne_smul_id⟩

/-- Counterexample on `EuclideanSpace ℝ (Fin 2)` showing that even when `A` and `B` are invertible,
`0 < ‖A‖`, `‖A - B‖ < 1`, `‖A - B‖ < 1 / ‖A‖`, and `‖A.inverse.comp (A - B)‖ < 1` (so the Neumann
series $\sum_{k=0}^\infty (A^{-1}(A - B))^k$ converges), the unscaled bound
`‖id - B.inverse.comp A‖ ≤ ‖A.inverse‖ * ‖A - B‖ / (1 - ‖A - B‖)` does not hold: one must divide by
`1 - ‖A.inverse‖ * ‖A - B‖` rather than `1 - ‖A - B‖`. -/
theorem exists_neumann_proof_step_counterexample_fin_two :
    ∃ A B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      A ∈ generalLinearSet (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ∧
      B ∈ generalLinearSet (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ∧
      0 < ‖A‖ ∧
      ‖A - B‖ < 1 ∧
      ‖A - B‖ < 1 / ‖A‖ ∧
      ‖A.inverse.comp (A - B)‖ < 1 ∧
      ¬ (‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - B.inverse.comp A‖ ≤
          ‖A.inverse‖ * ‖A - B‖ / (1 - ‖A - B‖)) := by
  let I : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := .id ℝ _
  have hInorm : ‖I‖ = 1 := norm_id
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := (1 / 4 : ℝ) • I
  let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := (1 / 20 : ℝ) • I
  have hA_left : ((4 : ℝ) • I).comp A = I := by
    ext v
    simp [A, I]
  have hA_right : A.comp ((4 : ℝ) • I) = I := by
    ext v
    simp [A, I]
  have hB_left : ((20 : ℝ) • I).comp B = I := by
    ext v
    simp [B, I]
  have hB_right : B.comp ((20 : ℝ) • I) = I := by
    ext v
    simp [B, I]
  have hA_mem : A ∈ generalLinearSet _ _ := ⟨(4 : ℝ) • I, hA_left, hA_right⟩
  have hB_mem : B ∈ generalLinearSet _ _ := ⟨(20 : ℝ) • I, hB_left, hB_right⟩
  have hA_inv : A.inverse = (4 : ℝ) • I := inverse_eq hA_right hA_left
  have hB_inv : B.inverse = (20 : ℝ) • I := inverse_eq hB_right hB_left
  have hAnorm : ‖A‖ = 1 / 4 := by
    rw [norm_smul, hInorm]
    norm_num
  have hAinv_norm : ‖A.inverse‖ = 4 := by
    rw [hA_inv, norm_smul, hInorm]
    norm_num
  have hAB_eq : A - B = (1 / 5 : ℝ) • I := by
    ext v
    simp [A, B, I, ← sub_smul]
    norm_num
  have hAB_norm : ‖A - B‖ = 1 / 5 := by
    rw [hAB_eq, norm_smul, hInorm]
    norm_num
  have hcomp_eq : A.inverse.comp (A - B) = (4 / 5 : ℝ) • I := by
    rw [hA_inv, hAB_eq]
    ext v
    simp [I, smul_smul]
    norm_num
  have hcomp_norm : ‖A.inverse.comp (A - B)‖ = 4 / 5 := by
    rw [hcomp_eq, norm_smul, hInorm]
    norm_num
  have hres_eq : I - B.inverse.comp A = (-4 : ℝ) • I := by
    rw [hB_inv]
    ext v i
    simp [A, I, smul_smul]
    ring
  have hres_norm : ‖I - B.inverse.comp A‖ = 4 := by
    rw [hres_eq, norm_smul, hInorm]
    norm_num
  refine ⟨A, B, hA_mem, hB_mem, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [hAnorm]
  · linarith [hAB_norm]
  · rw [hAB_norm, hAnorm]
    norm_num
  · linarith [hcomp_norm]
  · rw [hres_norm, hAinv_norm, hAB_norm]
    norm_num

/-- Counterexample on `EuclideanSpace ℝ (Fin 2)` showing that the reciprocal-norm condition
`‖A - B‖ < 1 / ‖A‖` (even together with `‖A - B‖ < 1` and `0 < ‖A‖`) neither implies
`B ∈ generalLinearSet V V` nor ensures convergence of the Neumann series
`∑' k : ℕ, (A.inverse.comp (A - B)) ^ k`: one must require `‖A - B‖ < 1 / ‖A.inverse‖` instead. -/
theorem exists_threshold_one_div_norm_counterexample_fin_two :
    ∃ A B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      A ∈ generalLinearSet (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ∧
      0 < ‖A‖ ∧
      ‖A - B‖ < 1 ∧
      ‖A - B‖ < 1 / ‖A‖ ∧
      B ∉ generalLinearSet (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ∧
      ¬ Summable (fun k : ℕ ↦ (A.inverse.comp (A - B)) ^ k) := by
  let I : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := .id ℝ _
  have hInorm : ‖I‖ = 1 := norm_id
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := (1 / 4 : ℝ) • I
  have hA_left : ((4 : ℝ) • I).comp A = I := by
    ext v
    simp [A, I]
  have hA_right : A.comp ((4 : ℝ) • I) = I := by
    ext v
    simp [A, I]
  have hA_mem : A ∈ generalLinearSet _ _ := ⟨(4 : ℝ) • I, hA_left, hA_right⟩
  have hAnorm : ‖A‖ = 1 / 4 := by
    rw [norm_smul, hInorm]
    norm_num
  refine ⟨A, 0, hA_mem, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [hAnorm]
  · simpa [sub_zero, hAnorm] using (by norm_num : (1 / 4 : ℝ) < 1)
  · rw [sub_zero, hAnorm]
    norm_num
  · rw [mem_generalLinearSet_iff_isInvertible, isInvertible_zero_iff]
    rintro ⟨hsub, -⟩
    exact not_subsingleton (EuclideanSpace ℝ (Fin 2)) hsub
  · intro hsum
    have htend := hsum.tendsto_atTop_zero
    rw [sub_zero, inverse_comp_self_of_mem_generalLinearSet hA_mem] at htend
    have hpow :
        (fun k : ℕ ↦ (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) ^ k) =
          fun _ ↦ I :=
      funext fun k ↦ one_pow k
    rw [hpow] at htend
    have heq : I = 0 := tendsto_nhds_unique (tendsto_const_nhds (x := I)) htend
    have h01 : (1 : ℝ) = 0 := by simpa [heq] using hInorm.symm
    norm_num at h01

/-- Counterexample on `EuclideanSpace ℝ (Fin 2)` with invertible operators: both `A` and `B`
belong to `generalLinearSet V V`, `0 < ‖A‖`, `‖A - B‖ < 1`, and `‖A - B‖ < 1 / ‖A‖`, yet the
Neumann series `∑' k : ℕ, (A.inverse.comp (A - B)) ^ k` still diverges because
`‖A.inverse.comp (A - B)‖ > 1`. -/
theorem exists_invertible_threshold_one_div_norm_counterexample_fin_two :
    ∃ A B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      A ∈ generalLinearSet (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ∧
      B ∈ generalLinearSet (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ∧
      0 < ‖A‖ ∧
      ‖A - B‖ < 1 ∧
      ‖A - B‖ < 1 / ‖A‖ ∧
      ¬ Summable (fun k : ℕ ↦ (A.inverse.comp (A - B)) ^ k) := by
  let I : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := .id ℝ _
  have hInorm : ‖I‖ = 1 := norm_id
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := (1 / 4 : ℝ) • I
  let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := (-1 / 12 : ℝ) • I
  have hA_left : ((4 : ℝ) • I).comp A = I := by ext v; simp [A, I]
  have hA_right : A.comp ((4 : ℝ) • I) = I := by ext v; simp [A, I]
  have hB_left : ((-12 : ℝ) • I).comp B = I := by ext v; simp [B, I]; ring
  have hB_right : B.comp ((-12 : ℝ) • I) = I := by ext v; simp [B, I]; ring
  have hA_mem : A ∈ generalLinearSet _ _ := ⟨(4 : ℝ) • I, hA_left, hA_right⟩
  have hB_mem : B ∈ generalLinearSet _ _ := ⟨(-12 : ℝ) • I, hB_left, hB_right⟩
  have hA_inv : A.inverse = (4 : ℝ) • I := inverse_eq hA_right hA_left
  have hAnorm : ‖A‖ = 1 / 4 := by rw [norm_smul, hInorm]; norm_num
  have hAB_eq : A - B = (1 / 3 : ℝ) • I := by
    ext v; simp [A, B, I, ← sub_smul]; norm_num
  have hAB_norm : ‖A - B‖ = 1 / 3 := by rw [hAB_eq, norm_smul, hInorm]; norm_num
  have hcomp_eq : A.inverse.comp (A - B) = (4 / 3 : ℝ) • I := by
    rw [hA_inv, hAB_eq]; ext v; simp [I, smul_smul]; norm_num
  refine ⟨A, B, hA_mem, hB_mem, by linarith [hAnorm], by linarith [hAB_norm],
    by rw [hAB_norm, hAnorm]; norm_num, fun hsum ↦ ?_⟩
  have htend := (hsum.norm).tendsto_atTop_zero
  rw [hcomp_eq] at htend
  have hpow_norm : ∀ k : ℕ, ‖((4 / 3 : ℝ) • I) ^ k‖ = (4 / 3 : ℝ) ^ k := fun k ↦ by
    have hIk : I ^ k = I := one_pow k
    rw [smul_pow, hIk, norm_smul, hInorm, mul_one, Real.norm_of_nonneg (by positivity)]
  simp_rw [hpow_norm] at htend
  exact absurd htend (not_tendsto_nhds_of_tendsto_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4 / 3)) 0)

end CounterexamplesAndBenchmarks

end Papers.arxiv_2505_08491
