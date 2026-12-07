module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Foucart, "Optimal Algorithms for
   Nonlinear Estimation with Convex Models", arXiv:2512.20826 (v1),
   https://arxiv.org/abs/2512.20826.
   Original paper copyright (c) 2025 Simon Foucart (retained under CC BY 4.0), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see
   Section 5 of the legalcode). Modifications: mathematical statements and proofs translated and
   formalized in Lean 4; no endorsement by the original author is implied. See
   README.md.
-/

public import Papers.arxiv_2512_20826.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Error Bounds, Support Identities, and Separation (`arxiv-2512.20826`)

Section 1 worst-case and intrinsic estimation bounds, Section 2 support-function and affine-form
lemmas, Section 2.3 `ℓ_p^m` dual-norm and inaccurate-observation support identities,
finite-dimensional concave-convex separation, and non-vacuity witnesses in
`Papers.«arxiv-2512.20826»`.
-/

public section

namespace Papers.arxiv_2512_20826

open Filter Set Topology
open scoped BigOperators ENNReal NNReal Pointwise

section SectionOne

variable {F α X : Type*} [PseudoMetricSpace X]

/-- The worst-case estimation error is always nonnegative. -/
theorem worstCaseError_nonneg (K : Set F) (Λ : F → α) (Γ : F → X) (Δ : α → X) :
    0 ≤ worstCaseError K Λ Γ Δ := by
  rw [worstCaseError_def]; exact Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ dist_nonneg

/-- Pointwise bound by `worstCaseError` under boundedness above on `K`. -/
theorem dist_le_worstCaseError_of_mem {K : Set F} {Λ : F → α} {Γ : F → X} {Δ : α → X}
    (hbdd : BddAbove ((fun f ↦ dist (Γ f) (Δ (Λ f))) '' K)) {f : F} (hf : f ∈ K) :
    dist (Γ f) (Δ (Λ f)) ≤ worstCaseError K Λ Γ Δ := by
  rw [worstCaseError_def]; exact le_csSup hbdd ⟨f, hf, rfl⟩

/-- Upper-bound characterization of `worstCaseError` on a nonempty bounded model set `K`. -/
theorem worstCaseError_le_iff_of_bddAbove {K : Set F} (hK : K.Nonempty) {Λ : F → α}
    {Γ : F → X} {Δ : α → X} (hbdd : BddAbove ((fun f ↦ dist (Γ f) (Δ (Λ f))) '' K)) {e : ℝ} :
    worstCaseError K Λ Γ Δ ≤ e ↔ ∀ f ∈ K, dist (Γ f) (Δ (Λ f)) ≤ e := by
  rw [worstCaseError_def]
  exact ⟨fun h f hf ↦ (le_csSup hbdd ⟨f, hf, rfl⟩).trans h,
    fun h ↦ csSup_le (hK.image _) fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ h f hf⟩

/-- Boundedness and upper bound for `worstCaseError` from a uniform pointwise bound on `K`. -/
theorem bddAbove_and_worstCaseError_le_iff {K : Set F} (hK : K.Nonempty) {Λ : F → α}
    {Γ : F → X} {Δ : α → X} {e : ℝ} :
    (BddAbove ((fun f ↦ dist (Γ f) (Δ (Λ f))) '' K) ∧ worstCaseError K Λ Γ Δ ≤ e) ↔
      ∀ f ∈ K, dist (Γ f) (Δ (Λ f)) ≤ e :=
  ⟨fun ⟨hbdd, hle⟩ ↦ (worstCaseError_le_iff_of_bddAbove hK hbdd).mp hle, fun h ↦
    have hbdd : BddAbove ((fun f ↦ dist (Γ f) (Δ (Λ f))) '' K) :=
      ⟨e, fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ h f hf⟩
    ⟨hbdd, (worstCaseError_le_iff_of_bddAbove hK hbdd).mpr h⟩⟩

/-- The intrinsic error `e_♭` is always nonnegative. -/
theorem intrinsicError_nonneg (K : Set F) (Λ : F → α) (Γ : F → X) :
    0 ≤ intrinsicError K Λ Γ := by
  rw [intrinsicError_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ div_nonneg dist_nonneg (by norm_num)

/-- Pointwise bound on `dist (Γ f') (Γ f'') / 2` by `intrinsicError` when bounded above. -/
theorem dist_div_two_le_intrinsicError {K : Set F} {Λ : F → α} {Γ : F → X}
    (hbdd : BddAbove ((fun p : F × F ↦ dist (Γ p.1) (Γ p.2) / 2) '' sameObsPairs K Λ))
    {f' f'' : F} (hf' : f' ∈ K) (hf'' : f'' ∈ K) (hΛ : Λ f' = Λ f'') :
    dist (Γ f') (Γ f'') / 2 ≤ intrinsicError K Λ Γ := by
  rw [intrinsicError_def]
  exact le_csSup hbdd ⟨(f', f''), mem_sameObsPairs_iff.mpr ⟨hf', hf'', hΛ⟩, rfl⟩

private lemma dist_le_add_of_obs_eq {Λ : F → α} {Γ : F → X} {Δ : α → X} {f' f'' : F}
    (hΛ : Λ f' = Λ f'') :
    dist (Γ f') (Γ f'') ≤ dist (Γ f') (Δ (Λ f')) + dist (Γ f'') (Δ (Λ f'')) :=
  (dist_triangle _ (Δ (Λ f')) _).trans_eq (by rw [hΛ, dist_comm _ (Γ f'')])

private lemma dist_div_two_le_worstCaseError {K : Set F} {Λ : F → α} {Γ : F → X} {Δ : α → X}
    (hbdd : BddAbove ((fun f ↦ dist (Γ f) (Δ (Λ f))) '' K))
    {p : F × F} (hp : p ∈ sameObsPairs K Λ) :
    dist (Γ p.1) (Γ p.2) / 2 ≤ worstCaseError K Λ Γ Δ := by
  obtain ⟨hf', hf'', hΛ⟩ := mem_sameObsPairs_iff.mp hp
  linarith [dist_le_worstCaseError_of_mem hbdd hf', dist_le_worstCaseError_of_mem hbdd hf'',
    dist_le_add_of_obs_eq (Γ := Γ) (Δ := Δ) hΛ]

/-- Section 1 lower bound `e_♭ ≤ e(Δ)` for every estimation map `Δ` when `e(Δ)` is finite. -/
theorem intrinsicError_le_worstCaseError {K : Set F} {Λ : F → α} {Γ : F → X} (Δ : α → X)
    (hbdd : BddAbove ((fun f ↦ dist (Γ f) (Δ (Λ f))) '' K)) :
    intrinsicError K Λ Γ ≤ worstCaseError K Λ Γ Δ := by
  rw [intrinsicError_def]
  exact Real.sSup_le (fun _ ⟨_, hp, hEq⟩ ↦ hEq ▸ dist_div_two_le_worstCaseError hbdd hp)
    (worstCaseError_nonneg K Λ Γ Δ)

/-- Boundedness of the intrinsic error image follows from boundedness of `e(Δ)`. -/
theorem bddAbove_intrinsicError_of_bddAbove_worstCaseError {K : Set F} {Λ : F → α} {Γ : F → X}
    (Δ : α → X) (hbdd : BddAbove ((fun f ↦ dist (Γ f) (Δ (Λ f))) '' K)) :
    BddAbove ((fun p : F × F ↦ dist (Γ p.1) (Γ p.2) / 2) '' sameObsPairs K Λ) :=
  ⟨worstCaseError K Λ Γ Δ, by rintro _ ⟨p, hp, rfl⟩; exact dist_div_two_le_worstCaseError hbdd hp⟩

/-- Section 1 near-optimality bound `e(Γ ∘ Δ^{cons}) ≤ 2 e_♭` for every consistent recovery
map `Δ^{cons}`, assuming `e_♭` is finite. -/
theorem worstCaseError_comp_le_two_mul_intrinsicError {K : Set F} {Λ : F → α} {Γ : F → X}
    {Δcons : α → F} (hcons : IsConsistent K Λ Δcons)
    (hbdd : BddAbove ((fun p : F × F ↦ dist (Γ p.1) (Γ p.2) / 2) '' sameObsPairs K Λ)) :
    BddAbove ((fun f ↦ dist (Γ f) ((Γ ∘ Δcons) (Λ f))) '' K) ∧
      worstCaseError K Λ Γ (Γ ∘ Δcons) ≤ 2 * intrinsicError K Λ Γ := by
  have hpt : ∀ f ∈ K, dist (Γ f) ((Γ ∘ Δcons) (Λ f)) ≤ 2 * intrinsicError K Λ Γ := fun f hf ↦ by
    obtain ⟨hΛ, hmem⟩ := isConsistent_iff.mp hcons f hf
    simpa [Function.comp_apply] using by
      linarith [dist_div_two_le_intrinsicError hbdd hf hmem hΛ.symm]
  refine ⟨⟨2 * intrinsicError K Λ Γ, fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ hpt f hf⟩, ?_⟩
  rw [worstCaseError_def]
  exact Real.sSup_le (fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ hpt f hf)
    (by linarith [intrinsicError_nonneg K Λ Γ])

private lemma abs_sub_div_two_le {a b M : ℝ} (h1 : (a - b) / 2 ≤ M) (h2 : (b - a) / 2 ≤ M) :
    |a - b| / 2 ≤ M := by
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]; exact h1
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]; exact h2

/-- Scalar intrinsic-error boundedness equivalence for `γ : F → ℝ`. -/
theorem bddAbove_intrinsicError_iff_sub {K : Set F} {Λ : F → α} {γ : F → ℝ} :
    BddAbove ((fun p : F × F ↦ dist (γ p.1) (γ p.2) / 2) '' sameObsPairs K Λ) ↔
      BddAbove ((fun p : F × F ↦ (γ p.1 - γ p.2) / 2) '' sameObsPairs K Λ) := by
  refine ⟨fun ⟨M, hM⟩ ↦ ⟨M, ?_⟩, fun ⟨M, hM⟩ ↦ ⟨M, ?_⟩⟩
  · rintro _ ⟨p, hp, rfl⟩
    have hle : dist (γ p.1) (γ p.2) / 2 ≤ M := hM ⟨p, hp, rfl⟩
    rw [Real.dist_eq] at hle
    exact le_trans (by linarith [le_abs_self (γ p.1 - γ p.2)]) hle
  · rintro _ ⟨⟨f', f''⟩, hp, rfl⟩
    obtain ⟨hf', hf'', hΛ⟩ := mem_sameObsPairs_iff.mp hp
    change dist (γ f') (γ f'') / 2 ≤ M; rw [Real.dist_eq]
    exact abs_sub_div_two_le (hM ⟨(f', f''), hp, rfl⟩)
      (hM ⟨(f'', f'), mem_sameObsPairs_iff.mpr ⟨hf'', hf', hΛ.symm⟩, rfl⟩)

/-- Scalar intrinsic-error identity: for `γ : F → ℝ` with bounded-above intrinsic error on
`sameObsPairs K Λ`, `e_♭ = sup { (γ f' - γ f'') / 2 | f', f'' ∈ K, Λ f' = Λ f'' }`. -/
theorem intrinsicError_eq_sSup_sub (K : Set F) (Λ : F → α) (γ : F → ℝ)
    (hbdd : BddAbove ((fun p : F × F ↦ dist (γ p.1) (γ p.2) / 2) '' sameObsPairs K Λ)) :
    intrinsicError K Λ γ = sSup ((fun p : F × F ↦ (γ p.1 - γ p.2) / 2) '' sameObsPairs K Λ) := by
  have hbdd_sub := bddAbove_intrinsicError_iff_sub.mp hbdd
  rcases (sameObsPairs K Λ).eq_empty_or_nonempty with hemp | hne
  · simp [intrinsicError_def, hemp]
  · rw [intrinsicError_def]
    refine le_antisymm (csSup_le (hne.image _) ?_) (csSup_le (hne.image _) ?_)
    · rintro _ ⟨⟨f', f''⟩, hp, rfl⟩
      obtain ⟨hf', hf'', hΛ⟩ := mem_sameObsPairs_iff.mp hp
      change dist (γ f') (γ f'') / 2 ≤ _; rw [Real.dist_eq]
      exact abs_sub_div_two_le (le_csSup hbdd_sub ⟨(f', f''), hp, rfl⟩)
        (le_csSup hbdd_sub ⟨(f'', f'), mem_sameObsPairs_iff.mpr ⟨hf'', hf', hΛ.symm⟩, rfl⟩)
    · rintro _ ⟨p, hp, rfl⟩
      have hle : dist (γ p.1) (γ p.2) / 2 ≤ sSup ((fun p : F × F ↦
          dist (γ p.1) (γ p.2) / 2) '' sameObsPairs K Λ) := le_csSup hbdd ⟨p, hp, rfl⟩
      rw [Real.dist_eq] at hle
      exact le_trans (by linarith [le_abs_self (γ p.1 - γ p.2)]) hle

/-- Unconditional Section 1 lower bound `e_♭ ≤ e(Δ)` in `EReal` for every estimation map `Δ`. -/
theorem eIntrinsicError_le_eWorstCaseError (K : Set F) (Λ : F → α) (Γ : F → X) (Δ : α → X) :
    eIntrinsicError K Λ Γ ≤ eWorstCaseError K Λ Γ Δ := by
  rw [eIntrinsicError_def, eWorstCaseError_def]; refine iSup₂_le fun p hp ↦ ?_
  obtain ⟨hp1, hp2, hΛ⟩ := mem_sameObsPairs_iff.mp hp
  have hle_sup : ∀ f ∈ K,
      (dist (Γ f) (Δ (Λ f)) : EReal) ≤ ⨆ g ∈ K, (dist (Γ g) (Δ (Λ g)) : EReal) :=
    fun f hf ↦ le_iSup₂ (f := fun g (_ : g ∈ K) ↦ (dist (Γ g) (Δ (Λ g)) : EReal)) f hf
  have htri := dist_le_add_of_obs_eq (Γ := Γ) (Δ := Δ) hΛ
  rcases le_total (dist (Γ p.1) (Δ (Λ p.1))) (dist (Γ p.2) (Δ (Λ p.2))) with hle | hle
  · exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans (hle_sup p.2 hp2)
  · exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans (hle_sup p.1 hp1)

private lemma iSup_mem_coe_eq_coe_sSup {ι : Type*} {S : Set ι} (hS : S.Nonempty) {g : ι → ℝ}
    (hbdd : BddAbove (g '' S)) :
    (⨆ x ∈ S, (g x : EReal)) = ((sSup (g '' S) : ℝ) : EReal) := by
  refine le_antisymm ?_ (le_of_not_gt fun hlt ↦ ?_)
  · simp only [iSup_le_iff, EReal.coe_le_coe_iff]; exact fun x hx ↦ le_csSup hbdd ⟨x, hx, rfl⟩
  · obtain ⟨b, hlt1, hlt2⟩ := EReal.exists_between_coe_real hlt
    obtain ⟨_, ⟨x, hx, rfl⟩, hbx⟩ := exists_lt_of_lt_csSup (hS.image g)
      (EReal.coe_lt_coe_iff.mp hlt2)
    have hle : (g x : EReal) ≤ ⨆ y ∈ S, (g y : EReal) :=
      le_iSup₂ (f := fun y (_ : y ∈ S) ↦ (g y : EReal)) x hx
    exact absurd (EReal.coe_lt_coe_iff.mp (lt_of_le_of_lt hle hlt1)) (not_lt.mpr hbx.le)

/-- Bridge between `eWorstCaseError` and `worstCaseError` when `K` is nonempty and bounded. -/
theorem eWorstCaseError_eq_coe {K : Set F} (hK : K.Nonempty) {Λ : F → α} {Γ : F → X}
    {Δ : α → X} (hbdd : BddAbove ((fun f ↦ dist (Γ f) (Δ (Λ f))) '' K)) :
    eWorstCaseError K Λ Γ Δ = (worstCaseError K Λ Γ Δ : EReal) := by
  rw [eWorstCaseError_def, worstCaseError_def]; exact iSup_mem_coe_eq_coe_sSup hK hbdd

/-- Bridge between `eIntrinsicError` and `intrinsicError` when `K` is nonempty and bounded. -/
theorem eIntrinsicError_eq_coe {K : Set F} (hK : K.Nonempty) {Λ : F → α} {Γ : F → X}
    (hbdd : BddAbove ((fun p : F × F ↦ dist (Γ p.1) (Γ p.2) / 2) '' sameObsPairs K Λ)) :
    eIntrinsicError K Λ Γ = (intrinsicError K Λ Γ : EReal) := by
  obtain ⟨f₀, hf₀⟩ := hK; rw [eIntrinsicError_def, intrinsicError_def]
  exact iSup_mem_coe_eq_coe_sSup ⟨(f₀, f₀), mem_sameObsPairs_iff.mpr ⟨hf₀, hf₀, rfl⟩⟩ hbdd

end SectionOne

section SectionOneNorm

variable {F α X : Type*} [SeminormedAddCommGroup X]

/-- Norm-form expression for `worstCaseError` on a seminormed space `X`. -/
theorem worstCaseError_eq_sSup_norm_sub (K : Set F) (Λ : F → α) (Γ : F → X) (Δ : α → X) :
    worstCaseError K Λ Γ Δ = sSup ((fun f ↦ ‖Γ f - Δ (Λ f)‖) '' K) := by
  simp only [worstCaseError_def, dist_eq_norm]

/-- Norm-form expression for `intrinsicError` on a seminormed space `X`. -/
theorem intrinsicError_eq_sSup_norm_sub (K : Set F) (Λ : F → α) (Γ : F → X) :
    intrinsicError K Λ Γ = sSup ((fun p : F × F ↦ ‖Γ p.1 - Γ p.2‖ / 2) '' sameObsPairs K Λ) := by
  simp only [intrinsicError_def, dist_eq_norm]

end SectionOneNorm

section SupportAndForms

variable {F : Type*}

/-- Pointwise bound by `supportFun` when `η` is bounded above on `K`. -/
theorem apply_le_supportFun {K : Set F} {η : F → ℝ} (hbdd : BddAbove (η '' K))
    {f : F} (hf : f ∈ K) : η f ≤ supportFun K η := by
  rw [supportFun_def]; exact le_csSup hbdd ⟨f, hf, rfl⟩

/-- Equivalence between boundedness + `supportFun K η ≤ κ` and `∀ f ∈ K, η f ≤ κ`. -/
theorem bddAbove_and_supportFun_le_iff {K : Set F} (hK : K.Nonempty) {η : F → ℝ} {κ : ℝ} :
    (BddAbove (η '' K) ∧ supportFun K η ≤ κ) ↔ ∀ f ∈ K, η f ≤ κ := by
  rw [supportFun_def]
  exact ⟨fun ⟨hbdd, hle⟩ _ hf ↦ (le_csSup hbdd ⟨_, hf, rfl⟩).trans hle, fun h ↦
    have hbdd : BddAbove (η '' K) := ⟨κ, fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ h f hf⟩
    ⟨hbdd, csSup_le (hK.image _) fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ h f hf⟩⟩

/-- When `K` is nonempty and `η` is bounded above on `K`, `esupportFun K η = supportFun K η`. -/
theorem esupportFun_eq_coe_supportFun {K : Set F} (hK : K.Nonempty) {η : F → ℝ}
    (hbdd : BddAbove (η '' K)) : esupportFun K η = (supportFun K η : EReal) := by
  rw [esupportFun_def, supportFun_def]; exact iSup_mem_coe_eq_coe_sSup hK hbdd

/-- If `0 ∈ K`, `η` is bounded above on `K`, and `η 0 = 0`, then `0 ≤ supportFun K η`. -/
theorem supportFun_nonneg_of_zero_mem [Zero F] {K : Set F} (h0 : (0 : F) ∈ K) {η : F → ℝ}
    (hbdd : BddAbove (η '' K)) (hη0 : η 0 = 0) : 0 ≤ supportFun K η := by
  simpa [hη0] using apply_le_supportFun hbdd h0

/-- Positive homogeneity of `supportFun` for `t ≥ 0` on a nonempty set `K` when `η` is bounded
above on `K`. -/
theorem supportFun_smul_of_nonneg {K : Set F} (hK : K.Nonempty) {η : F → ℝ}
    (hbdd : BddAbove (η '' K)) {t : ℝ} (ht : 0 ≤ t) :
    supportFun K (fun f ↦ t * η f) = t * supportFun K η := by
  rcases ht.eq_or_lt with rfl | ht
  · simp only [zero_mul, supportFun_def]; rw [Set.Nonempty.image_const hK 0, csSup_singleton]
  · have hbdd_t : BddAbove ((fun f ↦ t * η f) '' K) := ⟨t * supportFun K η, by
      rintro _ ⟨f, hf, rfl⟩; exact mul_le_mul_of_nonneg_left (apply_le_supportFun hbdd hf) ht.le⟩
    rw [supportFun_def, supportFun_def]
    refine le_antisymm (csSup_le (hK.image _) ?_) ?_
    · rintro _ ⟨f, hf, rfl⟩; exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨f, hf, rfl⟩) ht.le
    · rw [← le_div_iff₀' ht]; refine csSup_le (hK.image _) ?_
      rintro _ ⟨f, hf, rfl⟩; exact (le_div_iff₀' ht).mpr (le_csSup hbdd_t ⟨f, hf, rfl⟩)

/-- Subadditivity of `supportFun` when both summands are bounded above on a nonempty set `K`. -/
theorem supportFun_add_le {K : Set F} (hK : K.Nonempty) {η₁ η₂ : F → ℝ}
    (hbdd₁ : BddAbove (η₁ '' K)) (hbdd₂ : BddAbove (η₂ '' K)) :
    supportFun K (η₁ + η₂) ≤ supportFun K η₁ + supportFun K η₂ := by
  rw [supportFun_def]; refine csSup_le (hK.image _) ?_; rintro _ ⟨f, hf, rfl⟩
  exact add_le_add (apply_le_supportFun hbdd₁ hf) (apply_le_supportFun hbdd₂ hf)

/-- Product-set additivity for `supportFun`: `\tn{(η₁, η₂)}_{K × E} = \tn{η₁}_K + \tn{η₂}_E`
when both `K` and `E` are nonempty and bounded above. -/
theorem supportFun_prod_add {G : Type*} {K : Set F} {E : Set G}
    (hK : K.Nonempty) (hE : E.Nonempty) {η₁ : F → ℝ} {η₂ : G → ℝ}
    (hbdd₁ : BddAbove (η₁ '' K)) (hbdd₂ : BddAbove (η₂ '' E)) :
    BddAbove ((fun p : F × G ↦ η₁ p.1 + η₂ p.2) '' (K ×ˢ E)) ∧
      supportFun (K ×ˢ E) (fun p ↦ η₁ p.1 + η₂ p.2) = supportFun K η₁ + supportFun E η₂ := by
  have hbdd : BddAbove ((fun p : F × G ↦ η₁ p.1 + η₂ p.2) '' (K ×ˢ E)) := by
    refine ⟨supportFun K η₁ + supportFun E η₂, ?_⟩
    rintro _ ⟨⟨f, e⟩, ⟨hf, he⟩, rfl⟩
    exact add_le_add (apply_le_supportFun hbdd₁ hf) (apply_le_supportFun hbdd₂ he)
  refine ⟨hbdd, le_antisymm ?_ ?_⟩
  · rw [supportFun_def]; refine csSup_le ((hK.prod hE).image _) ?_
    rintro _ ⟨⟨f, e⟩, ⟨hf, he⟩, rfl⟩
    exact add_le_add (apply_le_supportFun hbdd₁ hf) (apply_le_supportFun hbdd₂ he)
  · have hsup₁ : supportFun K η₁ ≤
        supportFun (K ×ˢ E) (fun p ↦ η₁ p.1 + η₂ p.2) - supportFun E η₂ := by
      rw [supportFun_def]; refine csSup_le (hK.image _) ?_; rintro _ ⟨f, hf, rfl⟩
      have hsup₂ : supportFun E η₂ ≤
          supportFun (K ×ˢ E) (fun p ↦ η₁ p.1 + η₂ p.2) - η₁ f := by
        rw [supportFun_def]; refine csSup_le (hE.image _) ?_; rintro _ ⟨e, he, rfl⟩
        have hle := apply_le_supportFun hbdd (⟨hf, he⟩ : (f, e) ∈ K ×ˢ E)
        dsimp only at hle; linarith
      linarith
    linarith

/-- Pointwise lower bound for `supAffineFun` under boundedness above. -/
theorem le_supAffineFun {m : ℕ} {ι : Type*} {c₀ : ι → ℝ} {c : ι → Fin m → ℝ} {y : Fin m → ℝ}
    (hbdd : BddAbove (Set.range fun i : ι ↦ c₀ i + ∑ k : Fin m, c i k * y k)) (i : ι) :
    c₀ i + ∑ k : Fin m, c i k * y k ≤ supAffineFun c₀ c y := by
  rw [supAffineFun_def]; exact le_ciSup hbdd i

/-- Upper bound on `supAffineFun` on a nonempty index type `ι`. -/
theorem supAffineFun_le {m : ℕ} {ι : Type*} [Nonempty ι] {c₀ : ι → ℝ} {c : ι → Fin m → ℝ}
    {y : Fin m → ℝ} {r : ℝ} (h : ∀ i : ι, c₀ i + ∑ k : Fin m, c i k * y k ≤ r) :
    supAffineFun c₀ c y ≤ r := by
  rw [supAffineFun_def]; exact ciSup_le h

/-- Negation duality between `infAffineFun` and `supAffineFun`. -/
theorem neg_supAffineFun {m : ℕ} {ι : Type*} (c₀ : ι → ℝ) (c : ι → Fin m → ℝ) (y : Fin m → ℝ) :
    -supAffineFun c₀ c y = infAffineFun (-c₀) (-c) y := by
  rw [supAffineFun_def, infAffineFun_def, iSup, iInf]
  have h : sSup (-Set.range fun i : ι ↦ (-c₀) i + ∑ k : Fin m, (-c) i k * y k) =
      sSup (Set.range fun i : ι ↦ c₀ i + ∑ k : Fin m, c i k * y k) := by
    congr 1; ext r; simp only [Set.mem_neg, Set.mem_range]
    constructor <;> rintro ⟨i, hi⟩ <;> refine ⟨i, ?_⟩ <;>
      simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at hi ⊢ <;> linarith
  rw [← h, Real.sSup_neg, neg_neg]

end SupportAndForms

section InaccurateObservations

private lemma holderConj_eq_one_of_top {p q : ℝ≥0∞} (h : p.HolderConjugate q) (hp : p = ∞) :
    q = 1 := by simpa [hp] using h.conj_eq

private lemma inner_le_piLp_norm_mul {m : ℕ} {p q : ℝ≥0∞} [h : p.HolderConjugate q]
    (c e : Fin m → ℝ) : ∑ k : Fin m, c k * e k ≤ ‖WithLp.toLp q c‖ * ‖WithLp.toLp p e‖ := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hsum : ∑ k : Fin m, c k * e k ≤ ∑ k : Fin m, |c k| * |e k| :=
    Finset.sum_le_sum fun k _ ↦ by rw [← abs_mul]; exact le_abs_self _
  refine hsum.trans ?_
  rcases eq_or_ne p ∞ with rfl | hp_top
  · have hq : q = 1 := holderConj_eq_one_of_top h rfl; subst hq
    rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_ciSup]; simp only [Real.norm_eq_abs, Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
      (le_ciSup (Finite.bddAbove_range (fun i : Fin m ↦ |e i|)) k) (abs_nonneg _)
  · rcases eq_or_ne q ∞ with rfl | hq_top
    · have hp : p = 1 := holderConj_eq_one_of_top h.symm rfl; subst hp
      rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_of_L1]; simp only [Real.norm_eq_abs, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
        (le_ciSup (Finite.bddAbove_range (fun i : Fin m ↦ |c i|)) k) (abs_nonneg _)
    · have hp_pos := ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero p q) hp_top
      have hq_pos := ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero q p) hq_top
      rw [PiLp.norm_eq_sum hq_pos, PiLp.norm_eq_sum hp_pos]
      simpa only [Real.norm_eq_abs, abs_abs] using Real.inner_le_Lp_mul_Lq (s := Finset.univ)
        (fun k ↦ |c k|) (fun k ↦ |e k|) (h.toReal_of_ne_top hp_top hq_top).symm

private lemma exists_lpUnitBall_inner_eq_norm_finite {m : ℕ} {p q : ℝ≥0∞}
    (h : p.HolderConjugate q) (hp_top : p ≠ ∞) (hq_top : q ≠ ∞) (c : Fin m → ℝ)
    (hc : WithLp.toLp q c ≠ 0) :
    ∃ e ∈ lpUnitBall m p, ∑ k : Fin m, c k * e k = ‖WithLp.toLp q c‖ := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  let N : ℝ := ‖WithLp.toLp q c‖
  have hnorm_pos : 0 < N := (norm_pos_iff (a := WithLp.toLp q c)).mpr hc
  have hHolder := h.toReal_of_ne_top hp_top hq_top
  have hp_pos := ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero p q) hp_top
  have hq_pos := ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero q p) hq_top
  let sgn : Fin m → ℝ := fun k ↦ if 0 ≤ c k then 1 else -1
  let e : Fin m → ℝ := fun k ↦ sgn k * (|c k| / N) ^ (q.toReal - 1)
  have hcsgn : ∀ k, c k * sgn k = |c k| := fun k ↦ by
    by_cases hk : 0 ≤ c k <;> simp [sgn, hk, abs_of_nonneg, abs_of_neg, lt_of_not_ge]
  have habs_sgn : ∀ k, |sgn k| = 1 := fun k ↦ by by_cases hk : 0 ≤ c k <;> simp [sgn, hk]
  have hN_pow : N ^ q.toReal = ∑ k : Fin m, |c k| ^ q.toReal := by
    have hnorm : N = (∑ k : Fin m, |c k| ^ q.toReal) ^ (1 / q.toReal) := by
      simpa [N, Real.norm_eq_abs] using PiLp.norm_eq_sum hq_pos (WithLp.toLp q c)
    have hnn : 0 ≤ ∑ k : Fin m, |c k| ^ q.toReal :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    rw [hnorm, ← Real.rpow_mul hnn, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
  have hp_mul_q : (q.toReal - 1) * p.toReal = q.toReal := by
    have h1 := hHolder.inv_add_inv_eq_one; rw [← one_div,
      ← one_div] at h1; field_simp at h1 ⊢; linarith
  refine ⟨e, mem_lpUnitBall_iff.mpr ?_, ?_⟩
  · rw [PiLp.norm_eq_sum hp_pos]
    have hterm : ∀ k : Fin m,
        ‖WithLp.toLp p e k‖ ^ p.toReal = |c k| ^ q.toReal / N ^ q.toReal := fun k ↦ by
      have habs : |e k| = (|c k| / N) ^ (q.toReal - 1) := by
        rw [abs_mul, habs_sgn, one_mul, abs_of_nonneg (by positivity)]
      simp only [Real.norm_eq_abs, habs]
      rw [← Real.rpow_mul (by positivity), hp_mul_q, Real.div_rpow (abs_nonneg _) hnorm_pos.le]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.sum_div, ← hN_pow,
      div_self (Real.rpow_pos_of_pos hnorm_pos q.toReal).ne', Real.one_rpow]
  · have hterm : ∀ k : Fin m, c k * e k = |c k| ^ q.toReal / N ^ (q.toReal - 1) := fun k ↦ by
      rw [show c k * e k = (c k * sgn k) * (|c k| / N) ^ (q.toReal - 1) by simp only [e]; ring,
        hcsgn, Real.div_rpow (abs_nonneg _) hnorm_pos.le, ← mul_div_assoc,
        ← Real.rpow_one_add' (abs_nonneg _) (by linarith [hq_pos] : 1 + (q.toReal - 1) ≠ 0),
        add_sub_cancel]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.sum_div, ← hN_pow,
      ← Real.rpow_sub hnorm_pos, sub_sub_cancel, Real.rpow_one]

private lemma exists_lpUnitBall_inner_eq_norm {m : ℕ} {p q : ℝ≥0∞} [h : p.HolderConjugate q]
    (c : Fin m → ℝ) : ∃ e ∈ lpUnitBall m p, ∑ k : Fin m, c k * e k = ‖WithLp.toLp q c‖ := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  by_cases hc : WithLp.toLp q c = 0
  · refine ⟨0, mem_lpUnitBall_iff.mpr (by simp), ?_⟩
    have hc0 : ∀ k, c k = 0 := fun k ↦
      by simpa using congrArg (fun v : PiLp q (fun _ : Fin m ↦ ℝ) ↦ v k) hc
    simp [hc, hc0]
  · have hm : Nonempty (Fin m) := by
      by_contra hne; rw [not_nonempty_iff] at hne
      exact hc (PiLp.ext fun k ↦ (IsEmpty.false k).elim)
    rcases eq_or_ne p ∞ with rfl | hp_top
    · have hq : q = 1 := holderConj_eq_one_of_top h rfl; subst hq
      let e : Fin m → ℝ := fun k ↦ if 0 ≤ c k then 1 else -1
      refine ⟨e, mem_lpUnitBall_iff.mpr ?_, ?_⟩
      · rw [PiLp.norm_eq_ciSup]; exact ciSup_le fun k ↦ by by_cases hk : 0 ≤ c k <;> simp [e, hk]
      · rw [PiLp.norm_eq_of_L1]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : 0 ≤ c k <;> simp [e, hk, abs_of_nonneg, abs_of_neg, lt_of_not_ge]
    · rcases eq_or_ne q ∞ with rfl | hq_top
      · have hp : p = 1 := holderConj_eq_one_of_top h.symm rfl; subst hp
        obtain ⟨k₀, _, hk₀⟩ := Finset.exists_max_image Finset.univ (fun k ↦ |c k|)
          Finset.univ_nonempty
        let sgn : ℝ := if 0 ≤ c k₀ then 1 else -1
        let e : Fin m → ℝ := Pi.single k₀ sgn
        refine ⟨e, mem_lpUnitBall_iff.mpr ?_, ?_⟩
        · rw [PiLp.norm_eq_of_L1]
          have hsum1 : ∑ k : Fin m, ‖WithLp.toLp 1 e k‖ = |sgn| := by
            simp only [Real.norm_eq_abs, e]
            rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ by simp [hk])
              (fun hmem ↦ (hmem (Finset.mem_univ k₀)).elim), Pi.single_eq_same]
          rw [hsum1]; by_cases h0 : 0 ≤ c k₀ <;> simp [sgn, h0]
        · rw [show ∑ k : Fin m, c k * e k = c k₀ * sgn by simp [e, Pi.single_apply],
            PiLp.norm_eq_ciSup]
          have hsup : ⨆ k : Fin m, ‖WithLp.toLp ∞ c k‖ = |c k₀| :=
            le_antisymm (ciSup_le fun k ↦ by simpa using hk₀ k (Finset.mem_univ k))
              (le_ciSup (Finite.bddAbove_range (fun i : Fin m ↦ ‖WithLp.toLp ∞ c i‖)) k₀)
          rw [hsup]; by_cases h0 : 0 ≤ c k₀ <;>
            simp [sgn, h0, abs_of_nonneg, abs_of_neg, lt_of_not_ge]
      · exact exists_lpUnitBall_inner_eq_norm_finite h hp_top hq_top c hc

/-- Support function of the `ℓ_p^m` unit ball equals the dual `ℓ_{p'}^m` norm:
`\sup_{e ∈ B_p^m} ∑ c_k e_k = ‖c‖_{p'}`. -/
theorem supportFun_lpBall {m : ℕ} {p q : ℝ≥0∞} [h : p.HolderConjugate q] (c : Fin m → ℝ) :
    BddAbove ((fun e : Fin m → ℝ ↦ ∑ k : Fin m, c k * e k) '' lpUnitBall m p) ∧
      supportFun (lpUnitBall m p) (fun e ↦ ∑ k : Fin m, c k * e k) = ‖WithLp.toLp q c‖ := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hpt : ∀ e ∈ lpUnitBall m p, ∑ k : Fin m, c k * e k ≤ ‖WithLp.toLp q c‖ := fun e he ↦
    (inner_le_piLp_norm_mul (h := h) c e).trans
      (mul_le_of_le_one_right (norm_nonneg (WithLp.toLp q c)) (mem_lpUnitBall_iff.mp he))
  have hbdd : BddAbove ((fun e : Fin m → ℝ ↦ ∑ k : Fin m, c k * e k) '' lpUnitBall m p) :=
    ⟨‖WithLp.toLp q c‖, fun _ ⟨e, he, hEq⟩ ↦ hEq ▸ hpt e he⟩
  refine ⟨hbdd, le_antisymm ?_ ?_⟩
  · rw [supportFun_def]; exact csSup_le ⟨_, 0, mem_lpUnitBall_iff.mpr (by simp), rfl⟩
      fun _ ⟨e, he, hEq⟩ ↦ hEq ▸ hpt e he
  · obtain ⟨e, he, heq⟩ := exists_lpUnitBall_inner_eq_norm (p := p) (q := q) c
    rw [← heq]; exact apply_le_supportFun hbdd he

private lemma sum_mul_inexactObs_eq {F : Type*} [AddCommGroup F] [Module ℝ F] {m : ℕ}
    (Λ : F →ₗ[ℝ] (Fin m → ℝ)) (c : Fin m → ℝ) :
    (fun r : F × (Fin m → ℝ) ↦ ∑ k : Fin m, c k * inexactObs Λ r k) =
      fun r ↦ (∑ k : Fin m, c k * Λ r.1 k) + ∑ k : Fin m, c k * r.2 k := by
  ext ⟨f, e⟩; simp [inexactObs_apply, mul_add, Finset.sum_add_distrib]

/-- Section 2.3 support-function formula for inaccurate observations on `K × B_p^m`:
`\tn{∑ c_k \tilde{λ}_k}_{K × B_p^m} = \tn{∑ c_k λ_k}_K + ‖c‖_{p'}`. -/
theorem supportFun_prod_lpBall {F : Type*} [AddCommGroup F] [Module ℝ F] {m : ℕ}
    {K : Set F} (hK : K.Nonempty) {Λ : F →ₗ[ℝ] (Fin m → ℝ)} {p q : ℝ≥0∞} [h : p.HolderConjugate q]
    (c : Fin m → ℝ) (hbdd : BddAbove ((fun f ↦ ∑ k : Fin m, c k * Λ f k) '' K)) :
    BddAbove ((fun r : F × (Fin m → ℝ) ↦
        ∑ k : Fin m, c k * inexactObs Λ r k) '' (K ×ˢ lpUnitBall m p)) ∧
      supportFun (K ×ˢ lpUnitBall m p) (fun r ↦ ∑ k : Fin m, c k * inexactObs Λ r k) =
        supportFun K (fun f ↦ ∑ k : Fin m, c k * Λ f k) + ‖WithLp.toLp q c‖ := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  rw [sum_mul_inexactObs_eq]
  have hE : (lpUnitBall m p).Nonempty := ⟨0, mem_lpUnitBall_iff.mpr (by simp)⟩
  obtain ⟨hbdd_lp, hsup_lp⟩ := supportFun_lpBall (p := p) (q := q) c
  obtain ⟨hbdd_prod, hsup_prod⟩ := supportFun_prod_add hK hE hbdd hbdd_lp
  exact ⟨hbdd_prod, hsup_prod.trans (by rw [hsup_lp])⟩

/-- Extended-real Section 2.3 support-function formula for inaccurate observations on
`K × B_p^m`, holding without `BddAbove` assumptions on `K`. -/
theorem esupportFun_prod_lpBall {F : Type*} [AddCommGroup F] [Module ℝ F] {m : ℕ}
    (K : Set F) (Λ : F →ₗ[ℝ] (Fin m → ℝ)) {p q : ℝ≥0∞} [h : p.HolderConjugate q]
    (c : Fin m → ℝ) :
    esupportFun (K ×ˢ lpUnitBall m p) (fun r ↦ ∑ k : Fin m, c k * inexactObs Λ r k) =
      esupportFun K (fun f ↦ ∑ k : Fin m, c k * Λ f k) + (‖WithLp.toLp q c‖ : EReal) := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  let η₁ : F → ℝ := fun f ↦ ∑ k : Fin m, c k * Λ f k
  let η₂ : (Fin m → ℝ) → ℝ := fun e ↦ ∑ k : Fin m, c k * e k
  rw [sum_mul_inexactObs_eq]
  have h0 : (0 : Fin m → ℝ) ∈ lpUnitBall m p := mem_lpUnitBall_iff.mpr (by simp)
  have hE : (lpUnitBall m p).Nonempty := ⟨0, h0⟩
  obtain ⟨hbdd₂, hsup₂⟩ := supportFun_lpBall (p := p) (q := q) c
  rcases K.eq_empty_or_nonempty with rfl | hK
  · simp [esupportFun_def]
  · by_cases hbdd₁ : BddAbove (η₁ '' K)
    · obtain ⟨hbdd_prod, hsup_prod⟩ := supportFun_prod_add hK hE hbdd₁ hbdd₂
      rw [esupportFun_eq_coe_supportFun (hK.prod hE) hbdd_prod, hsup_prod, hsup₂, EReal.coe_add,
        esupportFun_eq_coe_supportFun hK hbdd₁]
    · have htop₁ : esupportFun K η₁ = ⊤ := by
        rw [EReal.eq_top_iff_forall_lt]; refine fun r ↦ not_le.mp fun hle ↦ hbdd₁ ⟨r, ?_⟩
        rintro _ ⟨f, hf, rfl⟩; exact esupportFun_le_coe_iff.mp hle f hf
      have htop_prod : esupportFun (K ×ˢ lpUnitBall m p) (fun r ↦ η₁ r.1 + η₂ r.2) = ⊤ := by
        rw [EReal.eq_top_iff_forall_lt]; refine fun r ↦ not_le.mp fun hle ↦ hbdd₁ ⟨r, ?_⟩
        rintro _ ⟨f, hf, rfl⟩; simpa [η₂] using esupportFun_le_coe_iff.mp hle (f, 0) ⟨hf, h0⟩
      rw [htop_prod, htop₁, EReal.top_add_coe]

/-- Support function of the `ℓ_p^m` ball of radius `ε ≥ 0` equals `ε * ‖c‖_{p'}`:
`\sup_{e ∈ ε B_p^m} ∑ c_k e_k = ε ‖c‖_{p'}`. -/
theorem supportFun_lpBall_radius {m : ℕ} {p q : ℝ≥0∞} [h : p.HolderConjugate q] {ε : ℝ}
    (hε : 0 ≤ ε) (c : Fin m → ℝ) :
    BddAbove ((fun e : Fin m → ℝ ↦ ∑ k : Fin m, c k * e k) '' lpBall m p ε) ∧
      supportFun (lpBall m p ε) (fun e ↦ ∑ k : Fin m, c k * e k) = ε * ‖WithLp.toLp q c‖ := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hpt : ∀ e ∈ lpBall m p ε, ∑ k : Fin m, c k * e k ≤ ε * ‖WithLp.toLp q c‖ := fun e he ↦ by
    calc ∑ k : Fin m, c k * e k
        ≤ ‖WithLp.toLp q c‖ * ‖WithLp.toLp p e‖ := inner_le_piLp_norm_mul (h := h) c e
      _ ≤ ‖WithLp.toLp q c‖ * ε :=
          mul_le_mul_of_nonneg_left (mem_lpBall_iff.mp he) (norm_nonneg (WithLp.toLp q c))
      _ = ε * ‖WithLp.toLp q c‖ := mul_comm _ _
  have hbdd : BddAbove ((fun e : Fin m → ℝ ↦ ∑ k : Fin m, c k * e k) '' lpBall m p ε) :=
    ⟨ε * ‖WithLp.toLp q c‖, fun _ ⟨e, he, hEq⟩ ↦ hEq ▸ hpt e he⟩
  refine ⟨hbdd, le_antisymm ?_ ?_⟩
  · rw [supportFun_def]
    exact csSup_le ⟨_, 0, zero_mem_lpBall hε, rfl⟩ fun _ ⟨e, he, hEq⟩ ↦ hEq ▸ hpt e he
  · obtain ⟨e₀, he₀, he₀_eq⟩ := exists_lpUnitBall_inner_eq_norm (p := p) (q := q) c
    have hεe₀ : ε • e₀ ∈ lpBall m p ε := by
      rw [mem_lpBall_iff]
      change ‖ε • WithLp.toLp p e₀‖ ≤ ε
      rw [norm_smul, Real.norm_of_nonneg hε]
      exact mul_le_of_le_one_right hε (mem_lpUnitBall_iff.mp he₀)
    have heq : ∑ k : Fin m, c k * (ε • e₀) k = ε * ‖WithLp.toLp q c‖ := by
      calc ∑ k : Fin m, c k * (ε • e₀) k
          = ε * ∑ k : Fin m, c k * e₀ k := by
            simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ε * ‖WithLp.toLp q c‖ := by rw [he₀_eq]
    rw [← heq]
    exact apply_le_supportFun hbdd hεe₀

/-- Section 2.3 support-function formula for inaccurate observations on `K × ε B_p^m`:
`\tn{∑ c_k \tilde{λ}_k}_{K × ε B_p^m} = \tn{∑ c_k λ_k}_K + ε ‖c‖_{p'}`. -/
theorem supportFun_prod_lpBall_radius {F : Type*} [AddCommGroup F] [Module ℝ F] {m : ℕ}
    {K : Set F} (hK : K.Nonempty) {Λ : F →ₗ[ℝ] (Fin m → ℝ)} {p q : ℝ≥0∞} [h : p.HolderConjugate q]
    {ε : ℝ} (hε : 0 ≤ ε) (c : Fin m → ℝ)
    (hbdd : BddAbove ((fun f ↦ ∑ k : Fin m, c k * Λ f k) '' K)) :
    BddAbove ((fun r : F × (Fin m → ℝ) ↦
        ∑ k : Fin m, c k * inexactObs Λ r k) '' (K ×ˢ lpBall m p ε)) ∧
      supportFun (K ×ˢ lpBall m p ε) (fun r ↦ ∑ k : Fin m, c k * inexactObs Λ r k) =
        supportFun K (fun f ↦ ∑ k : Fin m, c k * Λ f k) + ε * ‖WithLp.toLp q c‖ := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  rw [sum_mul_inexactObs_eq]
  have hE : (lpBall m p ε).Nonempty := ⟨0, zero_mem_lpBall hε⟩
  obtain ⟨hbdd_lp, hsup_lp⟩ := supportFun_lpBall_radius (p := p) (q := q) hε c
  obtain ⟨hbdd_prod, hsup_prod⟩ := supportFun_prod_add hK hE hbdd hbdd_lp
  exact ⟨hbdd_prod, hsup_prod.trans (by rw [hsup_lp])⟩

/-- Extended-real Section 2.3 support-function formula for inaccurate observations on
`K × ε B_p^m` (`ε ≥ 0`), holding without `BddAbove` assumptions on `K`. -/
theorem esupportFun_prod_lpBall_radius {F : Type*} [AddCommGroup F] [Module ℝ F] {m : ℕ}
    (K : Set F) (Λ : F →ₗ[ℝ] (Fin m → ℝ)) {p q : ℝ≥0∞} [h : p.HolderConjugate q]
    {ε : ℝ} (hε : 0 ≤ ε) (c : Fin m → ℝ) :
    esupportFun (K ×ˢ lpBall m p ε) (fun r ↦ ∑ k : Fin m, c k * inexactObs Λ r k) =
      esupportFun K (fun f ↦ ∑ k : Fin m, c k * Λ f k) +
        ((ε * ‖WithLp.toLp q c‖ : ℝ) : EReal) := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  let η₁ : F → ℝ := fun f ↦ ∑ k : Fin m, c k * Λ f k
  let η₂ : (Fin m → ℝ) → ℝ := fun e ↦ ∑ k : Fin m, c k * e k
  rw [sum_mul_inexactObs_eq]
  have h0 : (0 : Fin m → ℝ) ∈ lpBall m p ε := zero_mem_lpBall hε
  have hE : (lpBall m p ε).Nonempty := ⟨0, h0⟩
  obtain ⟨hbdd₂, hsup₂⟩ := supportFun_lpBall_radius (p := p) (q := q) hε c
  rcases K.eq_empty_or_nonempty with rfl | hK
  · simp [esupportFun_def]
  · by_cases hbdd₁ : BddAbove (η₁ '' K)
    · obtain ⟨hbdd_prod, hsup_prod⟩ := supportFun_prod_add hK hE hbdd₁ hbdd₂
      rw [esupportFun_eq_coe_supportFun (hK.prod hE) hbdd_prod, hsup_prod, hsup₂, EReal.coe_add,
        esupportFun_eq_coe_supportFun hK hbdd₁]
    · have htop₁ : esupportFun K η₁ = ⊤ := by
        rw [EReal.eq_top_iff_forall_lt]; refine fun r ↦ not_le.mp fun hle ↦ hbdd₁ ⟨r, ?_⟩
        rintro _ ⟨f, hf, rfl⟩; exact esupportFun_le_coe_iff.mp hle f hf
      have htop_prod : esupportFun (K ×ˢ lpBall m p ε) (fun r ↦ η₁ r.1 + η₂ r.2) = ⊤ := by
        rw [EReal.eq_top_iff_forall_lt]; refine fun r ↦ not_le.mp fun hle ↦ hbdd₁ ⟨r, ?_⟩
        rintro _ ⟨f, hf, rfl⟩; simpa [η₂] using esupportFun_le_coe_iff.mp hle (f, 0) ⟨hf, h0⟩
      rw [htop_prod, htop₁, EReal.top_add_coe]

end InaccurateObservations

section FiniteDimSeparation

/-- Finite-dimensional separation lemma for a concave-minus-convex difference on a nonempty
convex set `K ⊆ F` without absorbency or topology on `F`. -/
theorem exists_linear_sep_of_concave_convex {F : Type*} [AddCommGroup F] [Module ℝ F] {m : ℕ}
    {K : Set F} (hK : Convex ℝ K) (hK_ne : K.Nonempty) (Λ : F →ₗ[ℝ] (Fin m → ℝ))
    {g₁ g₂ : F → ℝ} (hg₁ : ConcaveOn ℝ K g₁) (hg₂ : ConvexOn ℝ K g₂) {M : ℝ}
    (hM : ∀ f' ∈ K, ∀ f'' ∈ K, Λ f' = Λ f'' → g₁ f' - g₂ f'' ≤ M) :
    ∃ c : Fin m → ℝ, ∀ f' ∈ K, ∀ f'' ∈ K,
      g₁ f' - g₂ f'' - ∑ k : Fin m, c k * (Λ f' k - Λ f'' k) ≤ M := by
  classical
  let D : Set (Fin m → ℝ) := {y | ∃ f' ∈ K, ∃ f'' ∈ K, Λ f' - Λ f'' = y}
  let W : Submodule ℝ (Fin m → ℝ) := Submodule.span ℝ D
  let S : Set (W × ℝ) :=
    {p | ∃ f' ∈ K, ∃ f'' ∈ K, (Λ f' - Λ f'' : Fin m → ℝ) = (p.1 : Fin m → ℝ) ∧
      g₂ f'' - g₁ f' + M < p.2}
  have hS_conv : Convex ℝ S := by
    rintro ⟨w₁, t₁⟩ ⟨f₁', hf₁', f₁'', hf₁'', hw₁, ht₁⟩
      ⟨w₂, t₂⟩ ⟨f₂', hf₂', f₂'', hf₂'', hw₂, ht₂⟩ a b ha hb hab
    dsimp only at hw₁ hw₂ ht₁ ht₂
    refine ⟨a • f₁' + b • f₂', hK hf₁' hf₂' ha hb hab,
      a • f₁'' + b • f₂'', hK hf₁'' hf₂'' ha hb hab, ?_, ?_⟩
    · simp only [Prod.smul_mk, Prod.mk_add_mk, Submodule.coe_add, Submodule.coe_smul,
        map_add, map_smul, ← hw₁, ← hw₂]; module
    · have h2 := hg₂.2 hf₁'' hf₂'' ha hb hab; have h1 := hg₁.2 hf₁' hf₂' ha hb hab
      simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk] at h1 h2 ⊢
      have hM_comb : a * M + b * M = M := by rw [← add_mul, hab, one_mul]
      rcases ha.eq_or_lt with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simp only [zero_mul, zero_add, one_mul] at h1 h2 ⊢; linarith
      · have ha_lt := mul_lt_mul_of_pos_left ht₁ ha_pos
        have hb_le := mul_le_mul_of_nonneg_left ht₂.le hb; linarith
  have h0_notMem_S : ((0 : W), (0 : ℝ)) ∉ S := by
    rintro ⟨f', hf', f'', hf'', hΛ, hlt⟩
    linarith [hM f' hf' f'' hf'' (sub_eq_zero.mp (by simpa using hΛ))]
  have hW_top : Submodule.span ℝ {w : W | (w : Fin m → ℝ) ∈ D} = ⊤ := by
    rw [eq_top_iff]; rintro ⟨y, hy⟩ _
    induction hy using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (show ((⟨x, Submodule.subset_span hx⟩ : W) :
        Fin m → ℝ) ∈ D from hx)
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ ihx ihy =>
      exact Submodule.add_mem _ (ihx Submodule.mem_top) (ihy Submodule.mem_top)
    | smul a _ _ ihx => exact Submodule.smul_mem _ a (ihx Submodule.mem_top)
  let bW := Module.finBasis ℝ W
  have hfin : ∃ t : Finset W, (∀ w ∈ t, (w : Fin m → ℝ) ∈ D) ∧
      Submodule.span ℝ (t : Set W) = ⊤ := by
    have hb_span : ∀ j, bW j ∈ Submodule.span ℝ {w : W | (w : Fin m → ℝ) ∈ D} := fun j ↦ by
      rw [hW_top]; exact Submodule.mem_top
    choose s hs_sub hs_mem using fun j ↦ Submodule.mem_span_finite_of_mem_span (hb_span j)
    refine ⟨Finset.univ.biUnion s, fun w hw ↦ ?_, eq_top_iff.mpr fun x _ ↦ ?_⟩
    · obtain ⟨j, _, hwj⟩ := Finset.mem_biUnion.mp hw; exact hs_sub j hwj
    · rw [← bW.sum_repr x]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
        (Submodule.span_mono (Finset.subset_biUnion_of_mem s (Finset.mem_univ j)) (hs_mem j))
  obtain ⟨t, ht_D, ht_span⟩ := hfin
  have hD_symm : ∀ {y : Fin m → ℝ}, y ∈ D → -y ∈ D := by
    rintro y ⟨f', hf', f'', hf'', rfl⟩; exact ⟨f'', hf'', f', hf', by simp⟩
  choose fp' hfp' fp'' hfp'' hfp_eq using fun w : t ↦ ht_D w.1 w.2
  choose fn' hfn' fn'' hfn'' hfn_eq using fun w : t ↦ hD_symm (ht_D w.1 w.2)
  obtain ⟨f₀, hf₀⟩ := hK_ne
  let bound : ℝ := |g₂ f₀ - g₁ f₀| +
    ∑ w : t, (|g₂ (fp'' w) - g₁ (fp' w)| + |g₂ (fn'' w) - g₁ (fn' w)|)
  let T : (t → ℝ) →ₗ[ℝ] W :=
    { toFun := fun α ↦ ∑ w : t, α w • w.1
      map_add' := fun α β ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r α ↦ by simp [Finset.smul_sum, smul_smul] }
  let TL : (t → ℝ) →L[ℝ] W := T.toContinuousLinearMap
  have hTL_surj : Function.Surjective TL := fun w ↦ by
    have hw : w ∈ Submodule.span ℝ (t : Set W) := by rw [ht_span]; exact Submodule.mem_top
    obtain ⟨α, _, hα⟩ := Submodule.mem_span_finset.mp hw
    exact ⟨fun u ↦ α u.1, by simpa [TL, T] using (Finset.sum_coe_sort t (fun u ↦ α u • u)).trans hα⟩
  let B : Set (t → ℝ) := {α | ∀ w : t, |α w| < (1 : ℝ) / (Fintype.card t + 1)}
  have hB_open : IsOpen B := by
    have hB_eq : B = ⋂ w : t, {α : t → ℝ | |α w| < (1 : ℝ) / (Fintype.card t + 1)} := by
      ext α; simp [B]
    rw [hB_eq]
    exact isOpen_iInter_of_finite fun w ↦ isOpen_lt (continuous_apply w).abs continuous_const
  have hTB_open : IsOpen (TL '' B) := TL.isOpenMap hTL_surj _ hB_open
  have hTB_nonempty : (0 : W) ∈ TL '' B := ⟨0, fun w ↦ by simp [Nat.cast_add_one_pos], by simp⟩
  have hU_sub : (TL '' B) ×ˢ Set.Ioi (bound + M) ⊆ S := by
    rintro ⟨w, r⟩ ⟨⟨α, hα, rfl⟩, hr⟩
    let αp : t → ℝ := fun u ↦ max (α u) 0
    let αn : t → ℝ := fun u ↦ max (-α u) 0
    have hα_split : ∀ u, α u = αp u - αn u := fun u ↦ by
      rcases le_total 0 (α u) with h | h <;> simp [αp, αn, h]
    have hα_abs : ∀ u, αp u + αn u = |α u| := fun u ↦ by
      rcases le_total 0 (α u) with h | h <;>
        simp [αp, αn, h, abs_of_nonneg, abs_of_nonpos]
    have hsum_abs : ∑ u : t, (αp u + αn u) ≤ 1 := by
      simp_rw [hα_abs]; refine (Finset.sum_le_sum fun u _ ↦ (hα u).le).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    let α₀ : ℝ := 1 - ∑ u : t, (αp u + αn u)
    let wts : Option (t ⊕ t) → ℝ := fun x ↦ Option.elim x α₀ (Sum.elim αp αn)
    let pts' : Option (t ⊕ t) → F := fun x ↦ Option.elim x f₀ (Sum.elim fp' fn')
    let pts'' : Option (t ⊕ t) → F := fun x ↦ Option.elim x f₀ (Sum.elim fp'' fn'')
    have hwts_nn : ∀ j ∈ (Finset.univ : Finset (Option (t ⊕ t))), 0 ≤ wts j := by
      rintro (_ | (u | u)) _
      · exact sub_nonneg.mpr hsum_abs
      · exact le_max_right _ _
      · exact le_max_right _ _
    have hwts_sum : ∑ j ∈ (Finset.univ : Finset (Option (t ⊕ t))), wts j = 1 := by
      simp [wts, Fintype.sum_option, Fintype.sum_sum_type, Finset.sum_add_distrib, α₀]
    have hpts'_mem : ∀ j ∈ (Finset.univ : Finset (Option (t ⊕ t))), pts' j ∈ K := by
      rintro (_ | (u | u)) _ <;> simp [pts', hf₀, hfp', hfn']
    have hpts''_mem : ∀ j ∈ (Finset.univ : Finset (Option (t ⊕ t))), pts'' j ∈ K := by
      rintro (_ | (u | u)) _ <;> simp [pts'', hf₀, hfp'', hfn'']
    let f' : F := ∑ j : Option (t ⊕ t), wts j • pts' j
    let f'' : F := ∑ j : Option (t ⊕ t), wts j • pts'' j
    refine ⟨f', hK.sum_mem hwts_nn hwts_sum hpts'_mem,
      f'', hK.sum_mem hwts_nn hwts_sum hpts''_mem, ?_, ?_⟩
    · have hsub : Λ f' - Λ f'' = ∑ j : Option (t ⊕ t), wts j • (Λ (pts' j) - Λ (pts'' j)) := by
        simp only [f', f'', map_sum, map_smul, ← Finset.sum_sub_distrib, smul_sub]
      rw [hsub]
      simp only [Fintype.sum_option, Fintype.sum_sum_type, wts, pts', pts'', sub_self, smul_zero,
        zero_add, Option.elim_none, Option.elim_some, Sum.elim_inl, Sum.elim_inr, hfp_eq, hfn_eq]
      have hTL_coe : (TL α : Fin m → ℝ) = ∑ w : ↥t, α w • (w.1 : Fin m → ℝ) := by simp [TL, T]
      rw [hTL_coe, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [hα_split u, sub_smul, smul_neg, sub_eq_add_neg]
    · have hwts_le1 : ∀ j, wts j ≤ 1 := fun j ↦
        (Finset.single_le_sum (fun i _ ↦ hwts_nn i (Finset.mem_univ i))
          (Finset.mem_univ j)).trans hwts_sum.le
      have hsum_abs_le : ∑ j : Option (t ⊕ t), wts j * (g₂ (pts'' j) - g₁ (pts' j)) ≤
          ∑ j : Option (t ⊕ t), |g₂ (pts'' j) - g₁ (pts' j)| :=
        Finset.sum_le_sum fun j _ ↦
          (mul_le_mul_of_nonneg_left (le_abs_self _) (hwts_nn j (Finset.mem_univ j))).trans
            ((mul_le_mul_of_nonneg_right (hwts_le1 j) (abs_nonneg _)).trans_eq (one_mul _))
      have hbound_val : ∑ j : Option (t ⊕ t), wts j * (g₂ (pts'' j) - g₁ (pts' j)) ≤ bound := by
        refine hsum_abs_le.trans (le_of_eq ?_)
        simp only [Fintype.sum_option, Fintype.sum_sum_type, pts', pts'', bound,
          Option.elim_none, Option.elim_some, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib]
      have h2 := hg₂.map_sum_le hwts_nn hwts_sum hpts''_mem
      have h1 := hg₁.le_map_sum hwts_nn hwts_sum hpts'_mem
      simp only [smul_eq_mul] at h1 h2
      have hsub_sum : (∑ j, wts j * g₂ (pts'' j)) - ∑ j, wts j * g₁ (pts' j) =
          ∑ j, wts j * (g₂ (pts'' j) - g₁ (pts' j)) := by
        simp_rw [← Finset.sum_sub_distrib, mul_sub]
      dsimp only; linarith [mem_Ioi.mp hr]
  have hS_int : (interior S).Nonempty := ⟨(0, bound + M + 1), mem_interior.mpr
    ⟨(TL '' B) ×ˢ Set.Ioi (bound + M), hU_sub, hTB_open.prod isOpen_Ioi, hTB_nonempty, by simp⟩⟩
  have h0_not_int : ((0 : W), (0 : ℝ)) ∉ interior S := fun h ↦ h0_notMem_S (interior_subset h)
  obtain ⟨φ, hφ_ne, hφ_le⟩ :=
    geometric_hahn_banach_of_nonempty_interior_point hS_conv h0_not_int hS_int
  let α : ℝ := φ (0, 1)
  let φ₀ : W →ₗ[ℝ] ℝ := φ.toLinearMap.comp (LinearMap.inl ℝ W ℝ)
  have hφ_split : ∀ (w : W) (r : ℝ), φ (w, r) = φ₀ w + α * r := fun w r ↦ by
    have hpair : (w, r) = LinearMap.inl ℝ W ℝ w + r • ((0 : W), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hpair, map_add, map_smul, smul_eq_mul]
    simp [φ₀, α, mul_comm]
  have hφ_zero : φ (0, 0) = 0 := map_zero φ
  have hα_nonpos : α ≤ 0 := by
    by_contra hα_pos; push Not at hα_pos
    let r₀ : ℝ := max 1 (g₂ f₀ - g₁ f₀ + M + 1)
    have hr₀_mem : ((0 : W), r₀) ∈ S :=
      ⟨f₀, hf₀, f₀, hf₀, by simp, lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩
    have hle0 : φ (0, r₀) ≤ 0 := hφ_zero ▸ hφ_le _ hr₀_mem
    have hr₀_pos : 0 < r₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [hφ_split, map_zero, zero_add] at hle0; nlinarith
  have hα_ne : α ≠ 0 := by
    intro hα0
    have hφ_W : ∀ w : W, (w : Fin m → ℝ) ∈ D → φ₀ w = 0 := by
      have hle_zero : ∀ u : W, (u : Fin m → ℝ) ∈ D → φ₀ u ≤ 0 := by
        rintro u ⟨g', hg', g'', hg'', hΛu⟩
        have hu_mem : (u, g₂ g'' - g₁ g' + M + 1) ∈ S := ⟨g', hg', g'', hg'', hΛu, by linarith⟩
        have hle : φ (u, g₂ g'' - g₁ g' + M + 1) ≤ 0 := hφ_zero ▸ hφ_le _ hu_mem
        rwa [hφ_split, hα0, zero_mul, add_zero] at hle
      rintro w ⟨f', hf', f'', hf'', hΛ⟩
      have hle1 := hle_zero w ⟨f', hf', f'', hf'', hΛ⟩
      have hle2 := hle_zero (-w) ⟨f'', hf'', f', hf', by simp [← hΛ]⟩
      rw [map_neg] at hle2; linarith
    have hφ_all : ∀ p : W × ℝ, φ p = 0 := fun ⟨w, r⟩ ↦ by
      have hw_mem : w ∈ Submodule.span ℝ {u : W | (u : Fin m → ℝ) ∈ D} := by
        rw [hW_top]; exact Submodule.mem_top
      have hφ_w0 : φ₀ w = 0 := by
        induction hw_mem using Submodule.span_induction with
        | mem u hu => exact hφ_W u hu
        | zero => exact map_zero φ₀
        | add u v _ _ ihu ihv => rw [map_add, ihu, ihv, add_zero]
        | smul c u _ ihu => rw [map_smul, ihu, smul_zero]
      rw [hφ_split, hφ_w0, hα0, zero_mul, add_zero]
    exact hφ_ne (ContinuousLinearMap.ext hφ_all)
  have hα_neg : α < 0 := lt_of_le_of_ne hα_nonpos hα_ne
  let ψ : W →ₗ[ℝ] ℝ := (-α)⁻¹ • φ₀
  obtain ⟨g, hg⟩ := ψ.exists_extend
  let c : Fin m → ℝ := fun k ↦ -g (Pi.single k 1)
  refine ⟨c, fun f' hf' f'' hf'' ↦ ?_⟩
  have hg_sum : ∀ y : Fin m → ℝ, g y = ∑ k : Fin m, g (Pi.single k 1) * y k := fun y ↦ by
    conv_lhs => rw [← (Pi.basisFun ℝ (Fin m)).sum_repr y]
    simp only [Pi.basisFun_repr, Pi.basisFun_apply, map_sum, map_smul, smul_eq_mul, mul_comm]
  have hc_eq : ∑ k : Fin m, c k * (Λ f' k - Λ f'' k) = -g (Λ f' - Λ f'') := by
    rw [hg_sum (Λ f' - Λ f''), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [c]
  have hy_W : Λ f' - Λ f'' ∈ W := Submodule.subset_span ⟨f', hf', f'', hf'', rfl⟩
  have hg_val : g (Λ f' - Λ f'') = ψ ⟨Λ f' - Λ f'', hy_W⟩ :=
    LinearMap.congr_fun hg ⟨Λ f' - Λ f'', hy_W⟩
  have hle_diff : ψ ⟨Λ f' - Λ f'', hy_W⟩ ≤ g₂ f'' - g₁ f' + M := by
    have hpos : 0 < -α := neg_pos.mpr hα_neg
    have hle0 : φ (⟨Λ f' - Λ f'', hy_W⟩, g₂ f'' - g₁ f' + M) ≤ 0 := by
      by_contra hgt; push Not at hgt
      let ε : ℝ := φ (⟨Λ f' - Λ f'', hy_W⟩, g₂ f'' - g₁ f' + M) / (2 * (-α))
      have hε_pos : 0 < ε := div_pos hgt (by positivity)
      have hr_mem : (⟨Λ f' - Λ f'', hy_W⟩, g₂ f'' - g₁ f' + M + ε) ∈ S :=
        ⟨f', hf', f'', hf'', rfl, by linarith⟩
      have hle_ε : φ (⟨Λ f' - Λ f'', hy_W⟩, g₂ f'' - g₁ f' + M + ε) ≤ 0 := hφ_zero ▸ hφ_le _ hr_mem
      rw [hφ_split] at hle_ε
      have hsplit0 := hφ_split ⟨Λ f' - Λ f'', hy_W⟩ (g₂ f'' - g₁ f' + M)
      have hε_eq : α * ε = -φ (⟨Λ f' - Λ f'', hy_W⟩, g₂ f'' - g₁ f' + M) / 2 := by
        dsimp [ε]; field_simp
      linarith
    rw [hφ_split] at hle0
    have h1 : φ₀ ⟨Λ f' - Λ f'', hy_W⟩ ≤ (-α) * (g₂ f'' - g₁ f' + M) := by linarith
    simp only [ψ, LinearMap.smul_apply, smul_eq_mul, inv_mul_eq_div]
    exact (div_le_iff₀' hpos).mpr h1
  rw [hc_eq, hg_val]; linarith

end FiniteDimSeparation

section NonVacuityWitnesses

/-- Non-vacuity and sharpness witness for Section 1 recovery bounds on `EuclideanSpace ℝ (Fin 2)`:
there exist a nonempty convex model `K`, observation map `Λ`, target `Γ`, and consistent recovery
map `Δcons` with `0 < intrinsicError K Λ Γ`, `intrinsicError K Λ Γ = 1`, and
`worstCaseError K Λ Γ (Γ ∘ Δcons) = 2 * intrinsicError K Λ Γ`. -/
theorem sectionOne_recovery_nonvacuity_witness :
    ∃ (K : Set (EuclideanSpace ℝ (Fin 2))) (Λ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (Γ : EuclideanSpace ℝ (Fin 2) → ℝ) (Δcons : ℝ → EuclideanSpace ℝ (Fin 2)),
      K.Nonempty ∧ Convex ℝ K ∧ IsConsistent K Λ Δcons ∧
        0 < intrinsicError K Λ Γ ∧ intrinsicError K Λ Γ = 1 ∧
        worstCaseError K Λ Γ (Γ ∘ Δcons) = 2 * intrinsicError K Λ Γ := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let Λ : EuclideanSpace ℝ (Fin 2) → ℝ := fun f ↦ f 0
  let Γ : EuclideanSpace ℝ (Fin 2) → ℝ := fun f ↦ f 1
  let Δcons : ℝ → EuclideanSpace ℝ (Fin 2) := fun y ↦ WithLp.toLp 2 ![y, 1 - |y|]
  have hnorm_pair : ∀ a b : ℝ, ‖WithLp.toLp 2 ![a, b]‖ = √(a ^ 2 + b ^ 2) := fun a b ↦ by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hcoord : ∀ f ∈ K, |f 0| ≤ 1 ∧ |f 1| ≤ 1 := fun f hf ↦ by
    have hf1 : ‖f‖ ≤ 1 := mem_closedBall_zero_iff.mp hf
    exact ⟨(PiLp.norm_apply_le f 0).trans hf1, (PiLp.norm_apply_le f 1).trans hf1⟩
  have hcons : IsConsistent K Λ Δcons := by
    rw [isConsistent_iff]; refine fun f hf ↦ ⟨rfl, mem_closedBall_zero_iff.mpr ?_⟩
    rw [hnorm_pair]; have hf0 : |f 0| ≤ 1 := (hcoord f hf).1
    exact Real.sqrt_le_one.mpr (by nlinarith [sq_abs (f 0), abs_nonneg (f 0)])
  have heb_pt : ∀ p ∈ sameObsPairs K Λ, dist (Γ p.1) (Γ p.2) / 2 ≤ 1 := by
    rintro ⟨f', f''⟩ hp; obtain ⟨hf', hf'', _⟩ := mem_sameObsPairs_iff.mp hp
    rw [Real.dist_eq]; linarith [abs_sub (f' 1) (f'' 1), (hcoord f' hf').2, (hcoord f'' hf'').2]
  have hbdd_eb : BddAbove ((fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      dist (Γ p.1) (Γ p.2) / 2) '' sameObsPairs K Λ) :=
    ⟨1, by rintro _ ⟨p, hp, rfl⟩; exact heb_pt p hp⟩
  let fPos : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
  let fNeg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), -1]
  have hfPos : fPos ∈ K := mem_closedBall_zero_iff.mpr (by rw [hnorm_pair]; norm_num)
  have hfNeg : fNeg ∈ K := mem_closedBall_zero_iff.mpr (by rw [hnorm_pair]; norm_num)
  have heb_eq : intrinsicError K Λ Γ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [intrinsicError_def]
      exact Real.sSup_le (by rintro _ ⟨p, hp, rfl⟩; exact heb_pt p hp) zero_le_one
    · have hle := dist_div_two_le_intrinsicError hbdd_eb hfPos hfNeg rfl
      have hdist : dist (Γ fPos) (Γ fNeg) / 2 = 1 := by simp [Γ, fPos, fNeg, Real.dist_eq]; norm_num
      linarith
  have hwc_pt : ∀ f ∈ K, dist (Γ f) ((Γ ∘ Δcons) (Λ f)) ≤ 2 := fun f hf ↦ by
    have hf0 : |f 0| ≤ 1 := (hcoord f hf).1
    have hf1 : |f 1| ≤ 1 := (hcoord f hf).2
    have h1 : abs (1 - |f 0|) ≤ 1 := abs_le.mpr ⟨by linarith, by linarith [abs_nonneg (f 0)]⟩
    rw [Function.comp_apply, Real.dist_eq]
    calc abs (f 1 - (1 - |f 0|)) ≤ abs (f 1) + abs (1 - |f 0|) := abs_sub _ _
      _ ≤ 2 := by linarith
  have hbdd_wc : BddAbove ((fun f ↦ dist (Γ f) ((Γ ∘ Δcons) (Λ f))) '' K) :=
    ⟨2, by rintro _ ⟨f, hf, rfl⟩; exact hwc_pt f hf⟩
  have hwc_eq : worstCaseError K Λ Γ (Γ ∘ Δcons) = 2 := by
    refine le_antisymm ?_ ?_
    · rw [worstCaseError_def]
      exact Real.sSup_le (by rintro _ ⟨f, hf, rfl⟩; exact hwc_pt f hf) (by norm_num)
    · have hle := dist_le_worstCaseError_of_mem hbdd_wc hfNeg
      have hdist : dist (Γ fNeg) ((Γ ∘ Δcons) (Λ fNeg)) = 2 := by
        simp [Γ, Λ, Δcons, fNeg, Real.dist_eq]; norm_num
      linarith
  exact ⟨K, Λ, Γ, Δcons, ⟨0, Metric.mem_closedBall_self zero_le_one⟩, convex_closedBall 0 1,
    hcons, heb_eq ▸ zero_lt_one, heb_eq, by rw [heb_eq, hwc_eq, mul_one]⟩

/-- Non-vacuity witness for Section 2.3 `ℓ_p^m` dual-norm and inaccurate-observation support
identities with `p = 2` and `q = 2`. -/
theorem inexactObs_lpBall_nonvacuity_witness :
    let p : ℝ≥0∞ := 2
    let q : ℝ≥0∞ := 2
    let K : Set (Fin 2 → ℝ) := lpUnitBall 2 p
    let Λ : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := LinearMap.id
    let c : Fin 2 → ℝ := ![3, 4]
    p.HolderConjugate q ∧ 0 < ‖WithLp.toLp q c‖ ∧
      supportFun (lpUnitBall 2 p) (fun e ↦ ∑ k : Fin 2, c k * e k) = 5 ∧
      supportFun (K ×ˢ lpUnitBall 2 p) (fun r ↦ ∑ k : Fin 2, c k * inexactObs Λ r k) = 10 ∧
      esupportFun (K ×ˢ lpUnitBall 2 p) (fun r ↦ ∑ k : Fin 2, c k * inexactObs Λ r k) =
        (10 : EReal) := by
  intro p q K Λ c
  have hconj : p.HolderConjugate q := inferInstance
  have hnorm_c : ‖WithLp.toLp q c‖ = 5 := by
    rw [PiLp.norm_eq_of_L2]
    have hsum : ∑ i : Fin 2, ‖WithLp.toLp q c i‖ ^ 2 = (5 : ℝ) ^ 2 := by
      simp [c, Fin.sum_univ_two, Real.norm_eq_abs]; norm_num
    rw [hsum, Real.sqrt_sq (by norm_num)]
  have hsup_ball : supportFun (lpUnitBall 2 p) (fun e ↦ ∑ k : Fin 2, c k * e k) = 5 :=
    (supportFun_lpBall (p := p) (q := q) c).2.trans hnorm_c
  have hK_ne : K.Nonempty := ⟨0, mem_lpUnitBall_iff.mpr (by simp)⟩
  have hbdd_K : BddAbove ((fun f ↦ ∑ k : Fin 2, c k * Λ f k) '' K) := by
    simpa [K, Λ] using (supportFun_lpBall (p := p) (q := q) c).1
  have hsup_K : supportFun K (fun f ↦ ∑ k : Fin 2, c k * Λ f k) = 5 := by
    simpa [K, Λ] using hsup_ball
  have hsup_prod :
      supportFun (K ×ˢ lpUnitBall 2 p) (fun r ↦ ∑ k : Fin 2, c k * inexactObs Λ r k) = 10 := by
    rw [(supportFun_prod_lpBall hK_ne (p := p) (q := q) c hbdd_K).2, hsup_K, hnorm_c]; norm_num
  have hesup_prod :
      esupportFun (K ×ˢ lpUnitBall 2 p) (fun r ↦ ∑ k : Fin 2, c k * inexactObs Λ r k) =
        (10 : EReal) := by
    rw [esupportFun_prod_lpBall K Λ (p := p) (q := q) c,
      esupportFun_eq_coe_supportFun hK_ne hbdd_K, hsup_K, hnorm_c, ← EReal.coe_add,
      show (5 : ℝ) + 5 = 10 by norm_num]
    rfl
  exact ⟨hconj, hnorm_c ▸ by norm_num, hsup_ball, hsup_prod, hesup_prod⟩

/-- Non-vacuity witness for arbitrary-radius (`ε = 2`) Section 2.3 `ℓ_p^m` dual-norm and
inaccurate-observation support identities with `p = 2` and `q = 2`. -/
theorem inexactObs_lpBall_radius_nonvacuity_witness :
    let p : ℝ≥0∞ := 2
    let q : ℝ≥0∞ := 2
    let ε : ℝ := 2
    let K : Set (Fin 2 → ℝ) := lpUnitBall 2 p
    let Λ : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := LinearMap.id
    let c : Fin 2 → ℝ := ![3, 4]
    p.HolderConjugate q ∧ 0 < ‖WithLp.toLp q c‖ ∧
      supportFun (lpBall 2 p ε) (fun e ↦ ∑ k : Fin 2, c k * e k) = 10 ∧
      supportFun (K ×ˢ lpBall 2 p ε) (fun r ↦ ∑ k : Fin 2, c k * inexactObs Λ r k) = 15 ∧
      esupportFun (K ×ˢ lpBall 2 p ε) (fun r ↦ ∑ k : Fin 2, c k * inexactObs Λ r k) =
        (15 : EReal) := by
  intro p q ε K Λ c
  have hconj : p.HolderConjugate q := inferInstance
  have hnorm_c : ‖WithLp.toLp q c‖ = 5 := by
    rw [PiLp.norm_eq_of_L2]
    have hsum : ∑ i : Fin 2, ‖WithLp.toLp q c i‖ ^ 2 = (5 : ℝ) ^ 2 := by
      simp [c, Fin.sum_univ_two, Real.norm_eq_abs]; norm_num
    rw [hsum, Real.sqrt_sq (by norm_num)]
  have hε : 0 ≤ ε := by norm_num
  have hsup_ball : supportFun (lpBall 2 p ε) (fun e ↦ ∑ k : Fin 2, c k * e k) = 10 := by
    rw [(supportFun_lpBall_radius (p := p) (q := q) hε c).2, hnorm_c]; norm_num
  have hK_ne : K.Nonempty := ⟨0, mem_lpUnitBall_iff.mpr (by simp)⟩
  have hbdd_K : BddAbove ((fun f ↦ ∑ k : Fin 2, c k * Λ f k) '' K) := by
    simpa [K, Λ] using (supportFun_lpBall (p := p) (q := q) c).1
  have hsup_K : supportFun K (fun f ↦ ∑ k : Fin 2, c k * Λ f k) = 5 := by
    simpa [K, Λ] using (supportFun_lpBall (p := p) (q := q) c).2.trans hnorm_c
  have hsup_prod :
      supportFun (K ×ˢ lpBall 2 p ε) (fun r ↦ ∑ k : Fin 2, c k * inexactObs Λ r k) = 15 := by
    rw [(supportFun_prod_lpBall_radius hK_ne (p := p) (q := q) hε c hbdd_K).2, hsup_K, hnorm_c]
    norm_num
  have hesup_prod :
      esupportFun (K ×ˢ lpBall 2 p ε) (fun r ↦ ∑ k : Fin 2, c k * inexactObs Λ r k) =
        (15 : EReal) := by
    rw [esupportFun_prod_lpBall_radius K Λ (p := p) (q := q) hε c,
      esupportFun_eq_coe_supportFun hK_ne hbdd_K, hsup_K, hnorm_c, ← EReal.coe_add,
      show (5 : ℝ) + ε * 5 = 15 by norm_num]
    rfl
  exact ⟨hconj, hnorm_c ▸ by norm_num, hsup_ball, hsup_prod, hesup_prod⟩

end NonVacuityWitnesses

end Papers.arxiv_2512_20826

end
