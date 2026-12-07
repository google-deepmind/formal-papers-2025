module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fletcher Gates, Scott Rodney, "Geometric
   Structure in Weighted Alpert Wavelets", arXiv:2503.21046, https://arxiv.org/abs/2503.21046.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Papers.arxiv_2503_21046.Defs
public import Papers.arxiv_2503_21046.PolynomialDefs
public import TauCeti.MeasureTheory.Integral.PiSystem

/-!
# Dyadic Towers, Tops, Orthogonal Projections, and Telescoping (`arXiv:2503.21046`, Section 5)

This module formalizes the first part of Section 5 ("Variable Alpert Bases", `main.tex`
lines 308–371) of Fletcher Gates and Scott Rodney, *Geometric Structure in Weighted Alpert
Wavelets* (`arXiv:2503.21046`):

- Dyadic towers $\Gamma(Q)$, tower tops $T$, equivalence of towers, and the partition of
  $\mathbb{R}^n$ into pairwise-disjoint unique tops $\tau(D)$ (`tower`, `towerTop`, `dyadicTops`,
  `towerTop_eq_or_disjoint`, `pairwiseDisjoint_dyadicTops`, `biUnion_dyadicTops`).
- Orthogonal projections $\mathbb{E}^\mu_{Q,U}$ (`componentProj`), $\mathbb{E}^\mu_{T,U_T}$,
  $\triangle^\mu_{Q,U,V}$ (`alpertProj`), difference spaces $P_{Q,V}(\mu) \ominus P_{Q,U}(\mu)$
  (`diffComponentSpace`) with projections $\mathbb{E}^\mu_{Q,V} - \mathbb{E}^\mu_{Q,U}$
  (`diffComponentProj`), and top function intersections $U_T = \bigcap_{Q \subset T} U_Q$
  (`topFunctions`).
- Remark 2 (`componentProj_empty`, `diffComponentProj_empty_right`), Theorem 3 orthogonality
  conditions (`alpertProj_integral_mul_eq_zero`), intermediate subspace decomposition
  (`iSup_children_componentSpace_eq`), Remark 1 chained telescoping
  (`variable_alpert_chained_telescoping`), and Theorem 3 telescoping
  (`variable_alpert_telescoping`, `variable_alpert_telescoping_set`).
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2503_21046
/-- The tower $\Gamma(Q) = \{R \in D : Q \subseteq R\}$ of a cube $Q \in D$
(`main.tex` line 313). -/
def tower {n : ℕ} (D : Set (Set (Fin n → ℝ))) (Q : Set (Fin n → ℝ)) : Set (Set (Fin n → ℝ)) :=
  {R ∈ D | Q ⊆ R}
@[simp] theorem mem_tower_iff {n : ℕ} {D : Set (Set (Fin n → ℝ))} {Q R : Set (Fin n → ℝ)} : R ∈
    tower D Q ↔ R ∈ D ∧ Q ⊆ R := by rfl
/-- The top $T = \bigcup_{R \in \Gamma(Q)} R$ of the tower $\Gamma(Q)$ (`main.tex` line 313). -/
def towerTop {n : ℕ} (D : Set (Set (Fin n → ℝ))) (Q : Set (Fin n → ℝ)) : Set (Fin n → ℝ) := ⋃ R ∈
  tower D Q, R
@[simp] theorem mem_towerTop_iff {n : ℕ} {D : Set (Set (Fin n → ℝ))} {Q : Set (Fin n → ℝ)} {x :
    Fin n → ℝ} : x ∈ towerTop D Q ↔ ∃ R ∈ tower D Q, x ∈ R := by simp [towerTop]
/-- The collection $\tau(D)$ of unique tops of towers in $D$ (`main.tex` line 313). -/
def dyadicTops {n : ℕ} (D : Set (Set (Fin n → ℝ))) : Set (Set (Fin n → ℝ)) := {T | ∃ Q ∈ D, T =
  towerTop D Q}
@[simp] theorem mem_dyadicTops_iff {n : ℕ} {D : Set (Set (Fin n → ℝ))} {T : Set (Fin n → ℝ)} : T ∈
    dyadicTops D ↔ ∃ Q ∈ D, T = towerTop D Q := by rfl
/-- Equivalence of cubes in $D$ whose towers have the same top (`main.tex` line 313). -/
def towerEquiv {n : ℕ} (D : Set (Set (Fin n → ℝ))) (Q₁ Q₂ : Set (Fin n → ℝ)) : Prop := towerTop D
  Q₁ = towerTop D Q₂
@[simp] theorem towerEquiv_iff {n : ℕ} {D : Set (Set (Fin n → ℝ))} {Q₁ Q₂ : Set (Fin n → ℝ)} :
    towerEquiv D Q₁ Q₂ ↔ towerTop D Q₁ = towerTop D Q₂ := by rfl
theorem equivalence_towerEquiv {n : ℕ} (D : Set (Set (Fin n → ℝ))) : Equivalence (towerEquiv D) :=
    ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩
theorem IsDyadicGrid.iterate_parent_mem {n : ℕ} {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D)
    {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D) (k : ℕ) : (parent D)^[k] Q ∈ D := by
  induction k with
  | zero => exact hQ
  | succ k ih => rw [Function.iterate_succ_apply']; exact hD.parent_mem ih
theorem IsDyadicGrid.subset_iterate_parent {n : ℕ} {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid
    D) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D) (k : ℕ) : Q ⊆ (parent D)^[k] Q := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hD.subset_parent (hD.iterate_parent_mem hQ k))
theorem IsDyadicGrid.iterate_parent_subset_of_le {n : ℕ} {D : Set (Set (Fin n → ℝ))} (hD :
    IsDyadicGrid D) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D) {j k : ℕ} (hjk : j ≤ k) : (parent D)^[j] Q
    ⊆ (parent D)^[k] Q := by
  rw [← Nat.add_sub_of_le hjk, add_comm, Function.iterate_add_apply]
  exact hD.subset_iterate_parent (hD.iterate_parent_mem hQ j) (k - j)
theorem IsDyadicGrid.sideLength_iterate_parent {n : ℕ} {D : Set (Set (Fin n → ℝ))} (hD :
    IsDyadicGrid D) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D) (k : ℕ) : sideLength ((parent D)^[k] Q) =
    (2 : ℝ) ^ k * sideLength Q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', hD.sideLength_parent (hD.iterate_parent_mem hQ k), ih,
      pow_succ', mul_assoc]
theorem IsDyadicGrid.iterate_parent_mem_tower {n : ℕ} {D : Set (Set (Fin n → ℝ))} (hD :
    IsDyadicGrid D) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D) (k : ℕ) : (parent D)^[k] Q ∈ tower D Q :=
    ⟨hD.iterate_parent_mem hQ k, hD.subset_iterate_parent hQ k⟩
theorem IsDyadicGrid.eq_iterate_parent_of_not_disjoint_of_scale_le {n : ℕ} {D : Set (Set (Fin n →
    ℝ))} (hD : IsDyadicGrid D) {Q R : Set (Fin n → ℝ)} (hQ : Q ∈ D) (hR : R ∈ D) {m₁ m₂ : ℤ} (hm₁
    : sideLength Q = (2 : ℝ) ^ m₁) (hm₂ : sideLength R = (2 : ℝ) ^ m₂) (hle : m₁ ≤ m₂) (hnd :
    ¬Disjoint Q R) : R = (parent D)^[(m₂ - m₁).toNat] Q := by
  set k := (m₂ - m₁).toNat
  have hk : (k : ℤ) = m₂ - m₁ := Int.toNat_of_nonneg (sub_nonneg.mpr hle)
  have hlayerP : (parent D)^[k] Q ∈ dyadicLayer D m₂ := mem_dyadicLayer_iff.mpr
    ⟨hD.iterate_parent_mem hQ k, by
      rw [hD.sideLength_iterate_parent hQ k, hm₁, ← zpow_natCast, hk, ← zpow_add₀ (by norm_num :
        (2 : ℝ) ≠ 0), sub_add_cancel]⟩
  apply hD.eq_of_mem_layer_of_not_disjoint (mem_dyadicLayer_iff.mpr ⟨hR, hm₂⟩) hlayerP
  rcases Set.not_disjoint_iff.mp hnd with ⟨x, hxQ, hxR⟩
  exact Set.not_disjoint_iff.mpr ⟨x, hxR, hD.subset_iterate_parent hQ k hxQ⟩
theorem IsDyadicGrid.subset_or_subset_of_not_disjoint {n : ℕ} {D : Set (Set (Fin n → ℝ))} (hD :
    IsDyadicGrid D) {Q₁ Q₂ : Set (Fin n → ℝ)} (h₁ : Q₁ ∈ D) (h₂ : Q₂ ∈ D) (hnd : ¬Disjoint Q₁ Q₂)
    : Q₁ ⊆ Q₂ ∨ Q₂ ⊆ Q₁ := by
  rcases hD.exists_scale Q₁ h₁ with ⟨m₁, hm₁⟩; rcases hD.exists_scale Q₂ h₂ with ⟨m₂, hm₂⟩
  rcases le_total m₁ m₂ with hle | hle
  · exact Or.inl (hD.eq_iterate_parent_of_not_disjoint_of_scale_le h₁ h₂ hm₁ hm₂ hle hnd ▸
      hD.subset_iterate_parent h₁ _)
  · exact Or.inr (hD.eq_iterate_parent_of_not_disjoint_of_scale_le h₂ h₁ hm₂ hm₁ hle (fun h => hnd
      h.symm) ▸ hD.subset_iterate_parent h₂ _)
theorem mem_tower_iff_exists_iterate_parent {n : ℕ} {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid
    D) {Q R : Set (Fin n → ℝ)} (hQ : Q ∈ D) : R ∈ tower D Q ↔ ∃ k : ℕ, R = (parent D)^[k] Q := by
  refine ⟨fun ⟨hR, hQR⟩ => ?_, fun ⟨k, h⟩ => h ▸ hD.iterate_parent_mem_tower hQ k⟩
  rcases (hD.isCube Q hQ).nonempty with ⟨x, hx⟩
  have hnd : ¬Disjoint Q R := Set.not_disjoint_iff.mpr ⟨x, hx, hQR hx⟩
  rcases hD.exists_scale Q hQ with ⟨m₁, hm₁⟩; rcases hD.exists_scale R hR with ⟨m₂, hm₂⟩
  rcases le_total m₁ m₂ with hle | hle
  · exact ⟨(m₂ - m₁).toNat, hD.eq_iterate_parent_of_not_disjoint_of_scale_le hQ hR hm₁ hm₂ hle
      hnd⟩
  · have hQeq := hD.eq_iterate_parent_of_not_disjoint_of_scale_le hR hQ hm₂ hm₁ hle (fun h => hnd
      h.symm)
    exact ⟨0, Subset.antisymm (hQeq ▸ hD.subset_iterate_parent hR _) hQR⟩
theorem towerTop_eq_iUnion_iterate_parent {n : ℕ} {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid
    D) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D) : towerTop D Q = ⋃ k : ℕ, (parent D)^[k] Q := by
  ext x; simp only [mem_towerTop_iff, mem_tower_iff_exists_iterate_parent hD hQ, mem_iUnion]
  exact ⟨fun ⟨_, ⟨k, rfl⟩, hx⟩ => ⟨k, hx⟩, fun ⟨k, hx⟩ => ⟨_, ⟨k, rfl⟩, hx⟩⟩
theorem towerTop_eq_or_disjoint {n : ℕ} {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D) {Q₁ Q₂ :
    Set (Fin n → ℝ)} (hQ₁ : Q₁ ∈ D) (hQ₂ : Q₂ ∈ D) : towerTop D Q₁ = towerTop D Q₂ ∨ Disjoint
    (towerTop D Q₁) (towerTop D Q₂) := by
  by_cases hdisj : Disjoint (towerTop D Q₁) (towerTop D Q₂)
  · exact Or.inr hdisj
  · left
    rcases Set.not_disjoint_iff.mp hdisj with ⟨x, hx₁, hx₂⟩
    rcases mem_towerTop_iff.mp hx₁ with ⟨R₁, ⟨hR₁D, hQ₁R₁⟩, hxR₁⟩
    rcases mem_towerTop_iff.mp hx₂ with ⟨R₂, ⟨hR₂D, hQ₂R₂⟩, hxR₂⟩
    have hnd : ¬Disjoint R₁ R₂ := Set.not_disjoint_iff.mpr ⟨x, hxR₁, hxR₂⟩
    have hcomm : ∃ S ∈ tower D Q₁, S ∈ tower D Q₂ := by
      rcases hD.subset_or_subset_of_not_disjoint hR₁D hR₂D hnd with hsub | hsub
      · exact ⟨R₂, ⟨hR₂D, hQ₁R₁.trans hsub⟩, ⟨hR₂D, hQ₂R₂⟩⟩
      · exact ⟨R₁, ⟨hR₁D, hQ₁R₁⟩, ⟨hR₁D, hQ₂R₂.trans hsub⟩⟩
    rcases hcomm with ⟨S, hS₁, hS₂⟩
    have hsub : ∀ {A B}, A ∈ D → S ∈ tower D A → S ∈ tower D B → towerTop D A ⊆ towerTop D B :=
        fun {A B} hAD hSA hSB y hy => by
      rcases mem_towerTop_iff.mp hy with ⟨R, ⟨hRD, hAR⟩, hyR⟩
      rcases (hD.isCube A hAD).nonempty with ⟨z, hz⟩
      rcases hD.subset_or_subset_of_not_disjoint hRD hSA.1 (Set.not_disjoint_iff.mpr ⟨z, hAR hz,
        hSA.2 hz⟩) with hRS | hSR
      · exact mem_towerTop_iff.mpr ⟨S, hSB, hRS hyR⟩
      · exact mem_towerTop_iff.mpr ⟨R, ⟨hRD, hSB.2.trans hSR⟩, hyR⟩
    exact Subset.antisymm (hsub hQ₁ hS₁ hS₂) (hsub hQ₂ hS₂ hS₁)
theorem pairwiseDisjoint_dyadicTops {n : ℕ} {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D) :
    (dyadicTops D).PairwiseDisjoint id := by
  rintro T₁ ⟨Q₁, hQ₁, rfl⟩ T₂ ⟨Q₂, hQ₂, rfl⟩ hne
  exact (towerTop_eq_or_disjoint hD hQ₁ hQ₂).resolve_left hne
theorem subset_towerTop_self {n : ℕ} {D : Set (Set (Fin n → ℝ))} {Q : Set (Fin n → ℝ)} (hQ : Q ∈
    D) : Q ⊆ towerTop D Q := fun _ hx => mem_towerTop_iff.mpr ⟨Q, ⟨hQ, Subset.rfl⟩, hx⟩
theorem biUnion_dyadicTops {n : ℕ} {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D) : ⋃ T ∈
    dyadicTops D, T = Set.univ := by
  ext x; simp only [mem_iUnion, mem_dyadicTops_iff, mem_univ, iff_true]
  have hx : x ∈ ⋃ Q ∈ {Q ∈ D | sideLength Q = (2 : ℝ) ^ (0 : ℤ)}, Q := by
    rw [hD.iUnion_scale 0]; trivial
  rcases mem_iUnion₂.mp hx with ⟨Q, hQlayer, hxQ⟩
  exact ⟨towerTop D Q, ⟨Q, hQlayer.1, rfl⟩, subset_towerTop_self hQlayer.1 hxQ⟩
theorem measurableSet_towerTop {n : ℕ} {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D) {Q : Set
    (Fin n → ℝ)} (hQ : Q ∈ D) : MeasurableSet (towerTop D Q) := by
  rw [towerTop_eq_iUnion_iterate_parent hD hQ]
  exact MeasurableSet.iUnion fun k => (hD.isCube _ (hD.iterate_parent_mem hQ k)).measurableSet
theorem measurableSet_of_mem_dyadicTops {n : ℕ} {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D)
    {T : Set (Fin n → ℝ)} (hT : T ∈ dyadicTops D) : MeasurableSet T := by
  rcases hT with ⟨Q, hQ, rfl⟩; exact measurableSet_towerTop hD hQ
theorem IsDyadicGrid.isPiSystem {n : ℕ} {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D) :
    IsPiSystem D := fun Q₁ h₁ Q₂ h₂ hne => by
  rcases hD.subset_or_subset_of_not_disjoint h₁ h₂ (Set.not_disjoint_iff_nonempty_inter.mpr hne)
    with hsub | hsub
  · rwa [Set.inter_eq_left.mpr hsub]
  · rwa [Set.inter_eq_right.mpr hsub]
theorem IsDyadicGrid.countable_dyadicLayer {n : ℕ} {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid
    D) (m : ℤ) : (dyadicLayer D m).Countable := by
  classical
  have hsurj : ∀ Q ∈ dyadicLayer D m, ∃ q : Fin n → ℚ, ∀ R ∈ dyadicLayer D m, (fun i => (q i : ℝ))
      ∈ R ↔ R = Q := fun Q hQ => by
    rcases isCube_iff.mp (hD.isCube Q (mem_dyadicLayer_iff.mp hQ).1) with ⟨a, l, hl, rfl⟩
    choose q hq using fun i : Fin n => exists_rat_btwn (lt_add_of_pos_right (a i) hl)
    have hqQ : (fun i => (q i : ℝ)) ∈ cube a l := mem_cube_iff.mpr fun i => ⟨le_of_lt (hq i).1,
      (hq i).2⟩
    refine ⟨q, fun R hR => ⟨fun hqR => ?_, fun hRQ => hRQ ▸ hqQ⟩⟩
    exact hD.eq_of_mem_layer_of_not_disjoint hR hQ (Set.not_disjoint_iff.mpr ⟨_, hqR, hqQ⟩)
  choose f hf using hsurj; rcases exists_injective_nat (Fin n → ℚ) with ⟨e, he⟩
  refine Set.countable_iff_exists_injOn.mpr ⟨fun Q => if hQ : Q ∈ dyadicLayer D m then e (f Q hQ)
    else 0, fun Q₁ h₁ Q₂ h₂ heq => ?_⟩
  simp only [h₁, h₂, ↓reduceDIte] at heq
  have hmem₁ : (fun i => (f Q₁ h₁ i : ℝ)) ∈ Q₁ := (hf Q₁ h₁ Q₁ h₁).mpr rfl
  rw [he heq] at hmem₁; exact (hf Q₂ h₂ Q₁ h₁).mp hmem₁
theorem IsDyadicGrid.countable {n : ℕ} {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D) :
    D.Countable := by
  have heq : D = ⋃ m : ℤ, dyadicLayer D m := by
    ext Q; simp only [mem_iUnion, mem_dyadicLayer_iff]
    exact ⟨fun hQ => let ⟨m, hm⟩ := hD.exists_scale Q hQ; ⟨m, hQ, hm⟩, fun ⟨_, hQ, _⟩ => hQ⟩
  exact heq ▸ Set.countable_iUnion hD.countable_dyadicLayer
theorem IsDyadicGrid.countable_dyadicTops {n : ℕ} {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid
    D) : (dyadicTops D).Countable := by
  have heq : dyadicTops D = towerTop D '' D := by ext T; simp [dyadicTops, eq_comm]
  exact heq ▸ hD.countable.image _
theorem IsDyadicGrid.isCountablySpanning {n : ℕ} {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D)
    : IsCountablySpanning D := by
  have hlayer_eq : dyadicLayer D 0 = {Q ∈ D | sideLength Q = (2 : ℝ) ^ (0 : ℤ)} := by
    ext Q; exact mem_dyadicLayer_iff
  have hne : (dyadicLayer D 0).Nonempty := by
    have hx : (0 : Fin n → ℝ) ∈ ⋃ Q ∈ dyadicLayer D 0, Q := by
      rw [hlayer_eq, hD.iUnion_scale 0]; trivial
    rcases mem_iUnion₂.mp hx with ⟨Q, hQ, _⟩; exact ⟨Q, hQ⟩
  rcases (hD.countable_dyadicLayer 0).exists_eq_range hne with ⟨v, hv⟩
  refine ⟨v, fun k => ?_, ?_⟩
  · have hvk : v k ∈ dyadicLayer D 0 := by rw [hv]; exact mem_range_self k
    exact (mem_dyadicLayer_iff.mp hvk).1
  · have hcov : ⋃ Q ∈ dyadicLayer D 0, Q = Set.univ := by rw [hlayer_eq, hD.iUnion_scale 0]
    rwa [hv, biUnion_range] at hcov
theorem IsDyadicGrid.measurableSpace_eq_generateFrom {n : ℕ} {D : Set (Set (Fin n → ℝ))} (hD :
    IsDyadicGrid D) : (inferInstance : MeasurableSpace (Fin n → ℝ)) = MeasurableSpace.generateFrom
    D := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun Q hQ => (hD.isCube Q hQ).measurableSet)
  rw [BorelSpace.measurable_eq (α := Fin n → ℝ)]
  refine MeasurableSpace.generateFrom_le fun U hU => ?_
  have hUeq : U = ⋃ Q ∈ {Q ∈ D | Q ⊆ U}, Q := by
    refine Subset.antisymm (fun x hx => ?_) (iUnion₂_subset fun _ hQ => hQ.2)
    rcases Metric.isOpen_iff.mp hU x hx with ⟨r, hr, hball⟩; obtain ⟨k, hk⟩ := exists_nat_gt r⁻¹
    have hpow : (2 : ℝ) ^ (-(k : ℤ)) < r := by
      rw [zpow_neg, zpow_natCast, inv_lt_comm₀ (by positivity) hr]
      exact lt_trans hk (by exact_mod_cast Nat.lt_two_pow_self)
    have hxU : x ∈ ⋃ Q ∈ {Q ∈ D | sideLength Q = (2 : ℝ) ^ (-(k : ℤ))}, Q := by
      rw [hD.iUnion_scale (-(k : ℤ))]; trivial
    rcases mem_iUnion₂.mp hxU with ⟨Q, ⟨hQD, hQlen⟩, hxQ⟩
    refine mem_iUnion₂.mpr ⟨Q, ⟨hQD, Subset.trans ?_ hball⟩, hxQ⟩
    rcases isCube_iff.mp (hD.isCube Q hQD) with ⟨a, l, hl, rfl⟩
    by_cases hn : n = 0
    · subst hn; intro y _; rw [Metric.mem_ball, Subsingleton.elim y x, dist_self]; exact hr
    · have : NeZero n := ⟨hn⟩
      rw [sideLength_cube a hl] at hQlen
      intro y hy; rw [Metric.mem_ball, dist_pi_lt_iff hr]; intro i
      have hxi := (mem_cube_iff.mp hxQ) i; have hyi := (mem_cube_iff.mp hy) i
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  rw [hUeq]
  exact MeasurableSet.biUnion (hD.countable.mono fun _ hQ => hQ.1) fun Q hQ =>
    MeasurableSpace.measurableSet_generateFrom hQ.1
/-- The orthogonal difference subspace $P_{Q,V}(\mu) \ominus P_{Q,U}(\mu) = P_{Q,V}(\mu) \cap
P_{Q,U}(\mu)^\perp$ (`main.tex` line 319). -/
noncomputable def diffComponentSpace {n : ℕ} (μ : Measure (Fin n → ℝ)) (Q : Set (Fin n → ℝ)) (V U
    : Set ((Fin n → ℝ) → ℝ)) : Submodule ℝ (Lp ℝ 2 μ) := componentSpace μ Q V ⊓ (componentSpace μ
    Q U)ᗮ
@[simp] theorem mem_diffComponentSpace_iff {n : ℕ} {μ : Measure (Fin n → ℝ)} {Q : Set (Fin n → ℝ)}
    {V U : Set ((Fin n → ℝ) → ℝ)} {f : Lp ℝ 2 μ} : f ∈ diffComponentSpace μ Q V U ↔ f ∈
    componentSpace μ Q V ∧ f ∈ (componentSpace μ Q U)ᗮ := by rfl
theorem diffComponentSpace_def {n : ℕ} (μ : Measure (Fin n → ℝ)) (Q : Set (Fin n → ℝ))
    (V U : Set ((Fin n → ℝ) → ℝ)) :
    diffComponentSpace μ Q V U = componentSpace μ Q V ⊓ (componentSpace μ Q U)ᗮ := by rfl
theorem diffComponentSpace_le_componentSpace {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {Q : Set (Fin n → ℝ)} {V U : Set ((Fin n → ℝ) → ℝ)} :
    diffComponentSpace μ Q V U ≤ componentSpace μ Q V := inf_le_left
theorem diffComponentSpace_le_L2Cube {n : ℕ} {μ : Measure (Fin n → ℝ)} {Q : Set (Fin n → ℝ)}
    {V U : Set ((Fin n → ℝ) → ℝ)} :
    diffComponentSpace μ Q V U ≤ L2Cube μ Q :=
  diffComponentSpace_le_componentSpace.trans componentSpace_le_L2Cube
theorem finiteDimensional_diffComponentSpace {n : ℕ} (μ : Measure (Fin n → ℝ)) (Q : Set (Fin n →
    ℝ)) {V : Set ((Fin n → ℝ) → ℝ)} (hV : V.Finite) (U : Set ((Fin n → ℝ) → ℝ)) :
    FiniteDimensional ℝ (diffComponentSpace μ Q V U) := by
  have : FiniteDimensional ℝ (componentSpace μ Q V) := finiteDimensional_componentSpace μ Q hV
  exact Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective inf_le_left)
private theorem hasOrthogonalProjection_of_finiteDimensional {n : ℕ} {μ : Measure (Fin n → ℝ)} (K
    : Submodule ℝ (Lp ℝ 2 μ)) [FiniteDimensional ℝ K] : K.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace K
theorem hasOrthogonalProjection_componentSpace {n : ℕ} (μ : Measure (Fin n → ℝ)) (S : Set (Fin n →
    ℝ)) {U : Set ((Fin n → ℝ) → ℝ)} (hU : U.Finite) : (componentSpace μ S
    U).HasOrthogonalProjection := by
  have := finiteDimensional_componentSpace μ S hU
  exact hasOrthogonalProjection_of_finiteDimensional _
theorem hasOrthogonalProjection_alpertAmbientSpace {n : ℕ} (μ : Measure (Fin n → ℝ)) {D : Set (Set
    (Fin n → ℝ))} (hD : IsDyadicGrid D) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D) {U : Set ((Fin n → ℝ) →
    ℝ)} (hU : U.Finite) : (alpertAmbientSpace μ D Q U).HasOrthogonalProjection := by
  have := finiteDimensional_alpertAmbientSpace μ hD hQ hU
  exact hasOrthogonalProjection_of_finiteDimensional _
theorem hasOrthogonalProjection_alpertSpace {n : ℕ} (μ : Measure (Fin n → ℝ)) {D : Set (Set (Fin n
    → ℝ))} (hD : IsDyadicGrid D) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D) {U : Set ((Fin n → ℝ) → ℝ)}
    (hU : U.Finite) (V : Set ((Fin n → ℝ) → ℝ)) : (alpertSpace μ D Q U V).HasOrthogonalProjection
    := by
  have := finiteDimensional_alpertSpace μ hD hQ hU V
  exact hasOrthogonalProjection_of_finiteDimensional _
theorem hasOrthogonalProjection_diffComponentSpace {n : ℕ} (μ : Measure (Fin n → ℝ)) (Q : Set (Fin
    n → ℝ)) {V : Set ((Fin n → ℝ) → ℝ)} (hV : V.Finite) (U : Set ((Fin n → ℝ) → ℝ)) :
    (diffComponentSpace μ Q V U).HasOrthogonalProjection := by
  have := finiteDimensional_diffComponentSpace μ Q hV U
  exact hasOrthogonalProjection_of_finiteDimensional _
/-- Orthogonal projection onto a subspace $K \subseteq L^2(\mu)$ via `Submodule.starProjection`
(defaulting to `0` when $K$ does not have an orthogonal projection). -/
noncomputable def orthoProj {n : ℕ} {μ : Measure (Fin n → ℝ)} (K : Submodule ℝ (Lp ℝ 2 μ))
    : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := by
  classical
  exact if h : K.HasOrthogonalProjection then @Submodule.starProjection ℝ (Lp ℝ 2 μ) _ _ _ K h
    else 0
theorem orthoProj_eq_starProjection {n : ℕ} {μ : Measure (Fin n → ℝ)} (K : Submodule ℝ (Lp
    ℝ 2 μ)) [h : K.HasOrthogonalProjection] : orthoProj K = K.starProjection := by classical simp
    [orthoProj, h]
theorem orthoProj_apply_mem {n : ℕ} {μ : Measure (Fin n → ℝ)} (K : Submodule ℝ (Lp ℝ 2 μ))
    (f : Lp ℝ 2 μ) : orthoProj K f ∈ K := by
  classical
  by_cases h : K.HasOrthogonalProjection
  · rw [orthoProj_eq_starProjection K]; exact Submodule.starProjection_apply_mem K f
  · simp [orthoProj, h]
theorem sub_orthoProj_mem_orthogonal {n : ℕ} {μ : Measure (Fin n → ℝ)} (K : Submodule ℝ
    (Lp ℝ 2 μ)) [K.HasOrthogonalProjection] (f : Lp ℝ 2 μ) : f - orthoProj K f ∈ Kᗮ := by
  rw [orthoProj_eq_starProjection K]; exact Submodule.sub_starProjection_mem_orthogonal f
theorem orthoProj_eq_zero_iff {n : ℕ} {μ : Measure (Fin n → ℝ)} (K : Submodule ℝ (Lp ℝ 2
    μ)) [K.HasOrthogonalProjection] {f : Lp ℝ 2 μ} : orthoProj K f = 0 ↔ f ∈ Kᗮ := by
  refine ⟨fun h0 => ?_, fun hf => ?_⟩
  · have hsub := sub_orthoProj_mem_orthogonal K f; rwa [h0, sub_zero] at hsub
  · rw [orthoProj_eq_starProjection K]
    exact Submodule.eq_starProjection_of_mem_orthogonal K.zero_mem (by simpa using hf)
theorem eq_orthoProj_of_mem_orthogonal {n : ℕ} {μ : Measure (Fin n → ℝ)} (K : Submodule ℝ
    (Lp ℝ 2 μ)) [K.HasOrthogonalProjection] {f g : Lp ℝ 2 μ} (hg : g ∈ K) (hfo : f - g ∈ Kᗮ) :
    orthoProj K f = g := by
  rw [orthoProj_eq_starProjection K]; exact Submodule.eq_starProjection_of_mem_orthogonal hg hfo
theorem orthoProj_eq_self_of_mem {n : ℕ} {μ : Measure (Fin n → ℝ)} (K : Submodule ℝ (Lp ℝ
    2 μ)) [K.HasOrthogonalProjection] {f : Lp ℝ 2 μ} (hf : f ∈ K) : orthoProj K f = f := by
  rw [orthoProj_eq_starProjection K]; exact Submodule.starProjection_eq_self_iff.mpr hf
attribute [local irreducible] orthoProj
theorem orthoProj_inf_orthogonal_of_le {n : ℕ} {μ : Measure (Fin n → ℝ)} {K₁ K₂ :
    Submodule ℝ (Lp ℝ 2 μ)} [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection] [(K₂ ⊓
    K₁ᗮ).HasOrthogonalProjection] (hle : K₁ ≤ K₂) : orthoProj (K₂ ⊓ K₁ᗮ) = orthoProj K₂ -
    orthoProj K₁ := by
  refine ContinuousLinearMap.ext fun f => ?_
  rw [sub_apply]; refine eq_orthoProj_of_mem_orthogonal (K₂ ⊓ K₁ᗮ) ?_ ?_
  · refine ⟨K₂.sub_mem (orthoProj_apply_mem K₂ f) (hle (orthoProj_apply_mem K₁ f)), ?_⟩
    have hsplit : orthoProj K₂ f - orthoProj K₁ f = (f - orthoProj K₁ f) - (f - orthoProj K₂ f) :=
        by abel
    rw [hsplit]
    exact K₁ᗮ.sub_mem (sub_orthoProj_mem_orthogonal K₁ f) (Submodule.orthogonal_le hle
      (sub_orthoProj_mem_orthogonal K₂ f))
  · have hsplit : f - (orthoProj K₂ f - orthoProj K₁ f) = (f - orthoProj K₂ f) + orthoProj K₁ f :=
        by abel
    rw [hsplit]
    refine (K₂ ⊓ K₁ᗮ)ᗮ.add_mem (Submodule.orthogonal_le inf_le_left (sub_orthoProj_mem_orthogonal
      K₂ f)) (Submodule.orthogonal_le inf_le_right (K₁.le_orthogonal_orthogonal
      (orthoProj_apply_mem K₁ f)))
/-- Orthogonal projection $\mathbb{E}^\mu_{S,U}$ onto $P_{S,U}(\mu)$ (`main.tex` line 317). -/
noncomputable def componentProj {n : ℕ} (μ : Measure (Fin n → ℝ)) (S : Set (Fin n → ℝ)) (U : Set
    ((Fin n → ℝ) → ℝ)) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := orthoProj (componentSpace μ S U)
/-- Orthogonal projection $\triangle^\mu_{Q,U,V}$ onto $L^2_{Q,U,V}(\mu)$ (`main.tex` line 317). -/
noncomputable def alpertProj {n : ℕ} (μ : Measure (Fin n → ℝ)) (D : Set (Set (Fin n → ℝ))) (Q :
    Set (Fin n → ℝ)) (U V : Set ((Fin n → ℝ) → ℝ)) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := orthoProj
    (alpertSpace μ D Q U V)
/-- Orthogonal projection onto $P_{Q,V}(\mu) \ominus P_{Q,U}(\mu)$ (`main.tex` line 319). -/
noncomputable def diffComponentProj {n : ℕ} (μ : Measure (Fin n → ℝ)) (Q : Set (Fin n → ℝ)) (V U :
    Set ((Fin n → ℝ) → ℝ)) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := orthoProj (diffComponentSpace μ Q V U)

theorem componentProj_def {n : ℕ} (μ : Measure (Fin n → ℝ)) (S : Set (Fin n → ℝ))
    (U : Set ((Fin n → ℝ) → ℝ)) :
    componentProj μ S U = orthoProj (componentSpace μ S U) := by rfl

theorem componentProj_eq_starProjection {n : ℕ} (μ : Measure (Fin n → ℝ)) (S : Set (Fin n → ℝ))
    (U : Set ((Fin n → ℝ) → ℝ)) [(componentSpace μ S U).HasOrthogonalProjection] :
    componentProj μ S U = (componentSpace μ S U).starProjection := by
  rw [componentProj_def, orthoProj_eq_starProjection]

theorem alpertProj_def {n : ℕ} (μ : Measure (Fin n → ℝ)) (D : Set (Set (Fin n → ℝ)))
    (Q : Set (Fin n → ℝ)) (U V : Set ((Fin n → ℝ) → ℝ)) :
    alpertProj μ D Q U V = orthoProj (alpertSpace μ D Q U V) := by rfl

theorem alpertProj_eq_starProjection {n : ℕ} (μ : Measure (Fin n → ℝ))
    (D : Set (Set (Fin n → ℝ))) (Q : Set (Fin n → ℝ)) (U V : Set ((Fin n → ℝ) → ℝ))
    [(alpertSpace μ D Q U V).HasOrthogonalProjection] :
    alpertProj μ D Q U V = (alpertSpace μ D Q U V).starProjection := by
  rw [alpertProj_def, orthoProj_eq_starProjection]

theorem diffComponentProj_def {n : ℕ} (μ : Measure (Fin n → ℝ)) (Q : Set (Fin n → ℝ))
    (V U : Set ((Fin n → ℝ) → ℝ)) :
    diffComponentProj μ Q V U = orthoProj (diffComponentSpace μ Q V U) := by rfl

theorem diffComponentProj_eq_starProjection {n : ℕ} (μ : Measure (Fin n → ℝ))
    (Q : Set (Fin n → ℝ)) (V U : Set ((Fin n → ℝ) → ℝ))
    [(diffComponentSpace μ Q V U).HasOrthogonalProjection] :
    diffComponentProj μ Q V U = (diffComponentSpace μ Q V U).starProjection := by
  rw [diffComponentProj_def, orthoProj_eq_starProjection]

theorem orthoProj_comp_self {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (K : Submodule ℝ (Lp ℝ 2 μ)) [K.HasOrthogonalProjection] :
    (orthoProj K).comp (orthoProj K) = orthoProj K := by
  refine ContinuousLinearMap.ext fun f => ?_
  exact orthoProj_eq_self_of_mem K (orthoProj_apply_mem K f)

theorem orthoProj_inner_eq_inner_orthoProj {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (K : Submodule ℝ (Lp ℝ 2 μ)) [K.HasOrthogonalProjection] (f g : Lp ℝ 2 μ) :
    inner ℝ (orthoProj K f) g = inner ℝ f (orthoProj K g) := by
  rw [orthoProj_eq_starProjection K]
  exact K.inner_starProjection_left_eq_right f g

/-- The top function set $U_T = \bigcap_{Q \in D,\ Q \subseteq T} U_Q$ (`main.tex` line 328). -/
def topFunctions {n : ℕ} (D : Set (Set (Fin n → ℝ))) (U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ))
    (T : Set (Fin n → ℝ)) : Set ((Fin n → ℝ) → ℝ) := ⋂ (Q ∈ D) (_ : Q ⊆ T), U Q
@[simp] theorem mem_topFunctions_iff {n : ℕ} {D : Set (Set (Fin n → ℝ))} {U : Set (Fin n → ℝ) →
    Set ((Fin n → ℝ) → ℝ)} {T : Set (Fin n → ℝ)} {p : (Fin n → ℝ) → ℝ} : p ∈ topFunctions D U T ↔
    ∀ Q ∈ D, Q ⊆ T → p ∈ U Q := by simp [topFunctions]
theorem topFunctions_subset_of_subset {n : ℕ} {D : Set (Set (Fin n → ℝ))} {U : Set (Fin n → ℝ) →
    Set ((Fin n → ℝ) → ℝ)} {T Q : Set (Fin n → ℝ)} (hQ : Q ∈ D) (hQT : Q ⊆ T) : topFunctions D U T
    ⊆ U Q := fun _ hp => (mem_topFunctions_iff.mp hp) Q hQ hQT
theorem topFunctions_eq_biInter_ssubset {n : ℕ} {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D)
    (U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ)) {T : Set (Fin n → ℝ)} (hT : T ∈ dyadicTops D) :
    topFunctions D U T = ⋂ (Q ∈ D) (_ : Q ⊂ T), U Q := by
  ext p
  simp only [mem_topFunctions_iff, mem_iInter]
  refine ⟨fun h Q hQ hQT => h Q hQ hQT.subset, fun h Q hQ hQT => h Q hQ ?_⟩
  refine ssubset_iff_subset_ne.mpr ⟨hQT, ?_⟩
  rintro rfl
  rcases hT with ⟨Q₀, hQ₀, hTeq⟩
  have hP_in_tower : parent D Q ∈ tower D Q₀ :=
    ⟨hD.parent_mem hQ, (hTeq ▸ subset_towerTop_self hQ₀).trans (hD.subset_parent hQ)⟩
  have hPsub : parent D Q ⊆ Q := by
    have hsubT : parent D Q ⊆ towerTop D Q₀ := fun _ hx =>
      mem_towerTop_iff.mpr ⟨parent D Q, hP_in_tower, hx⟩
    rwa [← hTeq] at hsubT
  have hPeq : parent D Q = Q := Subset.antisymm hPsub (hD.subset_parent hQ)
  have hlen := hD.sideLength_parent hQ
  rw [hPeq] at hlen
  linarith [(hD.isCube Q hQ).sideLength_pos]
theorem componentProj_apply_mem {n : ℕ} (μ : Measure (Fin n → ℝ)) (S : Set (Fin n → ℝ)) (U : Set
    ((Fin n → ℝ) → ℝ)) (f : Lp ℝ 2 μ) : componentProj μ S U f ∈ componentSpace μ S U :=
    orthoProj_apply_mem _ f
theorem alpertProj_apply_mem {n : ℕ} (μ : Measure (Fin n → ℝ)) (D : Set (Set (Fin n → ℝ))) (Q :
    Set (Fin n → ℝ)) (U V : Set ((Fin n → ℝ) → ℝ)) (f : Lp ℝ 2 μ) : alpertProj μ D Q U V f ∈
    alpertSpace μ D Q U V := orthoProj_apply_mem _ f
theorem diffComponentProj_apply_mem {n : ℕ} (μ : Measure (Fin n → ℝ)) (Q : Set (Fin n → ℝ)) (V U :
    Set ((Fin n → ℝ) → ℝ)) (f : Lp ℝ 2 μ) : diffComponentProj μ Q V U f ∈ diffComponentSpace μ Q V
    U := orthoProj_apply_mem _ f
/-- For finite $U \subseteq V$, the orthogonal projection onto $P_{Q,V}(\mu) \ominus P_{Q,U}(\mu)$
equals $\mathbb{E}^\mu_{Q,V} - \mathbb{E}^\mu_{Q,U}$ (`main.tex` line 319). -/
theorem diffComponentProj_eq_sub {n : ℕ} (μ : Measure (Fin n → ℝ)) (Q : Set (Fin n → ℝ)) {V U :
    Set ((Fin n → ℝ) → ℝ)} (hV : V.Finite) (hU : U.Finite) (hUV : U ⊆ V) : diffComponentProj μ Q V
    U = componentProj μ Q V - componentProj μ Q U := by
  have := hasOrthogonalProjection_componentSpace μ Q hU
  have := hasOrthogonalProjection_componentSpace μ Q hV
  have : (componentSpace μ Q V ⊓ (componentSpace μ Q U)ᗮ).HasOrthogonalProjection :=
    hasOrthogonalProjection_diffComponentSpace μ Q hV U
  exact orthoProj_inf_orthogonal_of_le (componentSpace_mono hUV)
@[simp] theorem componentSpace_empty {n : ℕ} (μ : Measure (Fin n → ℝ)) (S : Set (Fin n → ℝ)) :
    componentSpace μ S ∅ = ⊥ := by
  rw [eq_bot_iff]; intro g hg; rcases mem_componentSpace_iff.mp hg with ⟨p, hp, hLp, rfl⟩
  rw [Submodule.span_empty, Submodule.mem_bot] at hp; subst hp; rw [Submodule.mem_bot]; ext1
  filter_upwards [hLp.coeFn_toLp, Lp.coeFn_zero ℝ 2 μ] with x hx1 hx2
  rw [hx1, hx2, Set.indicator_zero' ℝ, Pi.zero_apply]
/-- Remark 2 (`main.tex` lines 369–371): $\mathbb{E}^\mu_{S,\varnothing} = 0$. -/
@[simp] theorem componentProj_empty {n : ℕ} (μ : Measure (Fin n → ℝ)) (S : Set (Fin n → ℝ)) :
    componentProj μ S ∅ = 0 := by
  have : (⊥ : Submodule ℝ (Lp ℝ 2 μ)).HasOrthogonalProjection := inferInstance
  simp [componentProj, orthoProj_eq_starProjection]
@[simp] theorem diffComponentSpace_empty_right {n : ℕ} (μ : Measure (Fin n → ℝ)) (S : Set (Fin n →
    ℝ)) (V : Set ((Fin n → ℝ) → ℝ)) : diffComponentSpace μ S V ∅ = componentSpace μ S V := by simp
    [diffComponentSpace]
/-- Remark 2 (`main.tex` lines 369–371): setting $U_{P(T)} = \varnothing$ for a top $T$ makes the
difference projection on $T$ coincide with $\mathbb{E}^\mu_{T, U_T}$. -/
@[simp] theorem diffComponentProj_empty_right {n : ℕ} (μ : Measure (Fin n → ℝ)) (S : Set (Fin n →
    ℝ)) (V : Set ((Fin n → ℝ) → ℝ)) : diffComponentProj μ S V ∅ = componentProj μ S V := by simp
    [diffComponentProj, componentProj]
/-- Multiplication by the indicator function $\mathbf{1}_S$ on $L^2(\mu)$. -/
noncomputable def restrictLpToSet {n : ℕ} (μ : Measure (Fin n → ℝ)) (S : Set (Fin n → ℝ)) (f : Lp
    ℝ 2 μ) : Lp ℝ 2 μ := restrictToLp μ S ⇑f
theorem coeFn_restrictLpToSet {n : ℕ} {μ : Measure (Fin n → ℝ)} {S : Set (Fin n → ℝ)} (hS :
    MeasurableSet S) (f : Lp ℝ 2 μ) : ⇑(restrictLpToSet μ S f) =ᵐ[μ] S.indicator ⇑f :=
    coeFn_restrictToLp ((Lp.memLp f).indicator hS.nullMeasurableSet)
@[simp] theorem restrictLpToSet_zero {n : ℕ} (μ : Measure (Fin n → ℝ)) (S : Set (Fin n → ℝ)) :
    restrictLpToSet μ S 0 = 0 := by
  have h_ae : S.indicator ⇑(0 : Lp ℝ 2 μ) =ᵐ[μ] (0 : (Fin n → ℝ) → ℝ) := by
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    by_cases hxS : x ∈ S; · rw [Set.indicator_of_mem hxS, hx]
    · rw [Set.indicator_of_notMem hxS, Pi.zero_apply]
  have hL : MemLp (S.indicator ⇑(0 : Lp ℝ 2 μ)) 2 μ := MemLp.zero.ae_eq h_ae.symm
  rw [restrictLpToSet, restrictToLp_of_memLp hL]; ext1
  filter_upwards [hL.coeFn_toLp, h_ae, Lp.coeFn_zero ℝ 2 μ] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3]

theorem restrictLpToSet_add {n : ℕ} {μ : Measure (Fin n → ℝ)} {S : Set (Fin n → ℝ)} (hS :
    MeasurableSet S) (f g : Lp ℝ 2 μ) : restrictLpToSet μ S (f + g) = restrictLpToSet μ S f +
    restrictLpToSet μ S g := by
  ext1
  filter_upwards [coeFn_restrictLpToSet hS (f + g), Lp.coeFn_add (restrictLpToSet μ S f)
    (restrictLpToSet μ S g), coeFn_restrictLpToSet hS f, coeFn_restrictLpToSet hS g, Lp.coeFn_add
    f g] with x hfg hadd hf hg hfg_add
  rw [hfg, hadd, Pi.add_apply, hf, hg]; by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx, hfg_add,
      Pi.add_apply]
  · simp [hx]

theorem restrictLpToSet_sub {n : ℕ} {μ : Measure (Fin n → ℝ)} {S : Set (Fin n → ℝ)} (hS :
    MeasurableSet S) (f g : Lp ℝ 2 μ) : restrictLpToSet μ S (f - g) = restrictLpToSet μ S f -
    restrictLpToSet μ S g := by
  ext1
  filter_upwards [coeFn_restrictLpToSet hS (f - g), Lp.coeFn_sub (restrictLpToSet μ S f)
    (restrictLpToSet μ S g), coeFn_restrictLpToSet hS f, coeFn_restrictLpToSet hS g, Lp.coeFn_sub
    f g] with x hfg hsub hf hg hfg_sub
  rw [hfg, hsub, Pi.sub_apply, hf, hg]; by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx, hfg_sub,
      Pi.sub_apply]
  · simp [hx]

theorem restrictLpToSet_sum {n : ℕ} {ι : Type*} {μ : Measure (Fin n → ℝ)} {S : Set (Fin n → ℝ)}
    (hS : MeasurableSet S) (s : Finset ι) (f : ι → Lp ℝ 2 μ) : restrictLpToSet μ S (∑ i ∈ s, f i)
    = ∑ i ∈ s, restrictLpToSet μ S (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, restrictLpToSet_add hS, ih, Finset.sum_insert ha]

theorem restrictLpToSet_union_of_disjoint {n : ℕ} {μ : Measure (Fin n → ℝ)} {A B : Set (Fin n →
    ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) (f : Lp ℝ 2 μ) :
    restrictLpToSet μ (A ∪ B) f = restrictLpToSet μ A f + restrictLpToSet μ B f := by
  ext1
  filter_upwards [coeFn_restrictLpToSet (hA.union hB) f, Lp.coeFn_add (restrictLpToSet μ A f)
    (restrictLpToSet μ B f), coeFn_restrictLpToSet hA f, coeFn_restrictLpToSet hB f] with x hab
    hadd ha hb
  rw [hab, hadd, Pi.add_apply, ha, hb, Set.indicator_union_of_disjoint hAB]

theorem restrictLpToSet_biUnion_finset {n : ℕ} {μ : Measure (Fin n → ℝ)} (s : Finset (Set (Fin n →
    ℝ))) (hdisj : (s : Set (Set (Fin n → ℝ))).PairwiseDisjoint id) (hmeas : ∀ Q' ∈ s,
    MeasurableSet Q') (f : Lp ℝ 2 μ) : restrictLpToSet μ (⋃ Q' ∈ s, Q') f = ∑ Q' ∈ s,
    restrictLpToSet μ Q' f := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hempty : (⋃ Q' ∈ (∅ : Finset (Set (Fin n → ℝ))), Q') = ∅ := by simp
    rw [hempty, Finset.sum_empty]; ext1
    filter_upwards [coeFn_restrictLpToSet MeasurableSet.empty f, Lp.coeFn_zero ℝ 2 μ] with x hx1
      hx2
    rw [hx1, hx2, Set.indicator_empty, Pi.zero_apply]
  | @insert A s hAs ih =>
    have hdisj_s : (s : Set (Set (Fin n → ℝ))).PairwiseDisjoint id := hdisj.subset
      (Finset.subset_insert A s)
    have hmeas_s : ∀ Q' ∈ s, MeasurableSet Q' := fun Q' hQ' => hmeas Q' (Finset.mem_insert_of_mem
      hQ')
    have hmeas_U : MeasurableSet (⋃ Q' ∈ s, Q') := MeasurableSet.biUnion s.countable_toSet hmeas_s
    have hdisj_AU : Disjoint A (⋃ Q' ∈ s, Q') := Set.disjoint_iUnion₂_right.mpr fun Q' hQ' =>
      hdisj (Finset.mem_insert_self A s) (Finset.mem_insert_of_mem hQ') (fun h => hAs (h ▸ hQ'))
    rw [Finset.set_biUnion_insert, restrictLpToSet_union_of_disjoint (hmeas A
      (Finset.mem_insert_self A s)) hmeas_U hdisj_AU, ih hdisj_s hmeas_s, Finset.sum_insert hAs]

theorem restrictLpToSet_mem_L2Cube {n : ℕ} {μ : Measure (Fin n → ℝ)} {S : Set (Fin n → ℝ)} (hS :
    MeasurableSet S) (f : Lp ℝ 2 μ) : restrictLpToSet μ S f ∈ L2Cube μ S := by
  rw [mem_L2Cube_iff]
  filter_upwards [coeFn_restrictLpToSet hS f] with x hx hxS
  rw [hx, Set.indicator_of_notMem hxS]

theorem restrictLpToSet_eq_self_of_mem_L2Cube {n : ℕ} {μ : Measure (Fin n → ℝ)} {S : Set (Fin n →
    ℝ)} (hS : MeasurableSet S) {f : Lp ℝ 2 μ} (hf : f ∈ L2Cube μ S) : restrictLpToSet μ S f = f :=
    by
  ext1
  filter_upwards [coeFn_restrictLpToSet hS f, mem_L2Cube_iff.mp hf] with x hx hfx
  rw [hx]; by_cases hxS : x ∈ S <;> simp [hxS, hfx]

theorem restrictLpToSet_eq_zero_of_disjoint {n : ℕ} {μ : Measure (Fin n → ℝ)} {S₁ S₂ : Set (Fin n
    → ℝ)} (hS₁ : MeasurableSet S₁) (hdisj : Disjoint S₁ S₂) {f : Lp ℝ 2 μ} (hf : f ∈ L2Cube μ S₂)
    : restrictLpToSet μ S₁ f = 0 := by
  ext1
  filter_upwards [coeFn_restrictLpToSet hS₁ f, mem_L2Cube_iff.mp hf, Lp.coeFn_zero ℝ 2 μ] with x
    hx hfx h0
  rw [hx, h0, Pi.zero_apply]
  by_cases hx₁ : x ∈ S₁
  · simp [hx₁, hfx (Set.disjoint_left.mp hdisj hx₁)]
  · simp [hx₁]

theorem restrictLpToSet_restrictLpToSet_of_subset {n : ℕ} {μ : Measure (Fin n → ℝ)} {S₁ S₂ : Set
    (Fin n → ℝ)} (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) (hsub : S₁ ⊆ S₂) (f : Lp ℝ 2 μ)
    : restrictLpToSet μ S₁ (restrictLpToSet μ S₂ f) = restrictLpToSet μ S₁ f := by
  ext1
  filter_upwards [coeFn_restrictLpToSet hS₁ (restrictLpToSet μ S₂ f), coeFn_restrictLpToSet hS₂ f,
    coeFn_restrictLpToSet hS₁ f] with x hx12 hx2 hx1
  rw [hx12, hx1]; by_cases hx : x ∈ S₁
  · simp [hx, hx2, hsub hx]
  · simp [hx]

theorem inner_eq_inner_restrictLpToSet_of_mem_L2Cube {n : ℕ} {μ : Measure (Fin n → ℝ)} {S : Set
    (Fin n → ℝ)} (hS : MeasurableSet S) {f : Lp ℝ 2 μ} (hf : f ∈ L2Cube μ S) (g : Lp ℝ 2 μ) :
    inner ℝ f g = inner ℝ f (restrictLpToSet μ S g) := by
  rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_restrictLpToSet hS g, mem_L2Cube_iff.mp hf] with x hxg hfx
  dsimp; by_cases hxS : x ∈ S <;> simp [hxg, hxS, hfx]

theorem L2Cube_isOrtho_of_disjoint {n : ℕ} {μ : Measure (Fin n → ℝ)} {S₁ S₂ : Set (Fin n → ℝ)}
    (hdisj : Disjoint S₁ S₂) : L2Cube μ S₁ ⟂ L2Cube μ S₂ := by
  rw [Submodule.isOrtho_iff_inner_eq]; intro f hf g hg; rw [L2.inner_def]
  have h0 : (fun x => ⟪(f : (Fin n → ℝ) → ℝ) x, (g : (Fin n → ℝ) → ℝ) x⟫) =ᵐ[μ] fun _ => (0 : ℝ)
      := by
    filter_upwards [mem_L2Cube_iff.mp hf, mem_L2Cube_iff.mp hg] with x hfx hgx
    dsimp; by_cases hx₁ : x ∈ S₁
    · simp [hgx (Set.disjoint_left.mp hdisj hx₁)]
    · simp [hfx hx₁]
  rw [integral_congr_ae h0, integral_zero]

theorem restrictLpToSet_mem_componentSpace_of_subset {n : ℕ} {μ : Measure (Fin n → ℝ)} {S₁ S₂ :
    Set (Fin n → ℝ)} (hS₁ : MeasurableSet S₁) (hsub : S₁ ⊆ S₂) {U : Set ((Fin n → ℝ) → ℝ)} {g : Lp
    ℝ 2 μ} (hg : g ∈ componentSpace μ S₂ U) : restrictLpToSet μ S₁ g ∈ componentSpace μ S₁ U := by
  rcases mem_componentSpace_iff.mp hg with ⟨p, hp, hLp, rfl⟩
  have h_ae : S₁.indicator ⇑(hLp.toLp (S₂.indicator p)) =ᵐ[μ] S₁.indicator p := by
    filter_upwards [hLp.coeFn_toLp] with x hx; by_cases hx₁ : x ∈ S₁
    · simp [hx₁, hx, hsub hx₁]
    · simp [hx₁]
  have hLp₁ : MemLp (S₁.indicator p) 2 μ := ((Lp.memLp (hLp.toLp (S₂.indicator p))).indicator
    hS₁.nullMeasurableSet).ae_eq h_ae
  refine mem_componentSpace_iff.mpr ⟨p, hp, hLp₁, ?_⟩; ext1
  filter_upwards [coeFn_restrictLpToSet hS₁ (hLp.toLp (S₂.indicator p)), h_ae, hLp₁.coeFn_toLp]
    with x hx1 hx2 hx3
  rw [hx1, hx2, hx3]

/-- Hypotheses of Theorem 3 (`main.tex` lines 323–327) on a variable collection
$\{U_Q\}_{Q \in D}$ of finite subsets of $L^2_{\mathrm{loc}}(\mu)$: 1. $1 \in U_Q$ for every
$Q \in D$. 2. $U_Q \subseteq U_{Q'}$ for every $Q \in D$ and every $Q' \in C(Q)$. -/
structure IsVariableAlpertFamily {n : ℕ} (μ : Measure (Fin n → ℝ)) (D : Set (Set (Fin n → ℝ))) (U
    : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ)) : Prop where
  finite : ∀ Q ∈ D, (U Q).Finite
  subset_l2Loc : ∀ Q ∈ D, U Q ⊆ l2Loc μ
  one_mem : ∀ Q ∈ D, (1 : (Fin n → ℝ) → ℝ) ∈ U Q
  subset_of_mem_children : ∀ Q ∈ D, ∀ Q' ∈ children D Q, U Q ⊆ U Q'

theorem IsVariableAlpertFamily.subset_of_parent {n : ℕ} {μ : Measure (Fin n → ℝ)} {D : Set (Set
    (Fin n → ℝ))} (hD : IsDyadicGrid D) {U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ)} (hU :
    IsVariableAlpertFamily μ D U) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D) : U (parent D Q) ⊆ U Q :=
    hU.subset_of_mem_children (parent D Q) (hD.parent_mem hQ) Q ((hD.mem_children_iff_parent_eq
    (hD.parent_mem hQ)).mpr ⟨hQ, rfl⟩)

theorem IsVariableAlpertFamily.subset_of_iterate_parent {n : ℕ} {μ : Measure (Fin n → ℝ)} {D : Set
    (Set (Fin n → ℝ))} (hD : IsDyadicGrid D) {U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ)} (hU :
    IsVariableAlpertFamily μ D U) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D) (k : ℕ) : U ((parent D)^[k]
    Q) ⊆ U Q := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (hU.subset_of_parent hD (hD.iterate_parent_mem hQ k)).trans ih

theorem IsVariableAlpertFamily.anti_of_subset {n : ℕ} {μ : Measure (Fin n → ℝ)} {D : Set (Set (Fin
    n → ℝ))} (hD : IsDyadicGrid D) {U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ)} (hU :
    IsVariableAlpertFamily μ D U) {Q R : Set (Fin n → ℝ)} (hQ : Q ∈ D) (hR : R ∈ D) (hQR : Q ⊆ R)
    : U R ⊆ U Q := by
  rcases (mem_tower_iff_exists_iterate_parent hD hQ).mp ⟨hR, hQR⟩ with ⟨k, rfl⟩
  exact hU.subset_of_iterate_parent hD hQ k

theorem IsVariableAlpertFamily.finite_topFunctions {n : ℕ} {μ : Measure (Fin n → ℝ)} {D : Set (Set
    (Fin n → ℝ))} {U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ)} (hU : IsVariableAlpertFamily μ D
    U) {T : Set (Fin n → ℝ)} (hT : T ∈ dyadicTops D) : (topFunctions D U T).Finite := by
  rcases hT with ⟨Q, hQ, rfl⟩
  exact (hU.finite Q hQ).subset (topFunctions_subset_of_subset hQ (subset_towerTop_self hQ))

theorem alpertAmbientSpace_le_L2Cube {n : ℕ} {μ : Measure (Fin n → ℝ)} {D : Set (Set (Fin
    n → ℝ))} {Q : Set (Fin n → ℝ)} {U : Set ((Fin n → ℝ) → ℝ)} : alpertAmbientSpace μ D Q U ≤
    L2Cube μ Q := by
  rw [alpertAmbientSpace_def]
  refine iSup₂_le fun Q' hQ' => componentSpace_le_L2Cube.trans (fun f hf => ?_)
  rw [mem_L2Cube_iff] at hf ⊢
  filter_upwards [hf] with x hfx hxQ
  exact hfx (fun hxQ' => hxQ ((mem_children_iff.mp hQ').2.1 hxQ'))

theorem alpertSpace_le_L2Cube {n : ℕ} {μ : Measure (Fin n → ℝ)} {D : Set (Set (Fin n →
    ℝ))} {Q : Set (Fin n → ℝ)} {U V : Set ((Fin n → ℝ) → ℝ)} : alpertSpace μ D Q U V ≤ L2Cube μ Q
    := fun _ hf => alpertAmbientSpace_le_L2Cube (mem_alpertSpace_iff_inner.mp hf).1

/-- Orthogonality in $L^2(\mu)$ of $\triangle^\mu_{Q,U,V} f$ against $\mathbf{1}_Q p$ for $p \in
V$ (`main.tex` line 335). -/
theorem alpertProj_inner_restrictToLp_eq_zero {n : ℕ} (μ : Measure (Fin n → ℝ)) (D : Set (Set (Fin
    n → ℝ))) (Q : Set (Fin n → ℝ)) (U V : Set ((Fin n → ℝ) → ℝ)) (f : Lp ℝ 2 μ) {p : (Fin n → ℝ) →
    ℝ} (hp : p ∈ V) : inner ℝ (alpertProj μ D Q U V f) (restrictToLp μ Q p) = 0 :=
    (mem_alpertSpace_iff_inner.mp (alpertProj_apply_mem μ D Q U V f)).2 p hp

/-- Set-integral orthogonality condition for $\triangle^\mu_{Q, U_Q, U_Q} f$ (`main.tex` line
335): $\int_Q \triangle^\mu_{Q, U_Q, U_Q} f(x)\, p(x)\, d\mu(x) = 0$ for all $Q \in D$ and $p \in
U_Q$. -/
theorem alpertProj_setIntegral_mul_eq_zero {n : ℕ} (μ : Measure (Fin n → ℝ)) {D : Set (Set (Fin n
    → ℝ))} (hD : IsDyadicGrid D) {U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ)} (hU : ∀ Q ∈ D, U Q
    ⊆ l2Loc μ) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D) {p : (Fin n → ℝ) → ℝ} (hp : p ∈ U Q) (f : Lp ℝ 2
    μ) : ∫ x in Q, (alpertProj μ D Q (U Q) (U Q) f) x * p x ∂μ = 0 := by
  have hQcube := hD.isCube Q hQ; have hploc : MemL2Loc μ p := mem_l2Loc_iff.mp (hU Q hQ hp)
  rw [← inner_restrictToLp _ hQcube.measurableSet (hploc.memLp_indicator_cube hQcube)]
  exact alpertProj_inner_restrictToLp_eq_zero μ D Q (U Q) (U Q) f hp

/-- Theorem 3 orthogonality condition (`main.tex` line 335):
$\int_{\mathbb{R}^n} \triangle^\mu_{Q, U_Q, U_Q} f(x)\, p(x)\, d\mu(x) = 0$ for all $Q \in D$ and
$p \in U_Q$. -/
theorem alpertProj_integral_mul_eq_zero {n : ℕ} (μ : Measure (Fin n → ℝ)) {D : Set (Set (Fin n →
    ℝ))} (hD : IsDyadicGrid D) {U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ)} (hU : ∀ Q ∈ D, U Q ⊆
    l2Loc μ) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D) {p : (Fin n → ℝ) → ℝ} (hp : p ∈ U Q) (f : Lp ℝ 2
    μ) : ∫ x, (alpertProj μ D Q (U Q) (U Q) f) x * p x ∂μ = 0 := by
  have hQcube := hD.isCube Q hQ
  have hsupp : alpertProj μ D Q (U Q) (U Q) f ∈ L2Cube μ Q := alpertSpace_le_L2Cube
    (alpertProj_apply_mem μ D Q (U Q) (U Q) f)
  have h_ind : (fun x => (alpertProj μ D Q (U Q) (U Q) f) x * p x) =ᵐ[μ] Q.indicator (fun x =>
      (alpertProj μ D Q (U Q) (U Q) f) x * p x) := by
    filter_upwards [mem_L2Cube_iff.mp hsupp] with x hfx
    by_cases hxQ : x ∈ Q <;> simp [hxQ, hfx]
  rw [integral_congr_ae h_ind, integral_indicator hQcube.measurableSet]
  exact alpertProj_setIntegral_mul_eq_zero μ hD hU hQ hp f

private theorem componentSpace_le_alpertAmbientSpace' {n : ℕ} {μ : Measure (Fin n → ℝ)} {D : Set
    (Set (Fin n → ℝ))} (hD : IsDyadicGrid D) {P : Set (Fin n → ℝ)} (hP : P ∈ D) (W : Set ((Fin n →
    ℝ) → ℝ)) : componentSpace μ P W ≤ alpertAmbientSpace μ D P W := by
  intro g hg; have hfin := hD.finite_children hP
  have hdisj : (hfin.toFinset : Set (Set (Fin n → ℝ))).PairwiseDisjoint id := by
    rw [Set.Finite.coe_toFinset]; exact hD.pairwiseDisjoint_children hP
  have hmeas : ∀ Q' ∈ hfin.toFinset, MeasurableSet Q' := fun Q' hQ' => (hD.isCube Q'
    (mem_children_iff.mp (hfin.mem_toFinset.mp hQ')).1).measurableSet
  have hUeq : (⋃ Q' ∈ hfin.toFinset, Q') = P := by simpa using hD.biUnion_children hP
  have hg_eq : g = ∑ Q' ∈ hfin.toFinset, restrictLpToSet μ Q' g := by
    rw [← restrictLpToSet_biUnion_finset hfin.toFinset hdisj hmeas g, hUeq,
      restrictLpToSet_eq_self_of_mem_L2Cube (hD.isCube P hP).measurableSet
      (componentSpace_le_L2Cube hg)]
  rw [hg_eq]
  refine Submodule.sum_mem _ fun Q' hQ' => ?_
  have hQ'c := hfin.mem_toFinset.mp hQ'
  rw [alpertAmbientSpace_def]
  exact le_iSup₂ (f := fun R (_ : R ∈ children D P) => componentSpace μ R W) Q' hQ'c
    (restrictLpToSet_mem_componentSpace_of_subset (hmeas Q' hQ') (mem_children_iff.mp hQ'c).2.1
    hg)

private theorem restrictLpToSet_mem_componentSpace_of_mem_alpertAmbientSpace {n : ℕ} {μ : Measure
    (Fin n → ℝ)} {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D) {P Q' : Set (Fin n → ℝ)} (hP :
    P ∈ D) (hQ' : Q' ∈ children D P) {W : Set ((Fin n → ℝ) → ℝ)} {g : Lp ℝ 2 μ} (hg : g ∈
    alpertAmbientSpace μ D P W) : restrictLpToSet μ Q' g ∈ componentSpace μ Q' W := by
  have hQ'meas : MeasurableSet Q' := (hD.isCube Q' (mem_children_iff.mp hQ').1).measurableSet
  let M : Submodule ℝ (Lp ℝ 2 μ) :=
    { carrier := {h : Lp ℝ 2 μ | restrictLpToSet μ Q' h ∈ componentSpace μ Q' W}
      add_mem' := fun {a b} ha hb => by
        change restrictLpToSet μ Q' (a + b) ∈ componentSpace μ Q' W
        rw [restrictLpToSet_add hQ'meas]; exact (componentSpace μ Q' W).add_mem ha hb
      zero_mem' := by
        change restrictLpToSet μ Q' 0 ∈ componentSpace μ Q' W
        rw [restrictLpToSet_zero]; exact (componentSpace μ Q' W).zero_mem
      smul_mem' := fun c {a} ha => by
        change restrictLpToSet μ Q' (c • a) ∈ componentSpace μ Q' W
        have hsmul : restrictLpToSet μ Q' (c • a) = c • restrictLpToSet μ Q' a := by
          ext1
          filter_upwards [coeFn_restrictLpToSet hQ'meas (c • a), Lp.coeFn_smul c (restrictLpToSet
            μ Q' a), coeFn_restrictLpToSet hQ'meas a, Lp.coeFn_smul c a] with x hca hcs ha' hca'
          rw [hca, hcs, Pi.smul_apply, ha']; by_cases hx : x ∈ Q'
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hca', Pi.smul_apply]
          · simp [hx]
        rw [hsmul]; exact (componentSpace μ Q' W).smul_mem c ha }
  have hle : alpertAmbientSpace μ D P W ≤ M := by
    rw [alpertAmbientSpace_def]
    refine iSup₂_le fun R hR h hh => ?_
    change restrictLpToSet μ Q' h ∈ componentSpace μ Q' W
    by_cases hRQ' : R = Q'
    · subst hRQ'
      rwa [restrictLpToSet_eq_self_of_mem_L2Cube hQ'meas (componentSpace_le_L2Cube hh)]
    · rw [restrictLpToSet_eq_zero_of_disjoint hQ'meas (hD.pairwiseDisjoint_children hP hQ' hR
        (Ne.symm hRQ')) (componentSpace_le_L2Cube hh)]
      exact (componentSpace μ Q' W).zero_mem
  exact hle hg

private theorem restrictLpToSet_orthoProj_alpertAmbientSpace {n : ℕ} {μ : Measure (Fin n → ℝ)} {D
    : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D) {P Q' : Set (Fin n → ℝ)} (hP : P ∈ D) (hQ' : Q'
    ∈ children D P) {W : Set ((Fin n → ℝ) → ℝ)} (hW : W.Finite) (f : Lp ℝ 2 μ) : restrictLpToSet μ
    Q' (orthoProj (alpertAmbientSpace μ D P W) f) = componentProj μ Q' W f := by
  have := hasOrthogonalProjection_alpertAmbientSpace μ hD hP hW
  have := hasOrthogonalProjection_componentSpace μ Q' hW
  have hQ'meas : MeasurableSet Q' := (hD.isCube Q' (mem_children_iff.mp hQ').1).measurableSet
  symm; refine eq_orthoProj_of_mem_orthogonal (componentSpace μ Q' W)
    (restrictLpToSet_mem_componentSpace_of_mem_alpertAmbientSpace hD hP hQ' (orthoProj_apply_mem
    (alpertAmbientSpace μ D P W) f)) ?_
  rw [Submodule.mem_orthogonal]; intro u hu
  rw [inner_sub_right, ← inner_eq_inner_restrictLpToSet_of_mem_L2Cube hQ'meas
    (componentSpace_le_L2Cube hu), ← inner_sub_right]
  have hu' : u ∈ alpertAmbientSpace μ D P W := by
    rw [alpertAmbientSpace_def]
    exact le_iSup₂ (f := fun R (_ : R ∈ children D P) => componentSpace μ R W) Q' hQ' hu
  exact (Submodule.mem_orthogonal _ _).mp (sub_orthoProj_mem_orthogonal (alpertAmbientSpace μ D P
    W) f) u hu'

/-- One-step child projection identity (`main.tex` lines 343–345): for $Q' \in C(P)$, restricting
$\triangle^\mu_{P,W,W} f + \mathbb{E}^\mu_{P,W} f$ to $Q'$ yields $\mathbb{E}^\mu_{Q',W} f$. -/
theorem restrictLpToSet_alpertProj_add_componentProj {n : ℕ} {μ : Measure (Fin n → ℝ)} {D : Set
    (Set (Fin n → ℝ))} (hD : IsDyadicGrid D) {P Q' : Set (Fin n → ℝ)} (hP : P ∈ D) (hQ' : Q' ∈
    children D P) {W : Set ((Fin n → ℝ) → ℝ)} (hWfin : W.Finite) (hWloc : W ⊆ l2Loc μ) (f : Lp ℝ 2
    μ) : restrictLpToSet μ Q' (alpertProj μ D P W W f) + restrictLpToSet μ Q' (componentProj μ P W
    f) = componentProj μ Q' W f := by
  have := hasOrthogonalProjection_componentSpace μ P hWfin
  have := hasOrthogonalProjection_alpertAmbientSpace μ hD hP hWfin
  have : (alpertAmbientSpace μ D P W ⊓ (componentSpace μ P W)ᗮ).HasOrthogonalProjection := by
    rw [← alpertSpace_eq_inf_orthogonal (hD.isCube P hP) hWloc]
    exact hasOrthogonalProjection_alpertSpace μ hD hP hWfin W
  have halpert_eq : alpertProj μ D P W W = orthoProj (alpertAmbientSpace μ D P W) - componentProj
      μ P W := by
    rw [alpertProj, alpertSpace_eq_inf_orthogonal (hD.isCube P hP) hWloc,
      orthoProj_inf_orthogonal_of_le (componentSpace_le_alpertAmbientSpace' hD hP W),
      componentProj]
  have hQ'meas : MeasurableSet Q' := (hD.isCube Q' (mem_children_iff.mp hQ').1).measurableSet
  rw [halpert_eq, sub_apply, restrictLpToSet_sub hQ'meas, sub_add_cancel,
    restrictLpToSet_orthoProj_alpertAmbientSpace hD hP hQ' hWfin]

/-- One-step variable Alpert decomposition on a child $Q' \in C(P)$ (`main.tex` line 348). -/
theorem componentProj_child_eq_restrictLpToSet_alpertProj_add_diff_add {n : ℕ} {μ : Measure (Fin n
    → ℝ)} {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D) {U : Set (Fin n → ℝ) → Set ((Fin n →
    ℝ) → ℝ)} (hU : IsVariableAlpertFamily μ D U) {P Q' : Set (Fin n → ℝ)} (hP : P ∈ D) (hQ' : Q' ∈
    children D P) (f : Lp ℝ 2 μ) : componentProj μ Q' (U Q') f = restrictLpToSet μ Q' (alpertProj
    μ D P (U P) (U P) f) + (componentProj μ Q' (U Q') f - componentProj μ Q' (U P) f) +
    restrictLpToSet μ Q' (componentProj μ P (U P) f) := by
  have h1 := restrictLpToSet_alpertProj_add_componentProj hD hP hQ' (hU.finite P hP)
    (hU.subset_l2Loc P hP) f
  calc componentProj μ Q' (U Q') f = (componentProj μ Q' (U Q') f - componentProj μ Q' (U P) f) +
      componentProj μ Q' (U P) f := (sub_add_cancel _ _).symm
    _ = (componentProj μ Q' (U Q') f - componentProj μ Q' (U P) f) + (restrictLpToSet μ Q'
          (alpertProj μ D P (U P) (U P) f) + restrictLpToSet μ Q' (componentProj μ P (U P) f)) :=
          by rw [← h1]
    _ = _ := by abel

/-- Remark 1 Chained Telescoping Identity (`main.tex` lines 351–352 and 365–367): chaining the
one-step decomposition along the tower $S_j = P^{(j)}(Q)$ for $0 \le j < m$. -/
theorem variable_alpert_chained_telescoping {n : ℕ} {μ : Measure (Fin n → ℝ)} {D : Set (Set (Fin n
    → ℝ))} (hD : IsDyadicGrid D) {U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ)} (hU :
    IsVariableAlpertFamily μ D U) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D) (m : ℕ) (f : Lp ℝ 2 μ) :
    componentProj μ Q (U Q) f - restrictLpToSet μ Q (componentProj μ ((parent D)^[m] Q) (U
    ((parent D)^[m] Q)) f) = ∑ j ∈ Finset.range m, restrictLpToSet μ Q (alpertProj μ D ((parent
    D)^[j + 1] Q) (U ((parent D)^[j + 1] Q)) (U ((parent D)^[j + 1] Q)) f) + ∑ j ∈ Finset.range m,
    restrictLpToSet μ Q (componentProj μ ((parent D)^[j] Q) (U ((parent D)^[j] Q)) f -
    componentProj μ ((parent D)^[j] Q) (U ((parent D)^[j + 1] Q)) f) := by
  have hQmeas : MeasurableSet Q := (hD.isCube Q hQ).measurableSet
  induction m with
  | zero =>
    simp [restrictLpToSet_eq_self_of_mem_L2Cube hQmeas (componentSpace_le_L2Cube
      (componentProj_apply_mem μ Q (U Q) f))]
  | succ m ih =>
    set Sm := (parent D)^[m] Q; set Sm1 := (parent D)^[m + 1] Q
    have hSmD : Sm ∈ D := hD.iterate_parent_mem hQ m
    have hSm1D : Sm1 ∈ D := hD.iterate_parent_mem hQ (m + 1)
    have hSm_child : Sm ∈ children D Sm1 := (hD.mem_children_iff_parent_eq hSm1D).mpr ⟨hSmD,
      (Function.iterate_succ_apply' (parent D) m Q).symm⟩
    have hSm_meas : MeasurableSet Sm := (hD.isCube Sm hSmD).measurableSet
    have hQ_sub_Sm : Q ⊆ Sm := hD.subset_iterate_parent hQ m
    have hrest := congrArg (restrictLpToSet μ Q)
      (componentProj_child_eq_restrictLpToSet_alpertProj_add_diff_add hD hU hSm1D hSm_child f)
    rw [restrictLpToSet_add hQmeas, restrictLpToSet_add hQmeas,
      restrictLpToSet_restrictLpToSet_of_subset hQmeas hSm_meas hQ_sub_Sm,
      restrictLpToSet_restrictLpToSet_of_subset hQmeas hSm_meas hQ_sub_Sm] at hrest
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← sub_add_sub_cancel (componentProj μ Q (U
      Q) f) (restrictLpToSet μ Q (componentProj μ Sm (U Sm) f)) (restrictLpToSet μ Q
      (componentProj μ Sm1 (U Sm1) f)), ih, hrest]
    abel

/-- Theorem 3 Telescoping Identity (`main.tex` line 333): for
$R = P^{(m)}(Q) \in \Gamma(Q)$ with $U_Q = U_R$, all intermediate difference projections vanish
and $\mathbf{1}_Q \sum_{j=0}^{m-1} \triangle^\mu_{P^{(j+1)}(Q), U_{P^{(j+1)}(Q)},
U_{P^{(j+1)}(Q)}} f = \mathbb{E}^\mu_{Q, U_Q} f - \mathbf{1}_Q \mathbb{E}^\mu_{R, U_R} f$. -/
theorem variable_alpert_telescoping {n : ℕ} {μ : Measure (Fin n → ℝ)} {D : Set (Set (Fin n → ℝ))}
    (hD : IsDyadicGrid D) {U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ)} (hU :
    IsVariableAlpertFamily μ D U) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D) (m : ℕ) (heq : U Q = U
    ((parent D)^[m] Q)) (f : Lp ℝ 2 μ) : restrictLpToSet μ Q (∑ j ∈ Finset.range m, alpertProj μ D
    ((parent D)^[j + 1] Q) (U ((parent D)^[j + 1] Q)) (U ((parent D)^[j + 1] Q)) f) =
    componentProj μ Q (U Q) f - restrictLpToSet μ Q (componentProj μ ((parent D)^[m] Q) (U
    ((parent D)^[m] Q)) f) := by
  have hQmeas : MeasurableSet Q := (hD.isCube Q hQ).measurableSet
  rw [restrictLpToSet_sum hQmeas, variable_alpert_chained_telescoping hD hU hQ m f]
  suffices hzero : ∑ j ∈ Finset.range m, restrictLpToSet μ Q (componentProj μ ((parent D)^[j] Q)
      (U ((parent D)^[j] Q)) f - componentProj μ ((parent D)^[j] Q) (U ((parent D)^[j + 1] Q)) f)
      = 0 by
    rw [hzero, add_zero]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_range] at hj
  have h1 : U ((parent D)^[m] Q) ⊆ U ((parent D)^[j + 1] Q) := hU.anti_of_subset hD
    (hD.iterate_parent_mem hQ (j + 1)) (hD.iterate_parent_mem hQ m)
    (hD.iterate_parent_subset_of_le hQ hj)
  have h2 : U ((parent D)^[j + 1] Q) ⊆ U ((parent D)^[j] Q) := by
    rw [Function.iterate_succ_apply']; exact hU.subset_of_parent hD (hD.iterate_parent_mem hQ j)
  have hUeq : U ((parent D)^[j] Q) = U ((parent D)^[j + 1] Q) := Subset.antisymm
    ((hU.subset_of_iterate_parent hD hQ j).trans (heq ▸ h1)) h2
  rw [hUeq, sub_self, restrictLpToSet_zero]

/-- Intermediate subspace decomposition (`main.tex` line 348):
$\bigoplus_{Q' \in C(Q)} P_{Q', U_{Q'}}(\mu) = L^2_{Q, U_Q, U_Q}(\mu) \oplus P_{Q, U_Q}(\mu)
\oplus \bigoplus_{Q' \in C(Q)} (P_{Q', U_{Q'}}(\mu) \ominus P_{Q', U_Q}(\mu))$. -/
theorem iSup_children_componentSpace_eq {n : ℕ} (μ : Measure (Fin n → ℝ))
    {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D)
    {U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ)} (hU : IsVariableAlpertFamily μ D U)
    {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D) :
    (⨆ Q' ∈ children D Q, componentSpace μ Q' (U Q')) =
      alpertSpace μ D Q (U Q) (U Q) ⊔ componentSpace μ Q (U Q) ⊔
        ⨆ Q' ∈ children D Q, diffComponentSpace μ Q' (U Q') (U Q) := by
  apply le_antisymm
  · refine iSup₂_le fun Q' hQ' g hg => ?_
    have := hasOrthogonalProjection_componentSpace μ Q' (hU.finite Q hQ)
    have := hasOrthogonalProjection_componentSpace μ Q (hU.finite Q hQ)
    let h : Lp ℝ 2 μ := componentProj μ Q' (U Q) g
    have hh_comp : h ∈ componentSpace μ Q' (U Q) := componentProj_apply_mem μ Q' (U Q) g
    have hh_amb : h ∈ alpertAmbientSpace μ D Q (U Q) := by
      rw [alpertAmbientSpace_def]
      exact le_iSup₂ (f := fun R (_ : R ∈ children D Q) => componentSpace μ R (U Q)) Q' hQ'
        hh_comp
    have hdiff_mem : g - h ∈ diffComponentSpace μ Q' (U Q') (U Q) := by
      refine mem_diffComponentSpace_iff.mpr ⟨?_, ?_⟩
      · exact (componentSpace μ Q' (U Q')).sub_mem hg
          (componentSpace_mono (hU.subset_of_mem_children Q hQ Q' hQ') hh_comp)
      · dsimp [h]; rw [componentProj_def]
        exact sub_orthoProj_mem_orthogonal (componentSpace μ Q' (U Q)) g
    let h₀ : Lp ℝ 2 μ := componentProj μ Q (U Q) h
    have hh₀_mem : h₀ ∈ componentSpace μ Q (U Q) := componentProj_apply_mem μ Q (U Q) h
    have halp_mem : h - h₀ ∈ alpertSpace μ D Q (U Q) (U Q) := by
      rw [alpertSpace_eq_inf_orthogonal (hD.isCube Q hQ) (hU.subset_l2Loc Q hQ),
        Submodule.mem_inf]
      refine ⟨(alpertAmbientSpace μ D Q (U Q)).sub_mem hh_amb
          (componentSpace_le_alpertAmbientSpace' hD hQ (U Q) hh₀_mem), ?_⟩
      dsimp [h₀]; rw [componentProj_def]
      exact sub_orthoProj_mem_orthogonal (componentSpace μ Q (U Q)) h
    have hg_eq : g = (h - h₀) + h₀ + (g - h) := by abel
    rw [hg_eq]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left halp_mem)
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right hh₀_mem)
    · exact Submodule.mem_sup_right (le_iSup₂ (f := fun R (_ : R ∈ children D Q) =>
        diffComponentSpace μ R (U R) (U Q)) Q' hQ' hdiff_mem)
  · have h_amb_le : alpertAmbientSpace μ D Q (U Q) ≤
        ⨆ Q' ∈ children D Q, componentSpace μ Q' (U Q') := by
      rw [alpertAmbientSpace_def]
      refine iSup₂_le fun Q' hQ' => ?_
      exact (componentSpace_mono (hU.subset_of_mem_children Q hQ Q' hQ')).trans
        (le_iSup₂ (f := fun R (_ : R ∈ children D Q) => componentSpace μ R (U R)) Q' hQ')
    refine sup_le (sup_le ?_ ?_) ?_
    · exact le_trans (fun _ hf => (mem_alpertSpace_iff_inner.mp hf).1) h_amb_le
    · exact (componentSpace_le_alpertAmbientSpace' hD hQ (U Q)).trans h_amb_le
    · refine iSup₂_le fun Q' hQ' => inf_le_left.trans ?_
      exact le_iSup₂ (f := fun R (_ : R ∈ children D Q) => componentSpace μ R (U R)) Q' hQ'

private theorem iterate_parent_injective {n : ℕ} {D : Set (Set (Fin n → ℝ))}
    (hD : IsDyadicGrid D) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D) :
    Function.Injective (fun k : ℕ => (parent D)^[k] Q) := by
  intro j k hjk
  have hlen := congrArg sideLength hjk
  rw [hD.sideLength_iterate_parent hQ j, hD.sideLength_iterate_parent hQ k] at hlen
  have hpow : (2 : ℝ) ^ j = (2 : ℝ) ^ k :=
    mul_right_cancel₀ (hD.isCube Q hQ).sideLength_pos.ne' hlen
  exact (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective hpow

private theorem between_cubes_eq_image_range {n : ℕ} {D : Set (Set (Fin n → ℝ))}
    (hD : IsDyadicGrid D) {Q R : Set (Fin n → ℝ)} (hQ : Q ∈ D) (hR : R ∈ D) (hQR : Q ⊂ R) :
    ∃ m : ℕ, R = (parent D)^[m] Q ∧
      {P ∈ D | Q ⊂ P ∧ P ⊆ R} = (fun j : ℕ => (parent D)^[j + 1] Q) '' ↑(Finset.range m) := by
  rcases (mem_tower_iff_exists_iterate_parent hD hQ).mp ⟨hR, hQR.subset⟩ with ⟨m, rfl⟩
  refine ⟨m, rfl, Set.ext fun P => ?_⟩
  simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_range]
  constructor
  · rintro ⟨hPD, hQP, hPR⟩
    rcases (mem_tower_iff_exists_iterate_parent hD hQ).mp ⟨hPD, hQP.subset⟩ with ⟨k, rfl⟩
    have hk0 : k ≠ 0 := by rintro rfl; exact hQP.ne rfl
    refine ⟨k - 1, ?_, ?_⟩
    · by_contra hle
      have hm_le : m ≤ k := by omega
      have hsub : (parent D)^[m] Q ⊆ (parent D)^[k] Q :=
        hD.iterate_parent_subset_of_le hQ hm_le
      have heq : (parent D)^[k] Q = (parent D)^[m] Q := Subset.antisymm hPR hsub
      have hkm := iterate_parent_injective hD hQ heq
      omega
    · rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0)]
  · rintro ⟨j, hj, rfl⟩
    refine ⟨hD.iterate_parent_mem hQ (j + 1), ?_, hD.iterate_parent_subset_of_le hQ hj⟩
    refine ssubset_iff_subset_ne.mpr ⟨hD.subset_iterate_parent hQ (j + 1), fun heq => ?_⟩
    have h0 : 0 = j + 1 := iterate_parent_injective hD hQ heq
    omega

/-- Finiteness of the set of dyadic cubes strictly between $Q$ and $R$ (`main.tex` line 333). -/
theorem finite_between_cubes {n : ℕ} {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D)
    {Q R : Set (Fin n → ℝ)} (hQ : Q ∈ D) (hR : R ∈ D) (hQR : Q ⊂ R) :
    {P ∈ D | Q ⊂ P ∧ P ⊆ R}.Finite := by
  rcases between_cubes_eq_image_range hD hQ hR hQR with ⟨m, _, himg⟩
  rw [himg]
  exact (Finset.range m).finite_toSet.image _

/-- Literal set-based Theorem 3 telescoping identity (`main.tex` line 333): for
$Q \subsetneqq R \in D$ with $U_Q = U_R$,
$\mathbf{1}_Q \sum_{P : Q \subsetneqq P \subseteq R} \triangle^\mu_{P, U_P, U_P} f =
\mathbb{E}^\mu_{Q, U_Q} f - \mathbf{1}_Q \mathbb{E}^\mu_{R, U_R} f$. -/
theorem variable_alpert_telescoping_set {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D)
    {U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ)} (hU : IsVariableAlpertFamily μ D U)
    {Q R : Set (Fin n → ℝ)} (hQ : Q ∈ D) (hR : R ∈ D) (hQR : Q ⊂ R) (heq : U Q = U R)
    (f : Lp ℝ 2 μ) :
    restrictLpToSet μ Q (∑ P ∈ (finite_between_cubes hD hQ hR hQR).toFinset,
      alpertProj μ D P (U P) (U P) f) =
      componentProj μ Q (U Q) f - restrictLpToSet μ Q (componentProj μ R (U R) f) := by
  rcases between_cubes_eq_image_range hD hQ hR hQR with ⟨m, rfl, himg⟩
  have hfin_eq : (finite_between_cubes hD hQ hR hQR).toFinset =
      (Finset.range m).image (fun j : ℕ => (parent D)^[j + 1] Q) := by
    ext P
    simp only [Set.Finite.mem_toFinset, Finset.mem_image, Finset.mem_range]
    rw [himg]
    simp
  have hinj : Function.Injective (fun j : ℕ => (parent D)^[j + 1] Q) := fun j₁ j₂ h =>
    Nat.succ_injective (iterate_parent_injective hD hQ h)
  rw [hfin_eq, Finset.sum_image (fun j₁ _ j₂ _ h => hinj h)]
  exact variable_alpert_telescoping hD hU hQ m heq f

end Papers.arxiv_2503_21046
