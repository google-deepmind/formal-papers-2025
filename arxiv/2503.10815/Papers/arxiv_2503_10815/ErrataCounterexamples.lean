module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Earnest Akofor, "Set-valued metrics and generalized Hausdorff distances", arXiv:2503.10815
(2026-03-11), https://arxiv.org/abs/2503.10815. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2503_10815.GeometricDistances
public import Papers.arxiv_2503_10815.FunctionalHausdorff

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Counterexamples for Source Statement Discrepancies

Compiling Lean 4 counterexamples on genuine carriers for the statement discrepancies documented in
`README.md#formalization-notes` for Earnest Akofor, *Set-valued metrics and generalized
Hausdorff distances* (`arXiv:2503.10815`, `2026-03-11`).

## Main declarations

- `erratum_partAlgAx1iii_requires_nonzero_half`: literal `PartAlgAx1(iii)` without $0_\Sigma \prec
  \varepsilon'$ does not ensure $\{m \in A \mid \exists \varepsilon \succ 0, B_\varepsilon(m)
  \subseteq A\}$ is open in `Definition SvOpenSetDfn`.
- `erratum_intSvMetEx_union_not_strictly_monotone`: $(\mathcal{P}(\mathrm{Bool}), \subseteq, \cup)$
  fails `PartAlgAx5`.
- `erratum_hausDistDec_le_sup_not_antisymmetric`: $(\mathcal{P}^*(\mathbb{R}_+), \le_{\sup})$ fails
  antisymmetry on $\{0, 1\} \neq \{1\}$.
- `erratum_practSvMetEx1_grid_card_and_pseudometric`: $\{0/k, \dots, k/k\}^n$ has
  $(k + 1)^n$ points rather than $k^n$, and $d_m$ vanishes on distinct curves agreeing on the grid.
- `erratum_relHausDist1_asymmetric_and_empty_ti`: $d^R$ fails symmetry without
  $R(B, A) = R(A, B)^{-1}$ and fails necessity in `Definition UrbGhdTIC` when $R(A, C) = \emptyset$.
- `erratum_hdrRmk2_noncompact_empty_rel`: on a non-compact complete metric space, $R_H(A, B)$ can be
  empty, so $d^{R_H}(A, B) = 0 \neq d_H(A, B)$.
- `erratum_relHausDist2_claim_requires_directedness`: $d^{\mathcal{R}}$ fails the triangle
  inequality when $\mathcal{R}$ is not downward-directed.
- `erratum_relHausDist3_not_faithful_or_symmetric`: $d_S$ fails faithfulness on distinct sets with
  equal active projections and fails symmetry without $S(B, A) = S(A, B)^{-1}$.
- `erratum_avgHausDist_pair_weight_triangle`: pair-dependent weights
  $\rho_{fg} = \chi_{q(f) \cup q(g)} \rho$ fail faithfulness and violate the triangle inequality.
- `erratum_dIntHausDist_contradictory_conditions`: conditions `(i)`, `(ii)`, and `(v)` in
  `Example DIntHausDist` are jointly inconsistent whenever $|BCl_Y(X)| \ge 2$.
- `erratum_metVecSpDist_asymmetric_weights`: $(y, y')$-dependent weights $\alpha, \beta$ can break
  symmetry in `Example MetVecSpDist`.
-/

public section

namespace Papers.arxiv_2503_10815

open MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal

private def singleCloseds {X : Type*} [PseudoMetricSpace X] [T1Space X] (x : X) :
    BoundedCloseds X :=
  ⟨{x}, isClosed_singleton, (Set.finite_singleton x).isBounded, ⟨x, rfl⟩⟩

private lemma coe_singleCloseds {X : Type*} [PseudoMetricSpace X] [T1Space X] (x : X) :
    (singleCloseds x : Set X) = {x} := rfl

private def pairCloseds {X : Type*} [PseudoMetricSpace X] [T1Space X] (x y : X) :
    BoundedCloseds X :=
  ⟨{x, y}, isClosed_singleton.union isClosed_singleton,
    ((Set.finite_singleton x).union (Set.finite_singleton y)).isBounded, ⟨x, by simp⟩⟩

private lemma coe_pairCloseds {X : Type*} [PseudoMetricSpace X] [T1Space X] (x y : X) :
    (pairCloseds x y : Set X) = {x, y} := rfl

private def HasTwoPts {X : Type*} (U : Set X) : Prop :=
  ∃ u₁ ∈ U, ∃ u₂ ∈ U, u₁ ≠ u₂

private lemma isIntersectionComplete_empty_of_two {X : Type*} {U V : Set X}
    (hU : HasTwoPts U) (hV : HasTwoPts V) :
    IsIntersectionComplete U V ∅ := by
  classical
  rcases hU with ⟨u₁, hu₁, u₂, hu₂, hu12⟩
  rcases hV with ⟨v₁, hv₁, v₂, hv₂, hv12⟩
  let f (a b c d : X) : Set (X × X) :=
    (fun u ↦ (u, if u = u₁ then a else b)) '' U ∪
    (fun v ↦ (if v = v₁ then c else d, v)) '' V
  have hcomp : ∀ a b c d, a ∈ V → b ∈ V → c ∈ U → d ∈ U →
      IsCompleteRelation U V (f a b c d) := by
    intro a b c d ha hb hc hd
    refine ⟨?_, ext fun x ↦ ?_, ext fun y ↦ ?_⟩
    · rintro _ (⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact ⟨hu, by dsimp only; split_ifs <;> assumption⟩
      · exact ⟨by dsimp only; split_ifs <;> assumption, hv⟩
    · simp only [SetRel.mem_dom, f, Set.mem_union, Set.mem_image, Prod.mk.injEq]
      exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨u, hu, h1, _⟩ ↦ h1 ▸ hu)
          (fun ⟨v, _, h1, _⟩ ↦ h1 ▸ by split_ifs <;> assumption),
        fun hx ↦ ⟨_, Or.inl ⟨x, hx, rfl, rfl⟩⟩⟩
    · simp only [SetRel.mem_cod, f, Set.mem_union, Set.mem_image, Prod.mk.injEq]
      exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨u, _, _, h2⟩ ↦ h2 ▸ by split_ifs <;> assumption)
          (fun ⟨v, hv, _, h2⟩ ↦ h2 ▸ hv),
        fun hy ↦ ⟨_, Or.inr ⟨y, hy, rfl, rfl⟩⟩⟩
  refine ⟨Set.empty_subset _, {f v₁ v₂ u₁ u₂, f v₂ v₁ u₂ u₁}, ⟨_, Or.inl rfl⟩, ?_, ?_⟩
  · rintro S (rfl | rfl)
    · exact hcomp v₁ v₂ u₁ u₂ hv₁ hv₂ hu₁ hu₂
    · exact hcomp v₂ v₁ u₂ u₁ hv₂ hv₁ hu₂ hu₁
  · ext ⟨x, y⟩
    simp only [Set.mem_empty_iff_false, Set.mem_sInter, Set.mem_insert_iff,
      Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, false_iff, not_and]
    rintro (⟨u, _, h1⟩ | ⟨v, _, h1⟩) (⟨u', _, h2⟩ | ⟨v', _, h2⟩)
    · obtain ⟨h1x, h1y⟩ := (Prod.mk.injEq _ _ _ _).mp h1
      obtain ⟨h2x, h2y⟩ := (Prod.mk.injEq _ _ _ _).mp h2
      have huu' : u' = u := h2x.trans h1x.symm
      rw [huu'] at h2y
      by_cases hu1 : u = u₁
      · simp only [hu1, ↓reduceIte] at h1y h2y; exact hv12 (h1y.trans h2y.symm)
      · simp only [hu1, ↓reduceIte] at h1y h2y; exact hv12 (h2y.trans h1y.symm)
    · obtain ⟨rfl, h1y⟩ := (Prod.mk.injEq _ _ _ _).mp h1
      obtain ⟨h2x, rfl⟩ := (Prod.mk.injEq _ _ _ _).mp h2
      by_cases hu1 : u = u₁ <;> by_cases hv1 : v' = v₁
      · simp only [hv1, ↓reduceIte] at h2x; exact hu12 (hu1.symm.trans h2x.symm)
      · simp only [hu1, ↓reduceIte] at h1y; exact hv1 h1y.symm
      · simp only [hu1, ↓reduceIte] at h1y; exact hv12 (h1y.trans hv1).symm
      · simp only [hv1, ↓reduceIte] at h2x; exact hu1 h2x.symm
    · obtain ⟨h1x, rfl⟩ := (Prod.mk.injEq _ _ _ _).mp h1
      obtain ⟨rfl, h2y⟩ := (Prod.mk.injEq _ _ _ _).mp h2
      by_cases hv1 : v = v₁ <;> by_cases hu1 : u' = u₁
      · simp only [hu1, ↓reduceIte] at h2y; exact hv12 (h2y.trans hv1).symm
      · simp only [hv1, ↓reduceIte] at h1x; exact hu1 h1x.symm
      · simp only [hv1, ↓reduceIte] at h1x; exact hu12 (hu1.symm.trans h1x.symm)
      · simp only [hu1, ↓reduceIte] at h2y; exact hv1 h2y.symm
    · obtain ⟨h1x, h1y⟩ := (Prod.mk.injEq _ _ _ _).mp h1
      obtain ⟨h2x, h2y⟩ := (Prod.mk.injEq _ _ _ _).mp h2
      have hvv' : v' = v := h2y.trans h1y.symm
      rw [hvv'] at h2x
      by_cases hv1 : v = v₁
      · simp only [hv1, ↓reduceIte] at h1x h2x; exact hu12 (h1x.trans h2x.symm)
      · simp only [hv1, ↓reduceIte] at h1x h2x; exact hu12 (h2x.trans h1x.symm)

private lemma isIntersectionComplete_singleton_right {X : Type*} {U V : Set X}
    (hU : HasTwoPts U) {v₀ : X} (hv₀ : v₀ ∈ V) :
    IsIntersectionComplete U V (U ×ˢ {v₀}) := by
  classical
  rcases hU with ⟨u₁, hu₁, u₂, hu₂, hu12⟩
  let g (u : X) : Set (X × X) := (U ×ˢ {v₀}) ∪ ({u} ×ˢ V)
  have hcomp : ∀ u, u ∈ U → IsCompleteRelation U V (g u) := fun u hu ↦ by
    refine ⟨?_, ext fun x ↦ ?_, ext fun y ↦ ?_⟩
    · rintro ⟨x, y⟩ (⟨hx, rfl⟩ | ⟨rfl, hy⟩) <;> [exact ⟨hx, hv₀⟩; exact ⟨hu, hy⟩]
    · simp only [SetRel.mem_dom, g, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun h ↦ h.1) (fun h ↦ h.1 ▸ hu),
        fun hx ↦ ⟨v₀, Or.inl ⟨hx, rfl⟩⟩⟩
    · simp only [SetRel.mem_cod, g, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun h ↦ h.2 ▸ hv₀) (fun h ↦ h.2),
        fun hy ↦ ⟨u, Or.inr ⟨rfl, hy⟩⟩⟩
  refine ⟨fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ⟨hx, hy ▸ hv₀⟩, {g u₁, g u₂}, ⟨g u₁, Or.inl rfl⟩, ?_, ?_⟩
  · rintro S (rfl | rfl) <;> [exact hcomp u₁ hu₁; exact hcomp u₂ hu₂]
  · ext ⟨x, y⟩
    simp only [g, Set.mem_sInter, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq, Set.mem_union, Set.mem_prod]
    exact ⟨fun h ↦ ⟨Or.inl h, Or.inl h⟩, by
      rintro ⟨h1 | ⟨rfl, _⟩, h2 | ⟨hxu, _⟩⟩ <;> first | exact h1 | exact h2 | exact (hu12 hxu).elim⟩

private lemma isIntersectionComplete_singleton_left {X : Type*} {U V : Set X}
    {u₀ : X} (hu₀ : u₀ ∈ U) (hV : HasTwoPts V) :
    IsIntersectionComplete U V ({u₀} ×ˢ V) := by
  have h := (isIntersectionComplete_singleton_right hV hu₀).inv
  have heq : SetRel.inv (V ×ˢ {u₀}) = ({u₀} ×ˢ V : Set (X × X)) := by
    ext ⟨x, y⟩; simp [SetRel.mem_inv, and_comm]
  rwa [heq] at h

private noncomputable def symmPairRel {X : Type*} [PseudoMetricSpace X]
    (A B : BoundedCloseds X) (S : Set (X × X)) (U V : BoundedCloseds X) : Set (X × X) := by
  classical
  exact if U = V then diagonalRel (U : Set X)
    else if U = A ∧ V = B then S
    else if U = B ∧ V = A then SetRel.inv S
    else (U : Set X) ×ˢ V

private lemma symmPairRel_diag {X : Type*} [PseudoMetricSpace X]
    (A B : BoundedCloseds X) (S : Set (X × X)) (U : BoundedCloseds X) :
    symmPairRel A B S U U = diagonalRel (U : Set X) := by
  classical simp [symmPairRel]

private lemma inv_diagonalRel {X : Type*} (U : Set X) :
    SetRel.inv (diagonalRel U) = diagonalRel U := by
  ext ⟨x, y⟩
  simp only [SetRel.mem_inv, mem_diagonalRel]
  exact ⟨fun ⟨hy, hxy⟩ ↦ ⟨hxy ▸ hy, hxy.symm⟩, fun ⟨hx, hyx⟩ ↦ ⟨hyx ▸ hx, hyx.symm⟩⟩

private lemma symmPairRel_inv {X : Type*} [PseudoMetricSpace X] {A B : BoundedCloseds X}
    (hAB : A ≠ B) (S : Set (X × X)) (U V : BoundedCloseds X) :
    symmPairRel A B S V U = SetRel.inv (symmPairRel A B S U V) := by
  classical
  dsimp only [symmPairRel]
  by_cases hUV : U = V
  · subst hUV; simp [inv_diagonalRel]
  · simp only [hUV, Ne.symm hUV, ↓reduceIte]
    by_cases h1 : U = A ∧ V = B
    · obtain ⟨rfl, rfl⟩ := h1
      simp only [true_and, ↓reduceIte, hAB.symm, false_and]
    · by_cases h2 : U = B ∧ V = A
      · obtain ⟨rfl, rfl⟩ := h2
        simp only [h1, ↓reduceIte, true_and]; ext ⟨x, y⟩; simp
      · have h1' : ¬ (V = A ∧ U = B) := fun ⟨hA, hB⟩ ↦ h2 ⟨hB, hA⟩
        have h2' : ¬ (V = B ∧ U = A) := fun ⟨hB, hA⟩ ↦ h1 ⟨hA, hB⟩
        simp only [h1, h2, h1', h2', ↓reduceIte]; ext ⟨x, y⟩; simp [SetRel.mem_inv, and_comm]

private lemma symmPairRel_ne {X : Type*} [PseudoMetricSpace X] (A B : BoundedCloseds X)
    {S : Set (X × X)} (hSne : S.Nonempty) (U V : BoundedCloseds X) :
    (symmPairRel A B S U V).Nonempty := by
  classical
  dsimp only [symmPairRel]; split_ifs
  · exact ⟨(U.nonempty.some, U.nonempty.some), U.nonempty.some_mem, rfl⟩
  · exact hSne
  · obtain ⟨⟨a, b⟩, hab⟩ := hSne; exact ⟨(b, a), hab⟩
  · exact ⟨(U.nonempty.some, V.nonempty.some), U.nonempty.some_mem, V.nonempty.some_mem⟩

private lemma symmPairRel_sub {X : Type*} [PseudoMetricSpace X] {A B : BoundedCloseds X}
    {S : Set (X × X)} (hS : S ⊆ (A : Set X) ×ˢ B) (U V : BoundedCloseds X) :
    symmPairRel A B S U V ⊆ (U : Set X) ×ˢ V := by
  classical
  dsimp only [symmPairRel]; split_ifs with h1 h2 h3
  · subst h1; rintro ⟨x, y⟩ ⟨hx, hxy⟩; exact ⟨hx, hxy ▸ hx⟩
  · obtain ⟨rfl, rfl⟩ := h2; exact hS
  · obtain ⟨rfl, rfl⟩ := h3; rintro ⟨x, y⟩ hxy; exact ⟨(hS hxy).2, (hS hxy).1⟩
  · exact Subset.rfl

private lemma symmPairRel_ic {X : Type*} [PseudoMetricSpace X] {A B : BoundedCloseds X}
    {S : Set (X × X)} (hSic : IsIntersectionComplete (A : Set X) B S) (U V : BoundedCloseds X) :
    IsIntersectionComplete (U : Set X) V (symmPairRel A B S U V) := by
  classical
  dsimp only [symmPairRel]; split_ifs with h1 h2 h3
  · subst h1; exact isIntersectionComplete_diagonalRel (U : Set X)
  · obtain ⟨rfl, rfl⟩ := h2; exact hSic
  · obtain ⟨rfl, rfl⟩ := h3; exact hSic.inv
  · exact (isCompleteRelation_prod U.nonempty V.nonempty).isIntersectionComplete

/-- Two-sided sequence `{false, true} × ℕ` equipped with the metric
`d((false, m), (true, n)) = 1 + 1 / (m + n + 2)` and `d = 2` within each side, used in
`erratum_hdrRmk2_noncompact_empty_rel`. -/
@[ext]
structure SpikePt where
  /-- Which copy of `ℕ` (`false` or `true`). -/
  side : Bool
  /-- Natural number index within the copy. -/
  idx : ℕ
deriving DecidableEq

private noncomputable def spikeDist (x y : SpikePt) : ℝ :=
  if x = y then 0
  else if x.side ≠ y.side then 1 + ((x.idx : ℝ) + (y.idx : ℝ) + 2)⁻¹
  else 2

private lemma spikeDist_self (x : SpikePt) : spikeDist x x = 0 := by
  simp [spikeDist]

private lemma spikeDist_comm (x y : SpikePt) : spikeDist x y = spikeDist y x := by
  by_cases hxy : x = y
  · subst hxy; rfl
  · simp only [spikeDist, hxy, Ne.symm hxy, ↓reduceIte]
    by_cases hs : x.side = y.side
    · simp [hs]
    · simp only [ne_eq, hs, not_false_eq_true, Ne.symm hs, ↓reduceIte]
      ring

private lemma one_le_spikeDist_of_ne {x y : SpikePt} (hxy : x ≠ y) : 1 ≤ spikeDist x y := by
  simp only [spikeDist, hxy, ↓reduceIte]
  split_ifs
  · have : (0 : ℝ) < ((x.idx : ℝ) + (y.idx : ℝ) + 2)⁻¹ := by positivity
    linarith
  · norm_num

private lemma spikeDist_le_two (x y : SpikePt) : spikeDist x y ≤ 2 := by
  simp only [spikeDist]
  split_ifs
  · norm_num
  · have : ((x.idx : ℝ) + (y.idx : ℝ) + 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by
        linarith [show (0 : ℝ) ≤ x.idx by positivity, show (0 : ℝ) ≤ y.idx by positivity])
    linarith
  · norm_num

private lemma spikeDist_triangle (x y z : SpikePt) :
    spikeDist x z ≤ spikeDist x y + spikeDist y z := by
  by_cases hxy : x = y
  · subst hxy; simp [spikeDist_self]
  by_cases hyz : y = z
  · subst hyz; simp [spikeDist_self]
  have h1 := one_le_spikeDist_of_ne hxy
  have h2 := one_le_spikeDist_of_ne hyz
  have h3 := spikeDist_le_two x z
  linarith

private lemma eq_of_spikeDist_eq_zero {x y : SpikePt} (h : spikeDist x y = 0) : x = y := by
  by_contra hne
  have h1 := one_le_spikeDist_of_ne hne
  linarith

section Section2Errata

/-- `Example IntSvMetEx` (`lines 268–287`): on `Bool`, `{false} ⊂ Set.univ` and `{true} ⊂ Set.univ`
are strict inclusions, yet `{false} ∪ {true} = Set.univ = Set.univ ∪ Set.univ`, violating
`PartAlgAx5` for $(\mathcal{P}(Z), \subseteq, \cup)$. -/
theorem erratum_intSvMetEx_union_not_strictly_monotone :
    ∃ (R S R' S' : Set Bool),
      (R ⊆ S ∧ R ≠ S) ∧ (R' ⊆ S' ∧ R' ≠ S') ∧ R ∪ R' = S ∪ S' := by
  refine ⟨{false}, Set.univ, {true}, Set.univ, ?_, ?_, ?_⟩
  · refine ⟨Set.subset_univ _, fun h ↦ ?_⟩
    have : true ∈ ({false} : Set Bool) := h ▸ Set.mem_univ true
    simp at this
  · refine ⟨Set.subset_univ _, fun h ↦ ?_⟩
    have : false ∈ ({true} : Set Bool) := h ▸ Set.mem_univ false
    simp at this
  · ext b
    cases b <;> simp

/-- `Theorem HausDistDec` (`lines 338–345`): the relation $R \le_{\sup} S \iff \sup R \le \sup S$
on nonempty subsets of $\mathbb{R}_+$ is not antisymmetric, witnessed by $\{0, 1\} \neq \{1\}$. -/
theorem erratum_hausDistDec_le_sup_not_antisymmetric :
    ∃ (R S : Set ℝ), R.Nonempty ∧ S.Nonempty ∧
      BddAbove R ∧ BddAbove S ∧ 0 < sSup R ∧
      (∀ r ∈ R, 0 ≤ r) ∧ (∀ s ∈ S, 0 ≤ s) ∧
      sSup R ≤ sSup S ∧ sSup S ≤ sSup R ∧ R ≠ S := by
  refine ⟨{0, 1}, {1}, ⟨1, by simp⟩, ⟨1, by simp⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨1, by rintro r (rfl | rfl) <;> norm_num⟩
  · exact ⟨1, by rintro s rfl; norm_num⟩
  · rw [csSup_pair]; norm_num
  · rintro r (rfl | rfl) <;> norm_num
  · rintro s rfl; norm_num
  · rw [csSup_pair]; norm_num
  · rw [csSup_pair]; norm_num
  · intro h
    have : (0 : ℝ) ∈ ({1} : Set ℝ) := h ▸ by simp
    simp at this

/-- `Example PractSvMetEx1` (`lines 359–364` & `Remark PracSvMetRmk`, `lines 393–400`):
(1) for `n = 1, k = 1`, `gridY 1 1 = {0, 1}` has cardinality `(1 + 1)^1 = 2 ≠ 1 = 1^1`;
(2) distinct bounded functions `f(t) = t(1 - t)` and `g(t) = 0` on `[0, 1]` have distinct closed
images `[0, 1/4] ≠ {0}` in `BoundedCloseds ℝ` yet identical grid approximations `{0}`, so `d_m`
vanishes between distinct elements of $BCl_Y(X)$. -/
theorem erratum_practSvMetEx1_grid_card_and_pseudometric :
    (Fintype.card (Fin 1 → Fin (1 + 1)) ≠ 1 ^ 1) ∧
    ∃ (f g : (Fin 1 → ℝ) → ℝ),
      Bornology.IsBounded (f '' {y : Fin 1 → ℝ | ∀ i, y i ∈ Set.Icc (0 : ℝ) 1}) ∧
      Bornology.IsBounded (g '' {y : Fin 1 → ℝ | ∀ i, y i ∈ Set.Icc (0 : ℝ) 1}) ∧
      closure (f '' {y : Fin 1 → ℝ | ∀ i, y i ∈ Set.Icc (0 : ℝ) 1}) ≠
        closure (g '' {y : Fin 1 → ℝ | ∀ i, y i ∈ Set.Icc (0 : ℝ) 1}) ∧
      discreteGridSubset (n := 1) (k := 1) f = discreteGridSubset (n := 1) (k := 1) g ∧
      multipathEDist (k := 1) f g = 0 := by
  have hgrid : discreteGridSubset (n := 1) (k := 1) (fun y : Fin 1 → ℝ ↦ y 0 * (1 - y 0)) =
      discreteGridSubset (n := 1) (k := 1) (fun _ : Fin 1 → ℝ ↦ (0 : ℝ)) := by
    ext x
    simp only [mem_discreteGridSubset_iff, gridY_def, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨j, hj⟩ := hy 0
      refine ⟨y, hy, ?_⟩
      fin_cases j <;> simp [hj]
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨j, hj⟩ := hy 0
      refine ⟨y, hy, ?_⟩
      fin_cases j <;> simp [hj]
  refine ⟨by decide, fun y ↦ y 0 * (1 - y 0), fun _ ↦ 0, ?_, ?_, ?_, hgrid, ?_⟩
  · refine (isBounded_Icc (0 : ℝ) 1).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨h0, h1⟩ := hy 0
    exact ⟨mul_nonneg h0 (sub_nonneg.mpr h1), by nlinarith⟩
  · refine (Set.finite_singleton (0 : ℝ)).isBounded.subset ?_
    rintro _ ⟨_, _, rfl⟩
    exact Set.mem_singleton 0
  · intro h
    have hmem : (1 / 4 : ℝ) ∈
        closure ((fun y : Fin 1 → ℝ ↦ y 0 * (1 - y 0)) ''
          {y : Fin 1 → ℝ | ∀ i, y i ∈ Set.Icc (0 : ℝ) 1}) :=
      subset_closure ⟨fun _ ↦ 1 / 2, fun _ ↦ ⟨by norm_num, by norm_num⟩, by norm_num⟩
    rw [h] at hmem
    have hzero : ((fun _ : Fin 1 → ℝ ↦ (0 : ℝ)) ''
        {y : Fin 1 → ℝ | ∀ i, y i ∈ Set.Icc (0 : ℝ) 1}) ⊆ ({0} : Set ℝ) := by
      rintro _ ⟨_, _, rfl⟩
      exact Set.mem_singleton 0
    have hcl : closure ((fun _ : Fin 1 → ℝ ↦ (0 : ℝ)) ''
        {y : Fin 1 → ℝ | ∀ i, y i ∈ Set.Icc (0 : ℝ) 1}) ⊆ ({0} : Set ℝ) :=
      isClosed_singleton.closure_subset_iff.mpr hzero
    have hne := hcl hmem
    simp at hne
  · rw [multipathEDist_def, hgrid]
    exact le_antisymm ((iInf_le _ (Path.refl _)).trans (by simp)) bot_le

/-- `Definition PartAlgDfn` (`line 242`) & `Definition SvOpenSetDfn` (`lines 281–285`):
literal `PartAlgAx1(iii)` ($\forall \varepsilon, \exists \varepsilon', \varepsilon' \uplus
\varepsilon' \preceq \varepsilon$) without requiring $0_\Sigma \prec \varepsilon'$ for $0_\Sigma
\prec \varepsilon$ holds for `uplus x y := if x = 0 then y else if y = 0 then x else x + y + 1`
on $\mathbb{R}_{\ge 0}$, yet an `sv-metric` $d$ valued in $(\mathbb{R}_{\ge 0}, \le, \uplus)$ can
have $O = \{m \in A \mid \exists \varepsilon > 0, B_\varepsilon(m) \subseteq A\}$ fail to be
open (witnessed at $0 \in O$ on $A = (-1/2, 1/2) \subset \mathbb{R}$). -/
theorem erratum_partAlgAx1iii_requires_nonzero_half :
    ∃ (uplus : ℝ≥0 → ℝ≥0 → ℝ≥0),
      (∀ E : ℝ≥0, (0 : ℝ≥0) ≤ E) ∧
      (∀ {ε ε' : ℝ≥0}, 0 < ε → 0 < ε' → ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ ε ∧ δ ≤ ε') ∧
      (∀ ε : ℝ≥0, ∃ ε' : ℝ≥0, uplus ε' ε' ≤ ε) ∧
      (∀ R S : ℝ≥0, uplus R S = uplus S R) ∧
      (∀ R S T : ℝ≥0, R ≤ S → uplus R T ≤ uplus S T) ∧
      (∀ R S R' S' : ℝ≥0, R < S → R' < S' → uplus R R' < uplus S S') ∧
      ∃ (d : ℝ → ℝ → ℝ≥0) (A : Set ℝ),
        (∀ x y, d x y = d y x) ∧
        (∀ x y z, d x y ≤ uplus (d x z) (d z y)) ∧
        (∀ x y, d x y = 0 ↔ x = y) ∧
        let O := {m ∈ A | ∃ ε : ℝ≥0, 0 < ε ∧ {m' : ℝ | d m m' < ε} ⊆ A}
        (0 : ℝ) ∈ O ∧ ¬ ∀ m ∈ O, ∃ ε : ℝ≥0, 0 < ε ∧ {m' : ℝ | d m m' < ε} ⊆ O := by
  classical
  let uplus : ℝ≥0 → ℝ≥0 → ℝ≥0 := fun x y ↦ if x = 0 then y else if y = 0 then x else x + y + 1
  have hu_comm : ∀ R S : ℝ≥0, uplus R S = uplus S R := fun R S ↦ by
    by_cases hR : R = 0 <;> by_cases hS : S = 0 <;> simp [uplus, hR, hS, add_comm]
  have hu_mono : ∀ R S T : ℝ≥0, R ≤ S → uplus R T ≤ uplus S T := fun R S T hRS ↦ by
    by_cases hT : T = 0
    · subst hT
      by_cases hR : R = 0 <;> by_cases hS : S = 0 <;> simp only [uplus, hR, hS, ↓reduceIte]
      · exact le_rfl
      · exact zero_le
      · subst hS; exact absurd (le_antisymm hRS zero_le) hR
      · exact hRS
    · by_cases hR : R = 0
      · subst hR; by_cases hS : S = 0
        · simp [uplus, hS]
        · simp only [uplus, hS, hT, ↓reduceIte]; exact le_add_self.trans le_self_add
      · have hS : S ≠ 0 := fun h0 ↦ hR (le_antisymm (hRS.trans h0.le) zero_le)
        simp only [uplus, hR, hS, hT, ↓reduceIte]
        exact add_le_add (add_le_add hRS le_rfl) le_rfl
  have hu_lt : ∀ R S R' S' : ℝ≥0, R < S → R' < S' → uplus R R' < uplus S S' := by
    intro R S R' S' hRS hR'S'
    have hS : S ≠ 0 := (zero_le.trans_lt hRS).ne'
    have hS' : S' ≠ 0 := (zero_le.trans_lt hR'S').ne'
    simp only [uplus, hS, hS', ↓reduceIte]
    by_cases hR : R = 0 <;> by_cases hR' : R' = 0
    · subst hR hR'; simp only [↓reduceIte]; positivity
    · subst hR; simp only [↓reduceIte]
      exact lt_of_lt_of_le hR'S' (le_add_self.trans le_self_add)
    · subst hR'; simp only [↓reduceIte, hR]
      exact lt_of_lt_of_le hRS (le_self_add.trans le_self_add)
    · simp only [↓reduceIte, hR, hR']
      exact add_lt_add_of_lt_of_le (add_lt_add hRS hR'S') le_rfl
  let half : ℝ≥0 := 1 / 2
  have hhalf_pos : (0 : ℝ≥0) < half := by norm_num [half]
  let d : ℝ → ℝ → ℝ≥0 := fun x y ↦
    if x = y then 0
    else if x = 0 ∨ y = 0 then min half (nndist x y)
    else if (0 < x ∧ x < 1 / 2) ∧ 1 < y then min half (nndist 1 y)
    else if (0 < y ∧ y < 1 / 2) ∧ 1 < x then min half (nndist 1 x)
    else half
  have hd_comm : ∀ x y, d x y = d y x := fun x y ↦ by
    by_cases hxy : x = y
    · subst hxy; rfl
    · simp only [d, hxy, Ne.symm hxy, ↓reduceIte, or_comm, nndist_comm]
      split_ifs with h0 h1 h2 h3 <;> try rfl
      exfalso; linarith [h1.1.2, h1.2]
  have hd_le_half : ∀ x y, d x y ≤ half := fun x y ↦ by
    dsimp only [d]; split_ifs <;> simp [hhalf_pos.le]
  have hnd_pos : ∀ a b : ℝ, a ≠ b → 0 < nndist a b := fun a b hab ↦
    pos_iff_ne_zero.mpr (mt nndist_eq_zero.mp hab)
  have hd_faith : ∀ x y, d x y = 0 ↔ x = y := fun x y ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [d]⟩
    by_contra hne
    dsimp only [d] at h
    split_ifs at h with h1 h2 h3
    · exact absurd h (lt_min hhalf_pos (hnd_pos x y hne)).ne'
    · exact absurd h (lt_min hhalf_pos (hnd_pos 1 y (by linarith [h2.2]))).ne'
    · exact absurd h (lt_min hhalf_pos (hnd_pos 1 x (by linarith [h3.2]))).ne'
    · exact absurd h hhalf_pos.ne'
  have hd_tri : ∀ x y z, d x y ≤ uplus (d x z) (d z y) := fun x y z ↦ by
    by_cases hxz : x = z
    · subst hxz; rw [(hd_faith x x).mpr rfl]; simp [uplus]
    · by_cases hzy : z = y
      · subst hzy; rw [(hd_faith z z).mpr rfl]; simp only [uplus]
        split_ifs with h0
        · exact absurd h0 ((hd_faith x z).not.mpr hxz)
        · exact le_rfl
      · have h1 : d x z ≠ 0 := fun h ↦ hxz ((hd_faith x z).mp h)
        have h2 : d z y ≠ 0 := fun h ↦ hzy ((hd_faith z y).mp h)
        simp only [uplus, h1, h2, ↓reduceIte]
        have hle : half ≤ (1 : ℝ≥0) := by norm_num [half]
        exact (hd_le_half x y).trans (hle.trans le_add_self)
  let A : Set ℝ := Set.Ioo (-1 / 2) (1 / 2)
  have h0_mem_O : (0 : ℝ) ∈ {m ∈ A | ∃ ε : ℝ≥0, 0 < ε ∧ {m' : ℝ | d m m' < ε} ⊆ A} := by
    refine ⟨⟨by norm_num, by norm_num⟩, half, hhalf_pos, fun y hy ↦ ?_⟩
    by_cases hy0 : y = 0
    · subst hy0; exact ⟨by norm_num, by norm_num⟩
    · have hdy : d 0 y = min half (nndist 0 y) := by simp [d, Ne.symm hy0]
      change d 0 y < half at hy
      rw [hdy, min_lt_iff] at hy
      rcases hy with hlt | hlt
      · exact absurd hlt (lt_irrefl _)
      · have hdist : |y| < 1 / 2 := by
          simpa [Real.dist_eq, sub_zero, half] using NNReal.coe_lt_coe.mpr hlt
        exact ⟨by linarith [(abs_lt.mp hdist).1], by linarith [(abs_lt.mp hdist).2]⟩
  refine ⟨uplus, fun _ ↦ zero_le, fun h1 h2 ↦ ⟨min _ _, lt_min h1 h2, min_le_left _ _,
    min_le_right _ _⟩, fun ε ↦ ⟨0, by simp [uplus]⟩, hu_comm, hu_mono, hu_lt,
    d, A, hd_comm, hd_tri, hd_faith, h0_mem_O, ?_⟩
  intro hopen
  obtain ⟨ε, hε, hsub⟩ := hopen 0 h0_mem_O
  let x : ℝ := min (1 / 4) ((ε : ℝ) / 2)
  have hx_pos : 0 < x := lt_min (by norm_num) (half_pos hε)
  have hx_lt_half : x < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hdx_lt : d 0 x < ε := by
    have h0x : (0 : ℝ) ≠ x := hx_pos.ne
    have hdx : d 0 x = min half (nndist 0 x) := by simp [d, h0x]
    rw [hdx]
    refine (min_le_right _ _).trans_lt ?_
    rw [← NNReal.coe_lt_coe, coe_nndist, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hx_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hε)
  obtain ⟨_, δ, hδ, hsubδ⟩ := hsub hdx_lt
  let y : ℝ := 1 + min (1 / 4) ((δ : ℝ) / 2)
  have hy_gt1 : 1 < y := lt_add_of_pos_right 1 (lt_min (by norm_num) (half_pos hδ))
  have hxy : x ≠ y := by linarith
  have hdy_lt : d x y < δ := by
    have hx0 : x ≠ 0 := hx_pos.ne'
    have hy0 : y ≠ 0 := by linarith
    have hdxy : d x y = min half (nndist 1 y) := by
      dsimp only [d]
      split_ifs with h1 h2 h3
      · exact absurd h1 hxy
      · exact absurd h2 (not_or.mpr ⟨hx0, hy0⟩)
      · rfl
      all_goals exact absurd ⟨⟨hx_pos, hx_lt_half⟩, hy_gt1⟩ h3
    rw [hdxy]
    refine (min_le_right _ _).trans_lt ?_
    rw [← NNReal.coe_lt_coe, coe_nndist, Real.dist_eq, abs_sub_comm,
      abs_of_pos (sub_pos.mpr hy_gt1)]
    dsimp only [y]
    rw [add_sub_cancel_left]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hyA : y ∈ A := hsubδ hdy_lt
  linarith [hyA.2]

end Section2Errata

section Section3Errata

/-- `Example RelHausDist1` & `Definition UrbGhdTIC` (`lines 471–485`):
(1) A diagonal-vanishing selection of complete relations on `BoundedCloseds ℝ` fails symmetry
of `d^R` without `R(B, A) = R(A, B)⁻¹`;
(2) On a 3-point metric space (`Fin 3`), `∅` is an intersection of complete relations on 2-point
sets, so setting `R({0, 1}, {0, 2}) = {(0, 0)}` and `R = ∅` on the remaining distinct 2-point
pairs gives a selection satisfying the triangle inequality everywhere while failing the literal
TI-criterion (`¬ SatisfiesTICriterion`). -/
theorem erratum_relHausDist1_asymmetric_and_empty_ti :
    (∃ (R : BoundedCloseds ℝ → BoundedCloseds ℝ → Set (ℝ × ℝ)),
      (∀ (A : BoundedCloseds ℝ), R A A = diagonalRel (A : Set ℝ)) ∧
      (∀ (A B : BoundedCloseds ℝ), IsCompleteRelation (A : Set ℝ) B (R A B)) ∧
      ∃ (A B : BoundedCloseds ℝ), upperRelDist R A B ≠ upperRelDist R B A) ∧
    (let m3 : MetricSpace (Fin 3) :=
      { dist := fun x y ↦ if x = y then 0 else 1
        dist_self := fun x ↦ by simp
        dist_comm := fun x y ↦ by by_cases h : x = y <;> simp [h, eq_comm]
        dist_triangle := fun x y z ↦ by split_ifs <;> simp_all
        eq_of_dist_eq_zero := fun {x y} h ↦ by split_ifs at h with h1 <;> simp_all }
    ∃ (R : @BoundedCloseds (Fin 3) m3.toPseudoMetricSpace →
           @BoundedCloseds (Fin 3) m3.toPseudoMetricSpace → Set (Fin 3 × Fin 3)),
      (∀ (A : @BoundedCloseds (Fin 3) m3.toPseudoMetricSpace),
        R A A = diagonalRel (A : Set (Fin 3))) ∧
      (∀ (A B : @BoundedCloseds (Fin 3) m3.toPseudoMetricSpace),
        R B A = SetRel.inv (R A B)) ∧
      (∀ (A B : @BoundedCloseds (Fin 3) m3.toPseudoMetricSpace),
        IsIntersectionComplete (A : Set (Fin 3)) B (R A B)) ∧
      (∀ (A B C : @BoundedCloseds (Fin 3) m3.toPseudoMetricSpace),
        @upperRelDist (Fin 3) m3 R A B ≤
          @upperRelDist (Fin 3) m3 R A C + @upperRelDist (Fin 3) m3 R C B) ∧
      ¬ @SatisfiesTICriterion (Fin 3) m3 R ∧
      ∃ (A B C : @BoundedCloseds (Fin 3) m3.toPseudoMetricSpace),
        ∃ a b, (a, b) ∈ R A B ∧
        ¬ ∃ a' ∈ (A : Set (Fin 3)), ∃ c₁ ∈ (C : Set (Fin 3)),
          ∃ c₂ ∈ (C : Set (Fin 3)), ∃ b' ∈ (B : Set (Fin 3)),
          (a', c₁) ∈ R A C ∧ (c₂, b') ∈ R C B ∧
          @dist (Fin 3) m3.toDist a b ≤
            @dist (Fin 3) m3.toDist a' c₁ + @dist (Fin 3) m3.toDist c₂ b' + 1) := by
  classical
  refine ⟨?_, ?_⟩
  · let U : BoundedCloseds ℝ := pairCloseds 0 1
    let V : BoundedCloseds ℝ := pairCloseds 0 2
    let R : BoundedCloseds ℝ → BoundedCloseds ℝ → Set (ℝ × ℝ) := fun A B ↦
      if A = B then diagonalRel (A : Set ℝ)
      else if A = U ∧ B = V then {(0, 0), (1, 2)}
      else if A = V ∧ B = U then {(0, 1), (2, 0)}
      else (A : Set ℝ) ×ˢ B
    have hUV : U ≠ V := fun h ↦ by
      have : (1 : ℝ) ∈ (V : Set ℝ) := h ▸ by simp [U, coe_pairCloseds]
      simp [V, coe_pairCloseds] at this
    refine ⟨R, fun A ↦ by simp [R], fun A B ↦ ?_, U, V, ?_⟩
    · dsimp only [R]
      split_ifs with h0 h1 h2
      · subst h0; exact isCompleteRelation_diagonalRel (A : Set ℝ)
      · obtain ⟨rfl, rfl⟩ := h1
        refine ⟨by rintro _ (rfl | rfl) <;> simp [U, V, coe_pairCloseds],
          ext fun x ↦ ?_, ext fun y ↦ ?_⟩
        · simp only [SetRel.mem_dom, U, coe_pairCloseds, Set.mem_insert_iff,
            Set.mem_singleton_iff, Prod.mk.injEq]
          exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1),
            fun h ↦ h.elim (fun h ↦ ⟨0, Or.inl ⟨h, rfl⟩⟩) (fun h ↦ ⟨2, Or.inr ⟨h, rfl⟩⟩)⟩
        · simp only [SetRel.mem_cod, V, coe_pairCloseds, Set.mem_insert_iff,
            Set.mem_singleton_iff, Prod.mk.injEq]
          exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun h ↦ Or.inl h.2) (fun h ↦ Or.inr h.2),
            fun h ↦ h.elim (fun h ↦ ⟨0, Or.inl ⟨rfl, h⟩⟩) (fun h ↦ ⟨1, Or.inr ⟨rfl, h⟩⟩)⟩
      · obtain ⟨rfl, rfl⟩ := h2
        refine ⟨by rintro _ (rfl | rfl) <;> simp [U, V, coe_pairCloseds],
          ext fun x ↦ ?_, ext fun y ↦ ?_⟩
        · simp only [SetRel.mem_dom, V, coe_pairCloseds, Set.mem_insert_iff,
            Set.mem_singleton_iff, Prod.mk.injEq]
          exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1),
            fun h ↦ h.elim (fun h ↦ ⟨1, Or.inl ⟨h, rfl⟩⟩) (fun h ↦ ⟨0, Or.inr ⟨h, rfl⟩⟩)⟩
        · simp only [SetRel.mem_cod, U, coe_pairCloseds, Set.mem_insert_iff,
            Set.mem_singleton_iff, Prod.mk.injEq]
          exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun h ↦ Or.inr h.2) (fun h ↦ Or.inl h.2),
            fun h ↦ h.elim (fun h ↦ ⟨2, Or.inr ⟨rfl, h⟩⟩) (fun h ↦ ⟨0, Or.inl ⟨rfl, h⟩⟩)⟩
      · exact isCompleteRelation_prod A.nonempty B.nonempty
    · have hRUV : R U V = {(0, 0), (1, 2)} := by simp [R, hUV]
      have hRVU : R V U = {(0, 1), (2, 0)} := by simp [R, hUV.symm]
      have hd1 : upperRelDist R U V = 1 := by
        rw [upperRelDist_def, hRUV]
        refine le_antisymm (csSup_le ⟨0, ⟨(0, 0), by simp, by simp⟩⟩ ?_)
          (le_csSup ⟨1, ?_⟩ ⟨(1, 2), by simp, by simp [Real.dist_eq]; norm_num⟩) <;>
          (rintro _ ⟨p, hp | hp, rfl⟩ <;> subst hp <;> simp [Real.dist_eq]; norm_num)
      have hd2 : upperRelDist R V U = 2 := by
        rw [upperRelDist_def, hRVU]
        refine le_antisymm (csSup_le ⟨1, ⟨(0, 1), by simp, by norm_num⟩⟩ ?_)
          (le_csSup ⟨2, ?_⟩ ⟨(2, 0), by simp, by norm_num⟩) <;>
          (rintro _ ⟨p, hp | hp, rfl⟩ <;> subst hp <;> norm_num)
      linarith
  · intro m3
    let _ : MetricSpace (Fin 3) := m3
    let P : BoundedCloseds (Fin 3) := pairCloseds 0 1
    let Q : BoundedCloseds (Fin 3) := pairCloseds 0 2
    let S : BoundedCloseds (Fin 3) := pairCloseds 1 2
    have hPQ : P ≠ Q := fun h ↦ by
      have : (1 : Fin 3) ∈ (Q : Set (Fin 3)) := h ▸ by simp [P, coe_pairCloseds]
      simp [Q, coe_pairCloseds] at this
    have hPS : P ≠ S := fun h ↦ by
      have : (0 : Fin 3) ∈ (S : Set (Fin 3)) := h ▸ by simp [P, coe_pairCloseds]
      simp [S, coe_pairCloseds] at this
    have hQS : Q ≠ S := fun h ↦ by
      have : (0 : Fin 3) ∈ (S : Set (Fin 3)) := h ▸ by simp [Q, coe_pairCloseds]
      simp [S, coe_pairCloseds] at this
    have h2P : HasTwoPts (P : Set (Fin 3)) :=
      ⟨0, by simp [P, coe_pairCloseds], 1, by simp [P, coe_pairCloseds], by decide⟩
    have h2Q : HasTwoPts (Q : Set (Fin 3)) :=
      ⟨0, by simp [Q, coe_pairCloseds], 2, by simp [Q, coe_pairCloseds], by decide⟩
    have h2S : HasTwoPts (S : Set (Fin 3)) :=
      ⟨1, by simp [S, coe_pairCloseds], 2, by simp [S, coe_pairCloseds], by decide⟩
    have hPQ_ic : IsIntersectionComplete (P : Set (Fin 3)) Q {(0, 0)} := by
      let S₁ : Set (Fin 3 × Fin 3) := {(0, 0), (1, 2)}
      let S₂ : Set (Fin 3 × Fin 3) := {(0, 0), (0, 2), (1, 0)}
      have hS₁ : IsCompleteRelation (P : Set (Fin 3)) Q S₁ := by
        refine ⟨by rintro _ (rfl | rfl) <;> simp [P, Q, coe_pairCloseds],
          ext fun x ↦ ?_, ext fun y ↦ ?_⟩
        · fin_cases x <;> simp [S₁, P, coe_pairCloseds, SetRel.mem_dom]
        · fin_cases y <;> simp [S₁, Q, coe_pairCloseds, SetRel.mem_cod]
      have hS₂ : IsCompleteRelation (P : Set (Fin 3)) Q S₂ := by
        refine ⟨by rintro _ (rfl | rfl | rfl) <;> simp [P, Q, coe_pairCloseds],
          ext fun x ↦ ?_, ext fun y ↦ ?_⟩
        · fin_cases x <;> simp [S₂, P, coe_pairCloseds, SetRel.mem_dom]
        · fin_cases y <;> simp [S₂, Q, coe_pairCloseds, SetRel.mem_cod]
      refine ⟨fun _ h ↦ ?_, {S₁, S₂}, ⟨S₁, Or.inl rfl⟩, ?_, ?_⟩
      · rcases h with rfl; simp [P, Q, coe_pairCloseds]
      · rintro T (rfl | rfl) <;> [exact hS₁; exact hS₂]
      · ext ⟨x, y⟩
        simp only [S₁, S₂, Set.mem_singleton_iff, Set.mem_sInter, Set.mem_insert_iff,
          forall_eq_or_imp, forall_eq, Prod.mk.injEq]
        decide +revert
    have hQP_ic : IsIntersectionComplete (Q : Set (Fin 3)) P {(0, 0)} := by
      have h := hPQ_ic.inv
      have heq : SetRel.inv ({(0, 0)} : Set (Fin 3 × Fin 3)) = {(0, 0)} := by
        ext ⟨x, y⟩; simp [SetRel.mem_inv, and_comm]
      rwa [heq] at h
    let R : BoundedCloseds (Fin 3) → BoundedCloseds (Fin 3) → Set (Fin 3 × Fin 3) := fun A B ↦
      if A = B then diagonalRel (A : Set (Fin 3))
      else if (A = P ∧ B = Q) ∨ (A = Q ∧ B = P) then {(0, 0)}
      else if HasTwoPts (A : Set (Fin 3)) ∧ HasTwoPts (B : Set (Fin 3)) then ∅
      else (A : Set (Fin 3)) ×ˢ B
    have hdiag : ∀ A : BoundedCloseds (Fin 3), R A A = diagonalRel (A : Set (Fin 3)) :=
      fun A ↦ by simp [R]
    have hle1 : ∀ U V : BoundedCloseds (Fin 3), upperRelDist R U V ≤ 1 := by
      intro U V
      by_cases hne : (R U V).Nonempty
      · rw [upperRelDist_def]
        refine csSup_le (hne.image _) ?_
        rintro _ ⟨⟨u, v⟩, _, rfl⟩
        change m3.dist u v ≤ 1
        rw [show m3.dist u v = if u = v then 0 else 1 from rfl]
        split_ifs <;> norm_num
      · rw [Set.not_nonempty_iff_eq_empty] at hne; simp [upperRelDist_def, hne]
    have hnot2_eq_singleton : ∀ U : BoundedCloseds (Fin 3), ¬ HasTwoPts (U : Set (Fin 3)) →
        ∃ u₀ : Fin 3, (U : Set (Fin 3)) = {u₀} := fun U hU ↦ by
      obtain ⟨u₀, hu₀⟩ := U.nonempty
      refine ⟨u₀, ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hu₀⟩⟩
      by_contra hne; exact hU ⟨x, hx, u₀, hu₀, hne⟩
    have htri : ∀ A B C : BoundedCloseds (Fin 3),
        upperRelDist R A B ≤ upperRelDist R A C + upperRelDist R C B := by
      intro A B C
      by_cases hAB : A = B
      · subst hAB; rw [upperRelDist_self_of_diagonal A (hdiag A)]
        exact add_nonneg (upperRelDist_nonneg R A C) (upperRelDist_nonneg R C A)
      by_cases hAC : A = C
      · subst hAC; rw [upperRelDist_self_of_diagonal A (hdiag A), zero_add]
      by_cases hCB : C = B
      · subst hCB; rw [upperRelDist_self_of_diagonal C (hdiag C), add_zero]
      by_cases h2AB : HasTwoPts (A : Set (Fin 3)) ∧ HasTwoPts (B : Set (Fin 3))
      · have h0 : upperRelDist R A B = 0 := by
          rw [upperRelDist_def]; dsimp only [R]; simp only [hAB, ↓reduceIte]
          split_ifs
          · have himg : ((fun p : Fin 3 × Fin 3 ↦ m3.dist p.1 p.2) '' {(0, 0)}) = {0} := by
              ext x; simp
            change sSup ((fun p : Fin 3 × Fin 3 ↦ m3.dist p.1 p.2) '' {(0, 0)}) = 0
            rw [himg, csSup_singleton]
          · simp
        rw [h0]; exact add_nonneg (upperRelDist_nonneg R A C) (upperRelDist_nonneg R C B)
      · rw [not_and_or] at h2AB
        rcases h2AB with hA1 | hB1
        · obtain ⟨a₀, ha₀⟩ := hnot2_eq_singleton A hA1
          have hex : ∃ c₁ ∈ (C : Set (Fin 3)), c₁ ≠ a₀ := by
            by_contra hall; push Not at hall
            exact hAC (SetLike.coe_injective (ha₀.trans (ext fun x ↦
              ⟨fun hx ↦ hall x hx, fun hx ↦ (Set.mem_singleton_iff.mp hx) ▸ by
                rw [← hall _ C.nonempty.some_mem]; exact C.nonempty.some_mem⟩).symm))
          obtain ⟨c₁, hc₁, hc1a⟩ := hex
          have hRAC : R A C = (A : Set (Fin 3)) ×ˢ C := by
            have h1 : ¬ ((A = P ∧ C = Q) ∨ (A = Q ∧ C = P)) := by
              rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> contradiction
            have h2 : ¬ (HasTwoPts (A : Set (Fin 3)) ∧ HasTwoPts (C : Set (Fin 3))) :=
              fun h ↦ hA1 h.1
            simp only [R, hAC, h1, h2, ↓reduceIte]
          have h1 : (1 : ℝ) ≤ upperRelDist R A C := by
            have hd1 : dist a₀ c₁ = 1 := by
              change m3.dist a₀ c₁ = 1
              rw [show m3.dist a₀ c₁ = if a₀ = c₁ then 0 else 1 from rfl]
              simp [hc1a.symm]
            rw [← hd1]
            exact dist_le_upperRelDist (fun _ h ↦ by rwa [hRAC] at h)
              (by rw [hRAC]; exact ⟨ha₀ ▸ rfl, hc₁⟩)
          exact (hle1 A B).trans (le_add_of_le_of_nonneg h1 (upperRelDist_nonneg R C B))
        · obtain ⟨b₀, hb₀⟩ := hnot2_eq_singleton B hB1
          have hex : ∃ c₁ ∈ (C : Set (Fin 3)), c₁ ≠ b₀ := by
            by_contra hall; push Not at hall
            exact hCB (SetLike.coe_injective ((ext fun x ↦
              ⟨fun hx ↦ hall x hx, fun hx ↦ (Set.mem_singleton_iff.mp hx) ▸ by
                rw [← hall _ C.nonempty.some_mem]; exact C.nonempty.some_mem⟩).trans hb₀.symm))
          obtain ⟨c₁, hc₁, hc1b⟩ := hex
          have hRCB : R C B = (C : Set (Fin 3)) ×ˢ B := by
            have h1 : ¬ ((C = P ∧ B = Q) ∨ (C = Q ∧ B = P)) := by
              rintro (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> contradiction
            have h2 : ¬ (HasTwoPts (C : Set (Fin 3)) ∧ HasTwoPts (B : Set (Fin 3))) :=
              fun h ↦ hB1 h.2
            simp only [R, hCB, h1, h2, ↓reduceIte]
          have h1 : (1 : ℝ) ≤ upperRelDist R C B := by
            have hd1 : dist c₁ b₀ = 1 := by
              change m3.dist c₁ b₀ = 1
              rw [show m3.dist c₁ b₀ = if c₁ = b₀ then 0 else 1 from rfl]
              simp [hc1b]
            rw [← hd1]
            exact dist_le_upperRelDist (fun _ h ↦ by rwa [hRCB] at h)
              (by rw [hRCB]; exact ⟨hc₁, hb₀ ▸ rfl⟩)
          exact (hle1 A B).trans (le_add_of_nonneg_of_le (upperRelDist_nonneg R A C) h1)
    have h00 : ((0 : Fin 3), (0 : Fin 3)) ∈ R P Q := by simp [R, hPQ]
    have hno : ¬ ∃ a' ∈ (P : Set (Fin 3)), ∃ c₁ ∈ (S : Set (Fin 3)),
        ∃ c₂ ∈ (S : Set (Fin 3)), ∃ b' ∈ (Q : Set (Fin 3)),
        (a', c₁) ∈ R P S ∧ (c₂, b') ∈ R S Q ∧
        @dist (Fin 3) m3.toDist 0 0 ≤
          @dist (Fin 3) m3.toDist a' c₁ + @dist (Fin 3) m3.toDist c₂ b' + 1 := by
      rintro ⟨a', _, c₁, _, c₂, _, b', _, hac, _, _⟩
      simp only [R, hPS, hPQ, hQS.symm, h2P, h2S, and_self, false_and, true_and, or_self,
        ↓reduceIte] at hac
      exact hac
    refine ⟨R, hdiag, fun A B ↦ ?_, fun A B ↦ ?_, htri, ?_, P, Q, S, 0, 0, h00, hno⟩
    · by_cases hAB : A = B
      · subst hAB; simp [R, inv_diagonalRel]
      · have heq1 : ((B = P ∧ A = Q) ∨ (B = Q ∧ A = P)) ↔
            ((A = P ∧ B = Q) ∨ (A = Q ∧ B = P)) := by tauto
        have heq2 : (HasTwoPts (B : Set (Fin 3)) ∧ HasTwoPts (A : Set (Fin 3))) ↔
            (HasTwoPts (A : Set (Fin 3)) ∧ HasTwoPts (B : Set (Fin 3))) := and_comm
        ext ⟨x, y⟩; dsimp only [R]
        simp only [SetRel.mem_inv, hAB, Ne.symm hAB, ↓reduceIte, heq1, heq2]
        split_ifs <;> simp [and_comm]
    · dsimp only [R]
      split_ifs with h1 h2 h3
      · subst h1; exact isIntersectionComplete_diagonalRel (A : Set (Fin 3))
      · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hPQ_ic
        · exact hQP_ic
      · exact isIntersectionComplete_empty_of_two h3.1 h3.2
      · exact (isCompleteRelation_prod A.nonempty B.nonempty).isIntersectionComplete
    · intro hTI
      obtain ⟨a', ha', c₁, hc₁, c₂, hc₂, b', hb', hac, hcb, hle⟩ :=
        hTI P Q S 0 0 h00 1 zero_lt_one
      exact hno ⟨a', ha', c₁, hc₁, c₂, hc₂, b', hb', hac, hcb, hle⟩

/-- `Remark HDRrmk2` (`lines 453–462`): on a non-compact complete metric space (`SpikePt` with
$d((0, m), (1, n)) = 1 + 1/(m + n + 2)$ and $d = 2$ within each copy),
$d_H(\{0\} \times \mathbb{N}, \{1\} \times \mathbb{N}) = 1$ while
$R_H(\{0\} \times \mathbb{N}, \{1\} \times \mathbb{N}) = \emptyset$, giving
$d^{R_H}(\{0\} \times \mathbb{N}, \{1\} \times \mathbb{N}) = 0 \neq 1$. -/
theorem erratum_hdrRmk2_noncompact_empty_rel :
    ∃ (pm : MetricSpace SpikePt)
      (A B : @BoundedCloseds SpikePt pm.toPseudoMetricSpace),
      @hausdorffDist SpikePt pm.toPseudoMetricSpace A B = 1 ∧
      @hausdorffRel SpikePt pm A B = ∅ ∧
      @upperRelDist SpikePt pm (fun U V ↦ @hausdorffRel SpikePt pm U V) A B = 0 := by
  let pm : MetricSpace SpikePt :=
    { dist := spikeDist
      dist_self := spikeDist_self
      dist_comm := spikeDist_comm
      dist_triangle := spikeDist_triangle
      eq_of_dist_eq_zero := eq_of_spikeDist_eq_zero }
  let _ : MetricSpace SpikePt := pm
  have hdist_eq : ∀ u v : SpikePt, dist u v = spikeDist u v := fun _ _ ↦ rfl
  have hdisc : DiscreteTopology SpikePt := discreteTopology_iff_isOpen_singleton.mpr fun m ↦ by
    rw [Metric.isOpen_iff]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨1 / 2, by norm_num, fun y hy ↦ ?_⟩
    rw [Metric.mem_ball] at hy
    by_contra hne
    have hge1 := one_le_spikeDist_of_ne hne
    rw [← hdist_eq] at hge1
    linarith
  have hbdd : Bornology.IsBounded (Set.univ : Set SpikePt) := by
    rw [Metric.isBounded_iff]
    exact ⟨2, fun x _ y _ ↦ spikeDist_le_two x y⟩
  let A : BoundedCloseds SpikePt :=
    ⟨{x : SpikePt | x.side = false}, isClosed_discrete _, hbdd.subset (Set.subset_univ _),
      ⟨⟨false, 0⟩, rfl⟩⟩
  let B : BoundedCloseds SpikePt :=
    ⟨{x : SpikePt | x.side = true}, isClosed_discrete _, hbdd.subset (Set.subset_univ _),
      ⟨⟨true, 0⟩, rfl⟩⟩
  have hdist_cross : ∀ (m n : ℕ),
      dist (⟨false, m⟩ : SpikePt) ⟨true, n⟩ = 1 + ((m : ℝ) + (n : ℝ) + 2)⁻¹ := by
    intro m n
    have hne : (⟨false, m⟩ : SpikePt) ≠ ⟨true, n⟩ := by intro h; cases h
    rw [hdist_eq]
    simp [spikeDist, hne]
  have hinfA : ∀ m : ℕ, infDist (⟨false, m⟩ : SpikePt) (B : Set SpikePt) = 1 := by
    intro m
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      have hNB : (⟨true, N⟩ : SpikePt) ∈ (B : Set SpikePt) := rfl
      have hle := infDist_le_dist_of_mem (x := (⟨false, m⟩ : SpikePt)) (y := ⟨true, N⟩) hNB
      rw [hdist_cross] at hle
      have hinv : ((m : ℝ) + (N : ℝ) + 2)⁻¹ ≤ ε := by
        rw [← one_div, div_le_iff₀ (by positivity)]
        have h1 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
        nlinarith [show (0 : ℝ) ≤ m by positivity]
      linarith
    · rw [le_infDist B.nonempty]
      rintro ⟨s, n⟩ hs
      change s = true at hs
      subst hs
      rw [hdist_cross]
      have : (0 : ℝ) < ((m : ℝ) + (n : ℝ) + 2)⁻¹ := by positivity
      linarith
  have hinfB : ∀ n : ℕ, infDist (⟨true, n⟩ : SpikePt) (A : Set SpikePt) = 1 := by
    intro n
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      have hNA : (⟨false, N⟩ : SpikePt) ∈ (A : Set SpikePt) := rfl
      have hle := infDist_le_dist_of_mem (x := (⟨true, n⟩ : SpikePt)) (y := ⟨false, N⟩) hNA
      rw [dist_comm, hdist_cross] at hle
      have hinv : ((N : ℝ) + (n : ℝ) + 2)⁻¹ ≤ ε := by
        rw [← one_div, div_le_iff₀ (by positivity)]
        have h1 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
        nlinarith [show (0 : ℝ) ≤ n by positivity]
      linarith
    · rw [le_infDist A.nonempty]
      rintro ⟨s, m⟩ hs
      change s = false at hs
      subst hs
      rw [dist_comm, hdist_cross]
      have : (0 : ℝ) < ((m : ℝ) + (n : ℝ) + 2)⁻¹ := by positivity
      linarith
  have hdH : hausdorffDist (A : Set SpikePt) B = 1 := by
    rw [hausdorffDist_eq_max_iSup_infDist A.nonempty A.isBounded B.nonempty B.isBounded]
    have hA_sup : (⨆ a : A, infDist (a : SpikePt) (B : Set SpikePt)) = 1 := by
      have : Nonempty A := A.nonempty.to_subtype
      refine le_antisymm (ciSup_le fun ⟨⟨s, m⟩, hs⟩ ↦ ?_) ?_
      · change s = false at hs
        subst hs
        exact (hinfA m).le
      · exact (hinfA 0).ge.trans (le_ciSup
          (f := fun a : A ↦ infDist (a : SpikePt) (B : Set SpikePt))
          ⟨1, by
            rintro _ ⟨⟨⟨s, m⟩, hs⟩, rfl⟩
            change s = false at hs
            subst hs
            exact (hinfA m).le⟩ ⟨⟨false, 0⟩, rfl⟩)
    have hB_sup : (⨆ b : B, infDist (b : SpikePt) (A : Set SpikePt)) = 1 := by
      have : Nonempty B := B.nonempty.to_subtype
      refine le_antisymm (ciSup_le fun ⟨⟨s, n⟩, hs⟩ ↦ ?_) ?_
      · change s = true at hs
        subst hs
        exact (hinfB n).le
      · exact (hinfB 0).ge.trans (le_ciSup
          (f := fun b : B ↦ infDist (b : SpikePt) (A : Set SpikePt))
          ⟨1, by
            rintro _ ⟨⟨⟨s, n⟩, hs⟩, rfl⟩
            change s = true at hs
            subst hs
            exact (hinfB n).le⟩ ⟨⟨true, 0⟩, rfl⟩)
    rw [← max_self (1 : ℝ)]
    congr 1
  have hrel : hausdorffRel SpikePt A B = ∅ := by
    ext ⟨⟨sa, m⟩, ⟨sb, n⟩⟩
    simp only [mem_hausdorffRel, Set.mem_empty_iff_false, iff_false, not_and]
    intro ha hb hle
    change sa = false at ha
    change sb = true at hb
    subst ha hb
    rw [hdist_cross] at hle
    have : (0 : ℝ) < ((m : ℝ) + (n : ℝ) + 2)⁻¹ := by positivity
    linarith [hdH]
  refine ⟨pm, A, B, hdH, hrel, ?_⟩
  simp [upperRelDist_def, hrel]

/-- `Example RelHausDist2` `Claim` (`lines 471–477`): without downward-directedness of
$\mathcal{R}$, each $d^R$ ($R \in \mathcal{R}$) can satisfy the triangle inequality while
$d^{\mathcal{R}} = \inf_{R \in \mathcal{R}} d^R$ violates it. -/
theorem erratum_relHausDist2_claim_requires_directedness :
    ∃ (ℛ : Set (BoundedCloseds ℝ → BoundedCloseds ℝ → Set (ℝ × ℝ))),
      ℛ.Nonempty ∧
      (∀ R ∈ ℛ, ∀ (U : BoundedCloseds ℝ), R U U = diagonalRel (U : Set ℝ)) ∧
      (∀ R ∈ ℛ, ∀ (U V : BoundedCloseds ℝ), R V U = SetRel.inv (R U V)) ∧
      (∀ R ∈ ℛ, ∀ (U V : BoundedCloseds ℝ), IsIntersectionComplete (U : Set ℝ) V (R U V)) ∧
      (∀ R ∈ ℛ, ∀ (U V W : BoundedCloseds ℝ),
        upperRelDist R U V ≤ upperRelDist R U W + upperRelDist R W V) ∧
      ∃ (A B C : BoundedCloseds ℝ),
        collectiveUpperRelDist ℛ A C + collectiveUpperRelDist ℛ C B <
          collectiveUpperRelDist ℛ A B := by
  classical
  let A : BoundedCloseds ℝ := pairCloseds 0 1
  let C : BoundedCloseds ℝ := pairCloseds 0 2
  let B : BoundedCloseds ℝ := pairCloseds 2 4
  have hAC : A ≠ C := fun h ↦ by
    have : (2 : ℝ) ∈ (A : Set ℝ) := h ▸ by simp [C, coe_pairCloseds]
    simp [A, coe_pairCloseds] at this
  have hCB : C ≠ B := fun h ↦ by
    have : (0 : ℝ) ∈ (B : Set ℝ) := h ▸ by simp [C, coe_pairCloseds]
    simp [B, coe_pairCloseds] at this
  have hAB : A ≠ B := fun h ↦ by
    have : (2 : ℝ) ∈ (A : Set ℝ) := h ▸ by simp [B, coe_pairCloseds]
    simp [A, coe_pairCloseds] at this
  have h0A : (0 : ℝ) ∈ (A : Set ℝ) := by simp [A, coe_pairCloseds]
  have h1A : (1 : ℝ) ∈ (A : Set ℝ) := by simp [A, coe_pairCloseds]
  have h0C : (0 : ℝ) ∈ (C : Set ℝ) := by simp [C, coe_pairCloseds]
  have h2C : (2 : ℝ) ∈ (C : Set ℝ) := by simp [C, coe_pairCloseds]
  have h2B : (2 : ℝ) ∈ (B : Set ℝ) := by simp [B, coe_pairCloseds]
  have h4B : (4 : ℝ) ∈ (B : Set ℝ) := by simp [B, coe_pairCloseds]
  let R₁ := symmPairRel A C ((A : Set ℝ) ×ˢ {0})
  let R₂ := symmPairRel C B ({2} ×ˢ (B : Set ℝ))
  have hS₁_sub : (A : Set ℝ) ×ˢ {0} ⊆ (A : Set ℝ) ×ˢ C :=
    fun ⟨_, _⟩ ⟨hx, hy⟩ ↦ ⟨hx, hy ▸ h0C⟩
  have hS₂_sub : {2} ×ˢ (B : Set ℝ) ⊆ (C : Set ℝ) ×ˢ B :=
    fun ⟨_, _⟩ ⟨hx, hy⟩ ↦ ⟨hx ▸ h2C, hy⟩
  have hR₁_ne := symmPairRel_ne A C (S := (A : Set ℝ) ×ˢ {0}) ⟨(0, 0), h0A, rfl⟩
  have hR₂_ne := symmPairRel_ne C B (S := {2} ×ˢ (B : Set ℝ)) ⟨(2, 2), rfl, h2B⟩
  have hR₁_sub : ∀ U V, R₁ U V ⊆ (U : Set ℝ) ×ˢ V := symmPairRel_sub hS₁_sub
  have hR₂_sub : ∀ U V, R₂ U V ⊆ (U : Set ℝ) ×ˢ V := symmPairRel_sub hS₂_sub
  have hR₁_other : ∀ {U V : BoundedCloseds ℝ}, U ≠ V → ¬ (U = A ∧ V = C) →
      ¬ (U = C ∧ V = A) → R₁ U V = (U : Set ℝ) ×ˢ V := fun h1 h2 h3 ↦ by
    simp only [R₁, symmPairRel, h1, h2, h3, ↓reduceIte]
  have hR₂_other : ∀ {U V : BoundedCloseds ℝ}, U ≠ V → ¬ (U = C ∧ V = B) →
      ¬ (U = B ∧ V = C) → R₂ U V = (U : Set ℝ) ×ˢ V := fun h1 h2 h3 ↦ by
    simp only [R₂, symmPairRel, h1, h2, h3, ↓reduceIte]
  have hR₁AC : R₁ A C = (A : Set ℝ) ×ˢ {0} := by
    simp only [R₁, symmPairRel, hAC, ↓reduceIte, and_self]
  have hR₁CA : R₁ C A = SetRel.inv ((A : Set ℝ) ×ˢ {0}) := by
    simp only [R₁, symmPairRel, hAC.symm, false_and, ↓reduceIte, and_self]
  have hR₂CB : R₂ C B = {2} ×ˢ (B : Set ℝ) := by
    simp only [R₂, symmPairRel, hCB, ↓reduceIte, and_self]
  have hR₂BC : R₂ B C = SetRel.inv ({2} ×ˢ (B : Set ℝ)) := by
    simp only [R₂, symmPairRel, hCB.symm, false_and, ↓reduceIte, and_self]
  have hR₁_tri : ∀ U V W, upperRelDist R₁ U V ≤ upperRelDist R₁ U W + upperRelDist R₁ W V := by
    intro U V W
    by_cases hUV : U = V
    · subst hUV; rw [upperRelDist_self_of_diagonal U (symmPairRel_diag _ _ _ U)]
      exact add_nonneg (upperRelDist_nonneg R₁ U W) (upperRelDist_nonneg R₁ W U)
    by_cases hUW : U = W
    · subst hUW; rw [upperRelDist_self_of_diagonal U (symmPairRel_diag _ _ _ U), zero_add]
    by_cases hWV : W = V
    · subst hWV; rw [upperRelDist_self_of_diagonal W (symmPairRel_diag _ _ _ W), add_zero]
    rw [upperRelDist_def]
    refine csSup_le ((hR₁_ne U V).image _) ?_
    rintro _ ⟨⟨u, v⟩, huv, rfl⟩
    have hu : u ∈ (U : Set ℝ) := (hR₁_sub U V huv).1
    have hv : v ∈ (V : Set ℝ) := (hR₁_sub U V huv).2
    by_cases hAC1 : U = A ∧ W = C
    · obtain ⟨rfl, rfl⟩ := hAC1
      have hu0 : (u, 0) ∈ R₁ A C := by rw [hR₁AC]; exact ⟨hu, rfl⟩
      have h0v : (0, v) ∈ R₁ C V := by
        rw [hR₁_other hWV (by rintro ⟨h, _⟩; exact hAC h.symm)
          (by rintro ⟨_, h⟩; exact hUV h.symm)]
        exact ⟨h0C, hv⟩
      exact (dist_triangle u 0 v).trans (add_le_add
        (dist_le_upperRelDist (hR₁_sub A C) hu0) (dist_le_upperRelDist (hR₁_sub C V) h0v))
    by_cases hCA1 : U = C ∧ W = A
    · obtain ⟨rfl, rfl⟩ := hCA1
      have h01 : ((0 : ℝ), (1 : ℝ)) ∈ R₁ C A := by
        rw [hR₁CA, SetRel.mem_inv]; exact ⟨h1A, rfl⟩
      have hd1 : (1 : ℝ) ≤ upperRelDist R₁ C A :=
        (by rw [Real.dist_eq]; norm_num : (1 : ℝ) ≤ dist (0 : ℝ) 1).trans
          (dist_le_upperRelDist (hR₁_sub C A) h01)
      rcases (by simpa [C, coe_pairCloseds] using hu : u = 0 ∨ u = 2) with rfl | rfl
      · have h0v : (0, v) ∈ R₁ A V := by
          rw [hR₁_other hWV (by rintro ⟨_, h⟩; exact hUV h.symm) (by rintro ⟨h, _⟩; exact hAC h)]
          exact ⟨h0A, hv⟩
        exact (dist_le_upperRelDist (hR₁_sub A V) h0v).trans
          (le_add_of_nonneg_left (upperRelDist_nonneg R₁ C A))
      · have h1v : (1, v) ∈ R₁ A V := by
          rw [hR₁_other hWV (by rintro ⟨_, h⟩; exact hUV h.symm) (by rintro ⟨h, _⟩; exact hAC h)]
          exact ⟨h1A, hv⟩
        exact (dist_triangle 2 1 v).trans (add_le_add
          ((by rw [Real.dist_eq]; norm_num : dist (2 : ℝ) 1 ≤ 1).trans hd1)
          (dist_le_upperRelDist (hR₁_sub A V) h1v))
    by_cases hAC2 : W = A ∧ V = C
    · obtain ⟨rfl, rfl⟩ := hAC2
      have hd1 : (1 : ℝ) ≤ upperRelDist R₁ A C :=
        (by rw [Real.dist_eq]; norm_num : (1 : ℝ) ≤ dist (1 : ℝ) 0).trans
          (dist_le_upperRelDist (hR₁_sub A C) (by rw [hR₁AC]; exact ⟨h1A, rfl⟩))
      rcases (by simpa [C, coe_pairCloseds] using hv : v = 0 ∨ v = 2) with rfl | rfl
      · have hu0 : (u, 0) ∈ R₁ U A := by
          rw [hR₁_other hUW (by rintro ⟨_, h⟩; exact hAC h) (by rintro ⟨h, _⟩; exact hUV h)]
          exact ⟨hu, h0A⟩
        exact (dist_le_upperRelDist (hR₁_sub U A) hu0).trans
          (le_add_of_nonneg_right (upperRelDist_nonneg R₁ A C))
      · have hu1 : (u, 1) ∈ R₁ U A := by
          rw [hR₁_other hUW (by rintro ⟨_, h⟩; exact hAC h) (by rintro ⟨h, _⟩; exact hUV h)]
          exact ⟨hu, h1A⟩
        exact (dist_triangle u 1 2).trans (add_le_add
          (dist_le_upperRelDist (hR₁_sub U A) hu1)
          ((by rw [Real.dist_eq]; norm_num : dist (1 : ℝ) 2 ≤ 1).trans hd1))
    by_cases hCA2 : W = C ∧ V = A
    · obtain ⟨rfl, rfl⟩ := hCA2
      have hu0 : (u, 0) ∈ R₁ U C := by
        rw [hR₁_other hUW (by rintro ⟨h, _⟩; exact hUV h) (by rintro ⟨_, h⟩; exact hAC h.symm)]
        exact ⟨hu, h0C⟩
      have h0v : ((0 : ℝ), v) ∈ R₁ C A := by
        rw [hR₁CA, SetRel.mem_inv]; exact ⟨hv, rfl⟩
      exact (dist_triangle u 0 v).trans (add_le_add
        (dist_le_upperRelDist (hR₁_sub U C) hu0) (dist_le_upperRelDist (hR₁_sub C A) h0v))
    · obtain ⟨w, hw⟩ := W.nonempty
      exact (dist_triangle u w v).trans (add_le_add
        (dist_le_upperRelDist (hR₁_sub U W) (by rw [hR₁_other hUW hAC1 hCA1]; exact ⟨hu, hw⟩))
        (dist_le_upperRelDist (hR₁_sub W V) (by rw [hR₁_other hWV hAC2 hCA2]; exact ⟨hw, hv⟩)))
  have hR₂_tri : ∀ U V W, upperRelDist R₂ U V ≤ upperRelDist R₂ U W + upperRelDist R₂ W V := by
    intro U V W
    by_cases hUV : U = V
    · subst hUV; rw [upperRelDist_self_of_diagonal U (symmPairRel_diag _ _ _ U)]
      exact add_nonneg (upperRelDist_nonneg R₂ U W) (upperRelDist_nonneg R₂ W U)
    by_cases hUW : U = W
    · subst hUW; rw [upperRelDist_self_of_diagonal U (symmPairRel_diag _ _ _ U), zero_add]
    by_cases hWV : W = V
    · subst hWV; rw [upperRelDist_self_of_diagonal W (symmPairRel_diag _ _ _ W), add_zero]
    rw [upperRelDist_def]
    refine csSup_le ((hR₂_ne U V).image _) ?_
    rintro _ ⟨⟨u, v⟩, huv, rfl⟩
    have hu : u ∈ (U : Set ℝ) := (hR₂_sub U V huv).1
    have hv : v ∈ (V : Set ℝ) := (hR₂_sub U V huv).2
    by_cases hCB1 : U = C ∧ W = B
    · obtain ⟨rfl, rfl⟩ := hCB1
      have hd2 : (2 : ℝ) ≤ upperRelDist R₂ C B :=
        (by rw [Real.dist_eq]; norm_num : (2 : ℝ) ≤ dist (2 : ℝ) 4).trans
          (dist_le_upperRelDist (hR₂_sub C B) (by rw [hR₂CB]; exact ⟨rfl, h4B⟩))
      have h2v : (2, v) ∈ R₂ B V := by
        rw [hR₂_other hWV (by rintro ⟨h, _⟩; exact hCB h.symm)
          (by rintro ⟨_, h⟩; exact hUV h.symm)]
        exact ⟨h2B, hv⟩
      rcases (by simpa [C, coe_pairCloseds] using hu : u = 0 ∨ u = 2) with rfl | rfl
      · exact (dist_triangle 0 2 v).trans (add_le_add
          ((by rw [Real.dist_eq]; norm_num : dist (0 : ℝ) 2 ≤ 2).trans hd2)
          (dist_le_upperRelDist (hR₂_sub B V) h2v))
      · exact (dist_le_upperRelDist (hR₂_sub B V) h2v).trans
          (le_add_of_nonneg_left (upperRelDist_nonneg R₂ C B))
    by_cases hBC1 : U = B ∧ W = C
    · obtain ⟨rfl, rfl⟩ := hBC1
      have h2v : (2, v) ∈ R₂ C V := by
        rw [hR₂_other hWV (by rintro ⟨_, h⟩; exact hUV h.symm) (by rintro ⟨h, _⟩; exact hCB h)]
        exact ⟨h2C, hv⟩
      have hu2 : (u, (2 : ℝ)) ∈ R₂ B C := by
        rw [hR₂BC, SetRel.mem_inv]; exact ⟨rfl, hu⟩
      exact (dist_triangle u 2 v).trans (add_le_add
        (dist_le_upperRelDist (hR₂_sub B C) hu2) (dist_le_upperRelDist (hR₂_sub C V) h2v))
    by_cases hCB2 : W = C ∧ V = B
    · obtain ⟨rfl, rfl⟩ := hCB2
      have hd2 : (2 : ℝ) ≤ upperRelDist R₂ C B :=
        (by rw [Real.dist_eq]; norm_num : (2 : ℝ) ≤ dist (2 : ℝ) 4).trans
          (dist_le_upperRelDist (hR₂_sub C B) (by rw [hR₂CB]; exact ⟨rfl, h4B⟩))
      have hu2 : (u, 2) ∈ R₂ U C := by
        rw [hR₂_other hUW (by rintro ⟨_, h⟩; exact hCB h) (by rintro ⟨h, _⟩; exact hUV h)]
        exact ⟨hu, h2C⟩
      rcases (by simpa [B, coe_pairCloseds] using hv : v = 2 ∨ v = 4) with rfl | rfl
      · exact (dist_le_upperRelDist (hR₂_sub U C) hu2).trans
          (le_add_of_nonneg_right (upperRelDist_nonneg R₂ C B))
      · exact (dist_triangle u 2 4).trans (add_le_add
          (dist_le_upperRelDist (hR₂_sub U C) hu2)
          ((by rw [Real.dist_eq]; norm_num : dist (2 : ℝ) 4 ≤ 2).trans hd2))
    by_cases hBC2 : W = B ∧ V = C
    · obtain ⟨rfl, rfl⟩ := hBC2
      have h42 : ((4 : ℝ), (2 : ℝ)) ∈ R₂ B C := by
        rw [hR₂BC, SetRel.mem_inv]; exact ⟨rfl, h4B⟩
      have hd2 : (2 : ℝ) ≤ upperRelDist R₂ B C :=
        (by rw [Real.dist_eq]; norm_num : (2 : ℝ) ≤ dist (4 : ℝ) 2).trans
          (dist_le_upperRelDist (hR₂_sub B C) h42)
      have hu2 : (u, 2) ∈ R₂ U B := by
        rw [hR₂_other hUW (by rintro ⟨h, _⟩; exact hUV h) (by rintro ⟨_, h⟩; exact hCB h.symm)]
        exact ⟨hu, h2B⟩
      rcases (by simpa [C, coe_pairCloseds] using hv : v = 0 ∨ v = 2) with rfl | rfl
      · exact (dist_triangle u 2 0).trans (add_le_add
          (dist_le_upperRelDist (hR₂_sub U B) hu2)
          ((by rw [Real.dist_eq]; norm_num : dist (2 : ℝ) 0 ≤ 2).trans hd2))
      · exact (dist_le_upperRelDist (hR₂_sub U B) hu2).trans
          (le_add_of_nonneg_right (upperRelDist_nonneg R₂ B C))
    · obtain ⟨w, hw⟩ := W.nonempty
      exact (dist_triangle u w v).trans (add_le_add
        (dist_le_upperRelDist (hR₂_sub U W) (by rw [hR₂_other hUW hCB1 hBC1]; exact ⟨hu, hw⟩))
        (dist_le_upperRelDist (hR₂_sub W V) (by rw [hR₂_other hWV hCB2 hBC2]; exact ⟨hw, hv⟩)))
  let ℛ : Set (BoundedCloseds ℝ → BoundedCloseds ℝ → Set (ℝ × ℝ)) := {R₁, R₂}
  have hR₁_mem : R₁ ∈ ℛ := Or.inl rfl
  have hR₂_mem : R₂ ∈ ℛ := Or.inr rfl
  have h2A_two : HasTwoPts (A : Set ℝ) := ⟨0, h0A, 1, h1A, by norm_num⟩
  have h2B_two : HasTwoPts (B : Set ℝ) := ⟨2, h2B, 4, h4B, by norm_num⟩
  refine ⟨ℛ, ⟨R₁, hR₁_mem⟩,
    fun R hR ↦ hR.elim (fun h ↦ h ▸ symmPairRel_diag _ _ _) (fun h ↦ h ▸ symmPairRel_diag _ _ _),
    fun R hR ↦ hR.elim (fun h ↦ h ▸ symmPairRel_inv hAC _) (fun h ↦ h ▸ symmPairRel_inv hCB _),
    fun R hR ↦ hR.elim
      (fun h ↦ h ▸ symmPairRel_ic (isIntersectionComplete_singleton_right h2A_two h0C))
      (fun h ↦ h ▸ symmPairRel_ic (isIntersectionComplete_singleton_left h2C h2B_two)),
    fun R hR ↦ hR.elim (fun h ↦ h ▸ hR₁_tri) (fun h ↦ h ▸ hR₂_tri), A, B, C, ?_⟩
  · have hd_AC : upperRelDist R₁ A C ≤ 1 := by
      rw [upperRelDist_def, hR₁AC]
      refine csSup_le ⟨0, ⟨(0, 0), ⟨h0A, rfl⟩, by simp⟩⟩ ?_
      rintro _ ⟨⟨x, y⟩, ⟨hx, rfl⟩, rfl⟩
      simp only [A, coe_pairCloseds, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> dsimp only <;> rw [Real.dist_eq] <;> norm_num
    have hd_CB : upperRelDist R₂ C B ≤ 2 := by
      rw [upperRelDist_def, hR₂CB]
      refine csSup_le ⟨0, ⟨(2, 2), ⟨rfl, h2B⟩, by simp⟩⟩ ?_
      rintro _ ⟨⟨x, y⟩, ⟨rfl, hy⟩, rfl⟩
      simp only [B, coe_pairCloseds, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl <;> dsimp only <;> rw [Real.dist_eq] <;> norm_num
    have hcur_AC : collectiveUpperRelDist ℛ A C ≤ 1 := by
      rw [collectiveUpperRelDist_def]
      have hb : BddBelow ((fun R ↦ upperRelDist R A C) '' ℛ) :=
        ⟨0, by rintro _ ⟨S, _, rfl⟩; exact upperRelDist_nonneg S A C⟩
      exact (csInf_le hb ⟨R₁, hR₁_mem, rfl⟩).trans hd_AC
    have hcur_CB : collectiveUpperRelDist ℛ C B ≤ 2 := by
      rw [collectiveUpperRelDist_def]
      have hb : BddBelow ((fun R ↦ upperRelDist R C B) '' ℛ) :=
        ⟨0, by rintro _ ⟨S, _, rfl⟩; exact upperRelDist_nonneg S C B⟩
      exact (csInf_le hb ⟨R₂, hR₂_mem, rfl⟩).trans hd_CB
    have hcur_AB : 4 ≤ collectiveUpperRelDist ℛ A B := by
      rw [collectiveUpperRelDist_def]
      refine le_csInf ⟨upperRelDist R₁ A B, R₁, hR₁_mem, rfl⟩ ?_
      rintro _ ⟨R, rfl | rfl, rfl⟩
      · have hR₁AB := hR₁_other hAB (by rintro ⟨_, h⟩; exact hCB h.symm)
          (by rintro ⟨h, _⟩; exact hAC h)
        exact (by rw [Real.dist_eq]; norm_num : (4 : ℝ) ≤ dist (0 : ℝ) 4).trans
          (dist_le_upperRelDist (hR₁_sub A B) (by rw [hR₁AB]; exact ⟨h0A, h4B⟩))
      · have hR₂AB := hR₂_other hAB (by rintro ⟨h, _⟩; exact hAC h) (by rintro ⟨h, _⟩; exact hAB h)
        exact (by rw [Real.dist_eq]; norm_num : (4 : ℝ) ≤ dist (0 : ℝ) 4).trans
          (dist_le_upperRelDist (hR₂_sub A B) (by rw [hR₂AB]; exact ⟨h0A, h4B⟩))
    linarith

/-- `Example RelHausDist3` (`lines 522–529`): $d_S$ is a pseudometric rather than a semimetric
(witnessed by $[0, 1] \neq [0, 2]$ having equal active projections $\{0\}$) and fails symmetry
unless $S(B, A) = S(A, B)^{-1}$. -/
theorem erratum_relHausDist3_not_faithful_or_symmetric :
    (∃ (S : BoundedCloseds ℝ → BoundedCloseds ℝ → Set (ℝ × ℝ)),
      (∀ (A B : BoundedCloseds ℝ), S A B ⊆ (A : Set ℝ) ×ˢ B) ∧
      (∀ (A : BoundedCloseds ℝ), SetRel.inv (S A A) = S A A) ∧
      (∀ (A B : BoundedCloseds ℝ), (S A B).Nonempty) ∧
      (∀ (A B : BoundedCloseds ℝ), S B A = SetRel.inv (S A B)) ∧
      ∃ (A B : BoundedCloseds ℝ), A ≠ B ∧ lowerRelDist S A B = 0) ∧
    (∃ (S : BoundedCloseds ℝ → BoundedCloseds ℝ → Set (ℝ × ℝ)),
      (∀ (A B : BoundedCloseds ℝ), S A B ⊆ (A : Set ℝ) ×ˢ B) ∧
      (∀ (A : BoundedCloseds ℝ), SetRel.inv (S A A) = S A A) ∧
      (∀ (A B : BoundedCloseds ℝ), (S A B).Nonempty) ∧
      ∃ (A B : BoundedCloseds ℝ), lowerRelDist S A B ≠ lowerRelDist S B A) := by
  let A : BoundedCloseds ℝ :=
    ⟨Set.Icc 0 1, isClosed_Icc, isBounded_Icc 0 1, ⟨0, by norm_num⟩⟩
  let B : BoundedCloseds ℝ :=
    ⟨Set.Icc 0 2, isClosed_Icc, isBounded_Icc 0 2, ⟨0, by norm_num⟩⟩
  have hAB : A ≠ B := fun h ↦ by
    have : (2 : ℝ) ∈ (A : Set ℝ) := h ▸ by change (2 : ℝ) ∈ Set.Icc 0 2; norm_num
    change (2 : ℝ) ∈ Set.Icc 0 1 at this
    linarith [this.2]
  refine ⟨?_, ?_⟩
  · let S : BoundedCloseds ℝ → BoundedCloseds ℝ → Set (ℝ × ℝ) :=
      fun U V ↦ {sInf (U : Set ℝ)} ×ˢ {sInf (V : Set ℝ)}
    have hmem : ∀ U : BoundedCloseds ℝ, sInf (U : Set ℝ) ∈ (U : Set ℝ) := fun U ↦
      U.isClosed.csInf_mem U.nonempty U.isBounded.bddBelow
    have hinv : ∀ U V : BoundedCloseds ℝ, S V U = SetRel.inv (S U V) := fun U V ↦ by
      ext ⟨x, y⟩; simp [S, SetRel.mem_inv, and_comm]
    refine ⟨S, fun U V ⟨a, b⟩ ⟨ha, hb⟩ ↦ ⟨ha ▸ hmem U, hb ▸ hmem V⟩,
      fun U ↦ (hinv U U).symm, fun U V ↦ ⟨(sInf U, sInf V), rfl, rfl⟩, hinv, A, B, hAB, ?_⟩
    rw [lowerRelDist_def]
    have hAinf : sInf (A : Set ℝ) = 0 := csInf_Icc (zero_le_one' ℝ)
    have hBinf : sInf (B : Set ℝ) = 0 := csInf_Icc (by norm_num : (0 : ℝ) ≤ 2)
    have hdom : SetRel.dom (S A B) = {0} := by ext x; simp [S, SetRel.mem_dom, hAinf]
    have hcod : SetRel.cod (S A B) = {0} := by ext x; simp [S, SetRel.mem_cod, hBinf]
    rw [hdom, hcod, hausdorffDist_self_zero]
  · classical
    let S' : BoundedCloseds ℝ → BoundedCloseds ℝ → Set (ℝ × ℝ) := fun U V ↦
      if U = A ∧ V = B then {(0, 0)}
      else if U = B ∧ V = A then {(2, 0)}
      else (U : Set ℝ) ×ˢ V
    refine ⟨S', fun U V ↦ ?_, fun U ↦ ?_, fun U V ↦ ?_, A, B, ?_⟩
    · dsimp only [S']
      split_ifs with h1 h2
      · obtain ⟨rfl, rfl⟩ := h1
        rintro ⟨x, y⟩ hxy
        simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hxy
        obtain ⟨rfl, rfl⟩ := hxy
        exact ⟨by change (0 : ℝ) ∈ Set.Icc 0 1; norm_num,
          by change (0 : ℝ) ∈ Set.Icc 0 2; norm_num⟩
      · obtain ⟨rfl, rfl⟩ := h2
        rintro ⟨x, y⟩ hxy
        simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hxy
        obtain ⟨rfl, rfl⟩ := hxy
        exact ⟨by change (2 : ℝ) ∈ Set.Icc 0 2; norm_num,
          by change (0 : ℝ) ∈ Set.Icc 0 1; norm_num⟩
      · exact Subset.rfl
    · have hS'UU : S' U U = (U : Set ℝ) ×ˢ U := by
        have h1 : ¬ (U = A ∧ U = B) := fun ⟨hA, hB⟩ ↦ hAB (hA.symm.trans hB)
        have h2 : ¬ (U = B ∧ U = A) := fun ⟨hB, hA⟩ ↦ hAB (hA.symm.trans hB)
        simp only [S', h1, h2, ↓reduceIte]
      rw [hS'UU]; ext ⟨x, y⟩; simp [SetRel.mem_inv, and_comm]
    · dsimp only [S']
      split_ifs
      · exact ⟨(0, 0), rfl⟩
      · exact ⟨(2, 0), rfl⟩
      · exact ⟨(U.nonempty.some, V.nonempty.some), U.nonempty.some_mem, V.nonempty.some_mem⟩
    · have hS1 : S' A B = {(0, 0)} := by simp [S']
      have hS2 : S' B A = {(2, 0)} := by simp [S', hAB.symm]
      have hd1 : lowerRelDist S' A B = 0 := by
        rw [lowerRelDist_def, hS1]
        have hdom : SetRel.dom ({(0, 0)} : Set (ℝ × ℝ)) = {0} := by ext x; simp [SetRel.mem_dom]
        have hcod : SetRel.cod ({(0, 0)} : Set (ℝ × ℝ)) = {0} := by ext x; simp [SetRel.mem_cod]
        rw [hdom, hcod, hausdorffDist_self_zero]
      have hd2 : lowerRelDist S' B A = 2 := by
        rw [lowerRelDist_def, hS2]
        have hdom : SetRel.dom ({(2, 0)} : Set (ℝ × ℝ)) = {2} := by ext x; simp [SetRel.mem_dom]
        have hcod : SetRel.cod ({(2, 0)} : Set (ℝ × ℝ)) = {0} := by ext x; simp [SetRel.mem_cod]
        rw [hdom, hcod, hausdorffDist_singleton, Real.dist_eq]
        norm_num
      linarith

end Section3Errata

section Section32Errata

/-- `Example AvgHausDist` (`lines 534–543`): with pair-dependent weight $\rho_{fg} =
\chi_{q(f) \cup q(g)} \rho$, $\rho \equiv 1$, $p = 1$, and Lebesgue measure on $\mathbb{R}$,
$d_{1,\nu}(\{0\}, \{0, 1/2, 1\}) = 0$ (failing faithfulness) and
$d_{1,\nu}(\{0\}, [0, 1]) = 1/2 > 0 + 1/4 \ge d_{1,\nu}(\{0\}, \{0, 1/2, 1\}) +
d_{1,\nu}(\{0, 1/2, 1\}, [0, 1])$. -/
theorem erratum_avgHausDist_pair_weight_triangle :
    let pairDist : BoundedCloseds ℝ → BoundedCloseds ℝ → ℝ :=
      fun U V ↦ ∫ x in (U : Set ℝ) ∪ V, |infDist x U - infDist x V|
    ∃ A B C : BoundedCloseds ℝ,
      A ≠ C ∧ pairDist A C = 0 ∧
      pairDist A C + pairDist C B < pairDist A B := by
  intro pairDist
  let A : BoundedCloseds ℝ := singleCloseds 0
  let B : BoundedCloseds ℝ :=
    ⟨Set.Icc 0 1, isClosed_Icc, isBounded_Icc 0 1, ⟨0, by norm_num⟩⟩
  let C : BoundedCloseds ℝ :=
    ⟨{0, 1 / 2, 1},
      isClosed_singleton.union (isClosed_singleton.union isClosed_singleton),
      ((Set.finite_singleton 0).union ((Set.finite_singleton (1 / 2)).union
        (Set.finite_singleton 1))).isBounded,
      ⟨0, by simp⟩⟩
  have hAC : A ≠ C := fun h ↦ by
    have : (1 : ℝ) ∈ (A : Set ℝ) := h ▸ by simp [C]
    simp [A, coe_singleCloseds] at this
  have hnull : volume ((A : Set ℝ) ∪ C) = 0 := by
    have hsub : (A : Set ℝ) ∪ C ⊆ {0, 1 / 2, 1} := by
      rintro x (hx | hx)
      · rw [coe_singleCloseds, Set.mem_singleton_iff] at hx; subst hx; simp
      · exact hx
    exact measure_mono_null hsub (((Set.finite_singleton 0).union
      ((Set.finite_singleton (1 / 2)).union (Set.finite_singleton 1))).measure_zero volume)
  have hdAC : pairDist A C = 0 := MeasureTheory.setIntegral_measure_zero _ hnull
  have hunionAB : (A : Set ℝ) ∪ B = Set.Icc 0 1 := by
    ext x; simp only [Set.mem_union, A, coe_singleCloseds, Set.mem_singleton_iff, B, Set.mem_Icc]
    exact ⟨by rintro (rfl | h); exacts [⟨le_rfl, zero_le_one⟩, h], Or.inr⟩
  have hunionCB : (C : Set ℝ) ∪ B = Set.Icc 0 1 := by
    ext x; simp only [Set.mem_union, C, B, Set.mem_Icc]
    change x ∈ ({0, 1 / 2, 1} : Set ℝ) ∨ x ∈ Set.Icc (0 : ℝ) 1 ↔ x ∈ Set.Icc (0 : ℝ) 1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Icc]
    refine ⟨?_, Or.inr⟩
    rintro ((rfl | rfl | rfl) | h)
    exacts [⟨le_rfl, zero_le_one⟩, ⟨by norm_num, by norm_num⟩, ⟨zero_le_one, le_rfl⟩, h]
  have hdAB : pairDist A B = 1 / 2 := by
    dsimp only [pairDist]; rw [hunionAB]
    have heq : Set.EqOn (fun x : ℝ ↦ |infDist x A - infDist x B|) (fun x : ℝ ↦ x)
        (Set.Icc 0 1) := fun x hx ↦ by
      dsimp only
      have hB0 : infDist x B = 0 := infDist_zero_of_mem hx
      have hAx : infDist x A = x := by
        simp only [A, coe_singleCloseds, infDist_singleton, Real.dist_eq, sub_zero]
        exact abs_of_nonneg hx.1
      rw [hB0, sub_zero, hAx, abs_of_nonneg hx.1]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc heq,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    simp
  have hdCB : pairDist C B ≤ 1 / 4 := by
    dsimp only [pairDist]; rw [hunionCB]
    have hle : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖|infDist x C - infDist x B|‖ ≤ 1 / 4 := fun x hx ↦ by
      have hB0 : infDist x B = 0 := infDist_zero_of_mem hx
      rw [hB0, sub_zero, abs_of_nonneg infDist_nonneg, Real.norm_of_nonneg infDist_nonneg]
      have h0 : infDist x C ≤ x := by
        have := infDist_le_dist_of_mem (x := x) (y := (0 : ℝ))
          (show (0 : ℝ) ∈ ({0, 1 / 2, 1} : Set ℝ) by simp)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg hx.1] at this
      have hhalf : infDist x C ≤ |x - 1 / 2| := by
        have := infDist_le_dist_of_mem (x := x) (y := (1 / 2 : ℝ))
          (show (1 / 2 : ℝ) ∈ ({0, 1 / 2, 1} : Set ℝ) by simp)
        rwa [Real.dist_eq] at this
      have h1 : infDist x C ≤ 1 - x := by
        have := infDist_le_dist_of_mem (x := x) (y := (1 : ℝ))
          (show (1 : ℝ) ∈ ({0, 1 / 2, 1} : Set ℝ) by simp)
        rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hx.2])] at this
      rcases le_total x (1 / 2) with hx2 | hx2
      · rw [abs_of_nonpos (sub_nonpos.mpr hx2)] at hhalf; linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr hx2)] at hhalf; linarith
    have hvol : volume.real (Set.Icc (0 : ℝ) 1) = 1 := by simp [Measure.real, Real.volume_Icc]
    have hbound := MeasureTheory.norm_setIntegral_le_of_norm_le_const
      (by rw [Real.volume_Icc]; simp) hle
    rw [Real.norm_of_nonneg (MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ ↦
      abs_nonneg _), hvol, mul_one] at hbound
    exact hbound
  refine ⟨A, B, C, hAC, hdAC, ?_⟩
  linarith

/-- `Example DIntHausDist` (`lines 548–566`): conditions `(i)`, `(ii)`, and `(v)` are jointly
inconsistent whenever $|BCl_Y(X)| \ge 2$, witnessed on $X = \mathbb{R}, Y = \mathrm{Unit}$. -/
theorem erratum_dIntHausDist_contradictory_conditions
    (c : (Unit → ℝ) → (Unit → ℝ) → ℝ → Unit → Unit → ℝ)
    (hi : ∀ u v x y y',
      x ∉ symmDiff (closure (Set.range u)) (closure (Set.range v)) → c u v x y y' = 0)
    (hii : ∀ u v x y y',
      x ∈ symmDiff (closure (Set.range u)) (closure (Set.range v)) → 0 < c u v x y y')
    (hv : ∀ u v w x y y',
      c u v x y y' ≤ c u w x y () * c w v x () y') :
    False := by
  let f : Unit → ℝ := fun _ ↦ 0
  let g : Unit → ℝ := fun _ ↦ 1
  have hx : (0 : ℝ) ∈ symmDiff (closure (Set.range f)) (closure (Set.range g)) := by
    left
    refine ⟨subset_closure ⟨(), rfl⟩, ?_⟩
    have hg : closure (Set.range g) ⊆ ({1} : Set ℝ) :=
      isClosed_singleton.closure_subset_iff.mpr (by rintro _ ⟨_, rfl⟩; exact Set.mem_singleton 1)
    intro h0
    have h1 := hg h0
    simp at h1
  have hpos : 0 < c f g 0 () () := hii f g 0 () () hx
  have hzero : c f f 0 () () = 0 := hi f f 0 () () (by simp)
  have hle := hv f g f 0 () ()
  rw [hzero, zero_mul] at hle
  linarith

/-- `Example MetVecSpDist` (`lines 637–650`): arbitrary $(y, y')$-dependent positive weights
$\alpha(x, y, y')$ can break symmetry $d_{p,\nu,\mu,\alpha,\beta}(q(f), q(g)) =
d_{p,\nu,\mu,\alpha,\beta}(q(g), q(f))$ on $X = \mathbb{R}, Y = \mathrm{Fin}\,2$, even when $\nu =
\delta_2$, $\mu = \frac{1}{2}\mathrm{count}$, and $c_{fg}(x, y, y') = \chi_{\Delta(q(f), q(g))}(x)$
satisfy `(i)`–`(iv)` and symmetry. -/
theorem erratum_metVecSpDist_asymmetric_weights :
    let α : ℝ → Fin 2 → Fin 2 → ℝ := fun _ y y' ↦ if y = 0 ∧ y' = 1 then 4 else 1
    let β : ℝ → Fin 2 → Fin 2 → ℝ := fun _ _ _ ↦ 1
    let c : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → Fin 2 → Fin 2 → ℝ := fun u v x _ _ ↦ by
      classical
      exact if x ∈ symmDiff (closure (Set.range u)) (closure (Set.range v)) then 1 else 0
    let f : Fin 2 → ℝ := ![0, 1]
    let g : Fin 2 → ℝ := ![0, 2]
    (∀ u v x y y', x ∉ symmDiff (closure (Set.range u)) (closure (Set.range v)) →
      c u v x y y' = 0) ∧
    (∀ u v x y y', x ∈ symmDiff (closure (Set.range u)) (closure (Set.range v)) →
      0 < c u v x y y') ∧
    (∀ u v x y', ∫⁻ y : Fin 2, ENNReal.ofReal (c u v x y y') ∂halfCountFin2 ≤ 1) ∧
    (∀ u v x y, ∫⁻ y' : Fin 2, ENNReal.ofReal (c u v x y y') ∂halfCountFin2 ≤ 1) ∧
    (∀ u v x y y', c v u x y' y = c u v x y y') ∧
    weightedVecDoubleIntDist (Measure.dirac (2 : ℝ)) halfCountFin2 c α β 1 f g = 7 / 2 ∧
    weightedVecDoubleIntDist (Measure.dirac (2 : ℝ)) halfCountFin2 c α β 1 g f = 11 / 4 ∧
    weightedVecDoubleIntDist (Measure.dirac (2 : ℝ)) halfCountFin2 c α β 1 f g ≠
      weightedVecDoubleIntDist (Measure.dirac (2 : ℝ)) halfCountFin2 c α β 1 g f := by
  intro α β c f g
  have hi : ∀ u v x y y', x ∉ symmDiff (closure (Set.range u)) (closure (Set.range v)) →
      c u v x y y' = 0 := fun u v x y y' hx ↦ by classical simp [c, hx]
  have hii : ∀ u v x y y', x ∈ symmDiff (closure (Set.range u)) (closure (Set.range v)) →
      0 < c u v x y y' := fun u v x y y' hx ↦ by classical simp [c, hx]
  have hc34 : ∀ u v x y₀,
      (∫⁻ y : Fin 2, ENNReal.ofReal (c u v x y y₀) ∂halfCountFin2 ≤ 1) ∧
      (∫⁻ y' : Fin 2, ENNReal.ofReal (c u v x y₀ y') ∂halfCountFin2 ≤ 1) := fun u v x y₀ ↦ by
    have hconst : ∀ y₁ y₂ : Fin 2, ENNReal.ofReal (c u v x y₁ y₂) ≤ 1 := fun y₁ y₂ ↦ by
      classical dsimp only [c]; split_ifs <;> simp
    have huniv : ∫⁻ _ : Fin 2, (1 : ℝ≥0∞) ∂halfCountFin2 = 1 := by
      rw [halfCountFin2_def, lintegral_smul_measure, lintegral_count, tsum_fintype,
        Fin.sum_univ_two, one_div, one_add_one_eq_two, smul_eq_mul,
        ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
    exact ⟨(lintegral_mono fun y ↦ hconst y y₀).trans huniv.le,
      (lintegral_mono fun y' ↦ hconst y₀ y').trans huniv.le⟩
  have hc_symm : ∀ u v x y y', c v u x y' y = c u v x y y' := fun u v x y y' ↦ by
    classical simp [c, symmDiff_comm]
  have : IsFiniteMeasure halfCountFin2 := ⟨by
    have hcard : (ENat.card (Fin 2) : ℝ≥0∞) = 2 := by simp
    rw [halfCountFin2_def, smul_apply, smul_eq_mul, Measure.count_univ, hcard, one_div,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
    exact ENNReal.one_lt_top⟩
  have hcount : ∀ t : Set (Fin 2),
      halfCountFin2 t = (1 / 2 : ℝ≥0∞) * (t.indicator 1 0 + t.indicator 1 1) := fun t ↦ by
    rw [halfCountFin2_def, smul_apply, smul_eq_mul,
      ← lintegral_indicator_one (MeasurableSet.of_discrete), lintegral_count,
      tsum_fintype, Fin.sum_univ_two]
  have hsum : ∀ φ : Fin 2 → ℝ≥0∞,
      ∫⁻ i : Fin 2, φ i ∂halfCountFin2 = (1 / 2 : ℝ≥0∞) * (φ 0 + φ 1) := fun φ ↦ by
    rw [halfCountFin2_def, lintegral_smul_measure, lintegral_count, tsum_fintype,
      Fin.sum_univ_two, smul_eq_mul]
  have hquarter : (1 / 2 : ℝ≥0∞) * (1 / 2) = 1 / 4 := by
    simp only [one_div]
    rw [← ENNReal.mul_inv (a := 2) (b := 2) (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have hprod : (Measure.dirac (2 : ℝ)).prod (halfCountFin2.prod halfCountFin2) =
      (1 / 4 : ℝ≥0∞) • (
        Measure.dirac ((2 : ℝ), (0 : Fin 2), (0 : Fin 2)) +
        Measure.dirac ((2 : ℝ), (0 : Fin 2), (1 : Fin 2)) +
        Measure.dirac ((2 : ℝ), (1 : Fin 2), (0 : Fin 2)) +
        Measure.dirac ((2 : ℝ), (1 : Fin 2), (1 : Fin 2))) := by
    ext s hs
    simp only [Measure.prod_apply hs, smul_apply, smul_eq_mul, add_apply, Measure.dirac_apply' _ hs]
    rw [lintegral_dirac' _ (measurable_measure_prodMk_left hs),
      Measure.prod_apply (hs.preimage measurable_prodMk_left), hsum]
    simp only [hcount, Set.indicator, Pi.one_apply]
    dsimp only [Set.preimage, Set.mem_ofPred_eq]
    rw [← mul_add, ← mul_assoc, hquarter]; ring
  have h2_mem : (2 : ℝ) ∈ symmDiff (closure (Set.range f)) (closure (Set.range g)) := by
    right; refine ⟨subset_closure ⟨1, by simp [g]⟩, fun h2 ↦ ?_⟩
    have hf_sub : Set.range f ⊆ ({0, 1} : Set ℝ) := by
      rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [f]
    have := (isClosed_singleton.union isClosed_singleton).closure_subset_iff.mpr hf_sub h2
    norm_num at this
  have hcfg2 : ∀ y y' : Fin 2, c f g 2 y y' = 1 := fun y y' ↦ by classical simp [c, h2_mem]
  have hcgf2 : ∀ y y' : Fin 2, c g f 2 y y' = 1 := fun y y' ↦
    (hc_symm f g 2 y' y).trans (hcfg2 y' y)
  have heval : ∀ u v : Fin 2 → ℝ, (∀ y y' : Fin 2, c u v 2 y y' = 1) →
      weightedVecDoubleIntDist (Measure.dirac (2 : ℝ)) halfCountFin2 c α β 1 u v =
        (1 / 4 : ℝ) * (
          (α 2 0 0 * |dist 2 (u 0) - dist 2 (v 0)| + β 2 0 0 * dist (2 - u 0) (2 - v 0)) +
          (α 2 0 1 * |dist 2 (u 0) - dist 2 (v 1)| + β 2 0 1 * dist (2 - u 0) (2 - v 1)) +
          (α 2 1 0 * |dist 2 (u 1) - dist 2 (v 0)| + β 2 1 0 * dist (2 - u 1) (2 - v 0)) +
          (α 2 1 1 * |dist 2 (u 1) - dist 2 (v 1)| + β 2 1 1 * dist (2 - u 1) (2 - v 1))) := by
    intro u v hcuv
    rw [weightedVecDoubleIntDist_def, div_one, Real.rpow_one, hprod, lintegral_smul_measure,
      smul_eq_mul]
    simp only [lintegral_add_measure, lintegral_dirac, hcuv, ENNReal.ofReal_one, mul_one,
      ENNReal.rpow_one]
    have hα : ∀ x y, 0 ≤ α 2 x y := fun x y ↦ by dsimp only [α]; split_ifs <;> norm_num
    have hβ : ∀ x y, 0 ≤ β 2 x y := fun _ _ ↦ by dsimp only [β]; norm_num
    have hnn : ∀ x y : Fin 2, 0 ≤ α 2 x y * |dist 2 (u x) - dist 2 (v y)| +
        β 2 x y * dist (2 - u x) (2 - v y) := fun x y ↦
      add_nonneg (mul_nonneg (hα x y) (abs_nonneg _)) (mul_nonneg (hβ x y) dist_nonneg)
    have hof : ∀ x y : Fin 2,
        ENNReal.ofReal (α 2 x y) * ENNReal.ofReal |dist 2 (u x) - dist 2 (v y)| +
        ENNReal.ofReal (β 2 x y) * ENNReal.ofReal (dist (2 - u x) (2 - v y)) =
        ENNReal.ofReal (α 2 x y * |dist 2 (u x) - dist 2 (v y)| +
          β 2 x y * dist (2 - u x) (2 - v y)) := fun x y ↦ by
      rw [← ENNReal.ofReal_mul (hα x y), ← ENNReal.ofReal_mul (hβ x y),
        ← ENNReal.ofReal_add (mul_nonneg (hα x y) (abs_nonneg _)) (mul_nonneg (hβ x y) dist_nonneg)]
    rw [hof 0 0, hof 0 1, hof 1 0, hof 1 1, ← ENNReal.ofReal_add (hnn 0 0) (hnn 0 1),
      ← ENNReal.ofReal_add (add_nonneg (hnn 0 0) (hnn 0 1)) (hnn 1 0),
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg (hnn 0 0) (hnn 0 1)) (hnn 1 0)) (hnn 1 1),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal
        (add_nonneg (add_nonneg (add_nonneg (hnn 0 0) (hnn 0 1)) (hnn 1 0)) (hnn 1 1)),
      show ((1 / 4 : ℝ≥0∞)).toReal = 1 / 4 by rw [one_div, ENNReal.toReal_inv]; norm_num]
  have hfg_val : weightedVecDoubleIntDist (Measure.dirac (2 : ℝ)) halfCountFin2 c α β 1 f g =
      7 / 2 := by
    rw [heval f g hcfg2]
    simp only [α, β, f, g, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq]; norm_num
  have hgf_val : weightedVecDoubleIntDist (Measure.dirac (2 : ℝ)) halfCountFin2 c α β 1 g f =
      11 / 4 := by
    rw [heval g f hcgf2]
    simp only [α, β, f, g, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq]; norm_num
  refine ⟨hi, hii, fun u v x y' ↦ (hc34 u v x y').1, fun u v x y ↦ (hc34 u v x y).2,
    hc_symm, hfg_val, hgf_val, ?_⟩
  rw [hfg_val, hgf_val]; norm_num

end Section32Errata

end Papers.arxiv_2503_10815
