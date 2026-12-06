module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeison Amorocho, Javier Camargo, Sergio
   Macías, "Orbit sets, transitivity, and sensitivity with upper semicontinuous maps",
   arXiv:2507.12272, https://arxiv.org/abs/2507.12272. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12272.Defs
public import Mathlib.Topology.Perfect
public import PaperLib.Topology.Hyperspace.CompactLimits
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Semicontinuity, Vietoris Topology, and Iterates of Set-Valued Maps

This module formalizes Proposition 2.1 on single-valued transitivity and dense orbits, Lemma 3.1
identifying coordinate projections of orbit sets with forward iterates, Propositions 3.2 and 3.3
characterizing lower and upper semicontinuity via Vietoris subbasic preimages, topological limits
($\liminf$ / $\limsup$), and closedness of the graph, Remarks 3.4--3.6 on Vietoris continuity,
closed images, and upper semicontinuity/continuum preservation of Jones' set function
$\mathcal{T}$ (together with the Case-1 counterexample on a disconnected compactum), and Theorems
3.7--3.9 and Corollary 3.10 on preservation of semicontinuity and Vietoris continuity under
composition and iteration, all proved under standard Lean axioms.

## Main declarations

- Transitivity and dense orbits: `isSingleTransitive_iff_exists_hasSingleDenseOrbit`.
- Orbit set projections: `setMapIterSet`, `setMapIter_eq_setMapIterSet`,
  `image_eval_orbitSet_eq_setMapIterSet`, `image_eval_orbitSet_eq_setMapIter`,
  `mem_setMapIter_iff_exists_orbit`.
- Semicontinuity equivalences: `tfae_lowerHemicontinuous`, `tfae_upperHemicontinuous`, and the
  associated pairwise `_iff` theorems.
- Vietoris continuity, closed images, and Jones' function: `isVietorisContinuous_iff_continuous`,
  `isCompact_setImage_of_upperHemicontinuous`, `setImageNonemptyCompacts`, `subset_jonesT`,
  `isClosed_jonesT`, `nonempty_jonesT_singleton`, `isClosed_jonesT_singleton`,
  `isContinuum_jonesT_of_isContinuum`, `isContinuum_jonesT_singleton`,
  `exists_compactum_not_isContinuum_jonesT_singleton`, `jonesNonemptyCompact`,
  `upperHemicontinuous_jonesT_singleton`.
- Composition and iteration: `upperHemicontinuous_setMapComp`, `upperHemicontinuous_setMapIter`,
  `preimage_setMapComp_vietorisLower`, `lowerHemicontinuous_setMapComp`,
  `lowerHemicontinuous_setMapIter`, `isVietorisContinuous_setMapIter`.

## Source correspondence

- `arXiv:2507.12272`, Section 2 (`\label{propB}`, `\label{defT}` / `[MS, Theorem 2.1.27]`), and
  Section 3 (`\label{lem0}`, `\label{prophfg6tg}`, `\label{prop7uh}`, Remarks 3.4--3.6 /
  `\label{defTT}`, `\label{theo9iuh67}`, `\label{theo8ucpa3}`, `\label{eqlscr}`,
  `\label{theo9yr34rs}`, and Corollary 3.10).

## Formalization notes

See `README.md#formalization-notes` for the Section 2 (`main.tex:168--176`) connectedness
omission in the statement of `[MS, Theorem 2.1.27]`, refuted by
`exists_compactum_not_isContinuum_jonesT_singleton` and repaired by
`isContinuum_jonesT_of_isContinuum`.
-/

public section

namespace Papers.arxiv_2507_12272

open Set Filter Topology

section SingleTransitivity

variable {X : Type*}

private lemma dense_iUnion_iterate_preimage [TopologicalSpace X] {f : X → X}
    (htrans : IsSingleTransitive f) {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) :
    Dense (⋃ m : ℕ, (f^[m]) ⁻¹' U) := by
  rw [dense_iff_inter_open]
  intro W hW hWne
  obtain ⟨z, hzW, m, -, hzm⟩ := isSingleTransitive_iff.mp htrans W U hW hWne hU hne
  exact ⟨z, hzW, mem_iUnion.mpr ⟨m, hzm⟩⟩

private lemma nonempty_diff_finset_of_perfectSpace [TopologicalSpace X] [T1Space X]
    [PerfectSpace X] {V : Set X} (hV : IsOpen V) (hVne : V.Nonempty) (S : Finset X) :
    (V \ (S : Set X)).Nonempty := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hVne
  | @insert a S' _ ih =>
    have hV'open : IsOpen (V \ (S' : Set X)) := hV.sdiff S'.finite_toSet.isClosed
    obtain ⟨y, hy⟩ := ih
    have hsub : V \ (insert a S' : Finset X) = (V \ (S' : Set X)) \ {a} := by
      ext z
      simp only [Finset.coe_insert, Set.mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]
      tauto
    rw [hsub]
    by_cases hya : y = a
    · subst hya
      have hnb : Filter.NeBot (𝓝[≠] y) :=
        perfectSpace_iff_forall_not_isolated.mp ‹PerfectSpace X› y
      have hmem : (V \ (S' : Set X)) ∩ {y}ᶜ ∈ 𝓝[≠] y := by
        rw [inter_comm]
        exact inter_mem_nhdsWithin _ (hV'open.mem_nhds hy)
      obtain ⟨z, hzV', hzy⟩ := hnb.nonempty_of_mem hmem
      exact ⟨z, hzV', hzy⟩
    · exact ⟨y, hy, hya⟩

/-- Proposition 2.1 (`\label{propB}`): On a compact metric space `X` with no isolated points
(`PerfectSpace X`), a continuous map `f : X → X` is transitive if and only if there exists a point
`p : X` with a dense orbit. -/
theorem isSingleTransitive_iff_exists_hasSingleDenseOrbit [MetricSpace X] [CompactSpace X]
    [PerfectSpace X] [Nonempty X] {f : X → X} (hf : Continuous f) :
    IsSingleTransitive f ↔ ∃ p : X, HasSingleDenseOrbit f p := by
  constructor
  · intro htrans
    obtain ⟨B, hB_cnt, hB_nempty, hB⟩ := TopologicalSpace.exists_countable_basis X
    have hB_ne : B.Nonempty := by
      obtain ⟨U, hUB, -, -⟩ := hB.exists_nonempty_subset univ_nonempty isOpen_univ
      exact ⟨U, hUB⟩
    obtain ⟨U, hU_range⟩ := hB_cnt.exists_eq_range hB_ne
    have hU_mem : ∀ n : ℕ, U n ∈ B := fun n ↦ hU_range ▸ mem_range_self n
    have hU_open : ∀ n : ℕ, IsOpen (U n) := fun n ↦ hB.isOpen (hU_mem n)
    have hU_ne : ∀ n : ℕ, (U n).Nonempty := fun n ↦
      nonempty_iff_ne_empty.mpr fun h ↦ hB_nempty (h ▸ hU_mem n)
    let G : ℕ → Set X := fun n ↦ ⋃ m : ℕ, (f^[m]) ⁻¹' U n
    have hG_open : ∀ n : ℕ, IsOpen (G n) := fun n ↦
      isOpen_iUnion fun m ↦ (hU_open n).preimage (hf.iterate m)
    have hG_dense : ∀ n : ℕ, Dense (G n) := fun n ↦
      dense_iUnion_iterate_preimage htrans (hU_open n) (hU_ne n)
    have h_inter_dense : Dense (⋂ n : ℕ, G n) :=
      dense_iInter_of_isOpen_nat hG_open hG_dense
    obtain ⟨p, -, hp⟩ := dense_iff_inter_open.mp h_inter_dense univ isOpen_univ univ_nonempty
    refine ⟨p, ?_⟩
    rw [hasSingleDenseOrbit_iff, dense_iff_inter_open]
    intro W hW ⟨x, hxW⟩
    obtain ⟨V, hVB, hxV, hVW⟩ := hB.exists_subset_of_mem_open hxW hW
    rw [hU_range, mem_range] at hVB
    obtain ⟨n, rfl⟩ := hVB
    obtain ⟨m, hm⟩ := mem_iUnion.mp (mem_iInter.mp hp n)
    exact ⟨f^[m] p, hVW hm, mem_range_self m⟩
  · classical
    rintro ⟨p, hp⟩
    rw [isSingleTransitive_iff]
    intro U V hU hUne hV hVne
    rw [hasSingleDenseOrbit_iff, dense_iff_inter_open] at hp
    obtain ⟨_, hfkU, k, rfl⟩ := hp U hU hUne
    let S : Finset X := Finset.univ.image (fun i : Fin (k + 1) ↦ f^[i.1] p)
    have hVS_open : IsOpen (V \ (S : Set X)) := hV.sdiff S.finite_toSet.isClosed
    have hVS_ne : (V \ (S : Set X)).Nonempty :=
      nonempty_diff_finset_of_perfectSpace hV hVne S
    obtain ⟨_, ⟨hfnV, hfn_not_S⟩, n, rfl⟩ := hp (V \ (S : Set X)) hVS_open hVS_ne
    have hkn : k < n := by
      by_contra hle
      push Not at hle
      apply hfn_not_S
      simp only [S, Finset.mem_coe, Finset.mem_image]
      exact ⟨⟨n, Nat.lt_succ_of_le hle⟩, Finset.mem_univ _, rfl⟩
    refine ⟨f^[k] p, hfkU, n - k, Nat.sub_pos_of_lt hkn, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt hkn)]
    exact hfnV

end SingleTransitivity

section OrbitProjections

variable {X : Type*}

/-- Forward iterates `F^n` of a general set-valued map `F : X → Set X`. -/
@[expose] def setMapIterSet (F : X → Set X) : ℕ → X → Set X
  | 0, x => {x}
  | n + 1, x => setImage F (setMapIterSet F n x)

@[simp, grind =]
lemma setMapIterSet_zero (F : X → Set X) (x : X) :
    setMapIterSet F 0 x = {x} := by rfl

@[simp, grind =]
lemma setMapIterSet_succ (F : X → Set X) (n : ℕ) (x : X) :
    setMapIterSet F (n + 1) x = setImage F (setMapIterSet F n x) := by rfl

lemma setMapIterSet_one (F : X → Set X) (x : X) :
    setMapIterSet F 1 x = F x := by
  ext y
  simp

/-- Equivalence between `setMapIter` on `NonemptyCompacts X` and `setMapIterSet` on the
underlying sets. -/
theorem setMapIter_eq_setMapIterSet [TopologicalSpace X]
    (F : X → TopologicalSpace.NonemptyCompacts X) (k : ℕ) (z : X) :
    setMapIter F k z = setMapIterSet (fun y ↦ (F y : Set X)) k z := by
  induction k generalizing z with
  | zero => simp [setMapIter_zero, setMapIterSet_zero]
  | succ k ih =>
    simp [setMapIter_succ, setMapIterSet_succ, ih]

private noncomputable def extendOrbitPrefix {F : X → Set X} (hne : ∀ y : X, (F y).Nonempty)
    {k : ℕ} (w : Fin (k + 1) → X) : ℕ → X
  | 0 => w 0
  | n + 1 =>
    if h : n + 1 ≤ k then w ⟨n + 1, Nat.lt_succ_of_le h⟩
    else (hne (extendOrbitPrefix hne w n)).some

private lemma exists_orbit_extending_prefix {F : X → Set X} (hne : ∀ y : X, (F y).Nonempty)
    {z : X} {k : ℕ} (w : Fin (k + 1) → X) (hw0 : w 0 = z)
    (hw : ∀ i : Fin k, w i.succ ∈ F (w i.castSucc)) :
    ∃ x ∈ orbitSet F z, ∀ i : Fin (k + 1), x i = w i := by
  have horb_le : ∀ (n : ℕ) (hn : n ≤ k),
      extendOrbitPrefix hne w n = w ⟨n, Nat.lt_succ_of_le hn⟩ := by
    intro n hn
    cases n with
    | zero => rfl
    | succ n => simp only [extendOrbitPrefix, hn, ↓reduceDIte]
  refine ⟨extendOrbitPrefix hne w, mem_orbitSet_iff.mpr ⟨hw0, fun n ↦ ?_⟩,
    fun i ↦ horb_le i.1 (Nat.le_of_lt_succ i.2)⟩
  by_cases hn : n + 1 ≤ k
  · have hn' : n ≤ k := Nat.le_of_succ_le hn
    rw [horb_le (n + 1) hn, horb_le n hn']
    exact hw ⟨n, Nat.lt_of_succ_le hn⟩
  · simp only [extendOrbitPrefix, dite_eq_right_iff.mpr (fun h ↦ absurd h hn)]
    exact (hne (extendOrbitPrefix hne w n)).some_mem

private lemma exists_prefix_of_mem_setMapIterSet {F : X → Set X} {z : X} {k : ℕ} {y : X}
    (hy : y ∈ setMapIterSet F k z) :
    ∃ w : Fin (k + 1) → X,
      w 0 = z ∧ (∀ i : Fin k, w i.succ ∈ F (w i.castSucc)) ∧ w (Fin.last k) = y := by
  induction k generalizing y with
  | zero =>
    rw [setMapIterSet_zero, mem_singleton_iff] at hy
    refine ⟨fun _ ↦ z, rfl, fun i ↦ Fin.elim0 i, hy.symm⟩
  | succ k ih =>
    rw [setMapIterSet_succ, mem_setImage_iff] at hy
    obtain ⟨u, hu, hyu⟩ := hy
    obtain ⟨w, hw0, hw, hwk⟩ := ih hu
    let w' : Fin (k + 2) → X := Fin.snoc w y
    refine ⟨w', ?_, fun i ↦ ?_, by simp [w', Fin.snoc_last]⟩
    · simpa [w', Fin.snoc_castSucc] using hw0
    · refine Fin.lastCases ?_ ?_ i
      · simp only [w', Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
        exact hwk.symm ▸ hyu
      · intro j
        simp only [w', Fin.succ_castSucc, Fin.snoc_castSucc]
        exact hw j

/-- Lemma 3.1 (`\label{lem0}`, general set-valued version): For any `F : X → Set X` with nonempty
values, the `k`-th coordinate projection of `orbitSet F z` equals `setMapIterSet F k z`. -/
theorem image_eval_orbitSet_eq_setMapIterSet {F : X → Set X} (hne : ∀ y : X, (F y).Nonempty)
    (z : X) (k : ℕ) :
    (fun x : ℕ → X ↦ x k) '' orbitSet F z = setMapIterSet F k z := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_orbitSet_iff] at hx
    induction k with
    | zero =>
      rw [setMapIterSet_zero, mem_singleton_iff]
      exact hx.1
    | succ k ih =>
      rw [setMapIterSet_succ, mem_setImage_iff]
      exact ⟨x k, ih, hx.2 k⟩
  · intro hy
    obtain ⟨w, hw0, hw, hwk⟩ := exists_prefix_of_mem_setMapIterSet hy
    obtain ⟨x, hx, hx_eq⟩ := exists_orbit_extending_prefix hne w hw0 hw
    exact ⟨x, hx, (hx_eq ⟨k, Nat.lt_succ_self k⟩).trans hwk⟩

/-- Lemma 3.1 (`\label{lem0}`, `NonemptyCompacts` version): The `k`-th coordinate projection of
`orbitSet (fun y ↦ (F y : Set X)) z` equals `setMapIter F k z`. -/
theorem image_eval_orbitSet_eq_setMapIter [TopologicalSpace X]
    (F : X → TopologicalSpace.NonemptyCompacts X) (z : X) (k : ℕ) :
    (fun x : ℕ → X ↦ x k) '' orbitSet (fun y ↦ (F y : Set X)) z = setMapIter F k z := by
  rw [setMapIter_eq_setMapIterSet]
  exact image_eval_orbitSet_eq_setMapIterSet (fun y ↦ (F y).nonempty) z k

/-- Membership bridge for Lemma 3.1: `y ∈ setMapIter F k z` if and only if there exists an orbit
`x ∈ orbitSet (fun w ↦ (F w : Set X)) z` with `x k = y`. -/
theorem mem_setMapIter_iff_exists_orbit [TopologicalSpace X]
    (F : X → TopologicalSpace.NonemptyCompacts X) {z y : X} {k : ℕ} :
    y ∈ setMapIter F k z ↔ ∃ x ∈ orbitSet (fun w ↦ (F w : Set X)) z, x k = y := by
  rw [← image_eval_orbitSet_eq_setMapIter F z k, mem_image]

end OrbitProjections

section SemicontinuityCharacterizations

variable {X : Type*}

private lemma lowerHemicontinuous_iff_vietorisLower [TopologicalSpace X]
    (F : X → TopologicalSpace.NonemptyCompacts X) :
    LowerHemicontinuous (fun x ↦ (F x : Set X)) ↔
      ∀ V : Set X, IsOpen V → IsOpen (F ⁻¹' TopologicalSpace.NonemptyCompacts.vietorisLower V) := by
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  refine forall₂_congr fun V _ ↦ ?_
  have hset : (F ⁻¹' TopologicalSpace.NonemptyCompacts.vietorisLower V) =
      {x : X | ((F x : Set X) ∩ V).Nonempty} := by
    ext x
    exact TopologicalSpace.NonemptyCompacts.mem_vietorisLower_iff
  rw [hset]

private lemma upperHemicontinuous_iff_vietorisUpper [TopologicalSpace X]
    (F : X → TopologicalSpace.NonemptyCompacts X) :
    UpperHemicontinuous (fun x ↦ (F x : Set X)) ↔
      ∀ V : Set X, IsOpen V → IsOpen (F ⁻¹' TopologicalSpace.NonemptyCompacts.vietorisUpper V) := by
  rw [upperHemicontinuous_iff_isOpen_preimage_Iic]
  refine forall₂_congr fun V _ ↦ ?_
  have hset : (F ⁻¹' TopologicalSpace.NonemptyCompacts.vietorisUpper V) =
      ((fun x ↦ (F x : Set X)) ⁻¹' Iic V) := by
    ext x
    exact TopologicalSpace.NonemptyCompacts.mem_vietorisUpper_iff
  rw [hset]

private lemma subset_seqSetLiminf_of_lowerHemicontinuous [TopologicalSpace X]
    {F : X → TopologicalSpace.NonemptyCompacts X}
    (hF : LowerHemicontinuous (fun x ↦ (F x : Set X)))
    {x : ℕ → X} {x₀ : X} (hx : Tendsto x atTop (𝓝 x₀)) :
    (F x₀ : Set X) ⊆ TopologicalSpace.seqSetLiminf (fun n ↦ (F (x n) : Set X)) := by
  intro y₀ hy₀
  rw [TopologicalSpace.mem_seqSetLiminf_iff_isOpen]
  intro U hU hy₀U
  have hopen : IsOpen {z : X | ((F z : Set X) ∩ U).Nonempty} :=
    (lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hF) U hU
  have hx₀ : x₀ ∈ {z : X | ((F z : Set X) ∩ U).Nonempty} := ⟨y₀, hy₀, hy₀U⟩
  filter_upwards [hx.eventually (hopen.mem_nhds hx₀)] with n hn
  rwa [inter_comm]

private def seqThresh (N : ℕ → ℕ) : ℕ → ℕ
  | 0 => N 0
  | k + 1 => max (seqThresh N k + 1) (N (k + 1))

private lemma lowerHemicontinuous_of_subset_seqSetLiminf [PseudoMetricSpace X]
    {F : X → TopologicalSpace.NonemptyCompacts X}
    (hseq : ∀ (x : ℕ → X) (x₀ : X), Tendsto x atTop (𝓝 x₀) →
      (F x₀ : Set X) ⊆ TopologicalSpace.seqSetLiminf (fun n ↦ (F (x n) : Set X))) :
    LowerHemicontinuous (fun x ↦ (F x : Set X)) := by
  intro x₀
  refine LowerHemicontinuousAt.of_sequences fun x hx y₀ hy₀ ↦ ?_
  have hlim : y₀ ∈ TopologicalSpace.seqSetLiminf (fun n ↦ (F (x n) : Set X)) := hseq x x₀ hx hy₀
  rw [TopologicalSpace.mem_seqSetLiminf_iff_isOpen] at hlim
  have hex : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      (Metric.ball y₀ (1 / (k + 1 : ℝ)) ∩ (F (x n) : Set X)).Nonempty := fun k ↦
    eventually_atTop.mp (hlim (Metric.ball y₀ (1 / (k + 1 : ℝ))) Metric.isOpen_ball
      (Metric.mem_ball_self (by positivity)))
  choose N hN using hex
  let M : ℕ → ℕ := seqThresh N
  have hM_mono : StrictMono M := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (M k)) (le_max_left _ _)
  have hM_ge : ∀ k : ℕ, N k ≤ M k := by
    intro k
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have h_exists_y : ∀ n : ℕ, ∃ y : X,
      y ∈ (F (x n) : Set X) ∧ (∀ k : ℕ, M k ≤ n → dist y y₀ < 1 / (k + 1 : ℝ)) := by
    intro n
    by_cases hn0 : n < M 0
    · obtain ⟨y, hy⟩ := (F (x n)).nonempty
      refine ⟨y, hy, fun k hk ↦ ?_⟩
      exact absurd (le_trans (hM_mono.monotone (Nat.zero_le k)) hk) (not_le.mpr hn0)
    · push Not at hn0
      have h0n : 0 ≤ n := Nat.zero_le n
      let S : Finset ℕ := (Finset.range (n + 1)).filter (fun k ↦ M k ≤ n)
      have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h0n), hn0⟩⟩
      let k₀ : ℕ := S.max' hS_ne
      have hk₀_mem : k₀ ∈ S := Finset.max'_mem S hS_ne
      have hk₀_le : M k₀ ≤ n := (Finset.mem_filter.mp hk₀_mem).2
      obtain ⟨y, hy_ball, hy_F⟩ := hN k₀ n (le_trans (hM_ge k₀) hk₀_le)
      refine ⟨y, hy_F, fun k hk ↦ ?_⟩
      have hk_le_n : k ≤ M k := hM_mono.id_le k
      have hk_mem : k ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans hk_le_n hk)), hk⟩
      have hk_le_k₀ : k ≤ k₀ := Finset.le_max' S k hk_mem
      refine lt_of_lt_of_le (Metric.mem_ball.mp hy_ball) ?_
      have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hle : (k : ℝ) + 1 ≤ (k₀ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk_le_k₀ 1
      exact one_div_le_one_div_of_le hpos hle
  choose y hy_F hy_dist using h_exists_y
  refine ⟨y, hy_F, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  refine ⟨M k, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  exact lt_trans (hy_dist n k hn) hk

/-- Proposition 3.2 (`\label{prophfg6tg}`): For a compact-valued map `F : X → NonemptyCompacts X`
on a metric space, lower hemicontinuity, openness of Vietoris lower subbasic preimages, and the
$\liminf$ sequential condition are equivalent. -/
theorem tfae_lowerHemicontinuous [PseudoMetricSpace X]
    (F : X → TopologicalSpace.NonemptyCompacts X) :
    [ LowerHemicontinuous (fun x ↦ (F x : Set X)),
      ∀ V : Set X, IsOpen V → IsOpen (F ⁻¹' TopologicalSpace.NonemptyCompacts.vietorisLower V),
      ∀ (x : ℕ → X) (x₀ : X), Tendsto x atTop (𝓝 x₀) →
        (F x₀ : Set X) ⊆ TopologicalSpace.seqSetLiminf (fun n ↦ (F (x n) : Set X))
    ].TFAE := by
  tfae_have 1 ↔ 2 := lowerHemicontinuous_iff_vietorisLower F
  tfae_have 1 → 3 := fun hF x x₀ hx ↦ subset_seqSetLiminf_of_lowerHemicontinuous hF hx
  tfae_have 3 → 1 := lowerHemicontinuous_of_subset_seqSetLiminf
  tfae_finish

/-- Proposition 3.2 (`\label{prophfg6tg}`, (1) ↔ (2)). -/
theorem lowerHemicontinuous_iff_forall_isOpen_preimage_vietorisLower [PseudoMetricSpace X]
    (F : X → TopologicalSpace.NonemptyCompacts X) :
    LowerHemicontinuous (fun x ↦ (F x : Set X)) ↔
      ∀ V : Set X, IsOpen V → IsOpen (F ⁻¹' TopologicalSpace.NonemptyCompacts.vietorisLower V) :=
  (tfae_lowerHemicontinuous F).out 1 2

/-- Proposition 3.2 (`\label{prophfg6tg}`, (1) ↔ (3)). -/
theorem lowerHemicontinuous_iff_forall_tendsto_subset_seqSetLiminf [PseudoMetricSpace X]
    (F : X → TopologicalSpace.NonemptyCompacts X) :
    LowerHemicontinuous (fun x ↦ (F x : Set X)) ↔
      ∀ (x : ℕ → X) (x₀ : X), Tendsto x atTop (𝓝 x₀) →
        (F x₀ : Set X) ⊆ TopologicalSpace.seqSetLiminf (fun n ↦ (F (x n) : Set X)) :=
  (tfae_lowerHemicontinuous F).out 1 3

private lemma seqSetLimsup_subset_of_upperHemicontinuous [TopologicalSpace X] [T2Space X]
    [NormalSpace X] {F : X → TopologicalSpace.NonemptyCompacts X}
    (hF : UpperHemicontinuous (fun x ↦ (F x : Set X)))
    {x : ℕ → X} {x₀ : X} (hx : Tendsto x atTop (𝓝 x₀)) :
    TopologicalSpace.seqSetLimsup (fun n ↦ (F (x n) : Set X)) ⊆ (F x₀ : Set X) := by
  intro y₀ hy₀
  by_contra hy₀_not
  have hcl : IsClosed (F x₀ : Set X) := (F x₀).isCompact.isClosed
  obtain ⟨U, W, hU, hW, hFxU, hy₀W, hdisj⟩ :=
    normal_separation hcl isClosed_singleton (disjoint_singleton_right.mpr hy₀_not)
  have hU_open : IsOpen {z : X | (F z : Set X) ⊆ U} :=
    (upperHemicontinuous_iff_isOpen_preimage_Iic.mp hF) U hU
  have hev : ∀ᶠ n in atTop, (F (x n) : Set X) ⊆ U := hx.eventually (hU_open.mem_nhds hFxU)
  rw [TopologicalSpace.mem_seqSetLimsup_iff_isOpen] at hy₀
  have hfreq : ∃ᶠ n in atTop, (W ∩ (F (x n) : Set X)).Nonempty :=
    hy₀ W hW (hy₀W (mem_singleton y₀))
  obtain ⟨n, hFnU, y, hyW, hyFn⟩ := (hev.and_frequently hfreq).exists
  exact Set.disjoint_left.mp hdisj (hFnU hyFn) hyW

private lemma isClosed_setGraph_of_seqSetLimsup_subset [TopologicalSpace X]
    [FirstCountableTopology X] {F : X → TopologicalSpace.NonemptyCompacts X}
    (hseq : ∀ (x : ℕ → X) (x₀ : X), Tendsto x atTop (𝓝 x₀) →
      TopologicalSpace.seqSetLimsup (fun n ↦ (F (x n) : Set X)) ⊆ (F x₀ : Set X)) :
    IsClosed (setGraph (fun x ↦ (F x : Set X))) := by
  rw [← closure_eq_iff_isClosed]
  ext p₀
  refine ⟨fun hp₀ ↦ ?_, fun hp₀ ↦ subset_closure hp₀⟩
  rw [mem_closure_iff_seq_limit] at hp₀
  obtain ⟨p, hp, hp₀⟩ := hp₀
  have hx : Tendsto (fun n ↦ (p n).1) atTop (𝓝 p₀.1) := continuous_fst.continuousAt.tendsto.comp hp₀
  have hy : Tendsto (fun n ↦ (p n).2) atTop (𝓝 p₀.2) := continuous_snd.continuousAt.tendsto.comp hp₀
  rw [mem_setGraph_iff]
  refine hseq (fun n ↦ (p n).1) p₀.1 hx ?_
  rw [TopologicalSpace.mem_seqSetLimsup_iff_isOpen]
  intro U hU hp₀U
  have hev : ∀ᶠ n in atTop, (p n).2 ∈ U := hy.eventually (hU.mem_nhds hp₀U)
  refine hev.frequently.mono fun n hn ↦ ⟨(p n).2, hn, mem_setGraph_iff.mp (hp n)⟩

private lemma upperHemicontinuous_of_isClosed_setGraph [PseudoMetricSpace X] [CompactSpace X]
    {F : X → TopologicalSpace.NonemptyCompacts X}
    (hcl : IsClosed (setGraph (fun x ↦ (F x : Set X)))) :
    UpperHemicontinuous (fun x ↦ (F x : Set X)) := by
  intro x₀
  refine UpperHemicontinuousAt.of_sequences isCompact_univ.isSeqCompact
    (Filter.Eventually.of_forall fun _ ↦ subset_univ _) ?_
  intro x hx y hy y₀ hy₀
  have hxy : Tendsto (fun n ↦ (x n, y n)) atTop (𝓝 (x₀, y₀)) := hx.prodMk_nhds hy₀
  exact mem_setGraph_iff.mp
    (hcl.mem_of_tendsto hxy (Filter.Eventually.of_forall fun n ↦ mem_setGraph_iff.mpr (hy n)))

/-- Proposition 3.3 (`\label{prop7uh}`): For a compact-valued map `F : X → NonemptyCompacts X`
on a compact metric space, upper hemicontinuity, openness of Vietoris upper subbasic preimages,
the $\limsup$ sequential inclusion, and closedness of the graph are equivalent. -/
theorem tfae_upperHemicontinuous [MetricSpace X] [CompactSpace X]
    (F : X → TopologicalSpace.NonemptyCompacts X) :
    [ UpperHemicontinuous (fun x ↦ (F x : Set X)),
      ∀ V : Set X, IsOpen V → IsOpen (F ⁻¹' TopologicalSpace.NonemptyCompacts.vietorisUpper V),
      ∀ (x : ℕ → X) (x₀ : X), Tendsto x atTop (𝓝 x₀) →
        TopologicalSpace.seqSetLimsup (fun n ↦ (F (x n) : Set X)) ⊆ (F x₀ : Set X),
      IsClosed (setGraph (fun x ↦ (F x : Set X)))
    ].TFAE := by
  tfae_have 1 ↔ 2 := upperHemicontinuous_iff_vietorisUpper F
  tfae_have 1 → 3 := fun hF x x₀ hx ↦ seqSetLimsup_subset_of_upperHemicontinuous hF hx
  tfae_have 3 → 4 := isClosed_setGraph_of_seqSetLimsup_subset
  tfae_have 4 → 1 := upperHemicontinuous_of_isClosed_setGraph
  tfae_finish

/-- Proposition 3.3 (`\label{prop7uh}`, (1) ↔ (2)). -/
theorem upperHemicontinuous_iff_forall_isOpen_preimage_vietorisUpper [MetricSpace X]
    [CompactSpace X] (F : X → TopologicalSpace.NonemptyCompacts X) :
    UpperHemicontinuous (fun x ↦ (F x : Set X)) ↔
      ∀ V : Set X, IsOpen V → IsOpen (F ⁻¹' TopologicalSpace.NonemptyCompacts.vietorisUpper V) :=
  (tfae_upperHemicontinuous F).out 1 2

/-- Proposition 3.3 (`\label{prop7uh}`, (1) ↔ (3)). -/
theorem upperHemicontinuous_iff_forall_tendsto_seqSetLimsup_subset [MetricSpace X] [CompactSpace X]
    (F : X → TopologicalSpace.NonemptyCompacts X) :
    UpperHemicontinuous (fun x ↦ (F x : Set X)) ↔
      ∀ (x : ℕ → X) (x₀ : X), Tendsto x atTop (𝓝 x₀) →
        TopologicalSpace.seqSetLimsup (fun n ↦ (F (x n) : Set X)) ⊆ (F x₀ : Set X) :=
  (tfae_upperHemicontinuous F).out 1 3

/-- Proposition 3.3 (`\label{prop7uh}`, (1) ↔ (4)). -/
theorem upperHemicontinuous_iff_isClosed_setGraph [MetricSpace X] [CompactSpace X]
    (F : X → TopologicalSpace.NonemptyCompacts X) :
    UpperHemicontinuous (fun x ↦ (F x : Set X)) ↔
      IsClosed (setGraph (fun x ↦ (F x : Set X))) :=
  (tfae_upperHemicontinuous F).out 1 4

end SemicontinuityCharacterizations

section VietorisClosedImageAndJonesT

variable {X : Type*}

/-- Remark 3.4: `F : X → NonemptyCompacts X` is Vietoris continuous (both upper and lower
hemicontinuous) if and only if `F` is continuous with respect to the Vietoris topology on
`NonemptyCompacts X`. -/
theorem isVietorisContinuous_iff_continuous [TopologicalSpace X]
    (F : X → TopologicalSpace.NonemptyCompacts X) :
    IsVietorisContinuous (fun x ↦ (F x : Set X)) ↔ Continuous F := by
  rw [isVietorisContinuous_iff, upperHemicontinuous_iff_vietorisUpper,
    lowerHemicontinuous_iff_vietorisLower]
  constructor
  · rintro ⟨hU, hL⟩
    rw [TopologicalSpace.NonemptyCompacts.isTopologicalBasis_vietorisBasicBasis.continuous_iff]
    rintro B hB
    obtain ⟨k, -, U, hUopen, rfl⟩ :=
      TopologicalSpace.NonemptyCompacts.mem_vietorisBasicBasis_iff.mp hB
    have hpre : F ⁻¹' TopologicalSpace.NonemptyCompacts.vietorisBasic U =
        (F ⁻¹' TopologicalSpace.NonemptyCompacts.vietorisUpper (⋃ j, U j)) ∩
          ⋂ j, F ⁻¹' TopologicalSpace.NonemptyCompacts.vietorisLower (U j) := by
      ext x
      simp [TopologicalSpace.NonemptyCompacts.mem_vietorisBasic_iff,
        TopologicalSpace.NonemptyCompacts.mem_vietorisUpper_iff,
        TopologicalSpace.NonemptyCompacts.mem_vietorisLower_iff]
    rw [hpre]
    exact (hU _ (isOpen_iUnion hUopen)).inter
      (isOpen_iInter_of_finite fun j ↦ hL _ (hUopen j))
  · intro hF
    exact ⟨fun V hV ↦ (TopologicalSpace.NonemptyCompacts.isOpen_vietorisUpper hV).preimage hF,
      fun V hV ↦ (TopologicalSpace.NonemptyCompacts.isOpen_vietorisLower hV).preimage hF⟩

/-- Remark 3.5 (compactness): The image `setImage F A` of a compact set `A` under an upper
hemicontinuous compact-valued map `F` is compact. -/
theorem isCompact_setImage_of_upperHemicontinuous [TopologicalSpace X]
    {F : X → TopologicalSpace.NonemptyCompacts X}
    (hF : UpperHemicontinuous (fun x ↦ (F x : Set X)))
    {A : Set X} (hA : IsCompact A) :
    IsCompact (setImage (fun x ↦ (F x : Set X)) A) := by
  refine isCompact_iff_finite_subcover.mpr fun U hU hcov ↦ ?_
  have hx_fin : ∀ x ∈ A, ∃ s : Finset _, (F x : Set X) ⊆ ⋃ i ∈ s, U i := by
    intro x hxA
    refine (F x).isCompact.elim_finite_subcover U hU fun y hy ↦ ?_
    exact hcov (mem_setImage_iff.mpr ⟨x, hxA, hy⟩)
  choose s hs using fun x : A ↦ hx_fin x.1 x.2
  let W : A → Set X := fun x ↦ {z : X | (F z : Set X) ⊆ ⋃ i ∈ s x, U i}
  have hW_open : ∀ x : A, IsOpen (W x) := fun x ↦
    (upperHemicontinuous_iff_isOpen_preimage_Iic.mp hF) _
      (isOpen_biUnion fun i _ ↦ hU i)
  have hA_cov : A ⊆ ⋃ x : A, W x := fun z hz ↦
    mem_iUnion.mpr ⟨⟨z, hz⟩, hs ⟨z, hz⟩⟩
  obtain ⟨t, ht⟩ := hA.elim_finite_subcover W hW_open hA_cov
  classical
  refine ⟨t.biUnion s, fun y hy ↦ ?_⟩
  obtain ⟨z, hzA, hyFz⟩ := mem_setImage_iff.mp hy
  obtain ⟨a, hat, hza⟩ := mem_iUnion₂.mp (ht hzA)
  obtain ⟨i, his, hyUi⟩ := mem_iUnion₂.mp (hza hyFz)
  exact mem_iUnion₂.mpr ⟨i, Finset.mem_biUnion.mpr ⟨a, hat, his⟩, hyUi⟩

/-- Remark 3.5: If `F : X → NonemptyCompacts X` is upper hemicontinuous and `A` is nonempty and
compact, then `setImage (fun x ↦ (F x : Set X)) A` belongs to `NonemptyCompacts X`. -/
@[expose] def setImageNonemptyCompacts [TopologicalSpace X]
    (F : X → TopologicalSpace.NonemptyCompacts X) (A : Set X)
    (hF : UpperHemicontinuous (fun x ↦ (F x : Set X)))
    (hA_ne : A.Nonempty) (hA_comp : IsCompact A) :
    TopologicalSpace.NonemptyCompacts X where
  carrier := setImage (fun x ↦ (F x : Set X)) A
  isCompact' := isCompact_setImage_of_upperHemicontinuous hF hA_comp
  nonempty' := by
    obtain ⟨a, ha⟩ := hA_ne
    obtain ⟨y, hy⟩ := (F a).nonempty
    exact ⟨y, mem_setImage_iff.mpr ⟨a, ha, hy⟩⟩

lemma setImageNonemptyCompacts_def [TopologicalSpace X]
    (F : X → TopologicalSpace.NonemptyCompacts X) (A : Set X)
    (hF : UpperHemicontinuous (fun x ↦ (F x : Set X)))
    (hA_ne : A.Nonempty) (hA_comp : IsCompact A) :
    (setImageNonemptyCompacts F A hF hA_ne hA_comp : Set X) =
      setImage (fun x ↦ (F x : Set X)) A := by rfl

@[simp, grind =]
lemma coe_setImageNonemptyCompacts [TopologicalSpace X]
    (F : X → TopologicalSpace.NonemptyCompacts X) (A : Set X)
    (hF : UpperHemicontinuous (fun x ↦ (F x : Set X)))
    (hA_ne : A.Nonempty) (hA_comp : IsCompact A) :
    (setImageNonemptyCompacts F A hF hA_ne hA_comp : Set X) =
      setImage (fun x ↦ (F x : Set X)) A := by rfl

/-- Extensive property of Jones' set function: `A ⊆ jonesT A` for any subset `A : Set X`. -/
theorem subset_jonesT [TopologicalSpace X] (A : Set X) : A ⊆ jonesT A :=
  fun x hx ↦ mem_jonesT_iff.mpr fun _ _ hxW ↦ ⟨x, interior_subset hxW, hx⟩

/-- For any subset `A : Set X`, `jonesT A` is closed in `X`. -/
theorem isClosed_jonesT [TopologicalSpace X] (A : Set X) : IsClosed (jonesT A) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y hy
  rw [mem_compl_iff, mem_jonesT_iff, not_forall] at hy
  obtain ⟨W, hW⟩ := hy
  rw [not_imp] at hW
  obtain ⟨hW_cont, hW⟩ := hW
  rw [not_imp] at hW
  obtain ⟨hyW, hdisj⟩ := hW
  refine Filter.mem_of_superset (isOpen_interior.mem_nhds hyW) fun z hz hzT ↦ ?_
  exact hdisj (mem_jonesT_iff.mp hzT W hW_cont hz)

/-- Nonemptiness of `jonesT A` whenever `A` is nonempty. -/
theorem nonempty_jonesT_of_nonempty [TopologicalSpace X] {A : Set X} (hA : A.Nonempty) :
    (jonesT A).Nonempty :=
  hA.mono (subset_jonesT A)

/-- Remark 3.6 (nonemptiness): For every point `x : X`, `x ∈ jonesT {x}` and hence
`jonesT {x}` is nonempty. -/
theorem nonempty_jonesT_singleton [TopologicalSpace X] (x : X) :
    (jonesT {x}).Nonempty :=
  nonempty_jonesT_of_nonempty (singleton_nonempty x)

/-- Remark 3.6 (closedness): For every point `x : X`, `jonesT {x}` is closed in `X`. -/
theorem isClosed_jonesT_singleton [TopologicalSpace X] (x : X) :
    IsClosed (jonesT {x}) :=
  isClosed_jonesT {x}

private lemma not_disjoint_split_jonesT [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]
    [T2Space X] {W U₀ V₀ : Set X} (hW : TopologicalSpace.IsContinuum W)
    (hU₀ : IsOpen U₀) (hV₀ : IsOpen V₀) (hcov : jonesT W ⊆ U₀ ∪ V₀)
    (_hU₀ne : (jonesT W ∩ U₀).Nonempty) (hV₀ne : (jonesT W ∩ V₀).Nonempty)
    (hdisj₀ : jonesT W ∩ (U₀ ∩ V₀) = ∅) (hWU₀ : W ⊆ U₀) : False := by
  let A' : Set X := jonesT W \ V₀
  let B' : Set X := jonesT W \ U₀
  have hA'_eq : A' = jonesT W ∩ U₀ := by
    ext z; simp only [A', Set.mem_sdiff, mem_inter_iff]
    refine ⟨fun ⟨hzT, hzV⟩ ↦ ⟨hzT, (hcov hzT).resolve_right hzV⟩, fun ⟨hzT, hzU⟩ ↦
      ⟨hzT, fun hzV ↦ (hdisj₀.subset ⟨hzT, hzU, hzV⟩ : False)⟩⟩
  have hB'_eq : B' = jonesT W ∩ V₀ := by
    ext z; simp only [B', Set.mem_sdiff, mem_inter_iff]
    refine ⟨fun ⟨hzT, hzU⟩ ↦ ⟨hzT, (hcov hzT).resolve_left hzU⟩, fun ⟨hzT, hzV⟩ ↦
      ⟨hzT, fun hzU ↦ (hdisj₀.subset ⟨hzT, hzU, hzV⟩ : False)⟩⟩
  have hA'_cl : IsClosed A' := (isClosed_jonesT W).sdiff hV₀
  have hB'_cl : IsClosed B' := (isClosed_jonesT W).sdiff hU₀
  have hA'B'_disj : Disjoint A' B' := Set.disjoint_left.mpr fun z hzA hzB ↦ by
    rw [hA'_eq] at hzA; exact hzB.2 hzA.2
  have hWA' : W ⊆ A' := fun z hzW ↦ hA'_eq ▸ ⟨subset_jonesT W hzW, hWU₀ hzW⟩
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := normal_separation hA'_cl hB'_cl hA'B'_disj
  have hU_clV : Disjoint U (closure V) := hUV.closure_right hU
  have hfr_not : ∀ z ∈ frontier V, z ∉ jonesT W := by
    intro z hz hzT
    rcases hcov hzT with hzU₀ | hzV₀
    · exact Set.disjoint_left.mp hU_clV (hAU (hA'_eq ▸ ⟨hzT, hzU₀⟩)) hz.1
    · exact hz.2 (hV.interior_eq.symm ▸ hBV (hB'_eq ▸ ⟨hzT, hzV₀⟩))
  have hfr_cov : ∀ z ∈ frontier V,
      ∃ K : Set X, TopologicalSpace.IsContinuum K ∧ z ∈ interior K ∧ Disjoint K W := by
    intro z hz
    have hnot := hfr_not z hz
    rw [mem_jonesT_iff, not_forall] at hnot
    obtain ⟨K, hK⟩ := hnot
    rw [not_imp] at hK
    obtain ⟨hK_cont, hK⟩ := hK
    rw [not_imp] at hK
    obtain ⟨hzK, hKW⟩ := hK
    exact ⟨K, hK_cont, hzK,
      Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hKW)⟩
  choose K hK_cont hzK hKW using fun z : frontier V ↦ hfr_cov z.1 z.2
  have hfr_sub : frontier V ⊆ ⋃ z : frontier V, interior (K z) :=
    fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, hzK ⟨z, hz⟩⟩
  obtain ⟨s, hs⟩ := isClosed_frontier.isCompact.elim_finite_subcover
    (fun z : frontier V ↦ interior (K z)) (fun _ ↦ isOpen_interior) hfr_sub
  let L : Set X := closure V ∪ ⋃ z ∈ s, K z
  have hL_cl : IsClosed L :=
    isClosed_closure.union (s.finite_toSet.isClosed_biUnion fun z _ ↦ (hK_cont z).isClosed)
  have : CompactSpace ↥L := isCompact_iff_compactSpace.mp hL_cl.isCompact
  let K_union : Set ↥L := ((↑) : ↥L → X) ⁻¹' (⋃ z ∈ s, K z)
  have hK_union_cl : IsClosed K_union :=
    (s.finite_toSet.isClosed_biUnion fun z _ ↦ (hK_cont z).isClosed).preimage continuous_subtype_val
  have hcc_hits : ∀ y : ↥L, (connectedComponent y ∩ K_union).Nonempty := by
    intro y
    by_contra hnot
    have hdisj_cc : Disjoint (connectedComponent y) K_union :=
      Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hnot)
    obtain ⟨P, Q, hP_clopen, -, hPQ_disj, hPQ_univ, hyP, hKQ⟩ :=
      TopologicalSpace.exists_isClopen_bipartition_of_saturated_isClosed
        isClosed_connectedComponent hK_union_cl hdisj_cc fun _ hz ↦ by rw [connectedComponent_eq hz]
    let M : Set X := Subtype.val '' P
    have hM_ne : M.Nonempty := ⟨y.1, y, hyP (mem_connectedComponent), rfl⟩
    have hMV : M ⊆ V := by
      rintro _ ⟨p, hpP, rfl⟩
      have hpK : p ∉ K_union := fun hpK ↦ Set.disjoint_left.mp hPQ_disj hpP (hKQ hpK)
      have hp_clV : p.1 ∈ closure V := p.2.resolve_right hpK
      have hp_not_fr : p.1 ∉ frontier V := fun hfr ↦ by
        obtain ⟨z, hzs, hzint⟩ := mem_iUnion₂.mp (hs hfr)
        exact hpK (mem_iUnion₂.mpr ⟨z, hzs, interior_subset hzint⟩)
      have hp_intV : p.1 ∈ interior V := by
        by_contra hnot_int
        exact hp_not_fr ⟨hp_clV, hnot_int⟩
      rwa [hV.interior_eq] at hp_intV
    have hM_cl : IsClosed M :=
      (hP_clopen.isClosed.isCompact.image continuous_subtype_val).isClosed
    have hM_open : IsOpen M := by
      obtain ⟨O, hO_open, hOP⟩ := isOpen_induced_iff.mp hP_clopen.isOpen
      have hMO : M = V ∩ O := by
        ext x; refine ⟨fun hx ↦ ⟨hMV hx, ?_⟩, fun ⟨hxV, hxO⟩ ↦ ?_⟩
        · obtain ⟨p, hpP, rfl⟩ := hx
          rw [← hOP] at hpP; exact hpP
        · have hxL : x ∈ L := Or.inl (subset_closure hxV)
          refine ⟨⟨x, hxL⟩, ?_, rfl⟩
          rw [← hOP]; exact hxO
      rw [hMO]; exact hV.inter hO_open
    have hM_univ : M = Set.univ :=
      (isClopen_iff.mp ⟨hM_cl, hM_open⟩).resolve_left hM_ne.ne_empty
    obtain ⟨w, hwW⟩ := hW.nonempty
    have hwM : w ∈ M := hM_univ.symm ▸ mem_univ w
    exact Set.disjoint_left.mp hUV (hAU (hWA' hwW)) (hMV hwM)
  obtain ⟨b, hbB'⟩ := hB'_eq ▸ hV₀ne
  have hbV : b ∈ V := hBV hbB'
  let b₀ : ↥L := ⟨b, Or.inl (subset_closure hbV)⟩
  let C : Set ↥L := connectedComponent b₀
  have hKz_pre : ∀ z ∈ s, IsPreconnected (((↑) : ↥L → X) ⁻¹' K z) := fun z hzs ↦ by
    have hsub : K z ⊆ L := fun x hx ↦ Or.inr (mem_iUnion₂.mpr ⟨z, hzs, hx⟩)
    rw [← Topology.IsEmbedding.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_self_of_subset_right hsub]
    exact (hK_cont z).isPreconnected
  classical
  let sDisj : Finset (frontier V) := s.filter fun z ↦ Disjoint (((↑) : ↥L → X) ⁻¹' K z) C
  have hsDisj_pt : ∀ z ∈ sDisj, ∃ p : ↥L, p.1 ∈ K z ∧ p ∉ C := by
    intro z hz
    have hzs : z ∈ s := (Finset.mem_filter.mp hz).1
    have hdisj_z : Disjoint (((↑) : ↥L → X) ⁻¹' K z) C := (Finset.mem_filter.mp hz).2
    obtain ⟨x, hxK⟩ := (hK_cont z).nonempty
    have hxL : x ∈ L := Or.inr (mem_iUnion₂.mpr ⟨z, hzs, hxK⟩)
    exact ⟨⟨x, hxL⟩, hxK, Set.disjoint_left.mp hdisj_z hxK⟩
  choose p hpK hpC using fun z : sDisj ↦ hsDisj_pt z.1 z.2
  have hC_compl : Cᶜ = ⋃ z : sDisj, connectedComponent (p z) := by
    ext w; simp only [mem_compl_iff, mem_iUnion]
    refine ⟨fun hwC ↦ ?_, fun ⟨z, hwz⟩ hwc ↦ ?_⟩
    · obtain ⟨c, hcw, hcK⟩ := hcc_hits w
      obtain ⟨z, hzs, hcz⟩ := mem_iUnion₂.mp hcK
      have hcc_eq : connectedComponent c = connectedComponent w := (connectedComponent_eq hcw).symm
      have hcC : c ∉ C := fun hcC ↦ hwC (by
        dsimp [C]
        rw [connectedComponent_eq hcC, hcc_eq]
        exact mem_connectedComponent)
      have hz_disj : Disjoint (((↑) : ↥L → X) ⁻¹' K z) C := by
        refine Set.disjoint_left.mpr fun u huK huC ↦ ?_
        have huc : u ∈ connectedComponent c :=
          (hKz_pre z hzs).subset_connectedComponent hcz huK
        exact hcC (by
          dsimp [C]
          rw [connectedComponent_eq huC, ← connectedComponent_eq huc]
          exact mem_connectedComponent)
      have hz_mem : z ∈ sDisj := Finset.mem_filter.mpr ⟨hzs, hz_disj⟩
      refine ⟨⟨z, hz_mem⟩, ?_⟩
      have hpc : p ⟨z, hz_mem⟩ ∈ connectedComponent c :=
        (hKz_pre z hzs).subset_connectedComponent hcz (hpK ⟨z, hz_mem⟩)
      rw [hcc_eq] at hpc
      exact (connectedComponent_eq hpc).symm ▸ mem_connectedComponent
    · exact hpC z (by
        dsimp [C]
        rw [connectedComponent_eq hwc, ← connectedComponent_eq hwz]
        exact mem_connectedComponent)
  have hC_open : IsOpen C := by
    rw [← isClosed_compl_iff, hC_compl]
    exact isClosed_iUnion_of_finite fun _ ↦ isClosed_connectedComponent
  let Q : Set X := Subtype.val '' C
  have hQ_cont : TopologicalSpace.IsContinuum Q :=
    ⟨⟨b, b₀, mem_connectedComponent, rfl⟩,
      isClosed_connectedComponent.isCompact.image continuous_subtype_val,
      isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn⟩
  have hb_intQ : b ∈ interior Q := by
    obtain ⟨O, hO_open, hOC⟩ := isOpen_induced_iff.mp hC_open
    refine mem_interior.mpr ⟨V ∩ O, fun x ⟨hxV, hxO⟩ ↦ ?_, hV.inter hO_open, hbV, ?_⟩
    · refine ⟨⟨x, Or.inl (subset_closure hxV)⟩, ?_, rfl⟩
      rw [← hOC]; exact hxO
    · change b₀ ∈ ((↑) : ↥L → X) ⁻¹' O
      rw [hOC]; exact mem_connectedComponent
  have hbT : b ∈ jonesT W := (hB'_eq ▸ hbB').1
  obtain ⟨u, huQ, huW⟩ := mem_jonesT_iff.mp hbT Q hQ_cont hb_intQ
  obtain ⟨q, hqC, rfl⟩ := huQ
  rcases q.2 with hq_clV | hq_K
  · exact Set.disjoint_left.mp hU_clV (hAU (hWA' huW)) hq_clV
  · obtain ⟨z, -, hqz⟩ := mem_iUnion₂.mp hq_K
    exact Set.disjoint_left.mp (hKW z) hqz huW

/-- `[MS, Theorem 2.1.27]` (repaired sharp version with `ConnectedSpace X`): If `X` is a
Hausdorff continuum (compact, connected, T2) and `W ⊆ X` is a subcontinuum, then `jonesT W`
is a subcontinuum of `X`. -/
theorem isContinuum_jonesT_of_isContinuum [TopologicalSpace X] [CompactSpace X]
    [ConnectedSpace X] [T2Space X] {W : Set X} (hW : TopologicalSpace.IsContinuum W) :
    TopologicalSpace.IsContinuum (jonesT W) := by
  refine ⟨nonempty_jonesT_of_nonempty hW.nonempty, (isClosed_jonesT W).isCompact,
    ⟨nonempty_jonesT_of_nonempty hW.nonempty, ?_⟩⟩
  by_contra hnot
  simp only [IsPreconnected, not_forall, not_nonempty_iff_eq_empty] at hnot
  obtain ⟨U₀, V₀, hU₀, hV₀, hcov, hU₀ne, hV₀ne, hdisj₀⟩ := hnot
  have hWcov : W ⊆ U₀ ∪ V₀ := (subset_jonesT W).trans hcov
  have hWdisj : W ∩ (U₀ ∩ V₀) = ∅ :=
    eq_empty_of_subset_empty (hdisj₀ ▸ inter_subset_inter_left (U₀ ∩ V₀) (subset_jonesT W))
  rcases isPreconnected_iff_subset_of_disjoint.mp hW.isPreconnected U₀ V₀ hU₀ hV₀ hWcov hWdisj
      with hWU₀ | hWV₀
  · exact not_disjoint_split_jonesT hW hU₀ hV₀ hcov hU₀ne hV₀ne hdisj₀ hWU₀
  · exact not_disjoint_split_jonesT hW hV₀ hU₀ (union_comm U₀ V₀ ▸ hcov) hV₀ne hU₀ne
      (inter_comm U₀ V₀ ▸ hdisj₀) hWV₀

/-- `[MS, Theorem 2.1.27]` for singletons: On a Hausdorff continuum `X`, `jonesT {x}` is a
subcontinuum of `X` for every `x : X`. -/
theorem isContinuum_jonesT_singleton [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]
    [T2Space X] (x : X) : TopologicalSpace.IsContinuum (jonesT ({x} : Set X)) :=
  isContinuum_jonesT_of_isContinuum
    ⟨singleton_nonempty x, isCompact_singleton, isConnected_singleton⟩

/-- Case-1 source erratum counterexample (`main.tex:168--176`): Section 2 states without
connectedness of `X` that if `X` is a compactum and `W` is a subcontinuum of `X`, then
`jonesT W` (and in particular `jonesT {x}`) is a subcontinuum of `X`. On the Cantor compactum
`ℕ → Bool`, `{x}` is a subcontinuum, yet every subcontinuum is a singleton with empty interior,
so `jonesT {x} = Set.univ`, which is disconnected. -/
theorem exists_compactum_not_isContinuum_jonesT_singleton :
    ∃ (X : Type) (_ : MetricSpace X), CompactSpace X ∧ Nontrivial X ∧
      ∃ x : X, TopologicalSpace.IsContinuum ({x} : Set X) ∧
        ¬ TopologicalSpace.IsContinuum (jonesT ({x} : Set X)) := by
  let x₀ : ℕ → Bool := fun _ ↦ false
  refine ⟨ℕ → Bool, PiNat.metricSpace, inferInstance, inferInstance, x₀,
    ⟨singleton_nonempty x₀, isCompact_singleton, isConnected_singleton⟩, fun hcont ↦ ?_⟩
  have hinterior_empty : ∀ W : Set (ℕ → Bool), TopologicalSpace.IsContinuum W →
      interior W = ∅ := by
    intro W hW
    have hsub : W.Subsingleton :=
      TotallyDisconnectedSpace.isTotallyDisconnected_univ W (subset_univ W) hW.isPreconnected
    rw [eq_empty_iff_forall_notMem]
    intro y hy
    have hy_nhds : interior W ∈ 𝓝 y := isOpen_interior.mem_nhds hy
    rw [nhds_pi, Filter.mem_pi] at hy_nhds
    obtain ⟨I, hI_fin, t, ht_nhds, ht_sub⟩ := hy_nhds
    let k : ℕ := hI_fin.toFinset.sup id + 1
    let z : ℕ → Bool := fun i ↦ if i = k then !y k else y i
    have hz_mem : z ∈ interior W := ht_sub fun i hi ↦ by
      have hik : i ≠ k := by
        have hle : i ≤ hI_fin.toFinset.sup id :=
          Finset.le_sup (f := id) (hI_fin.mem_toFinset.mpr hi)
        omega
      simp only [z, hik, ↓reduceIte]
      exact mem_of_mem_nhds (ht_nhds i)
    have hzy : z = y := hsub (interior_subset hz_mem) (interior_subset hy)
    have hzk : z k = !y k := by simp [z]
    have hyk : z k = y k := congrFun hzy k
    rw [hzk] at hyk
    cases h : y k <;> simp [h] at hyk
  have huniv : jonesT ({x₀} : Set (ℕ → Bool)) = Set.univ := by
    ext y
    simp only [mem_jonesT_iff, mem_univ, iff_true]
    intro W hW hyW
    rw [hinterior_empty W hW] at hyW
    exact False.elim hyW
  rw [huniv] at hcont
  have hsub_univ : (Set.univ : Set (ℕ → Bool)).Subsingleton :=
    TotallyDisconnectedSpace.isTotallyDisconnected_univ _ subset_rfl hcont.isPreconnected
  have hne : (fun _ : ℕ ↦ false) ≠ (fun _ : ℕ ↦ true) := fun h ↦ by
    have h0 := congrFun h 0
    cases h0
  exact hne (hsub_univ (mem_univ _) (mem_univ _))

/-- Remark 3.6 (`\label{defTT}`): On a compact topological space `X`, Jones' set function
$T(x) = \mathcal{T}(\{x\})$ takes values in `NonemptyCompacts X`. -/
@[expose] def jonesNonemptyCompact [TopologicalSpace X] [CompactSpace X] (x : X) :
    TopologicalSpace.NonemptyCompacts X where
  carrier := jonesT {x}
  isCompact' := (isClosed_jonesT_singleton x).isCompact
  nonempty' := nonempty_jonesT_singleton x

lemma jonesNonemptyCompact_def [TopologicalSpace X] [CompactSpace X] :
    (fun x : X ↦ (jonesNonemptyCompact x : Set X)) = fun x ↦ jonesT {x} := by rfl

@[simp, grind =]
lemma coe_jonesNonemptyCompact [TopologicalSpace X] [CompactSpace X] (x : X) :
    (jonesNonemptyCompact x : Set X) = jonesT {x} := by rfl

/-- Remark 3.6 (`\label{defTT}`): On a compact Hausdorff space `X` (in particular, any compactum),
the set-valued map $T(x) = \mathcal{T}(\{x\})$ is upper hemicontinuous. -/
theorem upperHemicontinuous_jonesT_singleton [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    UpperHemicontinuous (fun x : X ↦ jonesT {x}) := by
  rw [upperHemicontinuous_iff_forall_isOpen]
  intro x V hV hxV
  have hcov : ∀ y ∈ Vᶜ, ∃ W : Set X,
      TopologicalSpace.IsContinuum W ∧ y ∈ interior W ∧ x ∉ W := by
    intro y hyV
    have hyT : y ∉ jonesT {x} := fun hyT ↦ hyV (hxV hyT)
    rw [mem_jonesT_iff, not_forall] at hyT
    obtain ⟨W, hW⟩ := hyT
    rw [not_imp] at hW
    obtain ⟨hW_sub, hW⟩ := hW
    rw [not_imp] at hW
    obtain ⟨hyW, hdisj⟩ := hW
    refine ⟨W, hW_sub, hyW, fun hxW ↦ hdisj ⟨x, hxW, mem_singleton x⟩⟩
  choose W hW_sub hyW hxW using fun y : (Vᶜ : Set X) ↦ hcov y.1 y.2
  have hV_compl_cov : (Vᶜ : Set X) ⊆ ⋃ y : (Vᶜ : Set X), interior (W y) := fun z hz ↦
    mem_iUnion.mpr ⟨⟨z, hz⟩, hyW ⟨z, hz⟩⟩
  obtain ⟨s, hs⟩ := hV.isClosed_compl.isCompact.elim_finite_subcover
    (fun y : (Vᶜ : Set X) ↦ interior (W y)) (fun _ ↦ isOpen_interior) hV_compl_cov
  let U : Set X := (⋃ y ∈ s, W y)ᶜ
  have hU_open : IsOpen U :=
    (s.finite_toSet.isClosed_biUnion fun y _ ↦ (hW_sub y).isClosed).isOpen_compl
  have hxU : x ∈ U := by
    simp only [U, mem_compl_iff, mem_iUnion, exists_prop, not_exists, not_and]
    exact fun y _ ↦ hxW y
  refine Filter.mem_of_superset (hU_open.mem_nhds hxU) fun z hzU w hwT ↦ ?_
  by_contra hwV
  obtain ⟨y, hys, hwy⟩ := mem_iUnion₂.mp (hs hwV)
  obtain ⟨u, huWy, huz⟩ := mem_jonesT_iff.mp hwT (W y) (hW_sub y) hwy
  rw [mem_singleton_iff] at huz
  subst huz
  exact hzU (mem_iUnion₂.mpr ⟨y, hys, huWy⟩)

end VietorisClosedImageAndJonesT

section CompositionAndIteration

variable {X : Type*}

/-- Composition of upper hemicontinuous set-valued maps is upper hemicontinuous (used in
Theorem 3.7, `\label{theo9iuh67}`). -/
theorem upperHemicontinuous_setMapComp [TopologicalSpace X] {G F : X → Set X}
    (hG : UpperHemicontinuous G) (hF : UpperHemicontinuous F) :
    UpperHemicontinuous (setMapComp G F) := by
  rw [upperHemicontinuous_iff_isOpen_preimage_Iic] at hG hF ⊢
  intro V hV
  have hW_open : IsOpen (G ⁻¹' Iic V) := hG V hV
  have hpre : (setMapComp G F) ⁻¹' Iic V = F ⁻¹' Iic (G ⁻¹' Iic V) := by
    ext x
    simp only [mem_preimage, mem_Iic, setMapComp_def, setImage_def, iUnion_subset_iff]
    rfl
  rw [hpre]
  exact hF (G ⁻¹' Iic V) hW_open

/-- Theorem 3.7 (`\label{theo9iuh67}`): If `F : X → NonemptyCompacts X` is upper hemicontinuous,
then every iterate `setMapIter F n` is upper hemicontinuous for all `n : ℕ`. -/
theorem upperHemicontinuous_setMapIter [TopologicalSpace X]
    (F : X → TopologicalSpace.NonemptyCompacts X)
    (hF : UpperHemicontinuous (fun x ↦ (F x : Set X))) (n : ℕ) :
    UpperHemicontinuous (setMapIter F n) := by
  induction n with
  | zero =>
    rw [show setMapIter F 0 = fun x ↦ {x} from funext fun x ↦ setMapIter_zero F x]
    exact upperHemicontinuous_singleton_id
  | succ n ih =>
    have h_eq : setMapIter F (n + 1) =
        setMapComp (fun x ↦ (F x : Set X)) (setMapIter F n) := by
      ext x y
      simp [setMapComp_def, setMapIter_succ]
    rw [h_eq]
    exact upperHemicontinuous_setMapComp hF ih

/-- Equation (`\label{eqlscr}`) from Theorem 3.8: For set-valued maps `F, G : X → Set X` and
`V : Set X`, `{x | ((G ∘ F)(x) ∩ V).Nonempty} = {x | (F(x) ∩ {y | (G(y) ∩ V).Nonempty}).Nonempty}`.
-/
theorem preimage_setMapComp_vietorisLower (G F : X → Set X) (V : Set X) :
    {x : X | (setMapComp G F x ∩ V).Nonempty} =
      {x : X | (F x ∩ {y : X | (G y ∩ V).Nonempty}).Nonempty} := by
  ext x
  simp only [mem_ofPred_eq, Set.Nonempty, mem_inter_iff, mem_setMapComp_iff]
  constructor
  · rintro ⟨z, ⟨y, hyF, hzG⟩, hzV⟩
    exact ⟨y, hyF, z, hzG, hzV⟩
  · rintro ⟨y, hyF, z, hzG, hzV⟩
    exact ⟨z, ⟨y, hyF, hzG⟩, hzV⟩

/-- Theorem 3.8 (`\label{theo8ucpa3}`): The composition `setMapComp G F` of two lower
hemicontinuous set-valued maps `F, G : X → Set X` is lower hemicontinuous. -/
theorem lowerHemicontinuous_setMapComp [TopologicalSpace X] {G F : X → Set X}
    (hG : LowerHemicontinuous G) (hF : LowerHemicontinuous F) :
    LowerHemicontinuous (setMapComp G F) := by
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty] at hG hF ⊢
  intro V hV
  rw [preimage_setMapComp_vietorisLower]
  exact hF _ (hG V hV)

/-- Theorem 3.9 (`\label{theo9yr34rs}`): If `F : X → NonemptyCompacts X` is lower hemicontinuous,
then every iterate `setMapIter F n` is lower hemicontinuous for all `n : ℕ`. -/
theorem lowerHemicontinuous_setMapIter [TopologicalSpace X]
    (F : X → TopologicalSpace.NonemptyCompacts X)
    (hF : LowerHemicontinuous (fun x ↦ (F x : Set X))) (n : ℕ) :
    LowerHemicontinuous (setMapIter F n) := by
  induction n with
  | zero =>
    rw [show setMapIter F 0 = fun x ↦ {x} from funext fun x ↦ setMapIter_zero F x]
    exact lowerHemicontinuous_singleton_id
  | succ n ih =>
    have h_eq : setMapIter F (n + 1) =
        setMapComp (fun x ↦ (F x : Set X)) (setMapIter F n) := by
      ext x y
      simp [setMapComp_def, setMapIter_succ]
    rw [h_eq]
    exact lowerHemicontinuous_setMapComp hF ih

/-- Corollary 3.10: If `F : X → NonemptyCompacts X` is Vietoris continuous, then every iterate
`setMapIter F n` is Vietoris continuous for all `n : ℕ`. -/
theorem isVietorisContinuous_setMapIter [TopologicalSpace X]
    (F : X → TopologicalSpace.NonemptyCompacts X)
    (hF : IsVietorisContinuous (fun x ↦ (F x : Set X))) (n : ℕ) :
    IsVietorisContinuous (setMapIter F n) := by
  rw [isVietorisContinuous_iff] at hF ⊢
  exact ⟨upperHemicontinuous_setMapIter F hF.1 n, lowerHemicontinuous_setMapIter F hF.2 n⟩

end CompositionAndIteration

end Papers.arxiv_2507_12272
