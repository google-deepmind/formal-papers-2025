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
import Papers.arxiv_2507_12272.Semicontinuity
import Mathlib.Topology.Baire.Lemmas

/-!
# Dense Orbits, Transitivity, and Minimality for Set-Valued Maps

This module formalizes Section 5 of `arXiv:2507.12272` under standard Lean axioms, establishing
the implications among dense orbits, transitivity, and weak dense orbits (Proposition 5.1), the
separating counterexample of Remark 5.2, and the equivalence between dense minimality and weak
dense minimality together with its transitivity corollary (Theorem 5.5 and Corollary 5.6). Examples
5.3 and 5.4 are formalized in `ProngTransitivity` and `TwoSlopeTransitivity`.

## Main declarations

- Proposition 5.1 (`\label{proptgf6r}`): `isSetTransitive_of_exists_hasSetDenseOrbit`,
  `hasSetWeakDenseOrbit_of_hasSetDenseOrbit`,
  `exists_hasSetWeakDenseOrbit_of_isSetTransitive_of_lowerHemicontinuous`, and
  `exists_hasSetWeakDenseOrbit_of_isSetTransitive`.
- Remark 5.2: `remark52Map`, `coe_remark52Map_one`, `coe_remark52Map_of_ne_one`,
  `upperHemicontinuous_remark52Map`, `hasSetWeakDenseOrbit_remark52Map_one`,
  `not_isSetTransitive_remark52Map`, and `not_exists_hasSetDenseOrbit_remark52Map`.
- Theorem 5.5 (`\label{theodminimal}`) & Corollary 5.6:
  `isSetDenseMinimal_iff_isSetWeakDenseMinimal` and `isSetTransitive_of_isSetWeakDenseMinimal`.

## Source correspondence

- `arXiv:2507.12272`, Section 5 (`\label{DensOrbTrans}`): Proposition 5.1 (`\label{proptgf6r}`),
  Remark 5.2, Theorem 5.5 (`\label{theodminimal}`), and Corollary 5.6.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_12272

open Set Filter Topology

section Proposition51

private lemma nonempty_diff_finset_of_perfectSpace {X : Type*} [TopologicalSpace X] [T1Space X]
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
        rw [inter_comm]; exact inter_mem_nhdsWithin _ (hV'open.mem_nhds hy)
      exact hnb.nonempty_of_mem hmem
    · exact ⟨y, hy, hya⟩

/-- **Proposition 5.1 (`\label{proptgf6r}`, `(1) → (2)`)**: On a `T1` space without isolated
points, if some point has a dense orbit under `F`, then `F` is transitive. -/
theorem isSetTransitive_of_exists_hasSetDenseOrbit {X : Type*} [TopologicalSpace X] [T1Space X]
    [PerfectSpace X] {F : X → TopologicalSpace.NonemptyCompacts X}
    (h : ∃ p : X, HasSetDenseOrbit F p) : IsSetTransitive F := by
  classical
  obtain ⟨p, hpd⟩ := h
  obtain ⟨x, hx_orb, hx_dense⟩ := hasSetDenseOrbit_iff.mp hpd
  rw [isSetTransitive_iff]
  intro U V hU hUne hV hVne
  obtain ⟨_, hxU, k, rfl⟩ := dense_iff_inter_open.mp hx_dense U hU hUne
  let S : Finset X := Finset.univ.image (fun i : Fin (k + 1) ↦ x i.1)
  obtain ⟨_, ⟨hxlV, hxl_not_S⟩, l, rfl⟩ := dense_iff_inter_open.mp hx_dense
    (V \ (S : Set X)) (hV.sdiff S.finite_toSet.isClosed)
    (nonempty_diff_finset_of_perfectSpace hV hVne S)
  have hkl : k < l := by
    by_contra! hle
    exact hxl_not_S (Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨⟨l, Nat.lt_succ_of_le hle⟩, Finset.mem_univ _, rfl⟩))
  let y : ℕ → X := fun n ↦ x (k + n)
  have hy_orb : y ∈ orbitSet (fun z ↦ (F z : Set X)) (x k) :=
    mem_orbitSet_iff.mpr ⟨by simp [y],
      fun n ↦ by simpa [y, Nat.add_assoc] using (mem_orbitSet_iff.mp hx_orb).2 (k + n)⟩
  have hym : y (l - k) = x l := by dsimp [y]; rw [Nat.add_sub_cancel' (Nat.le_of_lt hkl)]
  exact ⟨x k, hxU, l - k, Nat.sub_pos_of_lt hkl,
    ⟨x l, (mem_setMapIter_iff_exists_orbit F).mpr ⟨y, hy_orb, hym⟩, hxlV⟩⟩

/-- **Proposition 5.1 (`\label{proptgf6r}`, `(1) → (3)`)**: On a `T1` space without isolated
points, every point with a dense orbit under `F` has a weak dense orbit. -/
theorem hasSetWeakDenseOrbit_of_hasSetDenseOrbit {X : Type*} [TopologicalSpace X] [T1Space X]
    [PerfectSpace X] {F : X → TopologicalSpace.NonemptyCompacts X} {p : X}
    (hp : HasSetDenseOrbit F p) : HasSetWeakDenseOrbit F p := by
  rw [hasSetWeakDenseOrbit_iff]
  obtain ⟨x, hx_orb, hx_dense⟩ := hasSetDenseOrbit_iff.mp hp
  intro U hU hUne
  have hU'_ne : (U \ {x 0}).Nonempty := by
    simpa using nonempty_diff_finset_of_perfectSpace hU hUne {x 0}
  obtain ⟨_, ⟨hxkU, hxk_ne⟩, k, rfl⟩ :=
    dense_iff_inter_open.mp hx_dense (U \ {x 0}) (hU.sdiff isClosed_singleton) hU'_ne
  have hk_pos : 0 < k := by
    by_contra! hk0
    obtain rfl : k = 0 := by omega
    exact hxk_ne rfl
  exact ⟨k, hk_pos, ⟨x k, (mem_setMapIter_iff_exists_orbit F).mpr ⟨x, hx_orb, rfl⟩, hxkU⟩⟩

/-- **Proposition 5.1 (`\label{proptgf6r}`, `(2) → (3)` under lower hemicontinuity)**: On a
nonempty compact metric space, if `F` is lower hemicontinuous and transitive, then there exists a
point `p : X` with a weak dense orbit. -/
theorem exists_hasSetWeakDenseOrbit_of_isSetTransitive_of_lowerHemicontinuous {X : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X]
    {F : X → TopologicalSpace.NonemptyCompacts X}
    (hF : LowerHemicontinuous (fun x ↦ (F x : Set X)))
    (htrans : IsSetTransitive F) : ∃ p : X, HasSetWeakDenseOrbit F p := by
  obtain ⟨B, hB_cnt, hB_nempty, hB⟩ := TopologicalSpace.exists_countable_basis X
  have hB_ne : B.Nonempty := by
    obtain ⟨U, hUB, -, -⟩ := hB.exists_nonempty_subset univ_nonempty isOpen_univ; exact ⟨U, hUB⟩
  obtain ⟨U, hU_range⟩ := hB_cnt.exists_eq_range hB_ne
  have hU_mem : ∀ n : ℕ, U n ∈ B := fun n ↦ hU_range ▸ mem_range_self n
  have hU_open : ∀ n : ℕ, IsOpen (U n) := fun n ↦ hB.isOpen (hU_mem n)
  have hU_ne : ∀ n : ℕ, (U n).Nonempty := fun n ↦
    nonempty_iff_ne_empty.mpr fun h ↦ hB_nempty (h ▸ hU_mem n)
  let W : ℕ → Set X := fun n ↦ ⋃ k : ℕ, {x : X | (setMapIter F (k + 1) x ∩ U n).Nonempty}
  have hW_open : ∀ n : ℕ, IsOpen (W n) := fun n ↦ isOpen_iUnion fun k ↦
    (lowerHemicontinuous_iff_isOpen_inter_nonempty.mp
      (lowerHemicontinuous_setMapIter F hF (k + 1))) (U n) (hU_open n)
  have hW_dense : ∀ n : ℕ, Dense (W n) := fun n ↦ dense_iff_inter_open.mpr fun V hV hVne ↦ by
    obtain ⟨x, hxV, k, hk_pos, hkx⟩ :=
      isSetTransitive_iff.mp htrans V (U n) hV hVne (hU_open n) (hU_ne n)
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact ⟨x, hxV, mem_iUnion.mpr ⟨m, hkx⟩⟩
  obtain ⟨p, -, hp⟩ := dense_iff_inter_open.mp
    (dense_iInter_of_isOpen_nat hW_open hW_dense) univ isOpen_univ univ_nonempty
  refine ⟨p, hasSetWeakDenseOrbit_iff.mpr fun V hV ⟨z, hzV⟩ ↦ ?_⟩
  obtain ⟨B₀, hB₀B, hzB₀, hB₀V⟩ := hB.exists_subset_of_mem_open hzV hV
  rw [hU_range, mem_range] at hB₀B
  obtain ⟨n, rfl⟩ := hB₀B
  obtain ⟨k, y, hy_iter, hyU⟩ := mem_iUnion.mp (mem_iInter.mp hp n)
  exact ⟨k + 1, Nat.succ_pos k, ⟨y, hy_iter, hB₀V hyU⟩⟩

/-- **Proposition 5.1 (`\label{proptgf6r}`, `(2) → (3)`)**: On a nonempty compact metric space,
if `F` is Vietoris continuous and transitive, then there exists a point `p : X` with a weak
dense orbit. -/
theorem exists_hasSetWeakDenseOrbit_of_isSetTransitive {X : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X]
    {F : X → TopologicalSpace.NonemptyCompacts X}
    (hF : IsVietorisContinuous (fun x ↦ (F x : Set X)))
    (htrans : IsSetTransitive F) : ∃ p : X, HasSetWeakDenseOrbit F p :=
  exists_hasSetWeakDenseOrbit_of_isSetTransitive_of_lowerHemicontinuous
    (isVietorisContinuous_iff.mp hF).2 htrans

end Proposition51

section Remark52

/-- **Remark 5.2**: The upper semicontinuous map $F : [0, 1] \to 2^{[0, 1]}$ defined by
$F(t) = \{t\}$ for $t \in [0, 1)$ and $F(1) = [0, 1]$. -/
noncomputable def remark52Map (t : unitInterval) :
    TopologicalSpace.NonemptyCompacts unitInterval :=
  let _ := Classical.decEq unitInterval
  if t = 1 then ⟨⟨Set.univ, isCompact_univ⟩, Set.univ_nonempty⟩
  else ⟨⟨{t}, isCompact_singleton⟩, Set.singleton_nonempty t⟩

@[simp]
theorem coe_remark52Map_one : (remark52Map 1 : Set unitInterval) = Set.univ := by
  simp [remark52Map]

theorem coe_remark52Map_of_ne_one {t : unitInterval} (ht : t ≠ 1) :
    (remark52Map t : Set unitInterval) = {t} := by
  simp [remark52Map, ht]

/-- **Remark 5.2**: `remark52Map` is upper semicontinuous on `[0, 1]`. -/
theorem upperHemicontinuous_remark52Map :
    UpperHemicontinuous (fun t ↦ (remark52Map t : Set unitInterval)) := by
  refine upperHemicontinuous_iff_forall_isOpen.mpr fun t u hu hsub ↦ ?_
  by_cases ht : t = 1
  · subst ht; rw [coe_remark52Map_one, univ_subset_iff] at hsub
    exact Filter.Eventually.of_forall fun t' ↦ by simp [hsub]
  · rw [coe_remark52Map_of_ne_one ht, singleton_subset_iff] at hsub
    refine Filter.mem_of_superset
      ((isClosed_singleton.isOpen_compl.inter hu).mem_nhds ⟨ht, hsub⟩) fun t' ht' ↦ ?_
    change (remark52Map t' : Set unitInterval) ⊆ u
    rw [coe_remark52Map_of_ne_one ht'.1, singleton_subset_iff]; exact ht'.2

private lemma setMapIter_remark52Map_of_ne_one {t : unitInterval} (ht : t ≠ 1) (k : ℕ) :
    setMapIter remark52Map k t = {t} := by
  induction k with
  | zero => exact setMapIter_zero remark52Map t
  | succ k ih =>
    rw [setMapIter_succ, ih]; ext z
    simp only [mem_setImage_iff, mem_singleton_iff, exists_eq_left, coe_remark52Map_of_ne_one ht]

/-- **Remark 5.2**: The endpoint `1 ∈ [0, 1]` has a weak dense orbit under `remark52Map`. -/
theorem hasSetWeakDenseOrbit_remark52Map_one : HasSetWeakDenseOrbit remark52Map 1 :=
  hasSetWeakDenseOrbit_iff.mpr fun U _ hUne ↦
    ⟨1, zero_lt_one, by rw [setMapIter_one, coe_remark52Map_one, univ_inter]; exact hUne⟩

/-- **Remark 5.2**: `remark52Map` is not transitive on `[0, 1]`. -/
theorem not_isSetTransitive_remark52Map : ¬ IsSetTransitive remark52Map := by
  intro htrans
  rw [isSetTransitive_iff] at htrans
  let p₀ : unitInterval := 0
  let p₁ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  obtain ⟨x, hxU, k, _, y, hy_iter, hyV⟩ := htrans (Metric.ball p₀ (1 / 4)) (Metric.ball p₁ (1 / 4))
    Metric.isOpen_ball ⟨p₀, Metric.mem_ball_self (by norm_num)⟩
    Metric.isOpen_ball ⟨p₁, Metric.mem_ball_self (by norm_num)⟩
  have hx_lt : (x : ℝ) < 1 / 4 := by
    have hdist : dist x p₀ < 1 / 4 := Metric.mem_ball.mp hxU
    rw [Subtype.dist_eq, Real.dist_eq] at hdist
    simpa [p₀, abs_of_nonneg x.2.1] using hdist
  have hx_ne : x ≠ 1 := fun hx1 ↦ by have : (x : ℝ) = 1 := congrArg Subtype.val hx1; linarith
  rw [setMapIter_remark52Map_of_ne_one hx_ne k, mem_singleton_iff] at hy_iter
  subst y
  have hdist1 : dist x p₁ < 1 / 4 := Metric.mem_ball.mp hyV
  rw [Subtype.dist_eq, Real.dist_eq] at hdist1
  have habs := abs_lt.mp hdist1
  change -(1 / 4) < (x : ℝ) - 1 / 2 ∧ (x : ℝ) - 1 / 2 < 1 / 4 at habs
  linarith

/-- **Remark 5.2**: No point of `[0, 1]` has a dense orbit under `remark52Map`. -/
theorem not_exists_hasSetDenseOrbit_remark52Map :
    ¬ ∃ p : unitInterval, HasSetDenseOrbit remark52Map p :=
  fun h ↦ not_isSetTransitive_remark52Map (isSetTransitive_of_exists_hasSetDenseOrbit h)

end Remark52

section Theorem55AndCorollary56

private structure OrbitChain {X : Type*} [TopologicalSpace X]
    (F : X → TopologicalSpace.NonemptyCompacts X) (x : X) (U : ℕ → Set X) (m : ℕ) where
  len : ℕ
  len_ge : m ≤ len
  pts : Fin (len + 1) → X
  start_eq : pts 0 = x
  step_mem : ∀ i : Fin len, pts i.succ ∈ (F (pts i.castSucc) : Set X)
  hits : ∀ j < m, ∃ r : Fin (len + 1), pts r ∈ U j

private noncomputable def extendOrbitChain {X : Type*} [TopologicalSpace X]
    {F : X → TopologicalSpace.NonemptyCompacts X} {x : X} {U : ℕ → Set X}
    (hweak : IsSetWeakDenseMinimal F) (hU_open : ∀ n : ℕ, IsOpen (U n))
    (hU_ne : ∀ n : ℕ, (U n).Nonempty) {m : ℕ} (c : OrbitChain F x U m) :
    OrbitChain F x U (m + 1) := by
  have hex : ∃ k : ℕ, 0 < k ∧ (setMapIter F k (c.pts (Fin.last c.len)) ∩ U m).Nonempty :=
    hasSetWeakDenseOrbit_iff.mp (isSetWeakDenseMinimal_iff.mp hweak _) (U m) (hU_open m) (hU_ne m)
  let k : ℕ := Classical.choose hex
  have hk_spec := Classical.choose_spec hex
  let w : X := Classical.choose hk_spec.2
  have hw_spec := Classical.choose_spec hk_spec.2
  have horb_ex : ∃ orb ∈ orbitSet (fun z ↦ (F z : Set X)) (c.pts (Fin.last c.len)), orb k = w :=
    (mem_setMapIter_iff_exists_orbit F).mp hw_spec.1
  let orb : ℕ → X := Classical.choose horb_ex
  have horb_spec := Classical.choose_spec horb_ex
  have horb_mem := mem_orbitSet_iff.mp horb_spec.1
  refine
    { len := c.len + k
      len_ge := by have := c.len_ge; have := hk_spec.1; omega
      pts := fun i ↦
        if hi : i.1 ≤ c.len then c.pts ⟨i.1, Nat.lt_succ_of_le hi⟩ else orb (i.1 - c.len)
      start_eq := by simp [c.start_eq]
      step_mem := fun i ↦ by
        by_cases h1 : i.1 + 1 ≤ c.len
        · have h2 : i.1 ≤ c.len := by omega
          simp only [Fin.val_succ, h1, ↓reduceDIte, Fin.val_castSucc, h2]
          exact c.step_mem ⟨i.1, by omega⟩
        · by_cases heq : i.1 = c.len
          · have h2 : i.1 ≤ c.len := by omega
            simp only [Fin.val_succ, h1, ↓reduceDIte, show i.1 + 1 - c.len = 1 by omega,
              Fin.val_castSucc, h2]
            have hfin : (⟨i.1, Nat.lt_succ_of_le h2⟩ : Fin (c.len + 1)) = Fin.last c.len :=
              Fin.ext heq
            have hpts : c.pts ⟨i.1, Nat.lt_succ_of_le h2⟩ = orb 0 :=
              (congrArg c.pts hfin).trans horb_mem.1.symm
            rw [hpts]
            exact horb_mem.2 0
          · have h2 : ¬ (i.1 ≤ c.len) := by omega
            simp only [Fin.val_succ, h1, ↓reduceDIte,
              show i.1 + 1 - c.len = (i.1 - c.len) + 1 by omega, Fin.val_castSucc, h2]
            exact horb_mem.2 (i.1 - c.len)
      hits := fun j hj ↦ by
        by_cases hjm : j < m
        · obtain ⟨r, hr⟩ := c.hits j hjm
          have hle : r.1 ≤ c.len := Nat.le_of_lt_succ r.2
          exact ⟨⟨r.1, by omega⟩, by simpa [hle] using hr⟩
        · have hjeq : j = m := by omega
          rw [hjeq]
          have hnot : ¬ (c.len + k ≤ c.len) := by have := hk_spec.1; omega
          refine ⟨Fin.last (c.len + k), ?_⟩
          simp only [Fin.val_last, hnot, ↓reduceDIte, show c.len + k - c.len = k by omega]
          have horb_eq : Classical.choose horb_ex k = w := horb_spec.2
          change Classical.choose horb_ex k ∈ U m
          rw [horb_eq]; exact hw_spec.2 }

private lemma extendOrbitChain_len_le {X : Type*} [TopologicalSpace X]
    {F : X → TopologicalSpace.NonemptyCompacts X} {x : X} {U : ℕ → Set X}
    (hweak : IsSetWeakDenseMinimal F) (hU_open : ∀ n : ℕ, IsOpen (U n))
    (hU_ne : ∀ n : ℕ, (U n).Nonempty) {m : ℕ} (c : OrbitChain F x U m) :
    c.len ≤ (extendOrbitChain hweak hU_open hU_ne c).len :=
  Nat.le_add_right _ _

private lemma extendOrbitChain_pts_eq {X : Type*} [TopologicalSpace X]
    {F : X → TopologicalSpace.NonemptyCompacts X} {x : X} {U : ℕ → Set X}
    (hweak : IsSetWeakDenseMinimal F) (hU_open : ∀ n : ℕ, IsOpen (U n))
    (hU_ne : ∀ n : ℕ, (U n).Nonempty) {m : ℕ} (c : OrbitChain F x U m)
    {i : ℕ} (hi : i ≤ c.len) :
    (extendOrbitChain hweak hU_open hU_ne c).pts
        ⟨i, Nat.lt_succ_of_le (le_trans hi (extendOrbitChain_len_le hweak hU_open hU_ne c))⟩ =
      c.pts ⟨i, Nat.lt_succ_of_le hi⟩ := by
  simp [extendOrbitChain, hi]

/-- **Theorem 5.5 (`\label{theodminimal}`)**: On a compact metric space, a compact-valued map `F`
is dense minimal if and only if it is weak dense minimal (in particular for upper semicontinuous
maps). -/
theorem isSetDenseMinimal_iff_isSetWeakDenseMinimal {X : Type*} [MetricSpace X] [CompactSpace X]
    {F : X → TopologicalSpace.NonemptyCompacts X} :
    IsSetDenseMinimal F ↔ IsSetWeakDenseMinimal F := by
  constructor
  · intro hdmin
    rw [isSetWeakDenseMinimal_iff]
    intro x
    rw [hasSetWeakDenseOrbit_iff]
    intro U hU hUne
    obtain ⟨y, hy_orb, hy_dense⟩ := hasSetDenseOrbit_iff.mp (isSetDenseMinimal_iff.mp hdmin x)
    by_cases hex : ∃ k : ℕ, 0 < k ∧ y k ∈ U
    · obtain ⟨k, hk, hky⟩ := hex
      exact ⟨k, hk, ⟨y k, (mem_setMapIter_iff_exists_orbit F).mpr ⟨y, hy_orb, rfl⟩, hky⟩⟩
    · push Not at hex
      obtain ⟨_, hyk, k, rfl⟩ := dense_iff_inter_open.mp hy_dense U hU hUne
      have hk0 : k = 0 := by by_contra hne; exact hex k (Nat.pos_of_ne_zero hne) hyk
      subst hk0
      obtain ⟨w, hw_orb, hw_dense⟩ :=
        hasSetDenseOrbit_iff.mp (isSetDenseMinimal_iff.mp hdmin (y 1))
      obtain ⟨_, hwm, m, rfl⟩ := dense_iff_inter_open.mp hw_dense U hU hUne
      let z : ℕ → X := fun n ↦ if n = 0 then x else w (n - 1)
      have hz_orb : z ∈ orbitSet (fun u ↦ (F u : Set X)) x := by
        refine mem_orbitSet_iff.mpr ⟨rfl, fun n ↦ ?_⟩
        cases n with
        | zero =>
          dsimp [z]
          rw [(mem_orbitSet_iff.mp hw_orb).1, ← (mem_orbitSet_iff.mp hy_orb).1]
          exact (mem_orbitSet_iff.mp hy_orb).2 0
        | succ d => dsimp [z]; exact (mem_orbitSet_iff.mp hw_orb).2 d
      exact ⟨m + 1, Nat.succ_pos m,
        ⟨w m, (mem_setMapIter_iff_exists_orbit F).mpr ⟨z, hz_orb, by simp [z]⟩, hwm⟩⟩
  · intro hwmin
    rw [isSetDenseMinimal_iff]
    intro x
    rw [hasSetDenseOrbit_iff]
    have : Nonempty X := ⟨x⟩
    obtain ⟨B, hB_cnt, hB_nempty, hB⟩ := TopologicalSpace.exists_countable_basis X
    have hB_ne : B.Nonempty := by
      obtain ⟨U, hUB, -, -⟩ := hB.exists_nonempty_subset univ_nonempty isOpen_univ
      exact ⟨U, hUB⟩
    obtain ⟨U, hU_range⟩ := hB_cnt.exists_eq_range hB_ne
    have hU_mem : ∀ n : ℕ, U n ∈ B := fun n ↦ hU_range ▸ mem_range_self n
    have hU_open : ∀ n : ℕ, IsOpen (U n) := fun n ↦ hB.isOpen (hU_mem n)
    have hU_ne : ∀ n : ℕ, (U n).Nonempty := fun n ↦
      nonempty_iff_ne_empty.mpr fun h ↦ hB_nempty (h ▸ hU_mem n)
    let c0 : OrbitChain F x U 0 :=
      { len := 0, len_ge := le_rfl, pts := fun _ ↦ x, start_eq := rfl,
        step_mem := fun i ↦ Fin.elim0 i, hits := fun _ hj ↦ by omega }
    let chain : ∀ m : ℕ, OrbitChain F x U m :=
      Nat.rec c0 fun _ prev ↦ extendOrbitChain hwmin hU_open hU_ne prev
    have hlen_mono : ∀ (m d : ℕ), (chain m).len ≤ (chain (m + d)).len := by
      intro m d; induction d with
      | zero => exact le_rfl
      | succ d ih => exact le_trans ih (extendOrbitChain_len_le hwmin hU_open hU_ne (chain (m + d)))
    have hpts_agree : ∀ (m d : ℕ) {i : ℕ} (hi : i ≤ (chain m).len),
        (chain (m + d)).pts ⟨i, Nat.lt_succ_of_le (le_trans hi (hlen_mono m d))⟩ =
          (chain m).pts ⟨i, Nat.lt_succ_of_le hi⟩ := by
      intro m d; induction d with
      | zero => intro i _; rfl
      | succ d ih =>
        intro i hi
        exact (extendOrbitChain_pts_eq hwmin hU_open hU_ne (chain (m + d))
          (le_trans hi (hlen_mono m d))).trans (ih hi)
    let orb : ℕ → X := fun i ↦ (chain i).pts ⟨i, Nat.lt_succ_of_le (chain i).len_ge⟩
    have horb_at : ∀ (m : ℕ) {i : ℕ} (hi : i ≤ (chain m).len),
        orb i = (chain m).pts ⟨i, Nat.lt_succ_of_le hi⟩ := by
      intro m i hi
      by_cases him : i ≤ m
      · obtain ⟨d, rfl⟩ : ∃ d, m = i + d := ⟨m - i, by omega⟩
        exact (hpts_agree i d (chain i).len_ge).symm
      · obtain ⟨d, rfl⟩ : ∃ d, i = m + d := ⟨i - m, by omega⟩
        exact hpts_agree m d hi
    refine ⟨orb, mem_orbitSet_iff.mpr ⟨(chain 0).start_eq, fun i ↦ ?_⟩, ?_⟩
    · have hi1 : i + 1 ≤ (chain (i + 1)).len := (chain (i + 1)).len_ge
      have hi0 : i ≤ (chain (i + 1)).len := by omega
      rw [horb_at (i + 1) hi1, horb_at (i + 1) hi0]
      exact (chain (i + 1)).step_mem ⟨i, by omega⟩
    · rw [dense_iff_inter_open]
      intro V hV ⟨z, hzV⟩
      obtain ⟨B₀, hB₀B, hzB₀, hB₀V⟩ := hB.exists_subset_of_mem_open hzV hV
      rw [hU_range, mem_range] at hB₀B
      obtain ⟨m, rfl⟩ := hB₀B
      obtain ⟨r, hr⟩ := (chain (m + 1)).hits m (Nat.lt_succ_self m)
      refine ⟨orb r.1, hB₀V ?_, mem_range_self r.1⟩
      rw [horb_at (m + 1) (Nat.le_of_lt_succ r.2)]
      exact hr

/-- **Corollary 5.6**: Every weak dense minimal compact-valued map on a topological space is
transitive (generalizing the compactum upper semicontinuous statement). -/
theorem isSetTransitive_of_isSetWeakDenseMinimal {X : Type*} [TopologicalSpace X]
    {F : X → TopologicalSpace.NonemptyCompacts X} (hmin : IsSetWeakDenseMinimal F) :
    IsSetTransitive F := by
  rw [isSetTransitive_iff]
  intro U V _ ⟨x, hxU⟩ hV hVne
  obtain ⟨k, hk, hne⟩ :=
    (hasSetWeakDenseOrbit_iff.mp ((isSetWeakDenseMinimal_iff.mp hmin) x)) V hV hVne
  exact ⟨x, hxU, k, hk, hne⟩

end Theorem55AndCorollary56

end Papers.arxiv_2507_12272
