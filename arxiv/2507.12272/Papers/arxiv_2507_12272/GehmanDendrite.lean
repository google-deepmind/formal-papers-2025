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
public import PaperLib.Topology.Connected.TopologicalArc
public import Mathlib.Topology.MetricSpace.PiNat
import Papers.arxiv_2507_12272.Semicontinuity
import Papers.arxiv_2507_12272.OrbitSets
import Papers.arxiv_2507_12272.ContinuumOrbits
import Papers.arxiv_2507_12272.DendriteOrbits

/-!
# The Gehman Dendrite as an Orbit Set

This module formalizes Example 4.5 (`\label{exoif6hdt7}`) of `arXiv:2507.12272` under standard Lean
axioms, realizing the Gehman dendrite as the orbit set $\mathcal{O}_F(0)$ of an upper
semicontinuous map on `[0, 1]` and proving its arc decomposition, dyadic diameter formula, local
connectedness, absence of simple closed curves, and dendrite structure.

## Main declarations

- Gehman map, open arcs & parameterization: `gehmanDendriteMap`,
  `upperHemicontinuous_gehmanDendriteMap`, `gehmanArcEmpty`, `gehmanArcWord`, `gehmanWordEmb`.
- Arc closures, disjointness & diameters: `isArc_closure_gehmanArcWord`,
  `isArc_closure_gehmanArcEmpty`, `pairwise_disjoint_gehmanArcWord`,
  `closure_gehmanArcWord_inter_append_false`, `closure_gehmanArcWord_inter_append_true`,
  `diam_closure_gehmanArcWord_eq`, `diam_closure_gehmanArcWord_le`.
- Orbit set decomposition & dendrite theorem: `orbitSet_gehmanDendriteMap_zero`,
  `isContinuum_orbitSet_gehmanDendriteMap_zero`, `isDendrite_orbitSet_gehmanDendriteMap_zero`.

## Source correspondence

- `arXiv:2507.12272`, Section 4 (`\label{MoreOrbits}`): Example 4.5 (`\label{exoif6hdt7}`),
  Figure 3 (`\label{figCantor}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_12272

open Set Filter Topology
open scoped PiCountable

section Example45GehmanDendrite

/-- Set-valued map $F \colon [0, 1] \to 2^{[0, 1]}$ in Example 4.5 (`\label{exoif6hdt7}`):
$F(t) = [0, 1]$ for $t \in \{0, 1\}$ and $F(t) = \{t\}$ for $t \in (0, 1)$. -/
noncomputable def gehmanDendriteMap (t : unitInterval) :
    TopologicalSpace.NonemptyCompacts unitInterval :=
  if t = 0 ∨ t = 1 then ⊤ else ⟨⟨{t}, isCompact_singleton⟩, singleton_nonempty t⟩
lemma gehmanDendriteMap_def (t : unitInterval) :
    gehmanDendriteMap t =
      if t = 0 ∨ t = 1 then ⊤ else ⟨⟨{t}, isCompact_singleton⟩, singleton_nonempty t⟩ := by rfl
@[simp, grind =]
lemma coe_gehmanDendriteMap_zero : (gehmanDendriteMap 0 : Set unitInterval) = Set.univ := by
  simp [gehmanDendriteMap_def]
@[simp, grind =]
lemma coe_gehmanDendriteMap_one : (gehmanDendriteMap 1 : Set unitInterval) = Set.univ := by
  simp [gehmanDendriteMap_def]
@[simp, grind =]
lemma coe_gehmanDendriteMap_of_ne {t : unitInterval} (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    (gehmanDendriteMap t : Set unitInterval) = {t} := by simp [gehmanDendriteMap_def, ht0, ht1]

/-- `gehmanDendriteMap` is upper hemicontinuous (Example 4.5). -/
theorem upperHemicontinuous_gehmanDendriteMap :
    UpperHemicontinuous (fun t ↦ (gehmanDendriteMap t : Set unitInterval)) :=
  upperHemicontinuous_of_isClosed_univ (isClosed_singleton.union isClosed_singleton)
    (fun _ ht ↦ by rcases ht with h0 | h1
                   · rw [mem_singleton_iff.mp h0, coe_gehmanDendriteMap_zero]
                   · rw [mem_singleton_iff.mp h1, coe_gehmanDendriteMap_one])
    (fun _ ht ↦ coe_gehmanDendriteMap_of_ne (fun h0 ↦ ht (Or.inl h0)) (fun h1 ↦ ht (Or.inr h1)))

/-- The open arc $A_\emptyset = \{(0, t, t, \ldots) : t \in (0, 1)\}$ in Example 4.5
(`\label{exoif6hdt7}`). -/
def gehmanArcEmpty : Set (ℕ → unitInterval) :=
  {x : ℕ → unitInterval | x 0 = 0 ∧ ∃ t ∈ Set.Ioo (0 : unitInterval) 1, ∀ n ≥ 1, x n = t}
lemma gehmanArcEmpty_def :
    gehmanArcEmpty =
      {x : ℕ → unitInterval | x 0 = 0 ∧ ∃ t ∈ Set.Ioo (0 : unitInterval) 1, ∀ n ≥ 1, x n = t} :=
  by rfl
@[simp, grind =]
lemma mem_gehmanArcEmpty_iff {x : ℕ → unitInterval} :
    x ∈ gehmanArcEmpty ↔ x 0 = 0 ∧ ∃ t ∈ Set.Ioo (0 : unitInterval) 1, ∀ n ≥ 1, x n = t := by
  exact Iff.rfl

/-- The open arc $A_{a_1 \cdots a_k} = \{(0, a_1, \ldots, a_k, t, t, \ldots) : t \in (0, 1)\}$
indexed by a finite binary word `w : List Bool` in Example 4.5 (`\label{exoif6hdt7}`). -/
def gehmanArcWord (w : List Bool) : Set (ℕ → unitInterval) :=
  {x : ℕ → unitInterval | x 0 = 0 ∧
    (∀ i : Fin w.length, x (i.1 + 1) = if w[i] = true then 1 else 0) ∧
    ∃ t ∈ Set.Ioo (0 : unitInterval) 1, ∀ n ≥ w.length + 1, x n = t}
lemma gehmanArcWord_def (w : List Bool) :
    gehmanArcWord w =
      {x : ℕ → unitInterval | x 0 = 0 ∧
        (∀ i : Fin w.length, x (i.1 + 1) = if w[i] = true then 1 else 0) ∧
        ∃ t ∈ Set.Ioo (0 : unitInterval) 1, ∀ n ≥ w.length + 1, x n = t} := by rfl
@[simp, grind =]
lemma mem_gehmanArcWord_iff {w : List Bool} {x : ℕ → unitInterval} :
    x ∈ gehmanArcWord w ↔ x 0 = 0 ∧
      (∀ i : Fin w.length, x (i.1 + 1) = if w[i] = true then 1 else 0) ∧
      ∃ t ∈ Set.Ioo (0 : unitInterval) 1, ∀ n ≥ w.length + 1, x n = t := by exact Iff.rfl

/-- Parameterization `t ↦ (0, w_0, ..., w_{k-1}, t, t, ...)` of the closed arc
$\overline{A_{a_1 \cdots a_k}}$ in Example 4.5 (`\label{exoif6hdt7}`). -/
def gehmanWordEmb (w : List Bool) (t : unitInterval) : ℕ → unitInterval
  | 0 => 0
  | k + 1 => if h : k < w.length then (if w[k] then 1 else 0) else t
lemma gehmanWordEmb_def (w : List Bool) (t : unitInterval) :
    gehmanWordEmb w t = fun n ↦ match n with
      | 0 => 0
      | k + 1 => if h : k < w.length then (if w[k] then 1 else 0) else t := by
  ext n; cases n <;> rfl
@[simp, grind =]
lemma gehmanWordEmb_zero (w : List Bool) (t : unitInterval) : gehmanWordEmb w t 0 = 0 := by rfl
@[simp, grind =]
lemma gehmanWordEmb_succ_of_lt (w : List Bool) (t : unitInterval) {k : ℕ} (hk : k < w.length) :
    gehmanWordEmb w t (k + 1) = if w[k] then 1 else 0 := by simp [gehmanWordEmb_def, hk]
@[simp, grind =]
lemma gehmanWordEmb_succ_of_le (w : List Bool) (t : unitInterval) {k : ℕ} (hk : w.length ≤ k) :
    gehmanWordEmb w t (k + 1) = t := by simp [gehmanWordEmb_def, not_lt.mpr hk]

private lemma gehmanArcWord_nil : gehmanArcWord [] = gehmanArcEmpty := by
  ext x; simp [gehmanArcWord_def, gehmanArcEmpty_def]

private lemma isClosedEmbedding_gehmanWordEmb (w : List Bool) :
    Topology.IsClosedEmbedding (gehmanWordEmb w) := by
  have hcont : Continuous (gehmanWordEmb w) := continuous_pi fun n ↦ by
    cases n with
    | zero => simpa [show (fun t ↦ gehmanWordEmb w t 0) = fun _ ↦ 0 from
        funext fun t ↦ gehmanWordEmb_zero w t] using continuous_const
    | succ k =>
      by_cases hk : k < w.length
      · rw [show (fun t ↦ gehmanWordEmb w t (k + 1)) = fun _ ↦ if w[k] then 1 else 0 from
          funext fun t ↦ gehmanWordEmb_succ_of_lt w t hk]; exact continuous_const
      · rw [show (fun t ↦ gehmanWordEmb w t (k + 1)) = id from
          funext fun t ↦ gehmanWordEmb_succ_of_le w t (not_lt.mp hk)]; exact continuous_id
  exact hcont.isClosedEmbedding fun t₁ t₂ h ↦ by simpa using congrFun h (w.length + 1)

private lemma eq_gehmanWordEmb {x : ℕ → unitInterval} (hx0 : x 0 = 0) {w : List Bool}
    {t : unitInterval} (hw : ∀ i : Fin w.length, x (i.1 + 1) = if w[i] = true then 1 else 0)
    (ht : ∀ n ≥ w.length + 1, x n = t) : x = gehmanWordEmb w t := by
  refine funext fun | 0 => hx0.trans (gehmanWordEmb_zero w t).symm | k + 1 => ?_
  by_cases hk : k < w.length
  · rw [gehmanWordEmb_succ_of_lt w t hk]; exact hw ⟨k, hk⟩
  · rw [gehmanWordEmb_succ_of_le w t (not_lt.mp hk)]; exact ht (k + 1) (by omega)

private lemma dense_Ioo_unitInterval : Dense (Set.Ioo (0 : unitInterval) 1) := by
  intro u; rw [Metric.mem_closure_iff]; intro ε hε
  let d : ℝ := min (1 / 4) (ε / 2)
  have hd_pos : 0 < d := lt_min (by norm_num) (half_pos hε)
  have hd_le14 : d ≤ 1 / 4 := min_le_left _ _
  have hd_ltε : d < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  by_cases hu : (u : ℝ) ≤ 1 / 2
  · let s : unitInterval := ⟨(u : ℝ) + d, by linarith [u.2.1], by linarith⟩
    refine ⟨s, ⟨show (0 : ℝ) < (u : ℝ) + d by linarith [u.2.1],
      show (u : ℝ) + d < 1 by linarith⟩, ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq]
    simpa [s, abs_neg, abs_of_pos hd_pos] using hd_ltε
  · let s : unitInterval := ⟨(u : ℝ) - d, by linarith, by linarith [u.2.2]⟩
    refine ⟨s, ⟨show (0 : ℝ) < (u : ℝ) - d by linarith,
      show (u : ℝ) - d < 1 by linarith [u.2.2]⟩, ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq]
    simpa [s, abs_of_pos hd_pos] using hd_ltε

private lemma closure_gehmanArcWord_eq (w : List Bool) :
    closure (gehmanArcWord w) = Set.range (gehmanWordEmb w) := by
  apply subset_antisymm
  · rw [(isClosedEmbedding_gehmanWordEmb w).isClosed_range.closure_subset_iff]
    rintro x ⟨hx0, hw, t, -, ht⟩; exact ⟨t, (eq_gehmanWordEmb hx0 hw ht).symm⟩
  · rintro _ ⟨t, rfl⟩
    refine closure_mono ?_ (image_closure_subset_closure_image
      (isClosedEmbedding_gehmanWordEmb w).continuous
      (mem_image_of_mem _ (dense_Ioo_unitInterval t)))
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨gehmanWordEmb_zero w s, fun i ↦ gehmanWordEmb_succ_of_lt w s i.2, s, hs, fun n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show w.length + 1 + k = (w.length + k) + 1 by omega]
    exact gehmanWordEmb_succ_of_le w s (Nat.le_add_right _ _)

/-- Example 4.5 (`\label{exoif6hdt7}`): $\overline{A_{a_1 \cdots a_k}}$ is an arc for every
word $(a_1, \ldots, a_k) \in \{0, 1\}^k$. -/
theorem isArc_closure_gehmanArcWord (w : List Bool) :
    TopologicalSpace.IsArcSubset (closure (gehmanArcWord w)) :=
  ⟨((isClosedEmbedding_gehmanWordEmb w).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (closure_gehmanArcWord_eq w).symm)).symm⟩

/-- Example 4.5 (`\label{exoif6hdt7}`): $\overline{A_\emptyset}$ is an arc. -/
theorem isArc_closure_gehmanArcEmpty :
    TopologicalSpace.IsArcSubset (closure gehmanArcEmpty) := by
  rw [← gehmanArcWord_nil]; exact isArc_closure_gehmanArcWord []

/-- Example 4.5 (`\label{exoif6hdt7}`): The open arcs $A_{a_1 \cdots a_k}$ are pairwise disjoint. -/
theorem pairwise_disjoint_gehmanArcWord : Pairwise (Function.onFun Disjoint gehmanArcWord) := by
  intro v w hne; refine Set.disjoint_left.mpr fun x hxv hxw ↦ ?_
  obtain ⟨-, hv, tv, htv, htv_eq⟩ := mem_gehmanArcWord_iff.mp hxv
  obtain ⟨-, hw, tw, htw, htw_eq⟩ := mem_gehmanArcWord_iff.mp hxw
  rcases lt_trichotomy v.length w.length with hlt | heq | hgt
  · have h1 := htv_eq (v.length + 1) le_rfl; have h2 := hw ⟨v.length, hlt⟩
    rw [h1] at h2; split_ifs at h2 <;> [exact (ne_of_lt htv.2) h2; exact (ne_of_gt htv.1) h2]
  · apply hne; refine List.ext_getElem heq fun i hi1 hi2 ↦ ?_
    have h1 := hv ⟨i, hi1⟩; have h2 := hw ⟨i, hi2⟩; rw [h1] at h2
    cases hv_i : v[i] <;> cases hw_i : w[i] <;> simp [hv_i, hw_i] at h2 ⊢
  · have h1 := htw_eq (w.length + 1) le_rfl; have h2 := hv ⟨w.length, hgt⟩
    rw [h1] at h2; split_ifs at h2 <;> [exact (ne_of_lt htw.2) h2; exact (ne_of_gt htw.1) h2]

private lemma gehmanWordEmb_append_bool (w : List Bool) (b : Bool) :
    gehmanWordEmb (w ++ [b]) (if b then 1 else 0) = gehmanWordEmb w (if b then 1 else 0) := by
  refine funext fun n ↦ ?_
  cases n with
  | zero => simp
  | succ k =>
    by_cases hk : k < w.length
    · rw [gehmanWordEmb_succ_of_lt _ _ (by simp; omega),
        gehmanWordEmb_succ_of_lt w _ hk, List.getElem_append_left hk]
    · by_cases heq : k = w.length
      · subst heq
        rw [gehmanWordEmb_succ_of_lt _ _ (by simp), gehmanWordEmb_succ_of_le w _ le_rfl]; simp
      · rw [gehmanWordEmb_succ_of_le _ _ (by simp; omega),
          gehmanWordEmb_succ_of_le w _ (by omega)]

private lemma closure_gehmanArcWord_inter_append (w : List Bool) (b : Bool) :
    closure (gehmanArcWord w) ∩ closure (gehmanArcWord (w ++ [b])) =
      {gehmanWordEmb w (if b then 1 else 0)} := by
  rw [closure_gehmanArcWord_eq, closure_gehmanArcWord_eq]
  ext x; simp only [mem_inter_iff, mem_range, mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨t, rfl⟩, ⟨s, hs⟩⟩
    have hval := congrFun hs (w.length + 1)
    rw [gehmanWordEmb_succ_of_le w t le_rfl,
      gehmanWordEmb_succ_of_lt (w ++ [b]) s (by simp)] at hval
    simp only [List.getElem_append_right (le_refl w.length), Nat.sub_self,
      List.getElem_cons_zero] at hval
    exact congrArg (gehmanWordEmb w) hval.symm
  · rintro rfl
    exact ⟨⟨_, rfl⟩, ⟨if b then 1 else 0, gehmanWordEmb_append_bool w b⟩⟩

/-- Example 4.5 (`\label{exoif6hdt7}`): $\overline{A_{a_1 \cdots a_k}} \cap
\overline{A_{a_1 \cdots a_k 0}} = \{(0, a_1, \ldots, a_k, 0, 0, \ldots)\}$. -/
theorem closure_gehmanArcWord_inter_append_false (w : List Bool) :
    closure (gehmanArcWord w) ∩ closure (gehmanArcWord (w ++ [false])) = {gehmanWordEmb w 0} := by
  simpa using closure_gehmanArcWord_inter_append w false

/-- Example 4.5 (`\label{exoif6hdt7}`): $\overline{A_{a_1 \cdots a_k}} \cap
\overline{A_{a_1 \cdots a_k 1}} = \{(0, a_1, \ldots, a_k, 1, 1, \ldots)\}$. -/
theorem closure_gehmanArcWord_inter_append_true (w : List Bool) :
    closure (gehmanArcWord w) ∩ closure (gehmanArcWord (w ++ [true])) = {gehmanWordEmb w 1} := by
  simpa using closure_gehmanArcWord_inter_append w true

/-- Example 4.5 (`\label{exoif6hdt7}`): $\mathrm{diam}(\overline{A_{a_1 \cdots a_k}}) = 1/2^k$
under the product metric (`PiCountable.dist`). -/
theorem diam_closure_gehmanArcWord_eq (w : List Bool) :
    Metric.diam (closure (gehmanArcWord w)) = (1 / 2 : ℝ) ^ w.length := by
  rw [closure_gehmanArcWord_eq]
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
    rintro _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩
    refine dist_piNat_le_of_eq_le w.length fun i hi ↦ ?_
    cases i with
    | zero => simp
    | succ k => rw [gehmanWordEmb_succ_of_lt w t₁ (by omega),
                    gehmanWordEmb_succ_of_lt w t₂ (by omega)]
  · have hdist : dist (gehmanWordEmb w 0) (gehmanWordEmb w 1) = (1 / 2 : ℝ) ^ w.length := by
      rw [PiCountable.dist_eq_tsum, ← Summable.sum_add_tsum_nat_add (w.length + 1)
        (PiCountable.dist_summable _ _)]
      have hzero : ∑ i ∈ Finset.range (w.length + 1),
          min ((2 : ℝ)⁻¹ ^ Encodable.encode i)
            (dist (gehmanWordEmb w 0 i) (gehmanWordEmb w 1 i)) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hle : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have heq : gehmanWordEmb w 0 i = gehmanWordEmb w 1 i := by
            cases i with
            | zero => simp
            | succ k => rw [gehmanWordEmb_succ_of_lt w 0 (by omega),
                            gehmanWordEmb_succ_of_lt w 1 (by omega)]
          rw [heq, dist_self, min_eq_right (by positivity)]
      rw [hzero, zero_add]
      have hsum_eq : (∑' j : ℕ, min ((2 : ℝ)⁻¹ ^ Encodable.encode (j + (w.length + 1)))
            (dist (gehmanWordEmb w 0 (j + (w.length + 1)))
              (gehmanWordEmb w 1 (j + (w.length + 1))))) =
          ∑' j : ℕ, (1 / 2 : ℝ) ^ (w.length + 1) * (1 / 2 : ℝ) ^ j := by
        refine tsum_congr fun j ↦ ?_
        have hidx : j + (w.length + 1) = (w.length + j) + 1 := by omega
        have h0 : gehmanWordEmb w 0 (j + (w.length + 1)) = 0 := by
          rw [hidx]; exact gehmanWordEmb_succ_of_le w 0 (Nat.le_add_right _ _)
        have h1 : gehmanWordEmb w 1 (j + (w.length + 1)) = 1 := by
          rw [hidx]; exact gehmanWordEmb_succ_of_le w 1 (Nat.le_add_right _ _)
        have hd : dist (0 : unitInterval) 1 = 1 := by rw [Subtype.dist_eq, Real.dist_eq]; norm_num
        simp only [Encodable.encode_nat, h0, h1, hd]
        rw [min_eq_left (pow_le_one₀ (by positivity) (by norm_num)), one_div,
          show j + (w.length + 1) = (w.length + 1) + j by omega, pow_add]
      rw [hsum_eq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
    rw [← hdist]
    exact Metric.dist_le_diam_of_mem
      (isCompact_range (isClosedEmbedding_gehmanWordEmb w).continuous).isBounded
      (mem_range_self 0) (mem_range_self 1)

/-- Example 4.5 (`\label{exoif6hdt7}`): $\mathrm{diam}(\overline{A_{a_1 \cdots a_k}}) \le 1/2^k$. -/
theorem diam_closure_gehmanArcWord_le (w : List Bool) :
    Metric.diam (closure (gehmanArcWord w)) ≤ (1 / 2 : ℝ) ^ w.length :=
  (diam_closure_gehmanArcWord_eq w).le

private lemma gehman_orbit_const_of_mem_Ioo {x : ℕ → unitInterval}
    (hx : x ∈ orbitSet (fun t ↦ (gehmanDendriteMap t : Set unitInterval)) 0)
    {m : ℕ} (hm0 : x m ≠ 0) (hm1 : x m ≠ 1) {n : ℕ} (hmn : m ≤ n) : x n = x m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep := (mem_orbitSet_iff.mp hx).2 (m + k)
    have hprev := ih (by omega)
    rw [coe_gehmanDendriteMap_of_ne (hprev ▸ hm0) (hprev ▸ hm1), mem_singleton_iff] at hstep
    simpa [Nat.add_assoc] using hstep.trans hprev

private lemma mem_orbitSet_gehman_of_step {x : ℕ → unitInterval} (hx0 : x 0 = 0)
    (hstep : ∀ n ≥ 1, x (n + 1) = x n ∨ x n = 0 ∨ x n = 1) :
    x 0 = 0 ∧ ∀ n : ℕ, x (n + 1) ∈ (gehmanDendriteMap (x n) : Set unitInterval) := by
  refine ⟨hx0, fun n ↦ ?_⟩
  cases n with
  | zero => rw [hx0, coe_gehmanDendriteMap_zero]; exact mem_univ _
  | succ m =>
    rcases hstep (m + 1) (by omega) with heq | h0 | h1
    · by_cases hx0' : x (m + 1) = 0
      · rw [hx0', coe_gehmanDendriteMap_zero]; exact mem_univ _
      · by_cases hx1' : x (m + 1) = 1
        · rw [hx1', coe_gehmanDendriteMap_one]; exact mem_univ _
        · rw [coe_gehmanDendriteMap_of_ne hx0' hx1', mem_singleton_iff]; exact heq
    · rw [h0, coe_gehmanDendriteMap_zero]; exact mem_univ _
    · rw [h1, coe_gehmanDendriteMap_one]; exact mem_univ _

/-- Example 4.5 (`\label{exoif6hdt7}`): Decomposition of $\mathcal{O}_F(0)$ into open arcs and
the Cantor endpoint set $\{0\} \times \{0, 1\}^{\mathbb{N}}$. -/
theorem orbitSet_gehmanDendriteMap_zero :
    orbitSet (fun t ↦ (gehmanDendriteMap t : Set unitInterval)) 0 =
      (⋃ w : List Bool, gehmanArcWord w) ∪ gehmanArcEmpty ∪
        {x : ℕ → unitInterval | x 0 = 0 ∧ ∀ n ≥ 1, x n ∈ ({0, 1} : Set unitInterval)} := by
  ext x; simp only [mem_orbitSet_iff, mem_union, mem_iUnion, mem_gehmanArcWord_iff,
    mem_gehmanArcEmpty_iff, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨hx0, hstep⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hall : ∀ n ≥ 1, x n = 0 ∨ x n = 1
    · exact Or.inr ⟨hx0, hall⟩
    · push Not at hall
      let m := Nat.find hall
      have hm_spec : 1 ≤ m ∧ x m ≠ 0 ∧ x m ≠ 1 := Nat.find_spec hall
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      have hbefore : ∀ j < k, x (j + 1) = 0 ∨ x (j + 1) = 1 := fun j hj ↦
        by_contra fun hnot ↦ Nat.find_min hall (by omega : j + 1 < m) ⟨by omega, not_or.mp hnot⟩
      let w : List Bool := List.ofFn fun i : Fin k ↦ decide (x (i.1 + 1) = 1)
      have hxk1_ne : x (k + 1) ≠ 0 ∧ x (k + 1) ≠ 1 := by have h := hm_spec.2; rwa [hk] at h
      have hxk1_ioo : x (k + 1) ∈ Set.Ioo (0 : unitInterval) 1 :=
        ⟨lt_of_le_of_ne unitInterval.nonneg' (Ne.symm hxk1_ne.1),
         lt_of_le_of_ne unitInterval.le_one' hxk1_ne.2⟩
      refine Or.inl (Or.inl ⟨w, hx0, fun i ↦ ?_, x (k + 1), hxk1_ioo, fun n hn ↦ ?_⟩)
      · have hi_lt : i.1 < k := by simpa [w] using i.2
        have hw_get : w[i] = decide (x (i.1 + 1) = 1) := by simp [w]
        rw [hw_get]
        rcases hbefore i.1 hi_lt with h | h <;> simp [h]
      · rw [show w.length = k by simp [w]] at hn
        exact gehman_orbit_const_of_mem_Ioo (mem_orbitSet_iff.mpr ⟨hx0, hstep⟩)
          hxk1_ne.1 hxk1_ne.2 hn
  · rcases h with (⟨w, hx0, hw, t, -, ht_eq⟩ | ⟨hx0, t, -, ht_eq⟩) | ⟨hx0, hend⟩
    · refine mem_orbitSet_gehman_of_step hx0 fun n hn ↦ ?_
      by_cases hm : n - 1 < w.length
      · have hxn : x n = 0 ∨ x n = 1 := by
          have := hw ⟨n - 1, hm⟩; rw [show n - 1 + 1 = n by omega] at this
          rw [this]; split_ifs <;> simp
        exact Or.inr hxn
      · exact Or.inl ((ht_eq (n + 1) (by omega)).trans (ht_eq n (by omega)).symm)
    · exact mem_orbitSet_gehman_of_step hx0 fun n hn ↦
        Or.inl ((ht_eq (n + 1) (by omega)).trans (ht_eq n hn).symm)
    · exact mem_orbitSet_gehman_of_step hx0 fun n hn ↦ Or.inr (hend n hn)

/-- Example 4.5 (`\label{exoif6hdt7}`): $\mathcal{O}_F(0)$ is a continuum (the Gehman dendrite). -/
theorem isContinuum_orbitSet_gehmanDendriteMap_zero :
    TopologicalSpace.IsContinuum
      (orbitSet (fun t ↦ (gehmanDendriteMap t : Set unitInterval)) 0) := by
  refine isContinuum_orbitSet gehmanDendriteMap upperHemicontinuous_gehmanDendriteMap
    (fun t ↦ ?_) 0
  by_cases ht0 : t = 0
  · subst ht0; rw [coe_gehmanDendriteMap_zero]; exact isConnected_univ
  · by_cases ht1 : t = 1
    · subst ht1; rw [coe_gehmanDendriteMap_one]; exact isConnected_univ
    · rw [coe_gehmanDendriteMap_of_ne ht0 ht1]; exact isConnected_singleton

private lemma gehmanWordEmb_mem_orbitSet (w : List Bool) (t : unitInterval) :
    gehmanWordEmb w t ∈ orbitSet (fun s ↦ (gehmanDendriteMap s : Set unitInterval)) 0 := by
  refine mem_orbitSet_iff.mpr (mem_orbitSet_gehman_of_step (gehmanWordEmb_zero w t) fun n hn ↦ ?_)
  cases n with
  | zero => omega
  | succ k =>
    by_cases hk : k < w.length
    · rw [gehmanWordEmb_succ_of_lt w t hk]; split_ifs <;> simp
    · exact Or.inl ((gehmanWordEmb_succ_of_le w t (by omega)).trans
        (gehmanWordEmb_succ_of_le w t (not_lt.mp hk)).symm)

private def gehmanEmb (w : List Bool) (t : unitInterval) :
    ↥(orbitSet (fun s ↦ (gehmanDendriteMap s : Set unitInterval)) 0) :=
  ⟨gehmanWordEmb w t, gehmanWordEmb_mem_orbitSet w t⟩

private lemma continuous_gehmanEmb (w : List Bool) : Continuous (gehmanEmb w) :=
  Continuous.subtype_mk (isClosedEmbedding_gehmanWordEmb w).continuous _

private lemma eq_gehmanEmb_of_tail
    {q : ↥(orbitSet (fun t ↦ (gehmanDendriteMap t : Set unitInterval)) 0)}
    {w : List Bool} {t : unitInterval} (ht0 : t ≠ 0) (ht1 : t ≠ 1)
    (hw : ∀ i : Fin w.length, q.1 (i.1 + 1) = if w[i] = true then 1 else 0)
    (hq : q.1 (w.length + 1) = t) : q = gehmanEmb w t :=
  Subtype.ext <| eq_gehmanWordEmb (mem_orbitSet_iff.mp q.2).1 hw fun _ hn ↦
    (gehman_orbit_const_of_mem_Ioo q.2 (hq ▸ ht0) (hq ▸ ht1) hn).trans hq

private lemma gehman_mem_word_or_end {x : ℕ → unitInterval}
    (hx : x ∈ orbitSet (fun t ↦ (gehmanDendriteMap t : Set unitInterval)) 0) :
    (∃ w : List Bool, x ∈ gehmanArcWord w) ∨
      (x 0 = 0 ∧ ∀ n ≥ 1, x n ∈ ({0, 1} : Set unitInterval)) := by
  rw [orbitSet_gehmanDendriteMap_zero] at hx
  rcases hx with (hW | hE) | hEnd
  · obtain ⟨w, hw⟩ := mem_iUnion.mp hW; exact Or.inl ⟨w, hw⟩
  · exact Or.inl ⟨[], gehmanArcWord_nil ▸ hE⟩
  · exact Or.inr hEnd

private lemma gehmanEmb_ofFn_eq {p : ℕ → unitInterval} (hp0 : p 0 = 0) {M : ℕ}
    (hpend : ∀ n, 1 ≤ n → n ≤ M → p n ∈ ({0, 1} : Set unitInterval)) (t : unitInterval)
    {i : ℕ} (hi : i ≤ M) :
    (gehmanEmb (List.ofFn fun j : Fin M ↦ decide (p (j.1 + 1) = 1)) t).1 i = p i := by
  cases i with
  | zero => simp [gehmanEmb, hp0]
  | succ j =>
    dsimp [gehmanEmb]; rw [gehmanWordEmb_succ_of_lt _ t (by simp; omega)]
    simp only [List.getElem_ofFn]
    have hj : p (j + 1) = 0 ∨ p (j + 1) = 1 := by simpa using hpend (j + 1) (by omega) hi
    rcases hj with h | h <;> simp [h]

private lemma gehmanArcWord_nhd_eq
    (p : ↥(orbitSet (fun t ↦ (gehmanDendriteMap t : Set unitInterval)) 0))
    {w : List Bool} (hpw : p.1 ∈ gehmanArcWord w) {r : ℝ} (hr_pos : 0 < r)
    (hr_le : r ≤ min ((p.1 (w.length + 1) : ℝ) / 2) ((1 - (p.1 (w.length + 1) : ℝ)) / 2)) :
    IsOpen {q : ↥(orbitSet (fun t ↦ (gehmanDendriteMap t : Set unitInterval)) 0) |
        ∀ i ≤ w.length + 1, |(q.1 i : ℝ) - (p.1 i : ℝ)| < r} ∧
      {q : ↥(orbitSet (fun t ↦ (gehmanDendriteMap t : Set unitInterval)) 0) |
        ∀ i ≤ w.length + 1, |(q.1 i : ℝ) - (p.1 i : ℝ)| < r} =
        gehmanEmb w '' {s : unitInterval | |(s : ℝ) - (p.1 (w.length + 1) : ℝ)| < r} := by
  let G := orbitSet (fun t ↦ (gehmanDendriteMap t : Set unitInterval)) 0
  obtain ⟨hp0, hpw_pref, s₀, hs₀_ioo, hs₀_eq⟩ := mem_gehmanArcWord_iff.mp hpw
  have hr1 : r ≤ (p.1 (w.length + 1) : ℝ) / 2 := hr_le.trans (min_le_left _ _)
  have hr2 : r ≤ (1 - (p.1 (w.length + 1) : ℝ)) / 2 := hr_le.trans (min_le_right _ _)
  have hr_half : r < 1 / 2 := by
    have hs1 : (p.1 (w.length + 1) : ℝ) < 1 := by
      rw [hs₀_eq (w.length + 1) le_rfl]; exact hs₀_ioo.2
    linarith
  refine ⟨?_, ?_⟩
  · have heq : {q : ↥G | ∀ i ≤ w.length + 1, |(q.1 i : ℝ) - (p.1 i : ℝ)| < r} =
        ⋂ i ∈ Finset.range (w.length + 2), {q : ↥G | |(q.1 i : ℝ) - (p.1 i : ℝ)| < r} := by
      ext q; simp [Nat.lt_succ_iff]
    rw [heq]; refine isOpen_biInter_finset fun i _ ↦ isOpen_lt ?_ continuous_const
    exact ((continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)).sub
      continuous_const).abs
  · ext q; simp only [mem_ofPred_eq, mem_image]
    refine ⟨fun hq ↦ ?_, ?_⟩
    · let s := q.1 (w.length + 1)
      have hsB : |(s : ℝ) - (p.1 (w.length + 1) : ℝ)| < r := hq (w.length + 1) le_rfl
      have hs_pos : s ≠ 0 := fun h0 ↦ by
        have h1 := (abs_lt.mp hsB).1; rw [h0] at h1; change -r < 0 - _ at h1; linarith
      have hs_lt1 : s ≠ 1 := fun h1 ↦ by
        have ha := (abs_lt.mp hsB).2; rw [h1] at ha; change (1 : ℝ) - _ < r at ha; linarith
      refine ⟨s, hsB, (eq_gehmanEmb_of_tail hs_pos hs_lt1 (fun i ↦ ?_) rfl).symm⟩
      have hqk_dist : |(q.1 (i.1 + 1) : ℝ) - (p.1 (i.1 + 1) : ℝ)| < r := hq (i.1 + 1) (by omega)
      have hpwk := hpw_pref i
      have hqk_end : q.1 (i.1 + 1) = 0 ∨ q.1 (i.1 + 1) = 1 := by
        by_contra hnot; obtain ⟨hne0, hne1⟩ := not_or.mp hnot
        have hqs := (gehman_orbit_const_of_mem_Ioo q.2 hne0 hne1
          (by omega : i.1 + 1 ≤ w.length + 1)).symm
        rw [hqs, hpwk] at hqk_dist
        cases hw_i : w[i] <;> simp [hw_i] at hqk_dist
        · linarith [(abs_lt.mp hqk_dist).2, (abs_lt.mp hsB).1]
        · linarith [(abs_lt.mp hqk_dist).1, (abs_lt.mp hsB).2]
      rw [hpwk] at hqk_dist
      rcases hqk_end with h | h <;> cases hw_i : w[i] <;> simp [h, hw_i] at hqk_dist ⊢ <;>
        linarith
    · rintro ⟨s, hsB, rfl⟩ i hi
      cases i with
      | zero => simpa [gehmanEmb, hp0] using hr_pos
      | succ k =>
        by_cases hk : k < w.length
        · dsimp [gehmanEmb]; rw [gehmanWordEmb_succ_of_lt w s hk, hpw_pref ⟨k, hk⟩]
          cases w[k] <;> simp [hr_pos]
        · have hk_eq : k = w.length := by omega
          subst hk_eq; dsimp [gehmanEmb]; rw [gehmanWordEmb_succ_of_le w s le_rfl]; exact hsB

private lemma isConnected_gehman_tailCylinder
    (p : ↥(orbitSet (fun t ↦ (gehmanDendriteMap t : Set unitInterval)) 0))
    (N : ℕ) (hp0 : p.1 0 = 0) (hpend : ∀ n ≥ 1, p.1 n ∈ ({0, 1} : Set unitInterval)) :
    IsConnected
      {q : ↥(orbitSet (fun t ↦ (gehmanDendriteMap t : Set unitInterval)) 0) |
        ∀ i ≤ N, q.1 i = p.1 i} := by
  let G := orbitSet (fun t ↦ (gehmanDendriteMap t : Set unitInterval)) 0
  let w : List Bool := List.ofFn fun i : Fin N ↦ decide (p.1 (i.1 + 1) = 1)
  have hw_len : w.length = N := List.length_ofFn
  let T : Set ↥G := {q : ↥G | ∀ i ≤ N, q.1 i = p.1 i}
  let E : Set ↥G := ⋃ u : List Bool, Set.range (gehmanEmb (w ++ u))
  have hE_sub_T : E ⊆ T := by
    rintro _ hq i hi; obtain ⟨u, t, rfl⟩ := mem_iUnion.mp hq
    cases i with
    | zero => exact (gehmanWordEmb_zero (w ++ u) t).trans hp0.symm
    | succ j =>
      dsimp [gehmanEmb]
      rw [gehmanWordEmb_succ_of_lt (w ++ u) t (by simp [hw_len]; omega),
        List.getElem_append_left (hw_len ▸ Nat.lt_of_succ_le hi)]
      have heq := gehmanEmb_ofFn_eq hp0 (fun n hn _ ↦ hpend n hn) t hi
      dsimp [gehmanEmb] at heq; rwa [gehmanWordEmb_succ_of_lt _ t (by simp; omega)] at heq
  have hE_reach : ∀ u : List Bool, ∃ S : Set ↥G, IsConnected S ∧ S ⊆ E ∧
      gehmanEmb w 0 ∈ S ∧ Set.range (gehmanEmb (w ++ u)) ⊆ S := fun u ↦ by
    refine List.reverseRecOn u ?_ ?_
    · refine ⟨Set.range (gehmanEmb (w ++ [])), isConnected_range (continuous_gehmanEmb _),
        subset_iUnion (fun v ↦ Set.range (gehmanEmb (w ++ v))) [], ⟨0, by simp [gehmanEmb]⟩,
        Subset.rfl⟩
    · rintro u₀ b ⟨S₀, hS₀_conn, hS₀E, hbase, hS₀_sub⟩
      let R := Set.range (gehmanEmb (w ++ (u₀ ++ [b])))
      let pt : ↥G := gehmanEmb (w ++ u₀) (if b then 1 else 0)
      have hpt_R : pt ∈ R := ⟨if b then 1 else 0, Subtype.ext <| by
        simpa [pt, gehmanEmb, List.append_assoc] using gehmanWordEmb_append_bool (w ++ u₀) b⟩
      exact ⟨S₀ ∪ R, hS₀_conn.union ⟨pt, ⟨hS₀_sub ⟨if b then 1 else 0, rfl⟩, hpt_R⟩⟩
        (isConnected_range (continuous_gehmanEmb _)),
        union_subset hS₀E (subset_iUnion (fun v ↦ Set.range (gehmanEmb (w ++ v))) _),
        Or.inl hbase, subset_union_right⟩
  have hE_pre : IsPreconnected E := isPreconnected_of_forall_pair fun x hx y hy ↦ by
    obtain ⟨u₁, hxu₁⟩ := mem_iUnion.mp hx; obtain ⟨u₂, hyu₂⟩ := mem_iUnion.mp hy
    obtain ⟨S₁, hS₁_conn, hS₁E, hb₁, hsub₁⟩ := hE_reach u₁
    obtain ⟨S₂, hS₂_conn, hS₂E, hb₂, hsub₂⟩ := hE_reach u₂
    exact ⟨S₁ ∪ S₂, union_subset hS₁E hS₂E, Or.inl (hsub₁ hxu₁), Or.inr (hsub₂ hyu₂),
      (hS₁_conn.union ⟨gehmanEmb w 0, ⟨hb₁, hb₂⟩⟩ hS₂_conn).isPreconnected⟩
  have hT_sub_cl : T ⊆ closure E := fun x hxT ↦ Metric.mem_closure_iff.mpr fun δ hδ ↦ by
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
    rcases gehman_mem_word_or_end x.2 with ⟨v, hxv⟩ | ⟨hx0, hxend⟩
    · obtain ⟨hx0, hv_pref, t, ht_ioo, ht_eq⟩ := mem_gehmanArcWord_iff.mp hxv
      have hNv : N ≤ v.length := by
        by_contra hlt; have hx_end := hpend (v.length + 1) (by omega)
        rw [← hxT (v.length + 1) (Nat.lt_of_not_ge hlt), ht_eq (v.length + 1) le_rfl] at hx_end
        rcases (by simpa using hx_end : (t = 0 ∨ t = 1)) with h0 | h1
        · exact (ne_of_gt ht_ioo.1) h0
        · exact (ne_of_lt ht_ioo.2) h1
      have htake : v.take N = w := List.ext_getElem (by simp [w, hNv]) fun i h1 h2 ↦ by
        have hiN : i < N := by rwa [List.length_take_of_le hNv] at h1
        simp only [List.getElem_take, List.getElem_ofFn, w]
        have h1' := hv_pref ⟨i, lt_of_lt_of_le hiN hNv⟩
        rw [hxT (i + 1) (by omega)] at h1'
        have hp_end : p.1 (i + 1) = 0 ∨ p.1 (i + 1) = 1 := by
          simpa using hpend (i + 1) (by omega)
        rcases hp_end with h | h <;> cases hvi : v[i] <;> simp [h, hvi] at h1' ⊢
      have hv_eq : v = w ++ v.drop N := by
        conv_lhs => rw [← List.take_append_drop N v, htake]
      refine ⟨x, mem_iUnion.mpr ⟨v.drop N, t, Subtype.ext ?_⟩, by simpa using hδ⟩
      exact (eq_gehmanWordEmb hx0 hv_pref ht_eq).trans
        (congrArg (fun l ↦ gehmanWordEmb l t) hv_eq) |>.symm
    · let v' : List Bool := List.ofFn fun i : Fin (N + K) ↦ decide (x.1 (i.1 + 1) = 1)
      have htake : v'.take N = w := List.ext_getElem (by simp [v', w]) fun i h1 h2 ↦ by
        have hiN : i < N := by rwa [List.length_take_of_le (by simp [v'])] at h1
        simp only [List.getElem_take, List.getElem_ofFn, v', w]
        rw [hxT (i + 1) (by omega)]
      have hv'_eq : v' = w ++ v'.drop N := by
        conv_lhs => rw [← List.take_append_drop N v', htake]
      refine ⟨gehmanEmb v' 0, hv'_eq ▸ mem_iUnion.mpr ⟨v'.drop N, 0, rfl⟩,
        lt_of_le_of_lt ((dist_piNat_le_of_eq_le (N + K) fun i hi ↦
          (gehmanEmb_ofFn_eq hx0 (fun n hn _ ↦ hxend n hn) 0 hi).symm).trans
          (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_add_left K N))) hK⟩
  exact ⟨⟨p, fun _ _ ↦ rfl⟩, hE_pre.subset_closure hE_sub_T hT_sub_cl⟩

private lemma isPreconnected_gehman_endpointBall
    (p : ↥(orbitSet (fun t ↦ (gehmanDendriteMap t : Set unitInterval)) 0))
    (hp0 : p.1 0 = 0) (hpend : ∀ n ≥ 1, p.1 n ∈ ({0, 1} : Set unitInterval))
    (N : ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    IsPreconnected
      {q : ↥(orbitSet (fun t ↦ (gehmanDendriteMap t : Set unitInterval)) 0) |
        ∀ i ≤ N, |(q.1 i : ℝ) - (p.1 i : ℝ)| < ε} := by
  classical
  let G := orbitSet (fun t ↦ (gehmanDendriteMap t : Set unitInterval)) 0
  let T : Set ↥G := {q : ↥G | ∀ i ≤ N, q.1 i = p.1 i}
  let W : Set ↥G := {q : ↥G | ∀ i ≤ N, |(q.1 i : ℝ) - (p.1 i : ℝ)| < ε}
  have hT_conn : IsConnected T := isConnected_gehman_tailCylinder p N hp0 hpend
  have hT_sub_W : T ⊆ W := fun q hq i hi ↦ by rw [hq i hi, sub_self, abs_zero]; exact hε0
  have hjoin : ∀ q ∈ W, ∃ S : Set ↥G, IsConnected S ∧ S ⊆ W ∧ q ∈ S ∧ (S ∩ T).Nonempty := by
    intro q hqW
    by_cases hqT : q ∈ T
    · exact ⟨{q}, isConnected_singleton, singleton_subset_iff.mpr hqW, rfl, ⟨q, ⟨rfl, hqT⟩⟩⟩
    · have hex : ∃ j : ℕ, j ≤ N ∧ q.1 j ≠ p.1 j := by
        by_contra hall; push Not at hall; exact hqT hall
      let j := Nat.find hex
      have hj_spec : j ≤ N ∧ q.1 j ≠ p.1 j := Nat.find_spec hex
      have hj0 : j ≠ 0 := fun h0 ↦
        hj_spec.2 (h0 ▸ (mem_orbitSet_iff.mp q.2).1.trans hp0.symm)
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have hbefore : ∀ i ≤ k, q.1 i = p.1 i := fun i hi ↦
        by_contra fun hne ↦ Nat.find_min hex (by omega : i < j) ⟨by omega, hne⟩
      have hqk_dist : |(q.1 (k + 1) : ℝ) - (p.1 (k + 1) : ℝ)| < ε := hqW (k + 1) (by omega)
      have hpk_end : p.1 (k + 1) = 0 ∨ p.1 (k + 1) = 1 := by
        simpa using hpend (k + 1) (by omega)
      have hqk_ne0 : q.1 (k + 1) ≠ 0 := fun h0 ↦ by
        rcases hpk_end with hp_0 | hp_1
        · exact hj_spec.2 (hk ▸ h0.trans hp_0.symm)
        · rw [h0, hp_1] at hqk_dist; norm_num at hqk_dist; linarith
      have hqk_ne1 : q.1 (k + 1) ≠ 1 := fun h1 ↦ by
        rcases hpk_end with hp_0 | hp_1
        · rw [h1, hp_0] at hqk_dist; norm_num at hqk_dist; linarith
        · exact hj_spec.2 (hk ▸ h1.trans hp_1.symm)
      have hp_tail_eq : ∀ i, k + 1 ≤ i → i ≤ N → p.1 i = p.1 (k + 1) := fun i hi1 hiN ↦ by
        have hqi : q.1 i = q.1 (k + 1) := gehman_orbit_const_of_mem_Ioo q.2 hqk_ne0 hqk_ne1 hi1
        have hdiff : |(p.1 i : ℝ) - (p.1 (k + 1) : ℝ)| < 1 := calc
          |(p.1 i : ℝ) - (p.1 (k + 1) : ℝ)|
              ≤ |(p.1 i : ℝ) - (q.1 (k + 1) : ℝ)| + |(q.1 (k + 1) : ℝ) - (p.1 (k + 1) : ℝ)| :=
                abs_sub_le _ _ _
          _ < ε + ε := by
              rw [abs_sub_comm (p.1 i : ℝ)]; exact add_lt_add (hqi ▸ hqW i hiN) hqk_dist
          _ < 1 := by linarith
        have hi_end : p.1 i = 0 ∨ p.1 i = 1 := by simpa using hpend i (by omega)
        rcases hi_end with hi0 | hi1' <;> rcases hpk_end with hk0 | hk1
        · exact hi0.trans hk0.symm
        · exfalso; rw [hi0, hk1] at hdiff; norm_num at hdiff
        · exfalso; rw [hi1', hk0] at hdiff; norm_num at hdiff
        · exact hi1'.trans hk1.symm
      let v : List Bool := List.ofFn fun i : Fin k ↦ decide (p.1 (i.1 + 1) = 1)
      have hv_len : v.length = k := List.length_ofFn
      have hv_apply : ∀ t : unitInterval, ∀ i ≤ k, (gehmanEmb v t).1 i = p.1 i := fun t i hi ↦
        gehmanEmb_ofFn_eq hp0 (fun n hn _ ↦ hpend n hn) t hi
      have hv_tail : ∀ t : unitInterval, ∀ i, k + 1 ≤ i → (gehmanEmb v t).1 i = t := fun t i hi ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
        rw [show k + 1 + m = (k + m) + 1 by omega]
        exact gehmanWordEmb_succ_of_le v t (by simp [hv_len])
      let s := q.1 (k + 1); let a := p.1 (k + 1)
      have hq_eq : q = gehmanEmb v s := eq_gehmanEmb_of_tail hqk_ne0 hqk_ne1 (fun i ↦ by
        have h1 := (hbefore (i.1 + 1) (by omega)).trans (hv_apply s (i.1 + 1) (by omega)).symm
        dsimp [gehmanEmb] at h1
        rwa [gehmanWordEmb_succ_of_lt v s i.2] at h1) (by rw [hv_len])
      have ha_mem : gehmanEmb v a ∈ T := fun i hiN ↦ by
        by_cases hi : i ≤ k
        · exact hv_apply a i hi
        · exact (hv_tail a i (by omega)).trans (hp_tail_eq i (by omega) hiN).symm
      refine ⟨gehmanEmb v '' Set.Icc (min s a) (max s a),
        (isConnected_Icc min_le_max).image (gehmanEmb v) (continuous_gehmanEmb v).continuousOn,
        ?_, ⟨s, ⟨min_le_left _ _, le_max_left _ _⟩, hq_eq.symm⟩,
        ⟨gehmanEmb v a, ⟨⟨a, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩, ha_mem⟩⟩⟩
      rintro _ ⟨t, htI, rfl⟩ i hiN
      by_cases hi : i ≤ k
      · rw [hv_apply t i hi, sub_self, abs_zero]; exact hε0
      · rw [hv_tail t i (by omega), hp_tail_eq i (by omega) hiN]
        have hlo : min (s : ℝ) (a : ℝ) ≤ (t : ℝ) := htI.1
        have hhi : (t : ℝ) ≤ max (s : ℝ) (a : ℝ) := htI.2
        rw [abs_lt] at hqk_dist ⊢
        rcases le_total (s : ℝ) (a : ℝ) with hsa | has
        · rw [min_eq_left hsa] at hlo; rw [max_eq_right hsa] at hhi
          exact ⟨by linarith, by linarith⟩
        · rw [min_eq_right has] at hlo; rw [max_eq_left has] at hhi
          exact ⟨by linarith, by linarith⟩
  refine isPreconnected_of_forall_pair fun q₁ hq₁ q₂ hq₂ ↦ ?_
  obtain ⟨S₁, hS₁_conn, hS₁W, hq₁S₁, x₁, hx₁S₁, hx₁T⟩ := hjoin q₁ hq₁
  obtain ⟨S₂, hS₂_conn, hS₂W, hq₂S₂, x₂, hx₂S₂, hx₂T⟩ := hjoin q₂ hq₂
  exact ⟨(S₁ ∪ T) ∪ S₂, union_subset (union_subset hS₁W hT_sub_W) hS₂W,
    Or.inl (Or.inl hq₁S₁), Or.inr hq₂S₂,
    ((hS₁_conn.union ⟨x₁, ⟨hx₁S₁, hx₁T⟩⟩ hT_conn).union
      ⟨x₂, ⟨Or.inr hx₂T, hx₂S₂⟩⟩ hS₂_conn).isPreconnected⟩

private lemma locallyConnectedSpace_gehman :
    LocallyConnectedSpace
      ↥(orbitSet (fun t ↦ (gehmanDendriteMap t : Set unitInterval)) 0) := by
  let G := orbitSet (fun t ↦ (gehmanDendriteMap t : Set unitInterval)) 0
  rw [locallyConnectedSpace_iff_connected_subsets]; intro p U hU
  rw [nhds_subtype_eq_comap, Filter.mem_comap] at hU; obtain ⟨W₀, hW₀_nhds, hW₀U⟩ := hU
  rw [nhds_pi, Filter.mem_pi] at hW₀_nhds; obtain ⟨I, hI_fin, t, ht_nhds, ht_sub⟩ := hW₀_nhds
  have hev_ball : ∀ i : ℕ, ∃ δ : ℝ, 0 < δ ∧
      (i ∈ I → ∀ u : unitInterval, |(u : ℝ) - (p.1 i : ℝ)| < δ → u ∈ t i) := fun i ↦ by
    by_cases hi : i ∈ I
    · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (ht_nhds i)
      exact ⟨δ, hδ, fun _ u hu ↦ hball (by rwa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq])⟩
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hi⟩
  choose δ hδ_pos hδ_sub using hev_ball
  rcases gehman_mem_word_or_end p.2 with ⟨w, hpw⟩ | ⟨hp0, hpend⟩
  · obtain ⟨hp0, hpw_pref, s₀, hs₀_ioo, hs₀_eq⟩ := mem_gehmanArcWord_iff.mp hpw
    let N : ℕ := max (w.length + 1) (hI_fin.toFinset.sup id)
    let r' : ℝ := (Finset.range (N + 1)).inf' Finset.nonempty_range_add_one δ
    have hr'_pos : 0 < r' := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hδ_pos i
    let p_tail := (p.1 (w.length + 1) : ℝ)
    let r : ℝ := min r' (min (p_tail / 2) ((1 - p_tail) / 2))
    have hps₀ : p_tail = (s₀ : ℝ) := congrArg Subtype.val (hs₀_eq (w.length + 1) le_rfl)
    have hs₀_pos : (0 : ℝ) < p_tail := hps₀ ▸ hs₀_ioo.1
    have hs₀_lt : p_tail < 1 := hps₀ ▸ hs₀_ioo.2
    have hr_pos : 0 < r :=
      lt_min hr'_pos (lt_min (half_pos hs₀_pos) (half_pos (sub_pos.mpr hs₀_lt)))
    obtain ⟨hV_open, hV_eq⟩ := gehmanArcWord_nhd_eq p hpw hr_pos (min_le_right _ _)
    let B : Set unitInterval := {s : unitInterval | |(s : ℝ) - p_tail| < r}
    have hB_pre : IsPreconnected B := isPreconnected_iff_ordConnected.mpr
      ⟨fun _ hx _ hy z hz ↦ by
        dsimp [B] at hx hy ⊢; rw [abs_lt] at hx hy ⊢
        have := Subtype.coe_le_coe.mpr hz.1; have := Subtype.coe_le_coe.mpr hz.2
        exact ⟨by linarith, by linarith⟩⟩
    refine ⟨{q : ↥G | ∀ i ≤ w.length + 1, |(q.1 i : ℝ) - (p.1 i : ℝ)| < r},
      hV_open.mem_nhds (fun _ _ ↦ by simpa using hr_pos), ?_, ?_⟩
    · rw [hV_eq]; exact hB_pre.image (gehmanEmb w) (continuous_gehmanEmb w).continuousOn
    · rw [hV_eq]; rintro _ ⟨s, hsB, rfl⟩
      refine hW₀U <| ht_sub fun i hiI ↦ hδ_sub i hiI _ ?_
      have hiN : i ≤ N := le_trans (Finset.le_sup (f := id) (hI_fin.mem_toFinset.mpr hiI))
        (le_max_right _ _)
      have hr_le : r ≤ δ i := (min_le_left _ _).trans
        (Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hiN)))
      cases i with
      | zero => simp [gehmanEmb, hp0, hδ_pos 0]
      | succ k =>
        by_cases hk : k < w.length
        · dsimp [gehmanEmb]; rw [gehmanWordEmb_succ_of_lt w s hk, hpw_pref ⟨k, hk⟩]
          cases w[k] <;> simp [hδ_pos (k + 1)]
        · dsimp [gehmanEmb]
          rw [gehmanWordEmb_succ_of_le w s (not_lt.mp hk), hs₀_eq (k + 1) (by omega), ← hps₀]
          exact lt_of_lt_of_le hsB hr_le
  · let N : ℕ := hI_fin.toFinset.sup id
    let ε : ℝ := min (1 / 4) ((Finset.range (N + 1)).inf' Finset.nonempty_range_add_one δ)
    have hε_pos : 0 < ε := lt_min (by norm_num) ((Finset.lt_inf'_iff _).mpr fun i _ ↦ hδ_pos i)
    let W : Set ↥G := {q : ↥G | ∀ i ≤ N, |(q.1 i : ℝ) - (p.1 i : ℝ)| < ε}
    have hW_open : IsOpen W := by
      have heq : W = ⋂ i ∈ Finset.range (N + 1), {q : ↥G | |(q.1 i : ℝ) - (p.1 i : ℝ)| < ε} := by
        ext q; simp [W]
      rw [heq]; refine isOpen_biInter_finset fun i _ ↦ isOpen_lt ?_ continuous_const
      exact ((continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)).sub
        continuous_const).abs
    have hε_lt : ε < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
    refine ⟨W, hW_open.mem_nhds (fun _ _ ↦ by simpa using hε_pos),
      isPreconnected_gehman_endpointBall p hp0 hpend N ε hε_pos hε_lt,
      fun q hqW ↦ hW₀U <| ht_sub fun i hiI ↦ ?_⟩
    have hiN : i ≤ N := Finset.le_sup (f := id) (hI_fin.mem_toFinset.mpr hiI)
    exact hδ_sub i hiI (q.1 i) (lt_of_lt_of_le (hqW i hiN)
      ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hiN)))))

private noncomputable def gehmanLastVal (w : List Bool) : ℝ :=
  if h : 0 < w.length then (if w[w.length - 1] then 1 else 0) else 0

private noncomputable def gehmanWordProj (w : List Bool)
    (q : ↥(orbitSet (fun t ↦ (gehmanDendriteMap t : Set unitInterval)) 0)) : ℝ :=
  if ∀ i : Fin w.length, q.1 (i.1 + 1) = if w[i] = true then 1 else 0 then
    (q.1 (w.length + 1) : ℝ)
  else gehmanLastVal w

private lemma gehmanLastVal_eq_zero_or_one (w : List Bool) :
    gehmanLastVal w = 0 ∨ gehmanLastVal w = 1 := by
  dsimp [gehmanLastVal]; split_ifs <;> simp

private lemma gehmanWordProj_mem_Icc (w : List Bool)
    (q : ↥(orbitSet (fun t ↦ (gehmanDendriteMap t : Set unitInterval)) 0)) :
    0 ≤ gehmanWordProj w q ∧ gehmanWordProj w q ≤ 1 := by
  dsimp [gehmanWordProj]; split_ifs
  · exact ⟨(q.1 _).2.1, (q.1 _).2.2⟩
  · rcases gehmanLastVal_eq_zero_or_one w with h | h <;> rw [h] <;> norm_num

private lemma gehmanWordProj_gehmanEmb (w : List Bool) (t : unitInterval) :
    gehmanWordProj w (gehmanEmb w t) = (t : ℝ) := by
  have hw : ∀ i : Fin w.length,
      (gehmanEmb w t).1 (i.1 + 1) = if w[i] = true then 1 else 0 := fun i ↦ by
    dsimp [gehmanEmb]; rw [gehmanWordEmb_succ_of_lt w t i.2]
  dsimp [gehmanWordProj]; split_ifs
  · dsimp [gehmanEmb]; rw [gehmanWordEmb_succ_of_le w t le_rfl]
  · exact absurd hw ‹_›

private lemma eq_gehmanEmb_of_gehmanWordProj {w : List Bool} {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1)
    {q : ↥(orbitSet (fun t ↦ (gehmanDendriteMap t : Set unitInterval)) 0)}
    (hq : gehmanWordProj w q = m) :
    q = gehmanEmb w ⟨m, hm.1.le, hm.2.le⟩ := by
  dsimp [gehmanWordProj] at hq
  split_ifs at hq with hT
  · refine eq_gehmanEmb_of_tail (fun h ↦ hm.1.ne' (congrArg Subtype.val h))
      (fun h ↦ hm.2.ne (congrArg Subtype.val h)) hT (Subtype.ext hq)
  · rcases gehmanLastVal_eq_zero_or_one w with h | h <;> rw [h] at hq
    · linarith [hm.1]
    · linarith [hm.2]

private lemma continuous_gehmanWordProj (w : List Bool) : Continuous (gehmanWordProj w) := by
  let G := orbitSet (fun t ↦ (gehmanDendriteMap t : Set unitInterval)) 0
  have hcoord : ∀ n : ℕ, Continuous (fun q : ↥G ↦ (q.1 n : ℝ)) := fun n ↦
    continuous_subtype_val.comp ((continuous_apply n).comp continuous_subtype_val)
  by_cases hnil : w = []
  · subst hnil; convert hcoord 1 using 1; ext q; simp [gehmanWordProj]
  · have hk : 0 < w.length := List.length_pos_of_ne_nil hnil
    let T : Set ↥G := {q : ↥G | ∀ i : Fin w.length, q.1 (i.1 + 1) = if w[i] = true then 1 else 0}
    have hT_closed : IsClosed T := by
      have heq : T = ⋂ i : Fin w.length,
          (fun q : ↥G ↦ q.1 (i.1 + 1)) ⁻¹' {if w[i] = true then 1 else 0} := by ext q; simp [T]
      rw [heq]; exact isClosed_iInter fun i ↦
        isClosed_singleton.preimage ((continuous_apply (i.1 + 1)).comp continuous_subtype_val)
    let i₀ : Fin w.length := ⟨w.length - 1, Nat.sub_lt hk Nat.one_pos⟩
    have hi₀_val : ∀ q ∈ T, (q.1 w.length : ℝ) = gehmanLastVal w := fun q hqT ↦ by
      have h1 := hqT i₀; rw [show i₀.1 + 1 = w.length by dsimp [i₀]; omega] at h1
      dsimp [gehmanLastVal]; split_ifs with h0 <;> rw [h1] <;> simp [i₀, h0]
    rw [continuous_iff_continuousAt]; intro q
    by_cases hqT : q ∈ T
    · by_cases hqv : (q.1 (w.length + 1) : ℝ) = gehmanLastVal w
      · rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
        have hopen : IsOpen {r : ↥G | |(r.1 (w.length + 1) : ℝ) - gehmanLastVal w| < ε} :=
          isOpen_lt ((hcoord (w.length + 1)).sub continuous_const).abs continuous_const
        refine Filter.mem_of_superset (hopen.mem_nhds (by simpa [hqv] using hε)) fun r hr ↦ ?_
        change |(gehmanWordProj w r : ℝ) - gehmanWordProj w q| < ε
        change |(r.1 (w.length + 1) : ℝ) - gehmanLastVal w| < ε at hr
        rw [show gehmanWordProj w q = gehmanLastVal w by
          dsimp [gehmanWordProj]; split_ifs
          · exact hqv
          · rfl]
        dsimp [gehmanWordProj]; split_ifs
        · exact hr
        · simpa using hε
      · let δ : ℝ := min (1 / 2) (|(q.1 (w.length + 1) : ℝ) - gehmanLastVal w| / 2)
        have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos (abs_sub_pos.mpr hqv))
        let V : Set ↥G :=
          {r : ↥G | |(r.1 (w.length + 1) : ℝ) - (q.1 (w.length + 1) : ℝ)| < δ} ∩
            ⋂ i : Fin w.length, {r : ↥G | |(r.1 (i.1 + 1) : ℝ) - (q.1 (i.1 + 1) : ℝ)| < δ}
        have hV_open : IsOpen V := (isOpen_lt ((hcoord (w.length + 1)).sub continuous_const).abs
          continuous_const).inter (isOpen_iInter_of_finite fun i ↦
          isOpen_lt ((hcoord (i.1 + 1)).sub continuous_const).abs continuous_const)
        have hV_sub_T : ∀ r ∈ V, r ∈ T := fun r ⟨hr_tail, hr_pref⟩ i ↦ by
          change |(r.1 (w.length + 1) : ℝ) - (q.1 (w.length + 1) : ℝ)| < δ at hr_tail
          rw [mem_iInter] at hr_pref
          have hr_last : |(r.1 w.length : ℝ) - gehmanLastVal w| < δ := by
            have := hr_pref i₀; change |(r.1 (i₀.1 + 1) : ℝ) - (q.1 (i₀.1 + 1) : ℝ)| < δ at this
            rwa [show i₀.1 + 1 = w.length by dsimp [i₀]; omega, hi₀_val q hqT] at this
          have hne : r.1 w.length ≠ r.1 (w.length + 1) := fun heq ↦ by
            have h1 : δ ≤ |(q.1 (w.length + 1) : ℝ) - gehmanLastVal w| / 2 := min_le_right _ _
            have h2 := congrArg (Subtype.val : unitInterval → ℝ) heq
            have h3 : |(q.1 (w.length + 1) : ℝ) - gehmanLastVal w| ≤
                |(r.1 (w.length + 1) : ℝ) - (q.1 (w.length + 1) : ℝ)| +
                  |(r.1 w.length : ℝ) - gehmanLastVal w| := by
              rw [abs_sub_comm (r.1 (w.length + 1) : ℝ), ← h2]; exact abs_sub_le _ _ _
            linarith
          have hr01 : r.1 (i.1 + 1) = 0 ∨ r.1 (i.1 + 1) = 1 := by
            by_contra hnot; obtain ⟨hne0, hne1⟩ := not_or.mp hnot
            exact hne ((gehman_orbit_const_of_mem_Ioo r.2 hne0 hne1
              (by omega : i.1 + 1 ≤ w.length)).trans
              (gehman_orbit_const_of_mem_Ioo r.2 hne0 hne1
                (by omega : i.1 + 1 ≤ w.length + 1)).symm)
          have hqi := hqT i
          have hri : |(r.1 (i.1 + 1) : ℝ) - (q.1 (i.1 + 1) : ℝ)| < δ := hr_pref i
          have hδ12 : δ ≤ 1 / 2 := min_le_left _ _
          rcases hr01 with h | h <;> cases hw_i : w[i] <;>
            simp only [h, hw_i, Bool.false_eq_true, ↓reduceIte] at hqi hri ⊢ <;>
            rw [hqi] at hri <;> norm_num at hri <;> linarith
        refine (hcoord (w.length + 1)).continuousAt.congr_of_eventuallyEq
          (Filter.mem_of_superset (hV_open.mem_nhds ⟨by simpa using hδ_pos,
            mem_iInter.mpr fun i ↦ by simpa using hδ_pos⟩) fun r hr ↦ by
              dsimp [gehmanWordProj]; split_ifs with h
              · rfl
              · exact absurd (hV_sub_T r hr) h)
    · exact continuousAt_const.congr_of_eventuallyEq
        (Filter.mem_of_superset (hT_closed.isOpen_compl.mem_nhds hqT) fun r hr ↦ by
          dsimp [gehmanWordProj]; split_ifs with h
          · exact absurd h hr
          · rfl)

private lemma not_isSimpleClosedCurve_gehman
    (C : Set ↥(orbitSet (fun t ↦ (gehmanDendriteMap t : Set unitInterval)) 0)) :
    ¬ TopologicalSpace.IsSimpleClosedCurve C := by
  intro hC
  let G := orbitSet (fun t ↦ (gehmanDendriteMap t : Set unitInterval)) 0
  obtain ⟨e⟩ := TopologicalSpace.isSimpleClosedCurve_iff.mp hC
  have hC_nt : C.Nontrivial := ⟨(e 1).1, (e 1).2, (e (-1)).1, (e (-1)).2,
    fun h ↦ (Circle.neg_ne_self 1).symm (e.injective (Subtype.ext h))⟩
  have hex_not_end : ∃ q₀ ∈ C, ¬ ∀ n ≥ 1, q₀.1 n ∈ ({0, 1} : Set unitInterval) := by
    by_contra hall; push Not at hall
    obtain ⟨q₁, hq₁C, q₂, hq₂C, hne⟩ := hC_nt
    obtain ⟨n, hn⟩ := Function.ne_iff.mp (fun h ↦ hne (Subtype.ext h))
    have hn1 : 1 ≤ n := by
      by_contra h0; rw [show n = 0 by omega] at hn
      exact hn ((mem_orbitSet_iff.mp q₁.2).1.trans (mem_orbitSet_iff.mp q₂.2).1.symm)
    let U : Set ↥G := {q : ↥G | (q.1 n : ℝ) < 1 / 2}
    let V : Set ↥G := {q : ↥G | 1 / 2 < (q.1 n : ℝ)}
    have hU : IsOpen U := isOpen_lt
      (continuous_subtype_val.comp ((continuous_apply n).comp continuous_subtype_val))
      continuous_const
    have hV : IsOpen V := isOpen_lt continuous_const
      (continuous_subtype_val.comp ((continuous_apply n).comp continuous_subtype_val))
    have hcov : C ⊆ U ∪ V := fun q hqC ↦ by
      rcases (by simpa using hall q hqC n hn1 : q.1 n = 0 ∨ q.1 n = 1) with h0 | h1
      · left; change (q.1 n : ℝ) < 1 / 2; rw [h0]; norm_num
      · right; change 1 / 2 < (q.1 n : ℝ); rw [h1]; norm_num
    rcases isPreconnected_iff_subset_of_disjoint.mp hC.isConnected.isPreconnected U V hU hV hcov
        (Set.eq_empty_of_forall_notMem fun q ⟨_, hqU, hqV⟩ ↦ by
          change (q.1 n : ℝ) < 1 / 2 at hqU; change 1 / 2 < (q.1 n : ℝ) at hqV
          exact lt_asymm hqU hqV) with hCU | hCV
    · rcases (by simpa using hall q₁ hq₁C n hn1 : q₁.1 n = 0 ∨ q₁.1 n = 1) with h0₁ | h1₁ <;>
        rcases (by simpa using hall q₂ hq₂C n hn1 : q₂.1 n = 0 ∨ q₂.1 n = 1) with h0₂ | h1₂
      · exact hn (h0₁.trans h0₂.symm)
      · have : (q₂.1 n : ℝ) < 1 / 2 := hCU hq₂C; rw [h1₂] at this; norm_num at this
      · have : (q₁.1 n : ℝ) < 1 / 2 := hCU hq₁C; rw [h1₁] at this; norm_num at this
      · exact hn (h1₁.trans h1₂.symm)
    · rcases (by simpa using hall q₁ hq₁C n hn1 : q₁.1 n = 0 ∨ q₁.1 n = 1) with h0₁ | h1₁ <;>
        rcases (by simpa using hall q₂ hq₂C n hn1 : q₂.1 n = 0 ∨ q₂.1 n = 1) with h0₂ | h1₂
      · exact hn (h0₁.trans h0₂.symm)
      · have : 1 / 2 < (q₁.1 n : ℝ) := hCV hq₁C; rw [h0₁] at this; norm_num at this
      · have : 1 / 2 < (q₂.1 n : ℝ) := hCV hq₂C; rw [h0₂] at this; norm_num at this
      · exact hn (h1₁.trans h1₂.symm)
  obtain ⟨q₀, hq₀C, hq₀_not⟩ := hex_not_end
  obtain ⟨w, hq₀w⟩ := (gehman_mem_word_or_end q₀.2).resolve_right fun h ↦ hq₀_not h.2
  obtain ⟨hq₀_0, hq₀_pref, t₀, ht₀_ioo, ht₀_eq⟩ := mem_gehmanArcWord_iff.mp hq₀w
  have hq₀_emb : q₀ = gehmanEmb w t₀ :=
    Subtype.ext (eq_gehmanWordEmb hq₀_0 hq₀_pref ht₀_eq)
  let ψ := gehmanWordProj w
  let S : Set ℝ := ψ '' C
  have hψ_cont : Continuous ψ := continuous_gehmanWordProj w
  have hS_comp : IsCompact S := hC.isCompact.image hψ_cont
  have hS_conn : IsConnected S := hC.isConnected.image ψ hψ_cont.continuousOn
  have hm₀ : (t₀ : ℝ) ∈ S := ⟨q₀, hq₀C, by rw [hq₀_emb]; exact gehmanWordProj_gehmanEmb w t₀⟩
  have hS_nt : S.Nontrivial := by
    obtain ⟨q₁, hq₁C, q₂, hq₂C, hne⟩ := hC_nt
    by_cases h1 : q₁ = q₀
    · refine ⟨(t₀ : ℝ), hm₀, ψ q₂, mem_image_of_mem ψ hq₂C, fun heq ↦ hne (h1.trans ?_)⟩
      exact hq₀_emb.trans (eq_gehmanEmb_of_gehmanWordProj ht₀_ioo heq.symm).symm
    · refine ⟨(t₀ : ℝ), hm₀, ψ q₁, mem_image_of_mem ψ hq₁C, fun heq ↦ h1 ?_⟩
      exact (eq_gehmanEmb_of_gehmanWordProj ht₀_ioo heq.symm).trans hq₀_emb.symm
  let a := sInf S; let b := sSup S
  have haS : a ∈ S := hS_comp.sInf_mem hS_conn.nonempty
  have hbS : b ∈ S := hS_comp.sSup_mem hS_conn.nonempty
  have hab : a < b := by
    obtain ⟨x, hxS, y, hyS, hxy⟩ := hS_nt
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · linarith [csInf_le hS_comp.bddBelow hxS, le_csSup hS_comp.bddAbove hyS]
    · linarith [csInf_le hS_comp.bddBelow hyS, le_csSup hS_comp.bddAbove hxS]
  have ha_ge0 : 0 ≤ a := by
    obtain ⟨qa, -, hqa⟩ := haS; rw [← hqa]; exact (gehmanWordProj_mem_Icc w qa).1
  have hb_le1 : b ≤ 1 := by
    obtain ⟨qb, -, hqb⟩ := hbS; rw [← hqb]; exact (gehmanWordProj_mem_Icc w qb).2
  let m := (a + b) / 2
  have hma : a < m := by dsimp [m]; linarith
  have hmb : m < b := by dsimp [m]; linarith
  have hm_ioo : m ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨pm, hpmC, hpm_eq⟩ := hS_conn.isPreconnected.Icc_subset haS hbS ⟨hma.le, hmb.le⟩
  have hS_diff_conn : IsConnected (S \ {m}) := by
    have him : ψ '' (C \ {pm}) = S \ {m} := by
      ext y; simp only [mem_image, Set.mem_sdiff, mem_singleton_iff, S]
      refine ⟨fun ⟨q, ⟨hqC, hq_ne⟩, hqy⟩ ↦ ⟨⟨q, hqC, hqy⟩, fun hy ↦ hq_ne ?_⟩,
        fun ⟨⟨q, hqC, hqy⟩, hy⟩ ↦ ⟨q, ⟨hqC, fun hq ↦ hy (hqy ▸ hq ▸ hpm_eq)⟩, hqy⟩⟩
      exact (eq_gehmanEmb_of_gehmanWordProj hm_ioo (hqy.trans hy)).trans
        (eq_gehmanEmb_of_gehmanWordProj hm_ioo hpm_eq).symm
    have hC_diff_conn : IsConnected (C \ {pm}) := by
      have himC : ((↑) : ↥C → ↥G) '' (({⟨pm, hpmC⟩} : Set ↥C)ᶜ) = C \ {pm} := by
        ext q; simp [Subtype.ext_iff]
      rw [← himC]
      exact (isConnected_compl_singleton_of_homeomorph_circle e.symm ⟨pm, hpmC⟩).image _
        continuous_subtype_val.continuousOn
    rw [← him]; exact hC_diff_conn.image ψ hψ_cont.continuousOn
  obtain ⟨z, -, hz1, hz2⟩ := hS_diff_conn.isPreconnected (Set.Iio m) (Set.Ioi m)
    isOpen_Iio isOpen_Ioi (fun _ hy ↦ lt_or_gt_of_ne hy.2)
    ⟨a, ⟨haS, ne_of_lt hma⟩, hma⟩ ⟨b, ⟨hbS, ne_of_gt hmb⟩, hmb⟩
  exact lt_asymm hz1 hz2

/-- Example 4.5 (`\label{exoif6hdt7}`): $\mathcal{O}_F(0)$ is a dendrite (the Gehman dendrite). -/
theorem isDendrite_orbitSet_gehmanDendriteMap_zero :
    IsDendrite ↥(orbitSet (fun t ↦ (gehmanDendriteMap t : Set unitInterval)) 0) :=
  isDendrite_iff.mpr
    ⟨isCompact_iff_compactSpace.mp
        (isCompact_orbitSet gehmanDendriteMap upperHemicontinuous_gehmanDendriteMap 0),
      isConnected_iff_connectedSpace.mp isContinuum_orbitSet_gehmanDendriteMap_zero.isConnected,
      locallyConnectedSpace_gehman, not_isSimpleClosedCurve_gehman⟩

end Example45GehmanDendrite

end Papers.arxiv_2507_12272
