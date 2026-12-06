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
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.MetricSpace.PiNat
import Papers.arxiv_2507_12272.Semicontinuity
import Papers.arxiv_2507_12272.OrbitSets
import Papers.arxiv_2507_12272.ContinuumOrbits

/-!
# The Infinite Fan Dendrite $F_\omega$ as an Orbit Set

This module formalizes Example 4.4 (`\label{exm8uh6}`) of `arXiv:2507.12272` under standard Lean
axioms, together with circle-disconnection helpers used to rule out simple closed curves in both
$F_\omega$ and the Gehman dendrite (`GehmanDendrite`).

## Main declarations

- Circle / simple-closed-curve helpers: `isConnected_compl_singleton_of_homeomorph_sphere`,
  `isConnected_compl_singleton_of_homeomorph_circle`, `not_isSimpleClosedCurve_of_sub_real`.
- Fan dendrite map & branches: `fanDendriteMap`, `upperHemicontinuous_fanDendriteMap`,
  `fanBranch`, `pairwise_disjoint_fanBranch`, `closure_fanBranch_sdiff`,
  `isArc_closure_fanBranch`, `orbitSet_fanDendriteMap_zero`, `tendsto_diam_fanBranch`.
- Dendrite structure & planar model: `isDendrite_orbitSet_fanDendriteMap_zero`,
  `planarFanTip`, `planarFan`, `nonempty_orbitSet_fanDendriteMap_homeomorph_planarFan`.

## Source correspondence

- `arXiv:2507.12272`, Section 4 (`\label{MoreOrbits}`): Example 4.4 (`\label{exm8uh6}`),
  Figure 2 (`\label{fig:enter-labelegt}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_12272

open Set Filter Topology
open scoped PiCountable

section CircleCurveHelpers

private def circleHomeomorphSphere : Circle ≃ₜ Metric.sphere (0 : ℂ) 1 where
  toEquiv := ⟨fun z ↦ ⟨(z : ℂ), z.2⟩, fun z ↦ ⟨(z : ℂ), z.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  continuous_toFun := continuous_induced_rng.mpr continuous_subtype_val
  continuous_invFun := continuous_induced_rng.mpr continuous_subtype_val

private lemma isConnected_circle_diff_singleton (z : Circle) :
    IsConnected (({z} : Set Circle)ᶜ) := by
  let g : ℝ → Circle := fun θ ↦ Circle.exp θ * z
  have hg_img : g '' Ioo 0 (2 * Real.pi) = ({z} : Set Circle)ᶜ := by
    ext w; simp only [g, mem_image, mem_Ioo, mem_compl_iff, mem_singleton_iff]
    refine ⟨?_, fun hw ↦ ?_⟩
    · rintro ⟨θ, ⟨h1, h2⟩, rfl⟩ heq
      have hexp : Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
        have h := congrArg (Subtype.val : Circle → ℂ) heq
        rw [Circle.coe_mul, Circle.coe_exp] at h
        exact mul_right_cancel₀ z.coe_ne_zero (h.trans (one_mul _).symm)
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
      have hk' : θ = (k : ℝ) * (2 * Real.pi) := Complex.ofReal_inj.mp <|
        mul_right_cancel₀ Complex.I_ne_zero (by push_cast; linear_combination hk)
      rcases Int.lt_trichotomy k 0 with hk_neg | rfl | hk_pos
      · have : (k : ℝ) < 0 := Int.cast_lt_zero.mpr hk_neg; nlinarith [Real.pi_pos]
      · simp at hk'; linarith
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hk_pos
        nlinarith [Real.pi_pos]
    · let u : ℂ := (w : ℂ) / (z : ℂ)
      have hu_norm : ‖u‖ = 1 := by rw [norm_div, w.norm_coe, z.norm_coe, div_one]
      have hu_exp : Complex.exp ((Complex.arg u : ℂ) * Complex.I) = u := by
        simpa [u, hu_norm] using Complex.norm_mul_exp_arg_mul_I u
      have hu1 : u ≠ 1 := fun h ↦ hw (Circle.ext ((div_eq_one_iff_eq z.coe_ne_zero).mp h))
      have harg0 : Complex.arg u ≠ 0 := fun h ↦ hu1 (by rw [← hu_exp, h]; simp)
      rcases lt_or_gt_of_ne harg0 with hneg | hpos
      · refine ⟨Complex.arg u + 2 * Real.pi,
          ⟨by linarith [Complex.neg_pi_lt_arg u], by linarith⟩, Circle.ext ?_⟩
        rw [Circle.coe_mul, Circle.coe_exp, Complex.ofReal_add, Complex.ofReal_mul,
          Complex.ofReal_ofNat, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one,
          hu_exp]
        exact div_mul_cancel₀ _ z.coe_ne_zero
      · refine ⟨Complex.arg u, ⟨hpos, by linarith [Complex.arg_le_pi u, Real.pi_pos]⟩,
          Circle.ext ?_⟩
        rw [Circle.coe_mul, Circle.coe_exp, hu_exp]; exact div_mul_cancel₀ _ z.coe_ne_zero
  rw [← hg_img]
  exact (isConnected_Ioo (by positivity : (0 : ℝ) < 2 * Real.pi)).image g
    (Circle.exp.continuous.mul continuous_const).continuousOn

/-- Removing any single point from a space homeomorphic to `Circle` leaves a connected
complement. -/
lemma isConnected_compl_singleton_of_homeomorph_circle {Y : Type*} [TopologicalSpace Y]
    (e : Y ≃ₜ Circle) (p : Y) : IsConnected (({p} : Set Y)ᶜ) := by
  have heq : (({p} : Set Y)ᶜ) = e.symm '' (({e p} : Set Circle)ᶜ) := by
    ext q; simp only [mem_compl_iff, mem_singleton_iff, mem_image]
    exact ⟨fun hq ↦ ⟨e q, fun h ↦ hq (e.injective h), e.symm_apply_apply q⟩,
      fun ⟨w, hw, hwq⟩ hq ↦ hw (by rw [← e.apply_symm_apply w, hwq, hq])⟩
  rw [heq]; exact (isConnected_circle_diff_singleton (e p)).image _ e.symm.continuous.continuousOn

/-- Removing any single point from a space homeomorphic to the unit sphere in `ℂ` leaves a
connected complement. -/
lemma isConnected_compl_singleton_of_homeomorph_sphere {Y : Type*} [TopologicalSpace Y]
    (e : Y ≃ₜ Metric.sphere (0 : ℂ) 1) (p : Y) : IsConnected (({p} : Set Y)ᶜ) :=
  isConnected_compl_singleton_of_homeomorph_circle (e.trans circleHomeomorphSphere.symm) p

/-- A subset admitting a topological embedding into `ℝ` cannot be a simple closed curve. -/
theorem not_isSimpleClosedCurve_of_sub_real {X : Type*} [TopologicalSpace X]
    {C : Set X} (f : ↥C → ℝ) (hf : Topology.IsEmbedding f) :
    ¬ TopologicalSpace.IsSimpleClosedCurve C := by
  intro hC
  obtain ⟨e⟩ := TopologicalSpace.isSimpleClosedCurve_iff.mp hC
  have : CompactSpace ↥C := isCompact_iff_compactSpace.mp hC.isCompact
  have : ConnectedSpace ↥C := isConnected_iff_connectedSpace.mp hC.isConnected
  let S : Set ℝ := Set.range f
  have hS_comp : IsCompact S := isCompact_range hf.continuous
  have hS_conn : IsConnected S := by
    rw [show S = f '' Set.univ from Set.image_univ.symm]
    exact isConnected_univ.image f hf.continuous.continuousOn
  have hS_nontriv : S.Nontrivial := ⟨f (e 1), mem_range_self _, f (e (-1)), mem_range_self _,
    fun heq ↦ (Circle.neg_ne_self 1).symm (e.injective (hf.injective heq))⟩
  let a := sInf S
  let b := sSup S
  have haS : a ∈ S := hS_comp.sInf_mem hS_conn.nonempty
  have hbS : b ∈ S := hS_comp.sSup_mem hS_conn.nonempty
  have hab : a < b := by
    obtain ⟨x, hxS, y, hyS, hxy⟩ := hS_nontriv
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · linarith [csInf_le hS_comp.bddBelow hxS, le_csSup hS_comp.bddAbove hyS]
    · linarith [csInf_le hS_comp.bddBelow hyS, le_csSup hS_comp.bddAbove hxS]
  let m := (a + b) / 2
  have hma : a < m := by dsimp [m]; linarith
  have hmb : m < b := by dsimp [m]; linarith
  obtain ⟨p, hfp⟩ : m ∈ S := hS_conn.isPreconnected.Icc_subset haS hbS ⟨hma.le, hmb.le⟩
  have hS_diff_conn : IsConnected (S \ {m}) := by
    have him : f '' (({p} : Set ↥C)ᶜ) = S \ {m} := by
      ext y; simp only [mem_image, mem_compl_iff, mem_singleton_iff, S, Set.mem_sdiff, mem_range]
      exact ⟨fun ⟨q, hqp, hqy⟩ ↦ ⟨⟨q, hqy⟩,
          fun hfm ↦ hqp (hf.injective (hqy.trans (hfm.trans hfp.symm)))⟩,
        fun ⟨⟨q, hqy⟩, hqm⟩ ↦ ⟨q, fun hqp ↦ hqm (hqy ▸ hqp ▸ hfp), hqy⟩⟩
    rw [← him]
    exact (isConnected_compl_singleton_of_homeomorph_circle e.symm p).image f
      hf.continuous.continuousOn
  obtain ⟨z, -, hz1, hz2⟩ := hS_diff_conn.isPreconnected (Set.Iio m) (Set.Ioi m)
    isOpen_Iio isOpen_Ioi (fun _ hy ↦ lt_or_gt_of_ne hy.2)
    ⟨a, ⟨haS, ne_of_lt hma⟩, hma⟩ ⟨b, ⟨hbS, ne_of_gt hmb⟩, hmb⟩
  exact lt_asymm hz1 hz2

end CircleCurveHelpers

section Example44FanDendrite

/-- Set-valued map $F \colon [0, 1] \to 2^{[0, 1]}$ in Example 4.4 (`\label{exm8uh6}`):
$F(0) = [0, 1]$ and $F(t) = \{t\}$ for $t \neq 0$. -/
noncomputable def fanDendriteMap (t : unitInterval) :
    TopologicalSpace.NonemptyCompacts unitInterval :=
  if t = 0 then ⊤ else ⟨⟨{t}, isCompact_singleton⟩, singleton_nonempty t⟩
lemma fanDendriteMap_def (t : unitInterval) :
    fanDendriteMap t =
      if t = 0 then ⊤ else ⟨⟨{t}, isCompact_singleton⟩, singleton_nonempty t⟩ := by rfl
@[simp, grind =]
lemma coe_fanDendriteMap_zero : (fanDendriteMap 0 : Set unitInterval) = Set.univ := by
  simp [fanDendriteMap_def]
@[simp, grind =]
lemma coe_fanDendriteMap_of_ne_zero {t : unitInterval} (ht : t ≠ 0) :
    (fanDendriteMap t : Set unitInterval) = {t} := by simp [fanDendriteMap_def, ht]

/-- `fanDendriteMap` is upper hemicontinuous (Example 4.4). -/
theorem upperHemicontinuous_fanDendriteMap :
    UpperHemicontinuous (fun t ↦ (fanDendriteMap t : Set unitInterval)) :=
  upperHemicontinuous_of_isClosed_univ isClosed_singleton
    (fun _ ht ↦ by rw [mem_singleton_iff.mp ht, coe_fanDendriteMap_zero])
    (fun _ ht ↦ coe_fanDendriteMap_of_ne_zero ht)

/-- The `n`-th half-open branch $A_n = \{(0, \ldots, 0, s, s, \ldots) : s \in (0, 1]\}$ (with
$n + 1$ leading zeros) of the dendrite $F_\omega$ in Example 4.4 (`\label{exm8uh6}`). -/
def fanBranch (n : ℕ) : Set (ℕ → unitInterval) :=
  {x : ℕ → unitInterval | (∀ i ≤ n, x i = 0) ∧ ∃ s : unitInterval, 0 < s ∧ ∀ i ≥ n + 1, x i = s}
lemma fanBranch_def (n : ℕ) :
    fanBranch n =
      {x : ℕ → unitInterval |
        (∀ i ≤ n, x i = 0) ∧ ∃ s : unitInterval, 0 < s ∧ ∀ i ≥ n + 1, x i = s} := by rfl
@[simp, grind =]
lemma mem_fanBranch_iff {n : ℕ} {x : ℕ → unitInterval} :
    x ∈ fanBranch n ↔
      (∀ i ≤ n, x i = 0) ∧ ∃ s : unitInterval, 0 < s ∧ ∀ i ≥ n + 1, x i = s := by exact Iff.rfl

private def fanBranchEmb (n : ℕ) (s : unitInterval) (i : ℕ) : unitInterval :=
  if i ≤ n then 0 else s
private lemma fanBranchEmb_of_le {n : ℕ} (s : unitInterval) {i : ℕ} (hi : i ≤ n) :
    fanBranchEmb n s i = 0 := ite_eq_left_iff.mpr fun h ↦ absurd hi h
private lemma fanBranchEmb_of_gt {n : ℕ} (s : unitInterval) {i : ℕ} (hi : n < i) :
    fanBranchEmb n s i = s := ite_eq_right_iff.mpr fun h ↦ absurd (not_le.mpr hi) (not_not.mpr h)

private lemma isClosedEmbedding_fanBranchEmb (n : ℕ) :
    Topology.IsClosedEmbedding (fanBranchEmb n) :=
  (continuous_pi fun _ ↦ by
    dsimp [fanBranchEmb]
    split_ifs <;> [exact continuous_const; exact continuous_id]).isClosedEmbedding
    fun s₁ s₂ h ↦ by
      have hval := congrFun h (n + 1)
      rwa [fanBranchEmb_of_gt s₁ (Nat.lt_succ_self n),
        fanBranchEmb_of_gt s₂ (Nat.lt_succ_self n)] at hval

private lemma range_fanBranchEmb_eq (n : ℕ) :
    Set.range (fanBranchEmb n) = insert (fun _ : ℕ ↦ 0) (fanBranch n) := by
  ext x; simp only [mem_range, mem_insert_iff, mem_fanBranch_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨s, rfl⟩
    by_cases hs : s = 0
    · left; subst hs; ext i; dsimp [fanBranchEmb]; split_ifs <;> rfl
    · exact Or.inr ⟨fun _ hi ↦ fanBranchEmb_of_le s hi, s,
        lt_of_le_of_ne unitInterval.nonneg' (Ne.symm hs),
        fun _ hi ↦ fanBranchEmb_of_gt s (by omega)⟩
  · rintro (rfl | ⟨h0, s, -, hs⟩)
    · exact ⟨0, funext fun i ↦ by dsimp [fanBranchEmb]; split_ifs <;> rfl⟩
    · refine ⟨s, funext fun i ↦ ?_⟩
      by_cases hi : i ≤ n
      · rw [fanBranchEmb_of_le s hi, h0 i hi]
      · rw [fanBranchEmb_of_gt s (not_le.mp hi), hs i (by omega)]

private lemma closure_fanBranch_eq (n : ℕ) :
    closure (fanBranch n) = Set.range (fanBranchEmb n) := by
  apply subset_antisymm
  · rw [(isClosedEmbedding_fanBranchEmb n).isClosed_range.closure_subset_iff,
      range_fanBranchEmb_eq]
    exact subset_insert _ _
  · rw [range_fanBranchEmb_eq, insert_subset_iff]
    refine ⟨mem_closure_iff_seq_limit.mpr ?_, subset_closure⟩
    let seq : ℕ → ℕ → unitInterval := fun k ↦ fanBranchEmb n
      ⟨1 / ((k : ℝ) + 1), by positivity, by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]⟩
    refine ⟨seq, fun k ↦ ⟨fun _ hi ↦ fanBranchEmb_of_le _ hi, _, ?_,
      fun _ hi ↦ fanBranchEmb_of_gt _ (by omega)⟩, tendsto_pi_nhds.mpr fun i ↦ ?_⟩
    · change (0 : ℝ) < 1 / ((k : ℝ) + 1); positivity
    · dsimp [seq, fanBranchEmb]; split_ifs
      · exact tendsto_const_nhds
      · rw [tendsto_subtype_rng]; simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

/-- Example 4.4 (`\label{exm8uh6}`): The branches $A_n$ are pairwise disjoint. -/
theorem pairwise_disjoint_fanBranch : Pairwise (Function.onFun Disjoint fanBranch) := by
  intro m n hne
  wlog hlt : m < n generalizing m n
  · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  refine Set.disjoint_left.mpr fun x hxm hxn ↦ ?_
  obtain ⟨-, s, hs_pos, hs_eq⟩ := mem_fanBranch_iff.mp hxm
  exact (ne_of_gt hs_pos) ((hs_eq (m + 1) le_rfl).symm.trans
    ((mem_fanBranch_iff.mp hxn).1 (m + 1) (Nat.succ_le_of_lt hlt)))

/-- Example 4.4 (`\label{exm8uh6}`): $\overline{A_n} \setminus A_n = \{(0, 0, \ldots)\}$ for every
$n \in \mathbb{N}$. -/
theorem closure_fanBranch_sdiff (n : ℕ) :
    closure (fanBranch n) \ fanBranch n = {fun _ : ℕ ↦ 0} := by
  rw [closure_fanBranch_eq, range_fanBranchEmb_eq]
  ext x; simp only [Set.mem_sdiff, mem_insert_iff, mem_singleton_iff]
  exact ⟨fun ⟨hx, hnot⟩ ↦ hx.resolve_right hnot, fun hx ↦ by
    subst hx; refine ⟨Or.inl rfl, fun hmem ↦ ?_⟩
    obtain ⟨-, s, hs_pos, hs_eq⟩ := mem_fanBranch_iff.mp hmem
    exact (ne_of_gt hs_pos) (hs_eq (n + 1) le_rfl).symm⟩

/-- Example 4.4 (`\label{exm8uh6}`): $\overline{A_n}$ is an arc for each $n \in \mathbb{N}$. -/
theorem isArc_closure_fanBranch (n : ℕ) :
    TopologicalSpace.IsArcSubset (closure (fanBranch n)) :=
  ⟨((isClosedEmbedding_fanBranchEmb n).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (closure_fanBranch_eq n).symm)).symm⟩

/-- Example 4.4 (`\label{exm8uh6}`): $\mathcal{O}_F(0) = \left(\bigcup_{n \in \mathbb{N}} A_n\right)
\cup \{(0, 0, \ldots)\}$. -/
theorem orbitSet_fanDendriteMap_zero :
    orbitSet (fun t ↦ (fanDendriteMap t : Set unitInterval)) 0 =
      (⋃ n : ℕ, fanBranch n) ∪ {fun _ : ℕ ↦ 0} := by
  ext x; simp only [mem_orbitSet_iff, mem_union, mem_iUnion, mem_fanBranch_iff, mem_singleton_iff]
  refine ⟨fun ⟨hx0, hstep⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hall : ∀ i : ℕ, x i = 0
    · exact Or.inr (funext hall)
    · push Not at hall
      let m := Nat.find hall
      have hxm : x m ≠ 0 := Nat.find_spec hall
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (fun h0 ↦ hxm (h0 ▸ hx0) : m ≠ 0)
      have hle : ∀ i ≤ n, x i = 0 := fun i hi ↦ not_not.mp (Nat.find_min hall (by omega))
      have hxn1 : x (n + 1) ≠ 0 := by simpa [hn] using hxm
      refine Or.inl ⟨n, hle, x (n + 1),
        lt_of_le_of_ne unitInterval.nonneg' (Ne.symm hxn1), fun i hi ↦ ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
      induction k with
      | zero => rfl
      | succ k ih =>
        have hk := hstep (n + 1 + k)
        have hne : x (n + 1 + k) ≠ 0 := by rw [ih (by omega)]; exact hxn1
        rw [coe_fanDendriteMap_of_ne_zero hne, mem_singleton_iff] at hk
        simpa [Nat.add_assoc] using hk.trans (ih (by omega))
  · rcases h with ⟨n, hle, s, hs_pos, hs_eq⟩ | rfl
    · refine ⟨hle 0 (Nat.zero_le n), fun i ↦ ?_⟩
      by_cases hi : i ≤ n
      · rw [hle i hi, coe_fanDendriteMap_zero]; exact mem_univ _
      · have hgt : n + 1 ≤ i := by omega
        have hne : x i ≠ 0 := by rw [hs_eq i hgt]; exact ne_of_gt hs_pos
        rw [coe_fanDendriteMap_of_ne_zero hne, mem_singleton_iff,
          hs_eq (i + 1) (by omega), hs_eq i hgt]
    · exact ⟨rfl, fun _ ↦ by rw [coe_fanDendriteMap_zero]; exact mem_univ _⟩

/-- Example 4.4 (`\label{exm8uh6}`): $\lim_{n \to \infty} \mathrm{diam}(A_n) = 0$. -/
theorem tendsto_diam_fanBranch :
    Tendsto (fun n : ℕ ↦ Metric.diam (fanBranch n)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    (fun _ ↦ Metric.diam_nonneg) fun n ↦
      Metric.diam_le_of_forall_dist_le (by positivity) fun _ hx _ hy ↦
        dist_piNat_le_of_eq_le n fun i hi ↦
          ((mem_fanBranch_iff.mp hx).1 i hi).trans ((mem_fanBranch_iff.mp hy).1 i hi).symm

private lemma fanZeroPt_mem :
    (fun _ : ℕ ↦ (0 : unitInterval)) ∈
      orbitSet (fun t ↦ (fanDendriteMap t : Set unitInterval)) 0 := by
  rw [orbitSet_fanDendriteMap_zero]; exact Or.inr rfl

private lemma fanBranchEmb_mem {n : ℕ} (s : unitInterval) :
    fanBranchEmb n s ∈ orbitSet (fun t ↦ (fanDendriteMap t : Set unitInterval)) 0 := by
  rw [orbitSet_fanDendriteMap_zero]
  rcases range_fanBranchEmb_eq n ▸ mem_range_self (f := fanBranchEmb n) s with h0 | hbr
  · exact Or.inr h0
  · exact Or.inl (mem_iUnion.mpr ⟨n, hbr⟩)

private lemma exists_fanBranch_of_ne_zero
    {q : ↥(orbitSet (fun t ↦ (fanDendriteMap t : Set unitInterval)) 0)}
    (hq0 : q.1 ≠ fun _ : ℕ ↦ 0) : ∃ n : ℕ, q.1 ∈ fanBranch n := by
  obtain ⟨x, hx⟩ := q; rw [orbitSet_fanDendriteMap_zero] at hx
  exact mem_iUnion.mp (hx.resolve_right hq0)

private lemma eq_fanBranchEmb_of_mem_fanBranch {q : ℕ → unitInterval} {n : ℕ}
    (hqn : q ∈ fanBranch n) : q = fanBranchEmb n (q (n + 1)) := by
  obtain ⟨h0, _, -, hs_eq⟩ := mem_fanBranch_iff.mp hqn
  refine funext fun i ↦ ?_
  by_cases hi : i ≤ n
  · exact (h0 i hi).trans (fanBranchEmb_of_le _ hi).symm
  · exact ((hs_eq i (by omega)).trans (hs_eq (n + 1) le_rfl).symm).trans
      (fanBranchEmb_of_gt _ (not_le.mp hi)).symm

private lemma isOpen_coordLt_zero (N : ℕ) (ε : ℝ) :
    IsOpen {q : ↥(orbitSet (fun t ↦ (fanDendriteMap t : Set unitInterval)) 0) |
      ∀ i ≤ N, (q.1 i : ℝ) < ε} := by
  have heq : {q : ↥(orbitSet (fun t ↦ (fanDendriteMap t : Set unitInterval)) 0) |
      ∀ i ≤ N, (q.1 i : ℝ) < ε} =
      ⋂ i ∈ Finset.range (N + 1), {q | (q.1 i : ℝ) < ε} := by ext q; simp
  rw [heq]; refine isOpen_biInter_finset fun i _ ↦ isOpen_lt ?_ continuous_const
  exact continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)

private lemma isOpen_fanBranch_orbitSet (n : ℕ) :
    IsOpen {q : ↥(orbitSet (fun t ↦ (fanDendriteMap t : Set unitInterval)) 0) |
      q.1 ∈ fanBranch n} := by
  let O := orbitSet (fun t ↦ (fanDendriteMap t : Set unitInterval)) 0
  have heq : {q : ↥O | q.1 ∈ fanBranch n} =
      ⋂ i ∈ Finset.range (n + 1), {q : ↥O | (q.1 i : ℝ) < (q.1 (n + 1) : ℝ)} := by
    ext ⟨q, hq⟩; simp only [mem_ofPred_eq, mem_iInter, Finset.mem_range, Nat.lt_succ_iff]
    refine ⟨fun hqn i hi ↦ ?_, fun hlt ↦ ?_⟩
    · obtain ⟨h0, s, hs_pos, hs_eq⟩ := mem_fanBranch_iff.mp hqn
      rw [h0 i hi, hs_eq (n + 1) le_rfl]; exact hs_pos
    · have hne0 : q ≠ fun _ : ℕ ↦ 0 := fun h0 ↦ by
        have h1 := hlt 0 (Nat.zero_le n); rw [h0] at h1; exact lt_irrefl _ h1
      obtain ⟨m, hqm⟩ := exists_fanBranch_of_ne_zero (q := ⟨q, hq⟩) hne0
      obtain ⟨h0m, _, -, hs_eqm⟩ := mem_fanBranch_iff.mp hqm
      dsimp only at h0m hs_eqm
      have hmn : m = n := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt_mn | hgt_mn
        · have h1 := hlt (m + 1) (Nat.succ_le_of_lt hlt_mn)
          rw [hs_eqm (m + 1) le_rfl, hs_eqm (n + 1) (by omega)] at h1; exact lt_irrefl _ h1
        · have h1 := hlt 0 (Nat.zero_le n)
          rw [h0m 0 (Nat.zero_le m), h0m (n + 1) (Nat.succ_le_of_lt hgt_mn)] at h1
          exact lt_irrefl _ h1
      exact hmn ▸ hqm
  rw [heq]; refine isOpen_biInter_finset fun i _ ↦ isOpen_lt ?_ ?_
  · exact continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)
  · exact continuous_subtype_val.comp ((continuous_apply (n + 1)).comp continuous_subtype_val)

/-- Example 4.4 (`\label{exm8uh6}`): $\mathcal{O}_F(0)$ is a dendrite (the infinite fan dendrite
$F_\omega$). -/
theorem isDendrite_orbitSet_fanDendriteMap_zero :
    IsDendrite ↥(orbitSet (fun t ↦ (fanDendriteMap t : Set unitInterval)) 0) := by
  let O := orbitSet (fun t ↦ (fanDendriteMap t : Set unitInterval)) 0
  have hO_comp : CompactSpace ↥O := isCompact_iff_compactSpace.mp
    (isCompact_orbitSet fanDendriteMap upperHemicontinuous_fanDendriteMap 0)
  have hO_conn : ConnectedSpace ↥O := isConnected_iff_connectedSpace.mp
    (isContinuum_orbitSet fanDendriteMap upperHemicontinuous_fanDendriteMap (fun t ↦ by
      by_cases ht : t = 0
      · subst ht; rw [coe_fanDendriteMap_zero]; exact isConnected_univ
      · rw [coe_fanDendriteMap_of_ne_zero ht]; exact isConnected_singleton) 0).isConnected
  let zeroPt : ↥O := ⟨fun _ : ℕ ↦ 0, fanZeroPt_mem⟩
  let embO : ℕ → unitInterval → ↥O := fun n s ↦ ⟨fanBranchEmb n s, fanBranchEmb_mem s⟩
  have hembO_cont : ∀ n, Continuous (embO n) := fun n ↦
    Continuous.subtype_mk (isClosedEmbedding_fanBranchEmb n).continuous _
  have hO_lc : LocallyConnectedSpace ↥O := by
    rw [locallyConnectedSpace_iff_connected_subsets]
    intro p U hU
    by_cases hp0 : p = zeroPt
    · subst hp0
      rw [nhds_subtype_eq_comap, Filter.mem_comap] at hU; obtain ⟨W, hW_nhds, hWU⟩ := hU
      rw [nhds_pi, Filter.mem_pi] at hW_nhds; obtain ⟨I, hI_fin, t, ht_nhds, ht_sub⟩ := hW_nhds
      let N : ℕ := hI_fin.toFinset.sup id
      have hev_ball : ∀ i : ℕ, ∃ δ : ℝ, 0 < δ ∧
          (i ∈ I → ∀ u : unitInterval, (u : ℝ) < δ → u ∈ t i) := fun i ↦ by
        by_cases hi : i ∈ I
        · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (ht_nhds i)
          exact ⟨δ, hδ, fun _ u hu ↦ hball (by
            rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
              show ((0 : unitInterval) : ℝ) = 0 from rfl, sub_zero, abs_of_nonneg u.2.1]; exact hu)⟩
        · exact ⟨1, zero_lt_one, fun h ↦ absurd h hi⟩
      choose δ hδ_pos hδ_sub using hev_ball
      let ε : ℝ := (Finset.range (N + 1)).inf' Finset.nonempty_range_add_one δ
      have hε_pos : 0 < ε := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hδ_pos i
      let V : Set ↥O := {q : ↥O | ∀ i ≤ N, (q.1 i : ℝ) < ε}
      have hVU : V ⊆ U := fun q hq ↦ hWU <| ht_sub fun i hiI ↦ by
        have hiN : i ≤ N := Finset.le_sup (f := id) (hI_fin.mem_toFinset.mpr hiI)
        exact hδ_sub i hiI (q.1 i) (lt_of_lt_of_le (hq i hiN)
          (Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hiN))))
      refine ⟨V, (isOpen_coordLt_zero N ε).mem_nhds fun _ _ ↦ hε_pos,
        isPreconnected_of_forall_pair fun q₁ hq₁ q₂ hq₂ ↦ ?_, hVU⟩
      have hjoin : ∀ q ∈ V, ∃ S : Set ↥O, IsConnected S ∧ zeroPt ∈ S ∧ q ∈ S ∧ S ⊆ V := by
        intro q hq
        by_cases hq0 : q = zeroPt
        · subst hq0; exact ⟨{zeroPt}, isConnected_singleton, rfl, rfl,
            singleton_subset_iff.mpr fun _ _ ↦ hε_pos⟩
        · obtain ⟨n, hqn⟩ := exists_fanBranch_of_ne_zero fun h0 ↦ hq0 (Subtype.ext h0)
          refine ⟨embO n '' Set.Icc 0 (q.1 (n + 1)),
            (isConnected_Icc unitInterval.nonneg').image (embO n) (hembO_cont n).continuousOn,
            ⟨0, Set.left_mem_Icc.mpr unitInterval.nonneg', Subtype.ext <| funext fun i ↦ by
              dsimp [embO, fanBranchEmb, zeroPt]; split_ifs <;> rfl⟩,
            ⟨q.1 (n + 1), Set.right_mem_Icc.mpr unitInterval.nonneg',
              Subtype.ext (eq_fanBranchEmb_of_mem_fanBranch hqn).symm⟩, ?_⟩
          rintro _ ⟨s, ⟨_, hss⟩, rfl⟩ i hiN
          dsimp [embO, fanBranchEmb]
          split_ifs <;> [exact hε_pos; exact lt_of_le_of_lt hss (hq _ (by omega))]
      obtain ⟨S₁, hS₁_conn, hpS₁, hq₁S₁, hS₁V⟩ := hjoin q₁ hq₁
      obtain ⟨S₂, hS₂_conn, hpS₂, hq₂S₂, hS₂V⟩ := hjoin q₂ hq₂
      exact ⟨S₁ ∪ S₂, union_subset hS₁V hS₂V, Or.inl hq₁S₁, Or.inr hq₂S₂,
        (hS₁_conn.union ⟨zeroPt, hpS₁, hpS₂⟩ hS₂_conn).isPreconnected⟩
    · obtain ⟨n, hpn⟩ := exists_fanBranch_of_ne_zero fun h0 ↦ hp0 (Subtype.ext h0)
      obtain ⟨-, s₀, hs₀_pos, hs₀_eq⟩ := mem_fanBranch_iff.mp hpn
      have hemb_p : embO n (p.1 (n + 1)) = p :=
        Subtype.ext (eq_fanBranchEmb_of_mem_fanBranch hpn).symm
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
        ((hembO_cont n).continuousAt.preimage_mem_nhds (hemb_p.symm ▸ hU))
      let δ' := min δ ((p.1 (n + 1) : ℝ) / 2)
      have hδ'_pos : 0 < δ' := lt_min hδ (half_pos (hs₀_eq (n + 1) le_rfl ▸ hs₀_pos))
      let B : Set unitInterval := {s : unitInterval | |(s : ℝ) - (p.1 (n + 1) : ℝ)| < δ'}
      let V : Set ↥O := {q : ↥O | q.1 ∈ fanBranch n} ∩ (fun q : ↥O ↦ q.1 (n + 1)) ⁻¹' B
      have hV_open : IsOpen V := (isOpen_fanBranch_orbitSet n).inter
        ((isOpen_lt (continuous_subtype_val.sub continuous_const).abs continuous_const).preimage
          ((continuous_apply (n + 1)).comp continuous_subtype_val))
      have hV_eq : V = embO n '' B := by
        ext q; simp only [V, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_image]
        refine ⟨fun ⟨hqn, hqI⟩ ↦ ⟨q.1 (n + 1), hqI,
            Subtype.ext (eq_fanBranchEmb_of_mem_fanBranch hqn).symm⟩, fun ⟨s, hsI, hsq⟩ ↦ ?_⟩
        subst hsq
        have hs_pos : 0 < s := by
          have h1 := (abs_lt.mp (show |(s : ℝ) - (p.1 (n + 1) : ℝ)| < δ' from hsI)).1
          have h2 : δ' ≤ (p.1 (n + 1) : ℝ) / 2 := min_le_right _ _
          change (0 : ℝ) < (s : ℝ); linarith
        rw [show (embO n s).1 (n + 1) = s from fanBranchEmb_of_gt s (Nat.lt_succ_self n)]
        exact ⟨⟨fun _ hi ↦ fanBranchEmb_of_le s hi, s, hs_pos,
          fun _ hi ↦ fanBranchEmb_of_gt s (by omega)⟩, hsI⟩
      have hB_preconn : IsPreconnected B := isPreconnected_iff_ordConnected.mpr
        ⟨fun _ hx _ hy z hz ↦ by
          dsimp [B] at hx hy ⊢; rw [abs_lt] at hx hy ⊢
          have := Subtype.coe_le_coe.mpr hz.1; have := Subtype.coe_le_coe.mpr hz.2
          exact ⟨by linarith, by linarith⟩⟩
      refine ⟨V, hV_open.mem_nhds ⟨hpn, by simpa [B] using hδ'_pos⟩, ?_, ?_⟩
      · rw [hV_eq]; exact hB_preconn.image (embO n) (hembO_cont n).continuousOn
      · rw [hV_eq]; rintro _ ⟨s, hsI, rfl⟩
        exact hball (by rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
                        exact lt_of_lt_of_le hsI (min_le_left _ _))
  refine isDendrite_iff.mpr ⟨hO_comp, hO_conn, hO_lc, fun C hC ↦ ?_⟩
  let C_diff : Set ↥O := C \ {zeroPt}
  have hC_sub_branches : C_diff ⊆ ⋃ n : ℕ, {q : ↥O | q.1 ∈ fanBranch n} := fun q ⟨_, hq0⟩ ↦
    mem_iUnion.mpr (exists_fanBranch_of_ne_zero fun h0 ↦ hq0 (Subtype.ext h0))
  have hex_branch : ∃ n : ℕ, C ⊆ {q : ↥O | q.1 ∈ closure (fanBranch n)} := by
    by_cases hC_empty : C_diff.Nonempty
    · obtain ⟨q₀, hq₀⟩ := hC_empty
      obtain ⟨n, hq₀n⟩ := mem_iUnion.mp (hC_sub_branches hq₀)
      have hC_diff_conn : IsConnected C_diff := by
        by_cases h0C : zeroPt ∈ C
        · obtain ⟨φ⟩ := TopologicalSpace.isSimpleClosedCurve_iff.mp hC
          have him : ((↑) : ↥C → ↥O) '' (({⟨zeroPt, h0C⟩} : Set ↥C)ᶜ) = C_diff := by
            ext q; simp [C_diff, Subtype.ext_iff]
          rw [← him]
          exact (isConnected_compl_singleton_of_homeomorph_circle φ.symm ⟨zeroPt, h0C⟩).image _
            continuous_subtype_val.continuousOn
        · dsimp [C_diff]; rw [sdiff_eq_left.mpr (disjoint_singleton_right.mpr h0C)]
          exact hC.isConnected
      let U_n : Set ↥O := {q : ↥O | q.1 ∈ fanBranch n}
      let U_other : Set ↥O := ⋃ (m : ℕ) (_ : m ≠ n), {q : ↥O | q.1 ∈ fanBranch m}
      have hcov_C : C_diff ⊆ U_n ∪ U_other := fun q hq ↦ by
        obtain ⟨m, hqm⟩ := mem_iUnion.mp (hC_sub_branches hq)
        by_cases hmn : m = n
        · subst hmn; exact Or.inl hqm
        · exact Or.inr (mem_iUnion₂.mpr ⟨m, hmn, hqm⟩)
      have hdisj_C : Disjoint C_diff (U_n ∩ U_other) :=
        Set.disjoint_left.mpr fun q _ ⟨hqn, hqo⟩ ↦ by
          obtain ⟨m, hmn, hqm⟩ := mem_iUnion₂.mp hqo
          exact Set.disjoint_left.mp (pairwise_disjoint_fanBranch hmn.symm) hqn hqm
      have hsub_Un : C_diff ⊆ U_n := by
        rcases isPreconnected_iff_subset_of_disjoint.mp hC_diff_conn.isPreconnected U_n U_other
            (isOpen_fanBranch_orbitSet n)
            (isOpen_iUnion fun m ↦ isOpen_iUnion fun _ ↦ isOpen_fanBranch_orbitSet m)
            hcov_C (Set.disjoint_iff_inter_eq_empty.mp hdisj_C) with h1 | h2
        · exact h1
        · obtain ⟨m, hmn, hq₀m⟩ := mem_iUnion₂.mp (h2 hq₀)
          exact False.elim (Set.disjoint_left.mp (pairwise_disjoint_fanBranch hmn.symm) hq₀n hq₀m)
      refine ⟨n, fun q hqC ↦ ?_⟩
      by_cases hq0 : q = zeroPt
      · subst hq0; change (fun _ : ℕ ↦ (0 : unitInterval)) ∈ closure (fanBranch n)
        rw [closure_fanBranch_eq, range_fanBranchEmb_eq]; exact Or.inl rfl
      · exact subset_closure (hsub_Un ⟨hqC, hq0⟩)
    · refine ⟨0, fun q hqC ↦ ?_⟩
      have hq0 : q = zeroPt := by_contra fun hne ↦ hC_empty ⟨q, hqC, hne⟩
      subst hq0; change (fun _ : ℕ ↦ (0 : unitInterval)) ∈ closure (fanBranch 0)
      rw [closure_fanBranch_eq, range_fanBranchEmb_eq]; exact Or.inl rfl
  obtain ⟨n, hC_sub⟩ := hex_branch
  let f : ↥C → ℝ := fun q ↦ (q.1.1 (n + 1) : ℝ)
  have hf_cont : Continuous f := continuous_subtype_val.comp
    ((continuous_apply (n + 1)).comp (continuous_subtype_val.comp continuous_subtype_val))
  have hf_inj : Function.Injective f := fun q₁ q₂ h ↦ by
    obtain ⟨s₁, hs₁⟩ := closure_fanBranch_eq n ▸ hC_sub q₁.2
    obtain ⟨s₂, hs₂⟩ := closure_fanBranch_eq n ▸ hC_sub q₂.2
    have hs_eq : s₁ = s₂ := Subtype.ext <| by
      have hv1 : (q₁.1.1 (n + 1) : ℝ) = (fanBranchEmb n s₁ (n + 1) : ℝ) := by rw [← hs₁]
      have hv2 : (q₂.1.1 (n + 1) : ℝ) = (fanBranchEmb n s₂ (n + 1) : ℝ) := by rw [← hs₂]
      rw [fanBranchEmb_of_gt s₁ (Nat.lt_succ_self n)] at hv1
      rw [fanBranchEmb_of_gt s₂ (Nat.lt_succ_self n)] at hv2
      exact hv1.symm.trans (h.trans hv2)
    exact Subtype.ext (Subtype.ext (hs₁.symm.trans (hs_eq ▸ hs₂)))
  have : CompactSpace ↥C := isCompact_iff_compactSpace.mp hC.isCompact
  exact not_isSimpleClosedCurve_of_sub_real f (hf_cont.isClosedEmbedding hf_inj).isEmbedding hC

/-- Tip $(1 / (n + 1), 1 / (n + 1)^2)$ of the `n`-th segment of the planar fan $F_\omega$ in
Example 4.4 (`\label{exm8uh6}`). -/
noncomputable def planarFanTip (n : ℕ) : ℝ × ℝ :=
  (1 / ((n : ℝ) + 1), 1 / ((n : ℝ) + 1) ^ 2)
lemma planarFanTip_def (n : ℕ) :
    planarFanTip n = (1 / ((n : ℝ) + 1), 1 / ((n : ℝ) + 1) ^ 2) := by rfl
@[simp, grind =]
lemma planarFanTip_fst (n : ℕ) : (planarFanTip n).1 = 1 / ((n : ℝ) + 1) := by rfl
@[simp, grind =]
lemma planarFanTip_snd (n : ℕ) : (planarFanTip n).2 = 1 / ((n : ℝ) + 1) ^ 2 := by rfl

/-- The planar fan $F_\omega = \bigcup_{n \in \mathbb{N}} \overline{(0, 0) (1/(n+1), 1/(n+1)^2)}$
in $\mathbb{R}^2$ from Example 4.4 (`\label{exm8uh6}`). -/
noncomputable def planarFan : Set (ℝ × ℝ) := ⋃ n : ℕ, segment ℝ (0, 0) (planarFanTip n)
lemma planarFan_def : planarFan = ⋃ n : ℕ, segment ℝ (0, 0) (planarFanTip n) := by rfl
@[simp, grind =]
lemma mem_planarFan_iff {p : ℝ × ℝ} :
    p ∈ planarFan ↔ ∃ n : ℕ, p ∈ segment ℝ (0, 0) (planarFanTip n) := by exact mem_iUnion

/-- Example 4.4 (`\label{exm8uh6}`): $\mathcal{O}_F(0)$ is homeomorphic to the planar fan
$F_\omega$. -/
theorem nonempty_orbitSet_fanDendriteMap_homeomorph_planarFan :
    Nonempty (↥(orbitSet (fun t ↦ (fanDendriteMap t : Set unitInterval)) 0) ≃ₜ ↥planarFan) := by
  classical
  let O := orbitSet (fun t ↦ (fanDendriteMap t : Set unitInterval)) 0
  have hO_comp : CompactSpace ↥O := isCompact_iff_compactSpace.mp
    (isCompact_orbitSet fanDendriteMap upperHemicontinuous_fanDendriteMap 0)
  let zeroPt : ↥O := ⟨fun _ : ℕ ↦ 0, fanZeroPt_mem⟩
  let embO : ℕ → unitInterval → ↥O := fun n s ↦ ⟨fanBranchEmb n s, fanBranchEmb_mem s⟩
  let toPlanarFan : ↥O → ↥planarFan := fun q ↦
    if h0 : q.1 = fun _ : ℕ ↦ 0 then
      ⟨(0, 0), mem_planarFan_iff.mpr ⟨0, left_mem_segment ℝ (0, 0) (planarFanTip 0)⟩⟩
    else
      let n := Classical.choose (exists_fanBranch_of_ne_zero h0)
      ⟨(q.1 (n + 1) : ℝ) • planarFanTip n, mem_planarFan_iff.mpr ⟨n, by
        rw [segment_eq_image]; exact ⟨(q.1 (n + 1) : ℝ), (q.1 (n + 1)).2, by simp⟩⟩⟩
  have hzero_val : (toPlanarFan zeroPt : ℝ × ℝ) = (0, 0) := by simp [toPlanarFan, zeroPt]
  have hbranch_val : ∀ {q : ↥O} {n : ℕ}, q.1 ∈ fanBranch n →
      (toPlanarFan q : ℝ × ℝ) = (q.1 (n + 1) : ℝ) • planarFanTip n := by
    intro q n hqn
    obtain ⟨-, s, hs_pos, hs_eq⟩ := mem_fanBranch_iff.mp hqn
    have hq0 : q.1 ≠ fun _ : ℕ ↦ 0 := fun h0 ↦
      (ne_of_gt hs_pos) ((hs_eq (n + 1) le_rfl).symm.trans (congrFun h0 (n + 1)))
    dsimp [toPlanarFan]; rw [dite_eq_right hq0]
    have hm := Classical.choose_spec (exists_fanBranch_of_ne_zero (q := q) hq0)
    have hmn : Classical.choose (exists_fanBranch_of_ne_zero (q := q) hq0) = n :=
      by_contra fun hne ↦ Set.disjoint_left.mp (pairwise_disjoint_fanBranch hne) hm hqn
    rw [hmn]
  have hzero_ne_branch : ∀ {q₁ q₂ : ↥O}, q₁ = zeroPt → q₂ ≠ zeroPt →
      toPlanarFan q₁ ≠ toPlanarFan q₂ := by
    intro q₁ q₂ h1 h2 heq
    obtain ⟨n, hqn⟩ := exists_fanBranch_of_ne_zero fun h0 ↦ h2 (Subtype.ext h0)
    obtain ⟨-, s, hs_pos, hs_eq⟩ := mem_fanBranch_iff.mp hqn
    have hfst := congrArg (fun x : ↥planarFan ↦ x.1.1) heq
    rw [h1, hzero_val, hbranch_val hqn] at hfst
    simp only [Prod.smul_fst, smul_eq_mul, planarFanTip_fst, mul_one_div] at hfst
    rw [hs_eq (n + 1) le_rfl] at hfst
    have hpos : (0 : ℝ) < (s : ℝ) / ((n : ℝ) + 1) := div_pos hs_pos (by positivity)
    linarith
  have hinj : Function.Injective toPlanarFan := by
    intro q₁ q₂ heq
    by_cases h1 : q₁ = zeroPt <;> by_cases h2 : q₂ = zeroPt
    · exact h1.trans h2.symm
    · exact False.elim (hzero_ne_branch h1 h2 heq)
    · exact False.elim (hzero_ne_branch h2 h1 heq.symm)
    · obtain ⟨n₁, hqn₁⟩ := exists_fanBranch_of_ne_zero fun h0 ↦ h1 (Subtype.ext h0)
      obtain ⟨n₂, hqn₂⟩ := exists_fanBranch_of_ne_zero fun h0 ↦ h2 (Subtype.ext h0)
      have hval := congrArg Subtype.val heq
      rw [hbranch_val hqn₁, hbranch_val hqn₂] at hval
      obtain ⟨-, s₁, hs₁_pos, hs₁_eq⟩ := mem_fanBranch_iff.mp hqn₁
      obtain ⟨-, s₂, hs₂_pos, hs₂_eq⟩ := mem_fanBranch_iff.mp hqn₂
      have hfst := congrArg Prod.fst hval; have hsnd := congrArg Prod.snd hval
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, planarFanTip_fst, planarFanTip_snd,
        mul_one_div] at hfst hsnd
      have hn1_pos : (0 : ℝ) < (n₁ : ℝ) + 1 := by positivity
      have hn2_pos : (0 : ℝ) < (n₂ : ℝ) + 1 := by positivity
      have hs1_r : (0 : ℝ) < (q₁.1 (n₁ + 1) : ℝ) := by rw [hs₁_eq (n₁ + 1) le_rfl]; exact hs₁_pos
      have hs2_r : (0 : ℝ) < (q₂.1 (n₂ + 1) : ℝ) := by rw [hs₂_eq (n₂ + 1) le_rfl]; exact hs₂_pos
      have hcross1 := (div_eq_div_iff hn1_pos.ne' hn2_pos.ne').mp hfst
      have hcross2 := (div_eq_div_iff (pow_pos hn1_pos 2).ne' (pow_pos hn2_pos 2).ne').mp hsnd
      have hfac : (q₂.1 (n₂ + 1) : ℝ) * ((n₁ : ℝ) + 1) * ((n₁ : ℝ) + 1) =
          (q₂.1 (n₂ + 1) : ℝ) * ((n₁ : ℝ) + 1) * ((n₂ : ℝ) + 1) := by
        linear_combination -hcross2 + ((n₂ : ℝ) + 1) * hcross1
      have hn_eq : n₁ = n₂ := by
        exact_mod_cast add_right_cancel (mul_left_cancel₀ (mul_pos hs2_r hn1_pos).ne' hfac)
      subst hn_eq
      have hs_eq : q₁.1 (n₁ + 1) = q₂.1 (n₁ + 1) :=
        Subtype.ext (mul_right_cancel₀ hn1_pos.ne' hcross1)
      exact Subtype.ext <| ((eq_fanBranchEmb_of_mem_fanBranch hqn₁).trans
        (hs_eq ▸ (eq_fanBranchEmb_of_mem_fanBranch hqn₂).symm))
  have hsurj : Function.Surjective toPlanarFan := by
    rintro ⟨p, hp⟩
    obtain ⟨n, hpn⟩ := mem_planarFan_iff.mp hp
    rw [segment_eq_image] at hpn; obtain ⟨t, ht, htp⟩ := hpn
    have htp' : t • planarFanTip n = p := by
      simpa only [← Prod.zero_eq_mk, smul_zero, zero_add] using htp
    by_cases ht0 : t = 0
    · refine ⟨zeroPt, Subtype.ext ?_⟩; dsimp only
      rw [hzero_val, ← htp', ht0, zero_smul, Prod.zero_eq_mk]
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      let s : unitInterval := ⟨t, ht.1, ht.2⟩
      have hbr : (embO n s).1 ∈ fanBranch n := ⟨fun _ hi ↦ fanBranchEmb_of_le s hi, s,
        ht_pos, fun _ hi ↦ fanBranchEmb_of_gt s (by omega)⟩
      refine ⟨embO n s, Subtype.ext ?_⟩; dsimp only; rw [hbranch_val hbr]
      simpa [embO, s, fanBranchEmb_of_gt s (Nat.lt_succ_self n)] using htp'
  have hcont : Continuous toPlanarFan := by
    rw [continuous_iff_continuousAt]; intro q
    by_cases hq0 : q = zeroPt
    · subst hq0; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine Filter.mem_of_superset
        ((isOpen_coordLt_zero N ε).mem_nhds fun _ _ ↦ hε) fun r hr ↦ ?_
      by_cases hr0 : r = zeroPt
      · subst hr0; simpa using hε
      · obtain ⟨n, hrn⟩ := exists_fanBranch_of_ne_zero fun h0 ↦ hr0 (Subtype.ext h0)
        change dist (toPlanarFan r) (toPlanarFan zeroPt) < ε
        rw [Subtype.dist_eq, hzero_val, hbranch_val hrn, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, planarFanTip_fst,
          planarFanTip_snd, sub_zero]
        have hs_nonneg : 0 ≤ (r.1 (n + 1) : ℝ) := (r.1 (n + 1)).2.1
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        have hle_fst : (r.1 (n + 1) : ℝ) * (1 / ((n : ℝ) + 1) ^ 2) ≤
            (r.1 (n + 1) : ℝ) * (1 / ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left
            (one_div_le_one_div_of_le (by positivity) (by nlinarith)) hs_nonneg
        rw [max_eq_left hle_fst, mul_one_div]
        by_cases hlt : n < N
        · exact (div_le_self hs_nonneg hn_ge1).trans_lt (hr (n + 1) hlt)
        · have hNn : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (not_lt.mp hlt)
          calc (r.1 (n + 1) : ℝ) / ((n : ℝ) + 1)
              ≤ 1 / ((n : ℝ) + 1) := div_le_div_of_nonneg_right (r.1 (n + 1)).2.2 (by positivity)
            _ ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hNn
            _ < ε := hN
    · obtain ⟨n, hqn⟩ := exists_fanBranch_of_ne_zero fun h0 ↦ hq0 (Subtype.ext h0)
      let g : ↥O → ↥planarFan := fun r ↦
        ⟨(r.1 (n + 1) : ℝ) • planarFanTip n, mem_planarFan_iff.mpr ⟨n, by
          rw [segment_eq_image]; exact ⟨(r.1 (n + 1) : ℝ), (r.1 (n + 1)).2, by simp⟩⟩⟩
      have hg_cont : Continuous g := by
        refine Continuous.subtype_mk (Continuous.smul (f := fun r : ↥O ↦ (r.1 (n + 1) : ℝ))
          (g := fun _ ↦ planarFanTip n) ?_ continuous_const) _
        exact continuous_subtype_val.comp ((continuous_apply (n + 1)).comp continuous_subtype_val)
      exact hg_cont.continuousAt.congr_of_eventuallyEq
        (Filter.mem_of_superset ((isOpen_fanBranch_orbitSet n).mem_nhds hqn) fun r hr ↦
          Subtype.ext (hbranch_val hr))
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective toPlanarFan ⟨hinj, hsurj⟩)
    hcont⟩

end Example44FanDendrite

end Papers.arxiv_2507_12272
