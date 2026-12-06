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
public import Mathlib.Analysis.Convex.Segment

/-!
# Harmonic Fan and Jones' Set Function

This module constructs the harmonic fan $X = \bigcup_{i=0}^\infty \overline{oa_i} \subseteq
\mathbb{R}^2$ and computes Jones' set function $\mathcal{T}(\{z\})$ for every point $z \in X$,
formalizing the geometric setup of Example 4.8 (`\label{MoreOrbits}`) in `arXiv:2507.12272` under
standard Lean axioms.

## Main declarations

- `harmonicFanTip`, `harmonicFanTip_zero`, `harmonicFanTip_of_ne_zero`: endpoints $a_i$ of the
  rays of the harmonic fan.
- `harmonicFanRay`, `harmonicFanRay_def`, `harmonicFan`, `harmonicFan_def`,
  `mem_harmonicFan_iff`, `harmonicFanOrigin`, `coe_harmonicFanOrigin`: the rays
  $\overline{oa_i}$, the harmonic fan $X$, and its apex $o = (0, 0)$.
- `isContinuum_harmonicFan`, `instCompactSpaceHarmonicFan`, `instConnectedSpaceHarmonicFan`:
  compactness and connectedness of the harmonic fan.
- `mem_segment_tip0_iff`, `jonesT_singleton_harmonicFan`: explicit computation of
  $\mathcal{T}(\{z\})$ on the harmonic fan.

## Source correspondence

- `arXiv:2507.12272`, Section 4 (`\label{MoreOrbits}`), Example 4.8.

## Formalization notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2507_12272

open Set Filter Topology

section HarmonicFan

/-- Tip $a_i$ of the $i$-th segment of the harmonic fan ($a_0 = (1, 0)$ and $a_i = (1, 1/i)$ for
$i \ge 1$). -/
noncomputable def harmonicFanTip (i : ℕ) : ℝ × ℝ :=
  if i = 0 then (1, 0) else (1, (1 : ℝ) / i)

/-- Definitional unfolding of `harmonicFanTip`. -/
theorem harmonicFanTip_def (i : ℕ) :
    harmonicFanTip i = if i = 0 then (1, 0) else (1, (1 : ℝ) / i) := by rfl

/-- The limiting tip $a_0 = (1, 0)$ of the harmonic fan. -/
theorem harmonicFanTip_zero : harmonicFanTip 0 = (1, 0) := by rfl

/-- For $i \neq 0$, the tip $a_i$ equals $(1, 1/i)$. -/
theorem harmonicFanTip_of_ne_zero {i : ℕ} (hi : i ≠ 0) :
    harmonicFanTip i = (1, (1 : ℝ) / i) := by
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hi

/-- The $i$-th closed segment $\overline{o a_i}$ of the harmonic fan in $\mathbb{R}^2$. -/
noncomputable def harmonicFanRay (i : ℕ) : Set (ℝ × ℝ) :=
  segment ℝ (0, 0) (harmonicFanTip i)

/-- Definitional unfolding of `harmonicFanRay`. -/
theorem harmonicFanRay_def (i : ℕ) :
    harmonicFanRay i = segment ℝ (0, 0) (harmonicFanTip i) := by rfl

/-- The harmonic fan $X = \bigcup_{i=0}^\infty \overline{o a_i} \subseteq \mathbb{R}^2$. -/
noncomputable def harmonicFan : Set (ℝ × ℝ) :=
  ⋃ i : ℕ, harmonicFanRay i

/-- Definitional unfolding of `harmonicFan`. -/
theorem harmonicFan_def : harmonicFan = ⋃ i : ℕ, harmonicFanRay i := by rfl

/-- The apex $o = (0, 0)$ of the harmonic fan. -/
noncomputable def harmonicFanOrigin : ↥harmonicFan :=
  ⟨(0, 0), mem_iUnion.mpr ⟨0, left_mem_segment ℝ (0, 0) (harmonicFanTip 0)⟩⟩

/-- Coercion of `harmonicFanOrigin` to $\mathbb{R}^2$ is $(0, 0)$. -/
@[simp, grind =]
theorem coe_harmonicFanOrigin : (harmonicFanOrigin : ℝ × ℝ) = (0, 0) := by rfl

private lemma isContinuum_of_closed_preconnected {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {W : Set X} (hW_ne : W.Nonempty) (hW_closed : IsClosed W) (hW_pre : IsPreconnected W) :
    TopologicalSpace.IsContinuum W :=
  ⟨hW_ne, hW_closed.isCompact, hW_ne, hW_pre⟩

private lemma mem_harmonicFanRay_zero_iff {p : ℝ × ℝ} :
    p ∈ harmonicFanRay 0 ↔ p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = 0 := by
  rw [harmonicFanRay_def, harmonicFanTip_zero, segment_eq_image]
  refine ⟨?_, fun ⟨⟨h0, h1⟩, hy⟩ ↦ ⟨p.1, ⟨h0, h1⟩, Prod.ext (by simp) (by simp [hy])⟩⟩
  rintro ⟨t, ⟨h0, h1⟩, htp⟩
  have h1' := congrArg Prod.fst htp
  have h2' := congrArg Prod.snd htp
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, mul_one, zero_add] at h1' h2'
  exact ⟨⟨h1' ▸ h0, h1' ▸ h1⟩, h2'.symm⟩

private lemma mem_harmonicFanRay_succ_iff (k : ℕ) {p : ℝ × ℝ} :
    p ∈ harmonicFanRay (k + 1) ↔
      p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = p.1 / ((k + 1 : ℕ) : ℝ) := by
  rw [harmonicFanRay_def, harmonicFanTip_of_ne_zero (Nat.succ_ne_zero k), segment_eq_image]
  refine ⟨?_, fun ⟨⟨h0, h1⟩, hy⟩ ↦
    ⟨p.1, ⟨h0, h1⟩, Prod.ext (by simp) (by simp [hy, div_eq_mul_inv])⟩⟩
  rintro ⟨t, ⟨h0, h1⟩, htp⟩
  have h1' := congrArg Prod.fst htp
  have h2' := congrArg Prod.snd htp
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, mul_one, zero_add] at h1' h2'
  exact ⟨⟨h1' ▸ h0, h1' ▸ h1⟩, by rw [← h2', ← h1', div_eq_mul_inv, one_mul]; rfl⟩

private lemma isClosed_harmonicFanRay (i : ℕ) : IsClosed (harmonicFanRay i) := by
  rw [harmonicFanRay_def, segment_eq_image]
  exact (isCompact_Icc.image (((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const))).isClosed

/-- Membership characterization for `harmonicFan`: $p \in X$ iff $p.1 \in [0, 1]$ and either
$p.2 = 0$ or $p.2 = p.1 / (k + 1)$ for some $k \in \mathbb{N}$. -/
theorem mem_harmonicFan_iff {p : ℝ × ℝ} :
    p ∈ harmonicFan ↔ p.1 ∈ Set.Icc (0 : ℝ) 1 ∧
      (p.2 = 0 ∨ ∃ k : ℕ, p.2 = p.1 / ((k + 1 : ℕ) : ℝ)) := by
  simp only [harmonicFan_def, mem_iUnion]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi⟩
    cases i with
    | zero => obtain ⟨hx, hy⟩ := mem_harmonicFanRay_zero_iff.mp hi; exact ⟨hx, Or.inl hy⟩
    | succ k =>
      obtain ⟨hx, hy⟩ := mem_harmonicFanRay_succ_iff k |>.mp hi
      exact ⟨hx, Or.inr ⟨k, hy⟩⟩
  · rintro ⟨hx, hy | ⟨k, hy⟩⟩
    · exact ⟨0, mem_harmonicFanRay_zero_iff.mpr ⟨hx, hy⟩⟩
    · exact ⟨k + 1, mem_harmonicFanRay_succ_iff k |>.mpr ⟨hx, hy⟩⟩

private lemma harmonicFan_subset_Icc :
    harmonicFan ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  intro p hp
  obtain ⟨hx, hy | ⟨k, hy⟩⟩ := mem_harmonicFan_iff.mp hp
  · exact ⟨hx, by rw [hy]; exact Set.left_mem_Icc.mpr zero_le_one⟩
  · have hx0 := hx.1
    refine ⟨hx, by rw [hy]; positivity, ?_⟩
    rw [hy, div_le_one (by positivity)]
    exact hx.2.trans (by exact_mod_cast (by omega : 1 ≤ k + 1))

private lemma isClosed_harmonicFan : IsClosed harmonicFan := by
  rw [isClosed_iff_frequently]
  intro p hp
  have hp_mem : p ∈ closure (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    closure_mono harmonicFan_subset_Icc (mem_closure_iff_frequently.mpr hp)
  rw [(isClosed_Icc.prod isClosed_Icc).closure_eq] at hp_mem
  have hx_mem : p.1 ∈ Set.Icc (0 : ℝ) 1 := hp_mem.1
  by_cases hy0 : p.2 = 0
  · exact mem_harmonicFan_iff.mpr ⟨hx_mem, Or.inl hy0⟩
  · have hy_pos : 0 < p.2 := lt_of_le_of_ne hp_mem.2.1 (Ne.symm hy0)
    have hopen : IsOpen {q : ℝ × ℝ | p.2 / 2 < q.2} := isOpen_lt continuous_const continuous_snd
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / p.2)
    have hclosed_fin : IsClosed (⋃ k ∈ Finset.range (N + 1), harmonicFanRay (k + 1)) :=
      (Finset.finite_toSet _).isClosed_biUnion fun k _ ↦ isClosed_harmonicFanRay (k + 1)
    have hp_fin : p ∈ closure (⋃ k ∈ Finset.range (N + 1), harmonicFanRay (k + 1)) := by
      rw [mem_closure_iff]
      intro V hV hpV
      obtain ⟨q, hqVU, hqX⟩ :=
        (Filter.frequently_iff.mp hp) ((hV.inter hopen).mem_nhds ⟨hpV, half_lt_self hy_pos⟩)
      obtain ⟨i, hi⟩ := mem_iUnion.mp (harmonicFan_def ▸ hqX)
      cases i with
      | zero =>
        obtain ⟨-, hqy⟩ := mem_harmonicFanRay_zero_iff.mp hi
        have : p.2 / 2 < 0 := hqy ▸ hqVU.2
        linarith
      | succ k =>
        obtain ⟨⟨-, hqx1⟩, hqy⟩ := mem_harmonicFanRay_succ_iff k |>.mp hi
        have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have h1 : p.2 / 2 < 1 / ((k + 1 : ℕ) : ℝ) := by
          calc p.2 / 2 < q.2 := hqVU.2
            _ = q.1 / ((k + 1 : ℕ) : ℝ) := hqy
            _ ≤ 1 / ((k + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right hqx1 hkpos.le
        have hk_lt : k < N := by
          have hlt : ((k + 1 : ℕ) : ℝ) < 2 / p.2 := by
            rw [lt_div_iff₀ hy_pos]
            rw [div_lt_div_iff₀ (by norm_num) hkpos] at h1
            linarith
          exact_mod_cast Nat.lt_of_succ_lt (by exact_mod_cast hlt.trans hN)
        exact ⟨q, hqVU.1, mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_lt hk_lt), hi⟩⟩
    rw [hclosed_fin.closure_eq] at hp_fin
    obtain ⟨k, -, hk⟩ := mem_iUnion₂.mp hp_fin
    exact harmonicFan_def ▸ mem_iUnion.mpr ⟨k + 1, hk⟩

/-- The harmonic fan is a compact connected subset of $\mathbb{R}^2$. -/
theorem isContinuum_harmonicFan : TopologicalSpace.IsContinuum harmonicFan :=
  ⟨⟨(0, 0), harmonicFan_def ▸
      mem_iUnion.mpr ⟨0, harmonicFanRay_def 0 ▸ left_mem_segment ℝ (0, 0) (harmonicFanTip 0)⟩⟩,
    IsCompact.of_isClosed_subset (isCompact_Icc.prod isCompact_Icc)
      isClosed_harmonicFan harmonicFan_subset_Icc,
    ⟨(0, 0), harmonicFan_def ▸
      mem_iUnion.mpr ⟨0, harmonicFanRay_def 0 ▸ left_mem_segment ℝ (0, 0) (harmonicFanTip 0)⟩⟩,
    harmonicFan_def ▸ isPreconnected_iUnion
      ⟨(0, 0), mem_iInter.mpr fun i ↦
        harmonicFanRay_def i ▸ left_mem_segment ℝ (0, 0) (harmonicFanTip i)⟩
      fun i ↦ harmonicFanRay_def i ▸ (convex_segment (0, 0) (harmonicFanTip i)).isPreconnected⟩

instance instCompactSpaceHarmonicFan : CompactSpace ↥harmonicFan :=
  isCompact_iff_compactSpace.mp isContinuum_harmonicFan.isCompact

instance instConnectedSpaceHarmonicFan : ConnectedSpace ↥harmonicFan :=
  isConnected_iff_connectedSpace.mp isContinuum_harmonicFan.isConnected

private lemma isContinuum_ray_ball (k : ℕ) (w : ↥harmonicFan)
    (hwk : w.1.2 = w.1.1 / ((k + 1 : ℕ) : ℝ)) (hw1_pos : 0 < w.1.1)
    (rmax : ℝ) (hrmax : 0 < rmax) :
    ∃ W : Set ↥harmonicFan, TopologicalSpace.IsContinuum W ∧
      w ∈ interior W ∧ ∀ p ∈ W, p.1 ∈ harmonicFanRay (k + 1) ∧ |p.1.1 - w.1.1| ≤ rmax := by
  let r : ℝ :=
    min rmax (min (w.1.1 / 2) (w.1.1 / (2 * ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))))
  have hr_pos : 0 < r := lt_min hrmax (lt_min (half_pos hw1_pos) (by positivity))
  have hr_rmax : r ≤ rmax := min_le_left _ _
  have hr_half : r ≤ w.1.1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_gap : r ≤ w.1.1 / (2 * ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  let W : Set ↥harmonicFan :=
    {p : ↥harmonicFan | p.1 ∈ harmonicFanRay (k + 1) ∧ |p.1.1 - w.1.1| ≤ r}
  have hW_closed : IsClosed W :=
    ((isClosed_harmonicFanRay (k + 1)).preimage continuous_subtype_val).inter
      (isClosed_le (continuous_abs.comp
        ((continuous_fst.comp continuous_subtype_val).sub continuous_const)) continuous_const)
  let U : Set ↥harmonicFan :=
    {p : ↥harmonicFan | |p.1.1 - w.1.1| < r ∧ |p.1.2 - w.1.2| < r}
  have hU_open : IsOpen U :=
    (isOpen_lt (continuous_abs.comp
        ((continuous_fst.comp continuous_subtype_val).sub continuous_const))
        continuous_const).inter
      (isOpen_lt (continuous_abs.comp
        ((continuous_snd.comp continuous_subtype_val).sub continuous_const)) continuous_const)
  have hUW : U ⊆ W := by
    intro p ⟨hp1, hp2⟩
    refine ⟨?_, hp1.le⟩
    have hp1_pos : 0 < p.1.1 := by have := (abs_lt.mp hp1).1; linarith
    have hp_mem := mem_harmonicFan_iff.mp p.2
    rcases hp_mem.2 with hp2_0 | ⟨j, hp2_j⟩
    · exfalso
      have := (abs_lt.mp hp2).1
      rw [hp2_0, hwk] at this
      have hdiv : w.1.1 / (2 * ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) <
          w.1.1 / ((k + 1 : ℕ) : ℝ) :=
        div_lt_div_of_pos_left hw1_pos (by positivity) (by
          nlinarith [show (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_pos k,
            show (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) by exact_mod_cast (by omega : 2 ≤ k + 2)])
      linarith
    · by_cases hjk : j = k
      · subst hjk; exact mem_harmonicFanRay_succ_iff j |>.mpr ⟨hp_mem.1, hp2_j⟩
      · exfalso
        have hk1_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        have hk2_cast : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
        have hmul : r * (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ w.1.1 := by
          have h := mul_le_mul_of_nonneg_right hr_gap
            (by positivity : (0 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))
          rw [div_mul_cancel₀ _ (by positivity), hk1_cast, hk2_cast] at h; exact h
        have hdiff_lower : r ≤ |p.1.2 - w.1.2| := by
          rw [hp2_j, hwk]
          have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
          have hj1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
          by_cases hjlt : j < k
          · have hjle : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjlt
            have hp1_ge : w.1.1 - r ≤ p.1.1 := by have := (abs_lt.mp hp1).1; linarith
            have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
            have h1 : (w.1.1 - r) / (k : ℝ) ≤ p.1.1 / ((j + 1 : ℕ) : ℝ) :=
              div_le_div₀ (by linarith) hp1_ge hj1 hjle
            have h2 : r ≤ (w.1.1 - r) / (k : ℝ) - w.1.1 / ((k + 1 : ℕ) : ℝ) := by
              have heq : (w.1.1 - r) / (k : ℝ) - w.1.1 / ((k : ℝ) + 1) =
                  (w.1.1 - r * ((k : ℝ) + 1)) / ((k : ℝ) * ((k : ℝ) + 1)) := by
                field_simp [hk_pos.ne', (by positivity : (k : ℝ) + 1 ≠ 0)]; ring
              rw [hk1_cast, heq, le_div_iff₀ (by positivity)]; nlinarith
            rw [abs_of_nonneg (by linarith)]; linarith
          · have hklt : k < j := lt_of_le_of_ne (not_lt.mp hjlt) (Ne.symm hjk)
            have hk2le : ((k + 2 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : k + 2 ≤ j + 1)
            have hp1_le : p.1.1 ≤ w.1.1 + r := by have := (abs_lt.mp hp1).2; linarith
            have h1 : p.1.1 / ((j + 1 : ℕ) : ℝ) ≤ (w.1.1 + r) / ((k + 2 : ℕ) : ℝ) :=
              div_le_div₀ (by linarith) hp1_le hk2 hk2le
            have h2 : r ≤ w.1.1 / ((k + 1 : ℕ) : ℝ) - (w.1.1 + r) / ((k + 2 : ℕ) : ℝ) := by
              have heq : w.1.1 / ((k : ℝ) + 1) - (w.1.1 + r) / ((k : ℝ) + 2) =
                  (w.1.1 - r * ((k : ℝ) + 1)) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
                field_simp
                  [(by positivity : (k : ℝ) + 1 ≠ 0), (by positivity : (k : ℝ) + 2 ≠ 0)]
                ring
              rw [hk1_cast, hk2_cast, heq, le_div_iff₀ (by positivity)]; nlinarith
            rw [abs_of_nonpos (by linarith), neg_sub]; linarith
        linarith [hp2, hdiff_lower]
  have hwW : w ∈ interior W :=
    interior_maximal hUW hU_open ⟨by simpa using hr_pos, by simpa using hr_pos⟩
  have hW_conn : IsPreconnected W := by
    let a : ℝ := max 0 (w.1.1 - r)
    let b : ℝ := min 1 (w.1.1 + r)
    have ha_le1 : a ≤ 1 :=
      max_le zero_le_one (by linarith [hr_half, (mem_harmonicFan_iff.mp w.2).1.2])
    have hab : a ≤ b := le_min ha_le1 (max_le (by linarith) (by linarith))
    let cl : ℝ → ℝ := fun t ↦ max a (min b t)
    have hcl_mem : ∀ t : ℝ, cl t ∈ Set.Icc a b := fun t ↦
      ⟨le_max_left a _, max_le hab (min_le_left b _)⟩
    have hcl_eq : ∀ t ∈ Set.Icc a b, cl t = t := fun t ⟨hta, htb⟩ ↦ by
      dsimp [cl]; rw [min_eq_right htb, max_eq_right hta]
    let g : ℝ → ↥harmonicFan := fun t ↦
      ⟨(cl t, cl t / ((k + 1 : ℕ) : ℝ)), mem_harmonicFan_iff.mpr
        ⟨⟨(le_max_left 0 _).trans (hcl_mem t).1, (hcl_mem t).2.trans (min_le_left 1 _)⟩,
          Or.inr ⟨k, rfl⟩⟩⟩
    have hcl_cont : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
    have hg_cont : Continuous g := Continuous.subtype_mk (hcl_cont.prodMk (hcl_cont.div_const _)) _
    have hg_image : g '' Set.Icc a b = W := by
      ext p; simp only [mem_image, mem_Icc, W, mem_ofPred_eq, mem_harmonicFanRay_succ_iff, abs_le]
      refine ⟨?_, ?_⟩
      · rintro ⟨t, ht, rfl⟩
        rw [show (g t).1 = (t, t / ((k + 1 : ℕ) : ℝ)) from by dsimp [g]; rw [hcl_eq t ht]]
        exact ⟨⟨⟨(le_max_left _ _).trans ht.1, ht.2.trans (min_le_left _ _)⟩, rfl⟩,
          by linarith [le_max_right (0 : ℝ) (w.1.1 - r)],
          by linarith [min_le_right (1 : ℝ) (w.1.1 + r)]⟩
      · rintro ⟨⟨⟨hp0, hp1⟩, hp2⟩, hp_lo, hp_hi⟩
        have hpab : p.1.1 ∈ Set.Icc a b := ⟨max_le hp0 (by linarith), le_min hp1 (by linarith)⟩
        refine ⟨p.1.1, hpab, Subtype.ext ?_⟩
        rw [show (g p.1.1).1 = (p.1.1, p.1.1 / ((k + 1 : ℕ) : ℝ)) from by
          dsimp [g]; rw [hcl_eq p.1.1 hpab]]
        exact Prod.ext rfl hp2.symm
    rw [← hg_image]
    exact (convex_Icc a b).isPreconnected.image g hg_cont.continuousOn
  exact ⟨W, isContinuum_of_closed_preconnected ⟨w, interior_subset hwW⟩ hW_closed hW_conn,
    hwW, fun p hp ↦ ⟨hp.1, hp.2.trans hr_rmax⟩⟩

private lemma isPreconnected_ray_trunc (b : ℕ → ℝ) (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1) :
    IsPreconnected (⋃ i : ℕ, {p : ↥harmonicFan |
      ∃ t ∈ Set.Icc (0 : ℝ) (b i), p.1 = (1 - t) • (0, 0) + t • harmonicFanTip i}) := by
  refine isPreconnected_iUnion
    ⟨harmonicFanOrigin, mem_iInter.mpr fun i ↦
      ⟨0, ⟨le_rfl, hb0 i⟩, by simp [coe_harmonicFanOrigin]⟩⟩ fun i ↦ ?_
  let cl : ℝ → ℝ := fun t ↦ max 0 (min (b i) t)
  have hcl_eq : ∀ t ∈ Set.Icc (0 : ℝ) (b i), cl t = t := fun t ⟨ht0, htb⟩ ↦ by
    dsimp [cl]; rw [min_eq_right htb, max_eq_right ht0]
  let f_i : ℝ → ↥harmonicFan := fun t ↦
    ⟨(1 - cl t) • (0, 0) + cl t • harmonicFanTip i,
      harmonicFan_def ▸ mem_iUnion.mpr ⟨i, by
        rw [harmonicFanRay_def, segment_eq_image]
        exact ⟨cl t, ⟨le_max_left 0 _, (max_le (hb0 i) (min_le_left _ _)).trans (hb1 i)⟩, rfl⟩⟩⟩
  have hcl_cont : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  have hf_cont : Continuous f_i := Continuous.subtype_mk
    (((continuous_const.sub hcl_cont).smul continuous_const).add
      (hcl_cont.smul continuous_const)) _
  have hf_range : f_i '' Set.Icc 0 (b i) =
      {p : ↥harmonicFan |
        ∃ t ∈ Set.Icc (0 : ℝ) (b i), p.1 = (1 - t) • (0, 0) + t • harmonicFanTip i} := by
    ext p; simp only [mem_image, mem_Icc, mem_ofPred_eq]
    refine ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, ht, by rw [← h]; dsimp only [f_i]; rw [hcl_eq t ht]⟩,
      fun ⟨t, ht, htp⟩ ↦ ⟨t, ht, Subtype.ext (by
        change (1 - cl t) • (0, 0) + cl t • harmonicFanTip i = p.1; rw [hcl_eq t ht, htp])⟩⟩
  rw [← hf_range]
  exact (convex_Icc 0 (b i)).isPreconnected.image f_i hf_cont.continuousOn

private lemma isContinuum_left_subfan (m : ℝ) (hm_pos : 0 < m) :
    ∃ W : Set ↥harmonicFan, TopologicalSpace.IsContinuum W ∧
      {p : ↥harmonicFan | p.1.1 < m} ⊆ interior W ∧ ∀ p ∈ W, p.1.1 ≤ m := by
  let W : Set ↥harmonicFan := {p : ↥harmonicFan | p.1.1 ≤ m}
  have hW_closed : IsClosed W :=
    isClosed_le (continuous_fst.comp continuous_subtype_val) continuous_const
  have hW_open_in : IsOpen {p : ↥harmonicFan | p.1.1 < m} :=
    isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const
  have hW_conn : IsPreconnected W := by
    have hW_eq : W = ⋃ i : ℕ, {p : ↥harmonicFan |
        ∃ t ∈ Set.Icc (0 : ℝ) (min 1 m),
          p.1 = (1 - t) • (0, 0) + t • harmonicFanTip i} := by
      ext p; simp only [W, mem_ofPred_eq, mem_iUnion]
      have htip1 : ∀ i : ℕ, (harmonicFanTip i).1 = 1 := fun i ↦ by
        rw [harmonicFanTip_def]; split_ifs <;> rfl
      refine ⟨fun hpm ↦ ?_, ?_⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.mp (show p.1 ∈ ⋃ i : ℕ, harmonicFanRay i from p.2)
        rw [harmonicFanRay_def, segment_eq_image] at hi
        obtain ⟨t, ⟨ht0, ht1⟩, htp⟩ := hi
        have htx : p.1.1 = t := by
          have h := congrArg Prod.fst htp; change (1 - t) * 0 + t * _ = _ at h
          rw [htip1] at h; linarith
        exact ⟨i, t, ⟨ht0, le_min ht1 (htx ▸ hpm)⟩, htp.symm⟩
      · rintro ⟨i, t, ⟨_, htb⟩, htp⟩
        have htx : p.1.1 = t := by
          have h := congrArg Prod.fst htp; change _ = (1 - t) * 0 + t * _ at h
          rw [htip1] at h; linarith
        linarith [htb.trans (min_le_right _ _)]
    rw [hW_eq]
    exact isPreconnected_ray_trunc (fun _ ↦ min 1 m) (fun _ ↦ le_min zero_le_one hm_pos.le)
      (fun _ ↦ min_le_left _ _)
  exact ⟨W, isContinuum_of_closed_preconnected
      ⟨harmonicFanOrigin, by simp [W, coe_harmonicFanOrigin, hm_pos.le]⟩ hW_closed hW_conn,
    interior_maximal (fun _ (hp : _ < m) ↦ hp.le) hW_open_in, fun _ hp ↦ hp⟩

/-- Points of the harmonic fan lying in the segment $\overline{u a_0}$ (for $u$ on the base ray
$y = 0$) are characterized by $w.2 = 0$ and $u.1 \le w.1$. -/
theorem mem_segment_tip0_iff {u w : ↥harmonicFan} (hu2 : u.1.2 = 0) :
    w.1 ∈ segment ℝ u.1 (harmonicFanTip 0) ↔ w.1.2 = 0 ∧ u.1.1 ≤ w.1.1 := by
  have hu1 : u.1.1 ∈ Set.Icc (0 : ℝ) 1 := (mem_harmonicFan_iff.mp u.2).1
  have hw1 : w.1.1 ∈ Set.Icc (0 : ℝ) 1 := (mem_harmonicFan_iff.mp w.2).1
  have hu_eq : u.1 = (u.1.1, 0) := Prod.ext rfl hu2
  rw [hu_eq, harmonicFanTip_zero, segment_eq_image]
  simp only [mem_image, mem_Icc, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one]
  refine ⟨?_, fun ⟨hw2, huw⟩ ↦ ?_⟩
  · rintro ⟨t, ⟨ht0, ht1⟩, htp⟩
    have h1 := congrArg Prod.fst htp
    have h2 := congrArg Prod.snd htp
    change (1 - t) * u.1.1 + t = w.1.1 at h1
    change (0 : ℝ) + 0 = w.1.2 at h2
    exact ⟨by linarith, by nlinarith [hu1.1, hu1.2]⟩
  · by_cases hu_one : u.1.1 = 1
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      ext <;> simp [hu_one, hw2.symm]; linarith [hw1.2]
    · have hden : 0 < 1 - u.1.1 := sub_pos.mpr (lt_of_le_of_ne hu1.2 hu_one)
      refine ⟨(w.1.1 - u.1.1) / (1 - u.1.1),
        ⟨div_nonneg (sub_nonneg.mpr huw) hden.le,
         (div_le_one hden).mpr (by linarith [hw1.2])⟩, ?_⟩
      ext
      · dsimp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]; field_simp [hden.ne']; ring
      · simp [hw2.symm]

private lemma fst_pos_of_snd_ne_zero {p : ↥harmonicFan} (hp2 : p.1.2 ≠ 0) : 0 < p.1.1 := by
  have hp := mem_harmonicFan_iff.mp p.2
  obtain ⟨k, hpk⟩ := hp.2.resolve_left hp2
  exact lt_of_le_of_ne hp.1.1 fun h0 ↦ hp2 (by rw [hpk, ← h0, zero_div])

/-- Example 4.8: On the harmonic fan $X$, for every point $z = (t_0, y_0) \in X$,
$\mathcal{T}(\{z\}) = \overline{z a_0}$ when $y_0 = 0$ and $\mathcal{T}(\{z\}) = \{z\}$ when
$y_0 > 0$. -/
theorem jonesT_singleton_harmonicFan (z : ↥harmonicFan) :
    jonesT ({z} : Set ↥harmonicFan) =
      if z.1.2 = 0 then Subtype.val ⁻¹' segment ℝ z.1 (harmonicFanTip 0) else {z} := by
  split_ifs with hz2
  · ext w
    simp only [mem_jonesT_iff, mem_preimage, mem_segment_tip0_iff hz2]
    have hz1 : z.1.1 ∈ Set.Icc (0 : ℝ) 1 := (mem_harmonicFan_iff.mp z.2).1
    refine ⟨fun hT ↦ ?_, fun ⟨hw2, hzw⟩ W hW hwW ↦ ?_⟩
    · by_contra hnot
      have hw_mem := mem_harmonicFan_iff.mp w.2
      by_cases hw2 : w.1.2 = 0
      · have hw_lt : w.1.1 < z.1.1 := lt_of_not_ge fun hle ↦ hnot ⟨hw2, hle⟩
        obtain ⟨W, hW, hW_int, hW_le⟩ :=
          isContinuum_left_subfan ((w.1.1 + z.1.1) / 2) (by linarith [hw_mem.1.1])
        obtain ⟨u, huW, huz⟩ := hT W hW (hW_int (by change w.1.1 < (w.1.1 + z.1.1) / 2; linarith))
        linarith [hW_le z (mem_singleton_iff.mp huz ▸ huW)]
      · obtain ⟨k, hwk⟩ := hw_mem.2.resolve_left hw2
        have hw1_pos := fst_pos_of_snd_ne_zero hw2
        obtain ⟨W, hW, hwW, hW_ray⟩ :=
          isContinuum_ray_ball k w hwk hw1_pos (w.1.1 / 2) (half_pos hw1_pos)
        obtain ⟨u, huW, huz⟩ := hT W hW hwW
        have hzW : z ∈ W := mem_singleton_iff.mp huz ▸ huW
        have hz1_pos : 0 < z.1.1 := by have := (abs_le.mp (hW_ray z hzW).2).1; linarith
        have hzk : z.1.2 = z.1.1 / ((k + 1 : ℕ) : ℝ) :=
          (mem_harmonicFanRay_succ_iff k |>.mp (hW_ray z hzW).1).2
        have : 0 < z.1.2 := by rw [hzk]; positivity
        linarith [hz2]
    · by_cases hwz : w = z
      · subst hwz; exact ⟨w, interior_subset hwW, mem_singleton w⟩
      · have hw1_gt : z.1.1 < w.1.1 :=
          lt_of_le_of_ne hzw fun heq ↦ hwz (Subtype.ext (Prod.ext heq.symm (hw2.trans hz2.symm)))
        have hw1_pos : 0 < w.1.1 := lt_of_le_of_lt hz1.1 hw1_gt
        have hw1_le1 : w.1.1 ≤ 1 := (mem_harmonicFan_iff.mp w.2).1.2
        obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp isOpen_interior w hwW
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
        have hpi_mem : ∀ k : ℕ, N ≤ k →
            (⟨(w.1.1, w.1.1 / ((k + 1 : ℕ) : ℝ)), mem_harmonicFan_iff.mpr
              ⟨⟨hw1_pos.le, hw1_le1⟩, Or.inr ⟨k, rfl⟩⟩⟩ : ↥harmonicFan) ∈ W := by
          intro k hk
          refine interior_subset (hδ_ball ?_)
          rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq, hw2]
          simp only [Real.dist_eq, sub_self, abs_zero]
          have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          rw [max_eq_right (abs_nonneg _), sub_zero, abs_of_pos (div_pos hw1_pos hk1)]
          have hk_gt : 1 / δ < ((k + 1 : ℕ) : ℝ) :=
            hN.trans (by exact_mod_cast Nat.lt_succ_of_le hk)
          calc w.1.1 / ((k + 1 : ℕ) : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) :=
                div_le_div_of_nonneg_right hw1_le1 hk1.le
            _ < δ := by rw [div_lt_iff₀ hk1]; rw [div_lt_iff₀ hδ_pos] at hk_gt; linarith
        by_cases hzW : z ∈ W
        · exact ⟨z, hzW, mem_singleton z⟩
        · exfalso
          have hex_q : ∀ k : ℕ, N ≤ k → ∃ q ∈ W,
              q.1.1 = z.1.1 ∧ q.1.2 ≤ z.1.1 / ((k + 2 : ℕ) : ℝ) := by
            intro k hk
            let mid : ℝ := (1 / ((k + 1 : ℕ) : ℝ) + 1 / ((k + 2 : ℕ) : ℝ)) / 2
            have hmid_pos : 0 < mid := by positivity
            have hinv_lt : 1 / ((k + 2 : ℕ) : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) :=
              div_lt_div_of_pos_left zero_lt_one (by positivity)
                (by exact_mod_cast (by omega : k + 1 < k + 2))
            have hmid_lt : mid < 1 / ((k + 1 : ℕ) : ℝ) := by dsimp [mid]; linarith
            have hmid_gt : 1 / ((k + 2 : ℕ) : ℝ) < mid := by dsimp [mid]; linarith
            let φ : ↥harmonicFan → ℝ := fun p ↦
              if p.1.1 * mid ≤ p.1.2 then p.1.1 else -(p.1.1)
            have hφ_cont : Continuous φ :=
              Continuous.if_le (continuous_fst.comp continuous_subtype_val)
                (continuous_fst.comp continuous_subtype_val).neg
                ((continuous_fst.comp continuous_subtype_val).mul continuous_const)
                (continuous_snd.comp continuous_subtype_val) fun p hp_eq ↦ by
                  by_cases hp0 : p.1.1 = 0
                  · simp [hp0]
                  · exfalso
                    have hp_pos : 0 < p.1.1 :=
                      lt_of_le_of_ne (mem_harmonicFan_iff.mp p.2).1.1 (Ne.symm hp0)
                    rcases (mem_harmonicFan_iff.mp p.2).2 with hp2_0 | ⟨j, hp2_j⟩
                    · rw [hp2_0] at hp_eq; linarith [mul_pos hp_pos hmid_pos]
                    · rw [hp2_j, div_eq_mul_inv] at hp_eq
                      have hmid_eq : mid = ((j + 1 : ℕ) : ℝ)⁻¹ :=
                        mul_left_cancel₀ hp_pos.ne' hp_eq
                      by_cases hjk : j ≤ k
                      · have hle : 1 / ((k + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ)⁻¹ := by
                          rw [one_div]; exact inv_anti₀ (by positivity)
                            (by exact_mod_cast Nat.succ_le_succ hjk)
                        linarith
                      · have hle : ((j + 1 : ℕ) : ℝ)⁻¹ ≤ 1 / ((k + 2 : ℕ) : ℝ) := by
                          rw [one_div]; exact inv_anti₀ (by positivity)
                            (by exact_mod_cast Nat.succ_le_succ (not_le.mp hjk))
                        linarith
            let pk : ↥harmonicFan :=
              ⟨(w.1.1, w.1.1 / ((k + 1 : ℕ) : ℝ)), mem_harmonicFan_iff.mpr
                ⟨⟨hw1_pos.le, hw1_le1⟩, Or.inr ⟨k, rfl⟩⟩⟩
            have hφ_pk : φ pk = w.1.1 := ite_eq_left_iff.mpr fun hnotS ↦ absurd (by
              change w.1.1 * mid ≤ w.1.1 / ((k + 1 : ℕ) : ℝ)
              rw [div_eq_mul_inv, ← one_div]
              exact mul_le_mul_of_nonneg_left hmid_lt.le hw1_pos.le) hnotS
            have hφ_w : φ w = -(w.1.1) := ite_eq_right_iff.mpr fun hwS ↦ by
              have hle : w.1.1 * mid ≤ 0 := hw2 ▸ hwS; linarith [mul_pos hw1_pos hmid_pos]
            have h_ivt : -(z.1.1) ∈ φ '' W := by
              have hseg : segment ℝ (-(w.1.1)) w.1.1 ⊆ φ '' W :=
                (hW.isPreconnected.image φ hφ_cont.continuousOn).convex.segment_subset
                  ⟨w, interior_subset hwW, hφ_w⟩ ⟨pk, hpi_mem k hk, hφ_pk⟩
              apply hseg; rw [segment_eq_image]
              refine ⟨(w.1.1 - z.1.1) / (2 * w.1.1),
                ⟨div_nonneg (by linarith) (by positivity),
                 (div_le_one (by positivity)).mpr (by linarith [hz1.1])⟩, ?_⟩
              simp only [smul_eq_mul]; field_simp [(by positivity : (2 * w.1.1) ≠ 0)]; ring
            obtain ⟨q, hqW, hφq⟩ := h_ivt
            by_cases hqS : q.1.1 * mid ≤ q.1.2
            · exfalso
              have h1 : q.1.1 = -(z.1.1) :=
                (ite_eq_left_iff.mpr fun h ↦ absurd hqS h).symm.trans hφq
              have hz0 : z.1.1 = 0 := by linarith [(mem_harmonicFan_iff.mp q.2).1.1, hz1.1]
              have hq0 : q.1.1 = 0 := by linarith
              have hq2 : q.1.2 = 0 := by
                rcases (mem_harmonicFan_iff.mp q.2).2 with h2 | ⟨j, h2⟩
                · exact h2
                · rw [h2, hq0, zero_div]
              exact hzW ((Subtype.ext (Prod.ext (hq0.trans hz0.symm) (hq2.trans hz2.symm))) ▸ hqW)
            · have hq1 : q.1.1 = z.1.1 := by
                have h1 : -(q.1.1) = -(z.1.1) :=
                  (ite_eq_right_iff.mpr fun h ↦ absurd h hqS).symm.trans hφq
                linarith
              refine ⟨q, hqW, hq1, ?_⟩
              have hz1_0 := hz1.1
              rcases (mem_harmonicFan_iff.mp q.2).2 with h2 | ⟨j, h2⟩
              · rw [h2]; positivity
              · have hq_pos : 0 < q.1.1 :=
                  lt_of_le_of_ne (mem_harmonicFan_iff.mp q.2).1.1 fun h0 ↦
                    hqS (by rw [← h0, zero_mul, h2, ← h0, zero_div])
                have hjk : ¬ (j ≤ k) := fun hjk ↦ hqS <| by
                  rw [h2, div_eq_mul_inv]
                  refine mul_le_mul_of_nonneg_left (hmid_lt.le.trans ?_) hq_pos.le
                  rw [one_div]; exact inv_anti₀ (by positivity)
                    (by exact_mod_cast Nat.succ_le_succ hjk)
                rw [h2, hq1]
                exact div_le_div_of_nonneg_left hz1.1 (by positivity)
                  (by exact_mod_cast Nat.succ_le_succ (not_le.mp hjk))
          choose q hqW hq1 hq2_le using hex_q
          have hz_clos : z ∈ closure W := by
            rw [Metric.mem_closure_iff]
            intro ε hε
            obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
            let k : ℕ := max N M
            have hkN : N ≤ k := le_max_left N M
            refine ⟨q k hkN, hqW k hkN, ?_⟩
            rw [Subtype.dist_eq, Prod.dist_eq, hq1 k hkN, hz2]
            simp only [Real.dist_eq, sub_self, abs_zero]
            have hq2_nonneg : 0 ≤ (q k hkN).1.2 := by
              have hq1_0 := (mem_harmonicFan_iff.mp (q k hkN).2).1.1
              rcases (mem_harmonicFan_iff.mp (q k hkN).2).2 with h2 | ⟨j, h2⟩
              · exact h2.ge
              · rw [h2]; positivity
            rw [max_eq_right (abs_nonneg _), zero_sub, abs_neg, abs_of_nonneg hq2_nonneg]
            have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            have hk_gt : 1 / ε < ((k + 2 : ℕ) : ℝ) := hM.trans (by
              exact_mod_cast (Nat.lt_succ_of_le (le_max_right N M)).trans (Nat.lt_succ_self _))
            calc (q k hkN).1.2 ≤ z.1.1 / ((k + 2 : ℕ) : ℝ) := hq2_le k hkN
              _ ≤ 1 / ((k + 2 : ℕ) : ℝ) := div_le_div_of_nonneg_right hz1.2 hk2.le
              _ < ε := by rw [div_lt_iff₀ hk2]; rw [div_lt_iff₀ hε] at hk_gt; linarith
          exact hzW (hW.isClosed.closure_eq ▸ hz_clos)
  · ext w
    simp only [mem_jonesT_iff, mem_singleton_iff]
    refine ⟨fun hT ↦ ?_, fun hwz W _ hwW ↦ ⟨z, hwz ▸ interior_subset hwW, mem_singleton z⟩⟩
    by_contra hwz
    have hw_mem := mem_harmonicFan_iff.mp w.2
    by_cases hw2 : w.1.2 = 0
    · obtain ⟨k, hzk⟩ := (mem_harmonicFan_iff.mp z.2).2.resolve_left hz2
      have hz1_pos := fst_pos_of_snd_ne_zero hz2
      have hz2_pos : 0 < z.1.2 := by rw [hzk]; positivity
      let m : ℝ := z.1.2 / 2
      have hm_pos : 0 < m := half_pos hz2_pos
      let W : Set ↥harmonicFan := {p : ↥harmonicFan | p.1.2 ≤ m}
      have hW_closed : IsClosed W :=
        isClosed_le (continuous_snd.comp continuous_subtype_val) continuous_const
      have hW_open_in : IsOpen {p : ↥harmonicFan | p.1.2 < m} :=
        isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const
      have hwW : w ∈ interior W := interior_maximal
        (show {p : ↥harmonicFan | p.1.2 < m} ⊆ W from fun _ (hp : _ < m) ↦ hp.le)
        hW_open_in (by change w.1.2 < m; rw [hw2]; exact hm_pos)
      let b : ℕ → ℝ := fun i ↦ if i = 0 then 1 else min 1 (m * (i : ℝ))
      have hb0 : ∀ i, 0 ≤ b i := fun i ↦ by dsimp [b]; split_ifs <;> positivity
      have hb1 : ∀ i, b i ≤ 1 := fun i ↦ by dsimp [b]; split_ifs <;> simp
      have hW_eq : W = ⋃ i : ℕ, {p : ↥harmonicFan |
          ∃ t ∈ Set.Icc (0 : ℝ) (b i), p.1 = (1 - t) • (0, 0) + t • harmonicFanTip i} := by
        ext p; simp only [W, mem_ofPred_eq, mem_iUnion]
        refine ⟨fun hpm ↦ ?_, ?_⟩
        · obtain ⟨i, hi⟩ := mem_iUnion.mp (show p.1 ∈ ⋃ i : ℕ, harmonicFanRay i from p.2)
          rw [harmonicFanRay_def, segment_eq_image] at hi
          obtain ⟨t, ⟨ht0, ht1⟩, htp⟩ := hi
          refine ⟨i, t, ⟨ht0, ?_⟩, htp.symm⟩
          dsimp [b]; split_ifs with hi0
          · exact ht1
          · refine le_min ht1 ?_
            have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi0)
            have hy_eq : p.1.2 = t / (i : ℝ) := by
              have h := congrArg Prod.snd htp
              rw [harmonicFanTip_of_ne_zero hi0] at h
              simpa [div_eq_mul_inv] using h.symm
            rw [hy_eq] at hpm; exact (div_le_iff₀ hi_pos).mp hpm
        · rintro ⟨i, t, ⟨_, htb⟩, htp⟩
          rw [htp]; dsimp [b] at htb
          by_cases hi0 : i = 0
          · rw [hi0, harmonicFanTip_zero]; simp [hm_pos.le]
          · rw [harmonicFanTip_of_ne_zero hi0]
            simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk_add_mk, zero_add]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0] at htb
            have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi0)
            calc t * (1 / (i : ℝ)) = t / (i : ℝ) := by ring
              _ ≤ m := (div_le_iff₀ hi_pos).mpr (htb.trans (min_le_right _ _))
      obtain ⟨u, huW, huz⟩ := hT W
        (isContinuum_of_closed_preconnected ⟨w, interior_subset hwW⟩ hW_closed
          (hW_eq ▸ isPreconnected_ray_trunc b hb0 hb1)) hwW
      have : z.1.2 ≤ m := mem_singleton_iff.mp huz ▸ huW; dsimp [m] at this; linarith
    · obtain ⟨k, hwk⟩ := hw_mem.2.resolve_left hw2
      have hw1_pos := fst_pos_of_snd_ne_zero hw2
      by_cases hw1 : w.1.1 = z.1.1
      · obtain ⟨W₀, hW₀, hwW₀, hW₀_prop⟩ := isContinuum_ray_ball k w hwk hw1_pos 1 zero_lt_one
        obtain ⟨u, huW₀, huz⟩ := hT W₀ hW₀ hwW₀
        have hzk : z.1.2 = z.1.1 / ((k + 1 : ℕ) : ℝ) :=
          (mem_harmonicFanRay_succ_iff k |>.mp (hW₀_prop z (mem_singleton_iff.mp huz ▸ huW₀)).1).2
        exact hwz (Subtype.ext (Prod.ext hw1 (hwk.trans (by rw [hw1, ← hzk]))))
      · have hd_pos : 0 < |z.1.1 - w.1.1| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hw1))
        obtain ⟨W₁, hW₁, hwW₁, hW₁_prop⟩ :=
          isContinuum_ray_ball k w hwk hw1_pos (|z.1.1 - w.1.1| / 2) (half_pos hd_pos)
        obtain ⟨u, huW₁, huz⟩ := hT W₁ hW₁ hwW₁
        linarith [(hW₁_prop z (mem_singleton_iff.mp huz ▸ huW₁)).2]

end HarmonicFan

end Papers.arxiv_2507_12272
