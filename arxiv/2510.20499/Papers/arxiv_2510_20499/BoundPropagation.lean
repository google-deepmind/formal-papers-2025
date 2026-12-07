module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akif Çördük, Piotr Sielski,
   Alice Boucher, and Kumar Aatish, "GPU-Accelerated Primal Heuristics for Mixed
   Integer Programming", arXiv:2510.20499 (v2), https://arxiv.org/abs/2510.20499v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2510_20499.Defs

/-!
# Savelsbergh Bound Propagation, GPU Parallel Reductions, and Probing Cache

Formalization of Savelsbergh bound propagation, GPU parallel reduction primitives, and probing
cache conflict analysis from Sections 2.1 and 2.2 of `arXiv:2510.20499v2`:
- Implied bound candidates (`impliedLowerCand`, `impliedUpperCand`), sign-filtered row supports
  (`negRowFinset`, `posRowFinset`), extended-real bounds (`impliedLowerEReal`, `impliedUpperEReal`),
  tightened bounds (`tightenLower`, `tightenUpper`, `tightenIntLower`, `tightenIntUpper`), and box
  operators (`boundPropStep`, `intBoundPropStep`, `boundPropRun`) with feasible-set invariance,
  threshold stopping, infeasibility certificates, and sub-box monotonicity.
- GPU parallel primitives: two-pass partitioned reductions (`blockMinActivity`, `blockTightenLower`,
  `blockTightenUpper`), Logarithmic Radix Binning (`logRadixBin`) with factor-of-2 load-balance
  bounds, and interleaved buffers (`interleavedBufferEquiv`, `interleaveVec`).
- Probing cache foundations: exhaustive integer splits, warm-start aggregation and bulk conflict
  soundness (`warmStartLower`, `warmStartUpper`), negated-sign filtering (`HasNegatedSigns`),
  flipped activity scoring (`flippedMinActivity`, `flipViolatedCount`, `flipMaxViolation`), and
  concrete non-vacuity witnesses on `benchmarkMILP`.

## Main declarations

- `Optimization.impliedLowerCand`, `Optimization.impliedUpperCand`, `Optimization.negRowFinset`,
  `Optimization.posRowFinset`, `Optimization.impliedLowerEReal`, `Optimization.impliedUpperEReal`.
- `Optimization.tightenLower`, `Optimization.tightenUpper`, `Optimization.tightenIntLower`,
  `Optimization.tightenIntUpper`, `Optimization.boundPropStep`, `Optimization.intBoundPropStep`,
  `Optimization.boundPropRun`, `Optimization.feasibleSet_boundPropStep`,
  `Optimization.feasibleSet_intBoundPropStep`, `Optimization.feasibleSet_iterate_boundPropStep`,
  `Optimization.feasibleSet_iterate_intBoundPropStep`, `Optimization.feasibleSet_boundPropRun`,
  `Optimization.feasibleSet_eq_empty_of_tightenUpper_lt_tightenLower`,
  `Optimization.tightenLower_mono_box`, `Optimization.tightenUpper_anti_box`.
- `Optimization.blockMinActivity`, `Optimization.sum_blockMinActivity_eq_minActivity`,
  `Optimization.blockTightenLower`, `Optimization.blockTightenUpper`,
  `Optimization.fold_max_blockTightenLower_eq_tightenLower`,
  `Optimization.fold_min_blockTightenUpper_eq_tightenUpper`, `Optimization.logRadixBin`,
  `Optimization.pow_logRadixBin_le_and_lt`, `Optimization.lt_two_mul_of_logRadixBin_eq`,
  `Optimization.interleavedBufferEquiv`, `Optimization.interleaveVec`.
- `Optimization.disjoint_boxedMidpointSplit`, `Optimization.boxedMidpointSplit_union_eq_Icc`,
  `Optimization.disjoint_oneSidedIntSplit`, `Optimization.oneSidedIntSplit_union_eq_Ici`,
  `Optimization.warmStartLower`, `Optimization.warmStartUpper`,
  `Optimization.mem_Icc_warmStart_of_probingCache`,
  `Optimization.mem_Icc_warmStart_of_intProbingCache`,
  `Optimization.not_exists_feasible_of_warmStartUpper_lt_warmStartLower`,
  `Optimization.not_exists_intFeasible_of_warmStartUpper_lt_warmStartLower`,
  `Optimization.tighten_warmStart_dominance`, `Optimization.feasibleSet_tighten_warmStart`,
  `Optimization.feasibleSet_tightenInt_warmStart`, `Optimization.HasNegatedSigns`,
  `Optimization.flippedMinActivity`, `Optimization.isLeast_mulVec_eq_upper_flippedMinActivity`,
  `Optimization.isLeast_mulVec_eq_lower_flippedMinActivity`, `Optimization.flipViolatedCount`,
  `Optimization.flipMaxViolation`.
- `Optimization.benchmarkMILP_tightenUpper_inl_two`,
  `Optimization.benchmarkMILP_tightenIntUpper_inl_two`,
  `Optimization.benchmarkMILP_tightenUpper_inr_one`,
  `Optimization.benchmarkMILP_hasNegatedSigns_inl_zero`,
  `Optimization.benchmarkMILP_not_hasNegatedSigns_inl_one`,
  `Optimization.benchmarkMILP_probingCache_conflict_witness`.

## Source correspondence

Formalizes Section 2.1 and Section 2.2 of `main.tex`
(`arXiv:2510.20499v2`):
- Section 2.1, lines 132–147: Savelsbergh bound propagation (`impliedLowerCand`,
  `impliedUpperCand`, `impliedLowerEReal`, `impliedUpperEReal`, `tightenLower`, `tightenUpper`,
  `tightenIntLower`, `tightenIntUpper`, `boundPropStep`, `intBoundPropStep`, `boundPropRun`).
- Section 2.1, lines 150–159: Logarithmic Radix Binning (`logRadixBin`), two-pass reductions
  (`blockMinActivity`, `blockTightenLower`, `blockTightenUpper`), and interleaved buffers
  (`interleavedBufferEquiv`, `interleaveVec`).
- Section 2.2, lines 165–171: exhaustive integer splits, probing-cache
  warm-start and bulk conflict detection (`warmStartLower`, `warmStartUpper`), negated-sign
  filtering (`HasNegatedSigns`), and flipped activity scoring (`flippedMinActivity`,
  `flipViolatedCount`, `flipMaxViolation`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Optimization

open scoped Matrix

/-! ### Savelsbergh implied bounds and extended-real bounds -/

section ImpliedCandidates

variable {κ ι : Type*} [Fintype ι]

/-- Single-constraint Savelsbergh implied lower-bound candidate
`(g k - minActivity M l u k + M k i * u i) / M k i` for `M k i < 0`. -/
noncomputable def impliedLowerCand (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ)
    (k : κ) (i : ι) : ℝ := (g k - minActivity M l u k + M k i * u i) / M k i
lemma impliedLowerCand_def (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) :
    impliedLowerCand M g l u = fun k i ↦ (g k - minActivity M l u k + M k i * u i) / M k i := rfl
@[simp, grind =]
lemma impliedLowerCand_apply (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) (k : κ) (i : ι) :
    impliedLowerCand M g l u k i = (g k - minActivity M l u k + M k i * u i) / M k i := rfl

/-- Single-constraint Savelsbergh implied upper-bound candidate
`(g k - minActivity M l u k + M k i * l i) / M k i` for `0 < M k i`. -/
noncomputable def impliedUpperCand (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ)
    (k : κ) (i : ι) : ℝ := (g k - minActivity M l u k + M k i * l i) / M k i
lemma impliedUpperCand_def (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) :
    impliedUpperCand M g l u = fun k i ↦ (g k - minActivity M l u k + M k i * l i) / M k i := rfl
@[simp, grind =]
lemma impliedUpperCand_apply (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) (k : κ) (i : ι) :
    impliedUpperCand M g l u k i = (g k - minActivity M l u k + M k i * l i) / M k i := rfl

/-- Soundness of `impliedLowerCand` when `M k i < 0`. -/
theorem impliedLowerCand_le_of_neg {M : Matrix κ ι ℝ} {g : κ → ℝ} {l u z : ι → ℝ}
    {k : κ} {i : ι} (hneg : M k i < 0) (hz : z ∈ Set.Icc l u) (hgz : (M *ᵥ z) k ≤ g k) :
    impliedLowerCand M g l u k i ≤ z i := div_sub_minActivity_add_le_of_neg hneg hz hgz

/-- Soundness of `impliedUpperCand` when `0 < M k i`. -/
theorem le_impliedUpperCand_of_pos {M : Matrix κ ι ℝ} {g : κ → ℝ} {l u z : ι → ℝ}
    {k : κ} {i : ι} (hpos : 0 < M k i) (hz : z ∈ Set.Icc l u) (hgz : (M *ᵥ z) k ≤ g k) :
    z i ≤ impliedUpperCand M g l u k i := le_div_sub_minActivity_add_of_pos hpos hz hgz

private lemma minActivity_sub_term_mono (M : Matrix κ ι ℝ) {l₁ u₁ l₂ u₂ : ι → ℝ}
    (hl : l₁ ≤ l₂) (hu : u₂ ≤ u₁) (k : κ) (i : ι) :
    (if 0 < M k i then minActivity M l₁ u₁ k - M k i * l₁ i
      else if M k i < 0 then minActivity M l₁ u₁ k - M k i * u₁ i
      else minActivity M l₁ u₁ k) ≤
      (if 0 < M k i then minActivity M l₂ u₂ k - M k i * l₂ i
      else if M k i < 0 then minActivity M l₂ u₂ k - M k i * u₂ i
      else minActivity M l₂ u₂ k) := by
  classical
  let term : (ι → ℝ) → (ι → ℝ) → ι → ℝ := fun l u j ↦
    if 0 < M k j then M k j * l j else if M k j < 0 then M k j * u j else 0
  have hsplit (l u : ι → ℝ) :
      (if 0 < M k i then minActivity M l u k - M k i * l i
        else if M k i < 0 then minActivity M l u k - M k i * u i
        else minActivity M l u k) = ∑ j ∈ Finset.univ.erase i, term l u j := by
    have hsum : minActivity M l u k - term l u i = ∑ j ∈ Finset.univ.erase i, term l u j := by
      rw [minActivity_apply]
      exact (eq_sub_iff_add_eq'.mpr
        (Finset.add_sum_erase Finset.univ (term l u) (Finset.mem_univ i))).symm
    rw [← hsum]; dsimp only [term]; split_ifs <;> ring
  rw [hsplit l₁ u₁, hsplit l₂ u₂]; refine Finset.sum_le_sum fun j _ ↦ ?_
  dsimp only [term]; split_ifs with hpos hneg
  · exact mul_le_mul_of_nonneg_left (hl j) hpos.le
  · exact mul_le_mul_of_nonpos_left (hu j) hneg.le
  · exact le_rfl

/-- Sub-box monotonicity of `impliedLowerCand` when `M k i < 0`. -/
theorem impliedLowerCand_mono_box (M : Matrix κ ι ℝ) (g : κ → ℝ) {l₁ u₁ l₂ u₂ : ι → ℝ}
    (hl : l₁ ≤ l₂) (hu : u₂ ≤ u₁) {k : κ} {i : ι} (hneg : M k i < 0) :
    impliedLowerCand M g l₁ u₁ k i ≤ impliedLowerCand M g l₂ u₂ k i := by
  have hsub := minActivity_sub_term_mono M hl hu k i
  simp only [not_lt_of_gt hneg, ↓reduceIte, hneg] at hsub
  rw [impliedLowerCand_apply, impliedLowerCand_apply]
  exact div_le_div_of_nonpos_of_le hneg.le (by linarith)

/-- Sub-box anti-monotonicity of `impliedUpperCand` when `0 < M k i`. -/
theorem impliedUpperCand_anti_box (M : Matrix κ ι ℝ) (g : κ → ℝ) {l₁ u₁ l₂ u₂ : ι → ℝ}
    (hl : l₁ ≤ l₂) (hu : u₂ ≤ u₁) {k : κ} {i : ι} (hpos : 0 < M k i) :
    impliedUpperCand M g l₂ u₂ k i ≤ impliedUpperCand M g l₁ u₁ k i := by
  have hsub := minActivity_sub_term_mono M hl hu k i
  simp only [hpos, ↓reduceIte] at hsub
  rw [impliedUpperCand_apply, impliedUpperCand_apply]
  exact div_le_div_of_nonneg_right (by linarith) hpos.le

end ImpliedCandidates

section RowFinsets

variable {κ ι : Type*} [Fintype κ]

/-- Finset of constraint rows `k` with `M k i < 0` on variable `i`. -/
noncomputable def negRowFinset (M : Matrix κ ι ℝ) (i : ι) : Finset κ :=
  Finset.univ.filter (M · i < 0)
lemma negRowFinset_def (M : Matrix κ ι ℝ) (i : ι) :
    negRowFinset M i = Finset.univ.filter (fun k ↦ M k i < 0) := rfl
@[simp, grind =]
lemma mem_negRowFinset_iff {M : Matrix κ ι ℝ} {i : ι} {k : κ} :
    k ∈ negRowFinset M i ↔ M k i < 0 := by simp [negRowFinset_def]

/-- Finset of constraint rows `k` with `0 < M k i` on variable `i`. -/
noncomputable def posRowFinset (M : Matrix κ ι ℝ) (i : ι) : Finset κ :=
  Finset.univ.filter (0 < M · i)
lemma posRowFinset_def (M : Matrix κ ι ℝ) (i : ι) :
    posRowFinset M i = Finset.univ.filter (fun k ↦ 0 < M k i) := rfl
@[simp, grind =]
lemma mem_posRowFinset_iff {M : Matrix κ ι ℝ} {i : ι} {k : κ} :
    k ∈ posRowFinset M i ↔ 0 < M k i := by simp [posRowFinset_def]

end RowFinsets

section ERealImpliedBounds

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

/-- Extended-real Savelsbergh implied lower bound in `EReal` (`⊥` when `negRowFinset M i = ∅`). -/
noncomputable def impliedLowerEReal (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ)
    (i : ι) : EReal := (negRowFinset M i).sup (fun k ↦ (impliedLowerCand M g l u k i : EReal))
lemma impliedLowerEReal_def (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) :
    impliedLowerEReal M g l u =
      fun i ↦ (negRowFinset M i).sup (fun k ↦ (impliedLowerCand M g l u k i : EReal)) := rfl
@[simp, grind =]
lemma impliedLowerEReal_apply (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) (i : ι) :
    impliedLowerEReal M g l u i =
      (negRowFinset M i).sup (fun k ↦ (impliedLowerCand M g l u k i : EReal)) := rfl

/-- Extended-real Savelsbergh implied upper bound in `EReal` (`⊤` when `posRowFinset M i = ∅`). -/
noncomputable def impliedUpperEReal (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ)
    (i : ι) : EReal := (posRowFinset M i).inf (fun k ↦ (impliedUpperCand M g l u k i : EReal))
lemma impliedUpperEReal_def (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) :
    impliedUpperEReal M g l u =
      fun i ↦ (posRowFinset M i).inf (fun k ↦ (impliedUpperCand M g l u k i : EReal)) := rfl
@[simp, grind =]
lemma impliedUpperEReal_apply (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) (i : ι) :
    impliedUpperEReal M g l u i =
      (posRowFinset M i).inf (fun k ↦ (impliedUpperCand M g l u k i : EReal)) := rfl

/-- When `negRowFinset M i = ∅`, `impliedLowerEReal` evaluates to `⊥`. -/
lemma impliedLowerEReal_eq_bot_of_eq_empty {M : Matrix κ ι ℝ} (g : κ → ℝ) (l u : ι → ℝ)
    {i : ι} (h : negRowFinset M i = ∅) : impliedLowerEReal M g l u i = ⊥ := by simp [h]

/-- When `posRowFinset M i = ∅`, `impliedUpperEReal` evaluates to `⊤`. -/
lemma impliedUpperEReal_eq_top_of_eq_empty {M : Matrix κ ι ℝ} (g : κ → ℝ) (l u : ι → ℝ)
    {i : ι} (h : posRowFinset M i = ∅) : impliedUpperEReal M g l u i = ⊤ := by simp [h]

/-- When `negRowFinset M i` is nonempty, `impliedLowerEReal` equals the coerced `sup'`. -/
theorem impliedLowerEReal_eq_coe_sup' {M : Matrix κ ι ℝ} (g : κ → ℝ) (l u : ι → ℝ) {i : ι}
    (h : (negRowFinset M i).Nonempty) :
    impliedLowerEReal M g l u i =
      (((negRowFinset M i).sup' h (fun k ↦ impliedLowerCand M g l u k i) : ℝ) : EReal) := by
  rw [impliedLowerEReal_apply, ← Finset.sup'_eq_sup h]
  exact (Finset.apply_sup'_eq_sup'_comp h Real.toEReal
    (fun x y ↦ EReal.coe_strictMono.monotone.map_sup x y)).symm

/-- When `posRowFinset M i` is nonempty, `impliedUpperEReal` equals the coerced `inf'`. -/
theorem impliedUpperEReal_eq_coe_inf' {M : Matrix κ ι ℝ} (g : κ → ℝ) (l u : ι → ℝ) {i : ι}
    (h : (posRowFinset M i).Nonempty) :
    impliedUpperEReal M g l u i =
      (((posRowFinset M i).inf' h (fun k ↦ impliedUpperCand M g l u k i) : ℝ) : EReal) := by
  rw [impliedUpperEReal_apply, ← Finset.inf'_eq_inf h]
  exact (Finset.apply_inf'_eq_inf'_comp h Real.toEReal
    (fun x y ↦ EReal.coe_strictMono.monotone.map_inf x y)).symm

/-- Soundness of `impliedLowerEReal` on feasible points `z ∈ Set.Icc l u` with `M *ᵥ z ≤ g`. -/
theorem impliedLowerEReal_le_coe {M : Matrix κ ι ℝ} {g : κ → ℝ} {l u z : ι → ℝ}
    (hz : z ∈ Set.Icc l u) (hgz : M *ᵥ z ≤ g) (i : ι) :
    impliedLowerEReal M g l u i ≤ (z i : EReal) :=
  Finset.sup_le fun _ hk ↦ EReal.coe_le_coe_iff.mpr
    (impliedLowerCand_le_of_neg (mem_negRowFinset_iff.mp hk) hz (hgz _))

/-- Soundness of `impliedUpperEReal` on feasible points `z ∈ Set.Icc l u` with `M *ᵥ z ≤ g`. -/
theorem coe_le_impliedUpperEReal {M : Matrix κ ι ℝ} {g : κ → ℝ} {l u z : ι → ℝ}
    (hz : z ∈ Set.Icc l u) (hgz : M *ᵥ z ≤ g) (i : ι) :
    (z i : EReal) ≤ impliedUpperEReal M g l u i :=
  Finset.le_inf fun _ hk ↦ EReal.coe_le_coe_iff.mpr
    (le_impliedUpperCand_of_pos (mem_posRowFinset_iff.mp hk) hz (hgz _))

/-- Sub-box monotonicity of `impliedLowerEReal`. -/
theorem impliedLowerEReal_mono_box (M : Matrix κ ι ℝ) (g : κ → ℝ) {l₁ u₁ l₂ u₂ : ι → ℝ}
    (hl : l₁ ≤ l₂) (hu : u₂ ≤ u₁) (i : ι) :
    impliedLowerEReal M g l₁ u₁ i ≤ impliedLowerEReal M g l₂ u₂ i :=
  Finset.sup_mono_fun fun _ hk ↦ EReal.coe_le_coe_iff.mpr
    (impliedLowerCand_mono_box M g hl hu (mem_negRowFinset_iff.mp hk))

/-- Sub-box anti-monotonicity of `impliedUpperEReal`. -/
theorem impliedUpperEReal_anti_box (M : Matrix κ ι ℝ) (g : κ → ℝ) {l₁ u₁ l₂ u₂ : ι → ℝ}
    (hl : l₁ ≤ l₂) (hu : u₂ ≤ u₁) (i : ι) :
    impliedUpperEReal M g l₂ u₂ i ≤ impliedUpperEReal M g l₁ u₁ i :=
  Finset.inf_mono_fun fun _ hk ↦ EReal.coe_le_coe_iff.mpr
    (impliedUpperCand_anti_box M g hl hu (mem_posRowFinset_iff.mp hk))

end ERealImpliedBounds

/-! ### Real-valued tightened bounds, integer rounding, and bound-propagation steps -/

section TightenedBox

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

/-- Real-valued tightened lower bound `max (l i) ̂l_i` for variable `i`. -/
noncomputable def tightenLower (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) (i : ι) : ℝ :=
  if h : (negRowFinset M i).Nonempty then
    max (l i) ((negRowFinset M i).sup' h fun k ↦ impliedLowerCand M g l u k i)
  else l i
lemma tightenLower_def (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) :
    tightenLower M g l u = fun i ↦
      if h : (negRowFinset M i).Nonempty then
        max (l i) ((negRowFinset M i).sup' h fun k ↦ impliedLowerCand M g l u k i)
      else l i := rfl
@[simp, grind =]
lemma tightenLower_apply (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) (i : ι) :
    tightenLower M g l u i =
      if h : (negRowFinset M i).Nonempty then
        max (l i) ((negRowFinset M i).sup' h fun k ↦ impliedLowerCand M g l u k i)
      else l i := rfl

/-- Real-valued tightened upper bound `min (u i) ̂u_i` for variable `i`. -/
noncomputable def tightenUpper (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) (i : ι) : ℝ :=
  if h : (posRowFinset M i).Nonempty then
    min (u i) ((posRowFinset M i).inf' h fun k ↦ impliedUpperCand M g l u k i)
  else u i
lemma tightenUpper_def (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) :
    tightenUpper M g l u = fun i ↦
      if h : (posRowFinset M i).Nonempty then
        min (u i) ((posRowFinset M i).inf' h fun k ↦ impliedUpperCand M g l u k i)
      else u i := rfl
@[simp, grind =]
lemma tightenUpper_apply (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) (i : ι) :
    tightenUpper M g l u i =
      if h : (posRowFinset M i).Nonempty then
        min (u i) ((posRowFinset M i).inf' h fun k ↦ impliedUpperCand M g l u k i)
      else u i := rfl

/-- `EReal` form of `tightenLower` as `max (l i : EReal) (impliedLowerEReal M g l u i)`. -/
theorem coe_tightenLower_eq_max (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) (i : ι) :
    (tightenLower M g l u i : EReal) = max (l i : EReal) (impliedLowerEReal M g l u i) := by
  rw [tightenLower_apply]; split_ifs with h
  · rw [EReal.coe_strictMono.monotone.map_sup (l i) _, impliedLowerEReal_eq_coe_sup' g l u h]
  · rw [impliedLowerEReal_eq_bot_of_eq_empty g l u (Finset.not_nonempty_iff_eq_empty.mp h),
      max_bot_right]

/-- `EReal` form of `tightenUpper` as `min (u i : EReal) (impliedUpperEReal M g l u i)`. -/
theorem coe_tightenUpper_eq_min (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) (i : ι) :
    (tightenUpper M g l u i : EReal) = min (u i : EReal) (impliedUpperEReal M g l u i) := by
  rw [tightenUpper_apply]; split_ifs with h
  · rw [EReal.coe_strictMono.monotone.map_inf (u i) _, impliedUpperEReal_eq_coe_inf' g l u h]
  · rw [impliedUpperEReal_eq_top_of_eq_empty g l u (Finset.not_nonempty_iff_eq_empty.mp h),
      min_top_right]

/-- Lower-bound contraction (`l ≤ tightenLower M g l u`). -/
theorem le_tightenLower (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) :
    l ≤ tightenLower M g l u := fun i ↦ by
  rw [tightenLower_apply]; split_ifs <;> [exact le_max_left _ _; exact le_rfl]

/-- Every negative-coefficient row candidate is dominated by `tightenLower`. -/
theorem impliedLowerCand_le_tightenLower (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ)
    {k : κ} {i : ι} (hk : M k i < 0) :
    impliedLowerCand M g l u k i ≤ tightenLower M g l u i := by
  have hmem : k ∈ negRowFinset M i := mem_negRowFinset_iff.mpr hk
  have hne : (negRowFinset M i).Nonempty := ⟨k, hmem⟩
  simp only [tightenLower_apply, hne, ↓reduceDIte]
  exact le_trans (Finset.le_sup' (fun j ↦ impliedLowerCand M g l u j i) hmem) (le_max_right _ _)

/-- Universal upper-bound characterization of `tightenLower M g l u i ≤ r`. -/
theorem tightenLower_le_iff {M : Matrix κ ι ℝ} {g : κ → ℝ} {l u : ι → ℝ} {i : ι} {r : ℝ} :
    tightenLower M g l u i ≤ r ↔
      l i ≤ r ∧ ∀ k, M k i < 0 → impliedLowerCand M g l u k i ≤ r := by
  refine ⟨fun h ↦ ⟨(le_tightenLower M g l u i).trans h,
    fun k hk ↦ (impliedLowerCand_le_tightenLower M g l u hk).trans h⟩, fun ⟨hl, hc⟩ ↦ ?_⟩
  rw [tightenLower_apply]; split_ifs with hne
  · exact max_le hl (Finset.sup'_le hne _ fun k hk ↦ hc k (mem_negRowFinset_iff.mp hk))
  · exact hl

/-- Upper-bound contraction (`tightenUpper M g l u ≤ u`). -/
theorem tightenUpper_le (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) :
    tightenUpper M g l u ≤ u := fun i ↦ by
  rw [tightenUpper_apply]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]

/-- `tightenUpper` is dominated by every positive-coefficient row candidate. -/
theorem tightenUpper_le_impliedUpperCand (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ)
    {k : κ} {i : ι} (hk : 0 < M k i) :
    tightenUpper M g l u i ≤ impliedUpperCand M g l u k i := by
  have hmem : k ∈ posRowFinset M i := mem_posRowFinset_iff.mpr hk
  have hne : (posRowFinset M i).Nonempty := ⟨k, hmem⟩
  simp only [tightenUpper_apply, hne, ↓reduceDIte]
  exact le_trans (min_le_right _ _) (Finset.inf'_le (fun j ↦ impliedUpperCand M g l u j i) hmem)

/-- Universal lower-bound characterization of `r ≤ tightenUpper M g l u i`. -/
theorem le_tightenUpper_iff {M : Matrix κ ι ℝ} {g : κ → ℝ} {l u : ι → ℝ} {i : ι} {r : ℝ} :
    r ≤ tightenUpper M g l u i ↔
      r ≤ u i ∧ ∀ k, 0 < M k i → r ≤ impliedUpperCand M g l u k i := by
  refine ⟨fun h ↦ ⟨h.trans (tightenUpper_le M g l u i),
    fun k hk ↦ h.trans (tightenUpper_le_impliedUpperCand M g l u hk)⟩, fun ⟨hu, hc⟩ ↦ ?_⟩
  rw [tightenUpper_apply]; split_ifs with hne
  · exact le_min hu (Finset.le_inf' hne _ fun k hk ↦ hc k (mem_posRowFinset_iff.mp hk))
  · exact hu

/-- Integer-rounded tightened lower bound: applies `⌈·⌉` on `I` and `tightenLower` off `I`. -/
noncomputable def tightenIntLower (M : Matrix κ ι ℝ) (g : κ → ℝ) (I : Set ι)
    (l u : ι → ℝ) (i : ι) : ℝ := by
  classical exact if i ∈ I then (⌈tightenLower M g l u i⌉ : ℝ) else tightenLower M g l u i
lemma tightenIntLower_def (M : Matrix κ ι ℝ) (g : κ → ℝ) (I : Set ι) (l u : ι → ℝ) :
    tightenIntLower M g I l u =
      fun i ↦ let _ := Classical.propDecidable
        if i ∈ I then (⌈tightenLower M g l u i⌉ : ℝ) else tightenLower M g l u i := rfl
@[simp, grind =]
lemma tightenIntLower_apply (M : Matrix κ ι ℝ) (g : κ → ℝ) (I : Set ι) (l u : ι → ℝ) (i : ι) :
    tightenIntLower M g I l u i =
      let _ := Classical.propDecidable
      if i ∈ I then (⌈tightenLower M g l u i⌉ : ℝ) else tightenLower M g l u i := rfl

/-- Integer-rounded tightened upper bound: applies `⌊·⌋` on `I` and `tightenUpper` off `I`. -/
noncomputable def tightenIntUpper (M : Matrix κ ι ℝ) (g : κ → ℝ) (I : Set ι)
    (l u : ι → ℝ) (i : ι) : ℝ := by
  classical exact if i ∈ I then (⌊tightenUpper M g l u i⌋ : ℝ) else tightenUpper M g l u i
lemma tightenIntUpper_def (M : Matrix κ ι ℝ) (g : κ → ℝ) (I : Set ι) (l u : ι → ℝ) :
    tightenIntUpper M g I l u =
      fun i ↦ let _ := Classical.propDecidable
        if i ∈ I then (⌊tightenUpper M g l u i⌋ : ℝ) else tightenUpper M g l u i := rfl
@[simp, grind =]
lemma tightenIntUpper_apply (M : Matrix κ ι ℝ) (g : κ → ℝ) (I : Set ι) (l u : ι → ℝ) (i : ι) :
    tightenIntUpper M g I l u i =
      let _ := Classical.propDecidable
      if i ∈ I then (⌊tightenUpper M g l u i⌋ : ℝ) else tightenUpper M g l u i := rfl

/-- Integer rounding strengthens continuous lower tightening (`tightenLower ≤ tightenIntLower`). -/
theorem tightenLower_le_tightenIntLower (M : Matrix κ ι ℝ) (g : κ → ℝ) (I : Set ι)
    (l u : ι → ℝ) : tightenLower M g l u ≤ tightenIntLower M g I l u := by
  classical intro i; rw [tightenIntLower_apply]; split_ifs <;> [exact Int.le_ceil _; exact le_rfl]

/-- Integer rounding strengthens continuous upper tightening (`tightenIntUpper ≤ tightenUpper`). -/
theorem tightenIntUpper_le_tightenUpper (M : Matrix κ ι ℝ) (g : κ → ℝ) (I : Set ι)
    (l u : ι → ℝ) : tightenIntUpper M g I l u ≤ tightenUpper M g l u := by
  classical intro i; rw [tightenIntUpper_apply]; split_ifs <;> [exact Int.floor_le _; exact le_rfl]

/-- Mixed-integer lower-bound contraction (`l ≤ tightenIntLower M g I l u`). -/
theorem le_tightenIntLower (M : Matrix κ ι ℝ) (g : κ → ℝ) (I : Set ι) (l u : ι → ℝ) :
    l ≤ tightenIntLower M g I l u :=
  (le_tightenLower M g l u).trans (tightenLower_le_tightenIntLower M g I l u)

/-- Mixed-integer upper-bound contraction (`tightenIntUpper M g I l u ≤ u`). -/
theorem tightenIntUpper_le (M : Matrix κ ι ℝ) (g : κ → ℝ) (I : Set ι) (l u : ι → ℝ) :
    tightenIntUpper M g I l u ≤ u :=
  (tightenIntUpper_le_tightenUpper M g I l u).trans (tightenUpper_le M g l u)

/-- One step of continuous Savelsbergh bound propagation acting on a box `(l, u)`. -/
noncomputable def boundPropStep (M : Matrix κ ι ℝ) (g : κ → ℝ)
    (lu : (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) :=
  (tightenLower M g lu.1 lu.2, tightenUpper M g lu.1 lu.2)
lemma boundPropStep_def (M : Matrix κ ι ℝ) (g : κ → ℝ) :
    boundPropStep M g = fun lu ↦ (tightenLower M g lu.1 lu.2, tightenUpper M g lu.1 lu.2) := rfl
@[simp, grind =]
lemma boundPropStep_apply (M : Matrix κ ι ℝ) (g : κ → ℝ) (lu : (ι → ℝ) × (ι → ℝ)) :
    boundPropStep M g lu = (tightenLower M g lu.1 lu.2, tightenUpper M g lu.1 lu.2) := rfl

/-- One step of mixed-integer Savelsbergh bound propagation with integer coordinates `I`. -/
noncomputable def intBoundPropStep (M : Matrix κ ι ℝ) (g : κ → ℝ) (I : Set ι)
    (lu : (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) :=
  (tightenIntLower M g I lu.1 lu.2, tightenIntUpper M g I lu.1 lu.2)
lemma intBoundPropStep_def (M : Matrix κ ι ℝ) (g : κ → ℝ) (I : Set ι) :
    intBoundPropStep M g I =
      fun lu ↦ (tightenIntLower M g I lu.1 lu.2, tightenIntUpper M g I lu.1 lu.2) := rfl
@[simp, grind =]
lemma intBoundPropStep_apply (M : Matrix κ ι ℝ) (g : κ → ℝ) (I : Set ι)
    (lu : (ι → ℝ) × (ι → ℝ)) :
    intBoundPropStep M g I lu =
      (tightenIntLower M g I lu.1 lu.2, tightenIntUpper M g I lu.1 lu.2) := rfl

/-- Threshold-stopped bound propagation loop halting early once all updates are at most `τ`. -/
noncomputable def boundPropRun (M : Matrix κ ι ℝ) (g : κ → ℝ) (τ : ℝ) :
    ℕ → (ι → ℝ) × (ι → ℝ) → (ι → ℝ) × (ι → ℝ) :=
  Nat.rec (fun lu ↦ lu) fun _ rec lu ↦
    let lu' := boundPropStep M g lu
    if ∀ i, lu'.1 i - lu.1 i ≤ τ ∧ lu.2 i - lu'.2 i ≤ τ then lu' else rec lu'
lemma boundPropRun_def (M : Matrix κ ι ℝ) (g : κ → ℝ) (τ : ℝ) :
    boundPropRun M g τ = Nat.rec (fun lu ↦ lu) fun _ rec lu ↦
      let lu' := boundPropStep M g lu
      if ∀ i, lu'.1 i - lu.1 i ≤ τ ∧ lu.2 i - lu'.2 i ≤ τ then lu' else rec lu' := rfl
@[simp, grind =]
lemma boundPropRun_zero (M : Matrix κ ι ℝ) (g : κ → ℝ) (τ : ℝ) (lu : (ι → ℝ) × (ι → ℝ)) :
    boundPropRun M g τ 0 lu = lu := rfl
@[simp, grind =]
lemma boundPropRun_succ (M : Matrix κ ι ℝ) (g : κ → ℝ) (τ : ℝ) (n : ℕ)
    (lu : (ι → ℝ) × (ι → ℝ)) :
    boundPropRun M g τ (n + 1) lu =
      let lu' := boundPropStep M g lu
      if ∀ i, lu'.1 i - lu.1 i ≤ τ ∧ lu.2 i - lu'.2 i ≤ τ then lu'
      else boundPropRun M g τ n lu' := rfl

/-! ### Feasible-set invariance, termination, infeasibility, and monotonicity -/

/-- Every feasible `z ∈ Set.Icc l u` with `M *ᵥ z ≤ g` lies in the tightened box. -/
theorem mem_Icc_tighten_of_mulVec_le {M : Matrix κ ι ℝ} {g : κ → ℝ} {l u z : ι → ℝ}
    (hz : z ∈ Set.Icc l u) (hgz : M *ᵥ z ≤ g) :
    z ∈ Set.Icc (tightenLower M g l u) (tightenUpper M g l u) :=
  ⟨fun i ↦ tightenLower_le_iff.mpr ⟨hz.1 i, fun k hk ↦ impliedLowerCand_le_of_neg hk hz (hgz k)⟩,
   fun i ↦ le_tightenUpper_iff.mpr ⟨hz.2 i, fun k hk ↦ le_impliedUpperCand_of_pos hk hz (hgz k)⟩⟩

/-- **One-step feasible-set invariance.** Continuous bound propagation preserves
`{z ∈ Set.Icc l u | M *ᵥ z ≤ g}`. -/
theorem feasibleSet_boundPropStep (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) :
    {z ∈ Set.Icc (tightenLower M g l u) (tightenUpper M g l u) | M *ᵥ z ≤ g} =
      {z ∈ Set.Icc l u | M *ᵥ z ≤ g} := by
  ext z
  exact ⟨fun ⟨hz, hgz⟩ ↦ ⟨⟨(le_tightenLower M g l u).trans hz.1,
      hz.2.trans (tightenUpper_le M g l u)⟩, hgz⟩,
    fun ⟨hz, hgz⟩ ↦ ⟨mem_Icc_tighten_of_mulVec_le hz hgz, hgz⟩⟩

/-- Every mixed-integer feasible `z ∈ mixedIntPoints I ∩ Set.Icc l u` with `M *ᵥ z ≤ g` lies in
the integer-rounded tightened box. -/
theorem mem_Icc_tightenInt_of_mulVec_le {M : Matrix κ ι ℝ} {g : κ → ℝ} {I : Set ι}
    {l u z : ι → ℝ} (hzInt : z ∈ mixedIntPoints I) (hz : z ∈ Set.Icc l u) (hgz : M *ᵥ z ≤ g) :
    z ∈ Set.Icc (tightenIntLower M g I l u) (tightenIntUpper M g I l u) := by
  classical
  have htight := mem_Icc_tighten_of_mulVec_le hz hgz
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [tightenIntLower_apply]; split_ifs with hi
    · obtain ⟨m, hm⟩ := (mem_mixedIntPoints_iff.mp hzInt) i hi
      exact hm ▸ Int.cast_le.mpr (Int.ceil_le.mpr (hm ▸ htight.1 i))
    · exact htight.1 i
  · rw [tightenIntUpper_apply]; split_ifs with hi
    · obtain ⟨m, hm⟩ := (mem_mixedIntPoints_iff.mp hzInt) i hi
      exact hm ▸ Int.cast_le.mpr (Int.le_floor.mpr (hm ▸ htight.2 i))
    · exact htight.2 i

/-- **One-step mixed-integer feasible-set invariance.** Mixed-integer bound propagation preserves
`{z ∈ mixedIntPoints I ∩ Set.Icc l u | M *ᵥ z ≤ g}`. -/
theorem feasibleSet_intBoundPropStep (M : Matrix κ ι ℝ) (g : κ → ℝ) (I : Set ι) (l u : ι → ℝ) :
    {z ∈ mixedIntPoints I ∩ Set.Icc (tightenIntLower M g I l u) (tightenIntUpper M g I l u) |
        M *ᵥ z ≤ g} = {z ∈ mixedIntPoints I ∩ Set.Icc l u | M *ᵥ z ≤ g} := by
  ext z; exact ⟨fun ⟨⟨hzI, hz⟩, hgz⟩ ↦
      ⟨⟨hzI, (le_tightenIntLower M g I l u).trans hz.1,
        hz.2.trans (tightenIntUpper_le M g I l u)⟩, hgz⟩,
    fun ⟨⟨hzI, hz⟩, hgz⟩ ↦ ⟨⟨hzI, mem_Icc_tightenInt_of_mulVec_le hzI hz hgz⟩, hgz⟩⟩

/-- Iterated continuous bound propagation contracts within `[l, u]`. -/
theorem iterate_boundPropStep_contraction (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) (t : ℕ) :
    l ≤ ((boundPropStep M g)^[t] (l, u)).1 ∧ ((boundPropStep M g)^[t] (l, u)).2 ≤ u := by
  induction t with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ t ih =>
      rw [Function.iterate_succ_apply', boundPropStep_apply]
      exact ⟨ih.1.trans (le_tightenLower M g _ _), (tightenUpper_le M g _ _).trans ih.2⟩

/-- **Multi-step feasible-set invariance.** Iterating `boundPropStep M g` for `t` steps preserves
the exact continuous feasible set. -/
theorem feasibleSet_iterate_boundPropStep (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) (t : ℕ) :
    {z ∈ Set.Icc ((boundPropStep M g)^[t] (l, u)).1 ((boundPropStep M g)^[t] (l, u)).2 |
        M *ᵥ z ≤ g} = {z ∈ Set.Icc l u | M *ᵥ z ≤ g} := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [Function.iterate_succ_apply', boundPropStep_apply]
      exact (feasibleSet_boundPropStep M g _ _).trans ih

/-- Iterated mixed-integer bound propagation contracts within `[l, u]`. -/
theorem iterate_intBoundPropStep_contraction (M : Matrix κ ι ℝ) (g : κ → ℝ) (I : Set ι)
    (l u : ι → ℝ) (t : ℕ) :
    l ≤ ((intBoundPropStep M g I)^[t] (l, u)).1 ∧
      ((intBoundPropStep M g I)^[t] (l, u)).2 ≤ u := by
  induction t with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ t ih =>
      rw [Function.iterate_succ_apply', intBoundPropStep_apply]
      exact ⟨ih.1.trans (le_tightenIntLower M g I _ _), (tightenIntUpper_le M g I _ _).trans ih.2⟩

/-- **Multi-step mixed-integer feasible-set invariance.** Iterating `intBoundPropStep M g I` for
`t` steps preserves the exact mixed-integer feasible set. -/
theorem feasibleSet_iterate_intBoundPropStep (M : Matrix κ ι ℝ) (g : κ → ℝ) (I : Set ι)
    (l u : ι → ℝ) (t : ℕ) :
    {z ∈ mixedIntPoints I ∩ Set.Icc ((intBoundPropStep M g I)^[t] (l, u)).1
        ((intBoundPropStep M g I)^[t] (l, u)).2 | M *ᵥ z ≤ g} =
      {z ∈ mixedIntPoints I ∩ Set.Icc l u | M *ᵥ z ≤ g} := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [Function.iterate_succ_apply', intBoundPropStep_apply]
      exact (feasibleSet_intBoundPropStep M g I _ _).trans ih

/-- **Exact fixed-point termination (`τ = 0`).** If all coordinate updates are nonpositive,
`boundPropStep M g (l, u) = (l, u)`. -/
theorem boundPropStep_eq_self_of_nonpos {M : Matrix κ ι ℝ} {g : κ → ℝ} {l u : ι → ℝ}
    (hstop : ∀ i, tightenLower M g l u i - l i ≤ 0 ∧ u i - tightenUpper M g l u i ≤ 0) :
    boundPropStep M g (l, u) = (l, u) := by
  rw [boundPropStep_apply]; ext i
  · exact le_antisymm (sub_nonpos.mp (hstop i).1) (le_tightenLower M g l u i)
  · exact le_antisymm (tightenUpper_le M g l u i) (sub_nonpos.mp (hstop i).2)

/-- Early termination of `boundPropRun` when coordinate changes do not exceed `τ`. -/
theorem boundPropRun_eq_step_of_le_threshold {M : Matrix κ ι ℝ} {g : κ → ℝ} {τ : ℝ}
    {l u : ι → ℝ} (n : ℕ)
    (hstop : ∀ i, tightenLower M g l u i - l i ≤ τ ∧ u i - tightenUpper M g l u i ≤ τ) :
    boundPropRun M g τ (n + 1) (l, u) = boundPropStep M g (l, u) := by
  rw [boundPropRun_succ]; dsimp only [boundPropStep_apply]; split_ifs; rfl

/-- **Threshold-stopped feasible-set invariance.** `boundPropRun M g τ n (l, u)` preserves the
exact continuous feasible set for every `τ` and `n`. -/
theorem feasibleSet_boundPropRun (M : Matrix κ ι ℝ) (g : κ → ℝ) (τ : ℝ) (n : ℕ) (l u : ι → ℝ) :
    {z ∈ Set.Icc (boundPropRun M g τ n (l, u)).1 (boundPropRun M g τ n (l, u)).2 |
        M *ᵥ z ≤ g} = {z ∈ Set.Icc l u | M *ᵥ z ≤ g} := by
  induction n generalizing l u with
  | zero => rfl
  | succ n ih =>
      rw [boundPropRun_succ]; dsimp only; split_ifs
      · exact feasibleSet_boundPropStep M g l u
      · rw [boundPropStep_apply]; exact (ih _ _).trans (feasibleSet_boundPropStep M g l u)

/-- **Continuous empty-box infeasibility certificate.** -/
theorem feasibleSet_eq_empty_of_tightenUpper_lt_tightenLower {M : Matrix κ ι ℝ} {g : κ → ℝ}
    {l u : ι → ℝ} (hinv : ∃ i, tightenUpper M g l u i < tightenLower M g l u i) :
    {z ∈ Set.Icc l u | M *ᵥ z ≤ g} = ∅ := by
  rw [← feasibleSet_boundPropStep M g l u, Set.eq_empty_iff_forall_notMem]
  rintro z ⟨hz, _⟩; rcases hinv with ⟨i, hi⟩; exact not_lt_of_ge ((hz.1 i).trans (hz.2 i)) hi

/-- **Mixed-integer empty-box infeasibility certificate.** -/
theorem feasibleSet_eq_empty_of_tightenIntUpper_lt_tightenIntLower {M : Matrix κ ι ℝ}
    {g : κ → ℝ} {I : Set ι} {l u : ι → ℝ}
    (hinv : ∃ i, tightenIntUpper M g I l u i < tightenIntLower M g I l u i) :
    {z ∈ mixedIntPoints I ∩ Set.Icc l u | M *ᵥ z ≤ g} = ∅ := by
  rw [← feasibleSet_intBoundPropStep M g I l u, Set.eq_empty_iff_forall_notMem]
  rintro z ⟨⟨_, hz⟩, _⟩; rcases hinv with ⟨i, hi⟩; exact not_lt_of_ge ((hz.1 i).trans (hz.2 i)) hi

/-- **Sub-box monotonicity of `tightenLower`.** Shrinking `[l₁, u₁]` to `[l₂, u₂]` (`l₁ ≤ l₂`,
`u₂ ≤ u₁`) monotonically increases tightened lower bounds. -/
theorem tightenLower_mono_box (M : Matrix κ ι ℝ) (g : κ → ℝ) {l₁ u₁ l₂ u₂ : ι → ℝ}
    (hl : l₁ ≤ l₂) (hu : u₂ ≤ u₁) : tightenLower M g l₁ u₁ ≤ tightenLower M g l₂ u₂ := fun i ↦
  tightenLower_le_iff.mpr ⟨(hl i).trans (le_tightenLower M g l₂ u₂ i), fun _ hk ↦
    (impliedLowerCand_mono_box M g hl hu hk).trans (impliedLowerCand_le_tightenLower M g l₂ u₂ hk)⟩

/-- **Sub-box anti-monotonicity of `tightenUpper`.** Shrinking `[l₁, u₁]` to `[l₂, u₂]`
(`l₁ ≤ l₂`, `u₂ ≤ u₁`) monotonically decreases tightened upper bounds. -/
theorem tightenUpper_anti_box (M : Matrix κ ι ℝ) (g : κ → ℝ) {l₁ u₁ l₂ u₂ : ι → ℝ}
    (hl : l₁ ≤ l₂) (hu : u₂ ≤ u₁) : tightenUpper M g l₂ u₂ ≤ tightenUpper M g l₁ u₁ := fun i ↦
  le_tightenUpper_iff.mpr ⟨(tightenUpper_le M g l₂ u₂ i).trans (hu i), fun _ hk ↦
    (tightenUpper_le_impliedUpperCand M g l₂ u₂ hk).trans (impliedUpperCand_anti_box M g hl hu hk)⟩

/-- Sub-box monotonicity of `tightenIntLower`. -/
theorem tightenIntLower_mono_box (M : Matrix κ ι ℝ) (g : κ → ℝ) (I : Set ι)
    {l₁ u₁ l₂ u₂ : ι → ℝ} (hl : l₁ ≤ l₂) (hu : u₂ ≤ u₁) :
    tightenIntLower M g I l₁ u₁ ≤ tightenIntLower M g I l₂ u₂ := by
  classical
  intro i; have htight := tightenLower_mono_box M g hl hu i; simp only [tightenIntLower_apply]
  split_ifs <;> [exact Int.cast_le.mpr (Int.ceil_mono htight); exact htight]

/-- Sub-box anti-monotonicity of `tightenIntUpper`. -/
theorem tightenIntUpper_anti_box (M : Matrix κ ι ℝ) (g : κ → ℝ) (I : Set ι)
    {l₁ u₁ l₂ u₂ : ι → ℝ} (hl : l₁ ≤ l₂) (hu : u₂ ≤ u₁) :
    tightenIntUpper M g I l₂ u₂ ≤ tightenIntUpper M g I l₁ u₁ := by
  classical
  intro i; have htight := tightenUpper_anti_box M g hl hu i; simp only [tightenIntUpper_apply]
  split_ifs <;> [exact Int.cast_le.mpr (Int.floor_mono htight); exact htight]

/-- Multi-step sub-box monotonicity for iterated continuous bound propagation. -/
theorem iterate_boundPropStep_mono_box (M : Matrix κ ι ℝ) (g : κ → ℝ)
    {l₁ u₁ l₂ u₂ : ι → ℝ} (hl : l₁ ≤ l₂) (hu : u₂ ≤ u₁) (t : ℕ) :
    ((boundPropStep M g)^[t] (l₁, u₁)).1 ≤ ((boundPropStep M g)^[t] (l₂, u₂)).1 ∧
      ((boundPropStep M g)^[t] (l₂, u₂)).2 ≤ ((boundPropStep M g)^[t] (l₁, u₁)).2 := by
  induction t with
  | zero => exact ⟨hl, hu⟩
  | succ t ih =>
      simp only [Function.iterate_succ_apply', boundPropStep_apply]
      exact ⟨tightenLower_mono_box M g ih.1 ih.2, tightenUpper_anti_box M g ih.1 ih.2⟩

/-- Multi-step sub-box monotonicity for iterated mixed-integer bound propagation. -/
theorem iterate_intBoundPropStep_mono_box (M : Matrix κ ι ℝ) (g : κ → ℝ) (I : Set ι)
    {l₁ u₁ l₂ u₂ : ι → ℝ} (hl : l₁ ≤ l₂) (hu : u₂ ≤ u₁) (t : ℕ) :
    ((intBoundPropStep M g I)^[t] (l₁, u₁)).1 ≤ ((intBoundPropStep M g I)^[t] (l₂, u₂)).1 ∧
      ((intBoundPropStep M g I)^[t] (l₂, u₂)).2 ≤ ((intBoundPropStep M g I)^[t] (l₁, u₁)).2 := by
  induction t with
  | zero => exact ⟨hl, hu⟩
  | succ t ih =>
      simp only [Function.iterate_succ_apply', intBoundPropStep_apply]
      exact ⟨tightenIntLower_mono_box M g I ih.1 ih.2, tightenIntUpper_anti_box M g I ih.1 ih.2⟩

end TightenedBox

/-! ### GPU two-pass partitioned reductions, logarithmic radix binning, and interleaved buffers -/

section PartitionedReductions

variable {κ ι : Type*}

/-- Partial minimal activity of constraint row `k` summed over a column block `cols : Finset ι`. -/
noncomputable def blockMinActivity (M : Matrix κ ι ℝ) (l u : ι → ℝ) (k : κ)
    (cols : Finset ι) : ℝ :=
  ∑ i ∈ cols, if 0 < M k i then M k i * l i else if M k i < 0 then M k i * u i else 0
lemma blockMinActivity_def (M : Matrix κ ι ℝ) (l u : ι → ℝ) (k : κ) :
    blockMinActivity M l u k = fun cols ↦ ∑ i ∈ cols,
      if 0 < M k i then M k i * l i else if M k i < 0 then M k i * u i else 0 := rfl
@[simp, grind =]
lemma blockMinActivity_apply (M : Matrix κ ι ℝ) (l u : ι → ℝ) (k : κ) (cols : Finset ι) :
    blockMinActivity M l u k cols =
      ∑ i ∈ cols, if 0 < M k i then M k i * l i else if M k i < 0 then M k i * u i else 0 := rfl

/-- **Two-pass heavy-constraint activity reduction.** Summing `blockMinActivity M l u k` across a
pairwise-disjoint block family `blocks : β → Finset ι` covering `{i | M k i ≠ 0}` equals
`minActivity M l u k`. -/
theorem sum_blockMinActivity_eq_minActivity [Fintype ι] {β : Type*} [Fintype β]
    (M : Matrix κ ι ℝ) (l u : ι → ℝ) (k : κ) (blocks : β → Finset ι)
    (hdisj : Pairwise (fun b₁ b₂ ↦ Disjoint (blocks b₁) (blocks b₂)))
    (hcov : ∀ i, M k i ≠ 0 → ∃ b, i ∈ blocks b) :
    ∑ b : β, blockMinActivity M l u k (blocks b) = minActivity M l u k := by
  classical
  let term : ι → ℝ := fun i ↦
    if 0 < M k i then M k i * l i else if M k i < 0 then M k i * u i else 0
  have hbi : ∑ b : β, blockMinActivity M l u k (blocks b) =
      ∑ i ∈ Finset.univ.biUnion blocks, term i := by
    simp only [blockMinActivity_apply]
    exact (Finset.sum_biUnion fun b₁ _ b₂ _ hne ↦ hdisj hne).symm
  rw [hbi, minActivity_apply]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  have hzero : M k i = 0 := by
    by_contra hne; obtain ⟨b, hb⟩ := hcov i hne
    exact hi (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, hb⟩)
  simp [term, hzero]

/-- Two-pass activity reduction specialized to a pairwise-disjoint cover of all columns. -/
theorem sum_blockMinActivity_eq_minActivity_of_cover [Fintype ι] {β : Type*} [Fintype β]
    (M : Matrix κ ι ℝ) (l u : ι → ℝ) (k : κ) (blocks : β → Finset ι)
    (hdisj : Pairwise (fun b₁ b₂ ↦ Disjoint (blocks b₁) (blocks b₂)))
    (hcov : ∀ i, ∃ b, i ∈ blocks b) :
    ∑ b : β, blockMinActivity M l u k (blocks b) = minActivity M l u k :=
  sum_blockMinActivity_eq_minActivity M l u k blocks hdisj fun i _ ↦ hcov i

/-- Partial tightened lower bound for variable `i` over a row block `rows : Finset κ`. -/
noncomputable def blockTightenLower [Fintype ι] (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ)
    (i : ι) (rows : Finset κ) : ℝ :=
  if h : (rows.filter (fun k ↦ M k i < 0)).Nonempty then
    max (l i) ((rows.filter (fun k ↦ M k i < 0)).sup' h fun k ↦ impliedLowerCand M g l u k i)
  else l i
lemma blockTightenLower_def [Fintype ι] (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) (i : ι) :
    blockTightenLower M g l u i = fun rows ↦
      if h : (rows.filter (fun k ↦ M k i < 0)).Nonempty then
        max (l i) ((rows.filter (fun k ↦ M k i < 0)).sup' h fun k ↦ impliedLowerCand M g l u k i)
      else l i := rfl
@[simp, grind =]
lemma blockTightenLower_apply [Fintype ι] (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ)
    (i : ι) (rows : Finset κ) :
    blockTightenLower M g l u i rows =
      if h : (rows.filter (fun k ↦ M k i < 0)).Nonempty then
        max (l i) ((rows.filter (fun k ↦ M k i < 0)).sup' h fun k ↦ impliedLowerCand M g l u k i)
      else l i := rfl

/-- Partial tightened upper bound for variable `i` over a row block `rows : Finset κ`. -/
noncomputable def blockTightenUpper [Fintype ι] (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ)
    (i : ι) (rows : Finset κ) : ℝ :=
  if h : (rows.filter (fun k ↦ 0 < M k i)).Nonempty then
    min (u i) ((rows.filter (fun k ↦ 0 < M k i)).inf' h fun k ↦ impliedUpperCand M g l u k i)
  else u i
lemma blockTightenUpper_def [Fintype ι] (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) (i : ι) :
    blockTightenUpper M g l u i = fun rows ↦
      if h : (rows.filter (fun k ↦ 0 < M k i)).Nonempty then
        min (u i) ((rows.filter (fun k ↦ 0 < M k i)).inf' h fun k ↦ impliedUpperCand M g l u k i)
      else u i := rfl
@[simp, grind =]
lemma blockTightenUpper_apply [Fintype ι] (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ)
    (i : ι) (rows : Finset κ) :
    blockTightenUpper M g l u i rows =
      if h : (rows.filter (fun k ↦ 0 < M k i)).Nonempty then
        min (u i) ((rows.filter (fun k ↦ 0 < M k i)).inf' h fun k ↦ impliedUpperCand M g l u k i)
      else u i := rfl

private lemma blockTightenLower_le_iff [Fintype ι] {M : Matrix κ ι ℝ} {g : κ → ℝ}
    {l u : ι → ℝ} {i : ι} {rows : Finset κ} {r : ℝ} :
    blockTightenLower M g l u i rows ≤ r ↔
      l i ≤ r ∧ ∀ k ∈ rows, M k i < 0 → impliedLowerCand M g l u k i ≤ r := by
  rw [blockTightenLower_apply]; split_ifs with hne
  · simp [max_le_iff, Finset.sup'_le_iff, Finset.mem_filter]
  · exact ⟨fun hl ↦ ⟨hl, fun k hk hn ↦ False.elim (hne ⟨k, Finset.mem_filter.mpr ⟨hk, hn⟩⟩)⟩,
      fun h ↦ h.1⟩

private lemma le_blockTightenUpper_iff [Fintype ι] {M : Matrix κ ι ℝ} {g : κ → ℝ}
    {l u : ι → ℝ} {i : ι} {rows : Finset κ} {r : ℝ} :
    r ≤ blockTightenUpper M g l u i rows ↔
      r ≤ u i ∧ ∀ k ∈ rows, 0 < M k i → r ≤ impliedUpperCand M g l u k i := by
  rw [blockTightenUpper_apply]; split_ifs with hne
  · simp [le_min_iff, Finset.le_inf'_iff, Finset.mem_filter]
  · exact ⟨fun hu ↦ ⟨hu, fun k hk hp ↦ False.elim (hne ⟨k, Finset.mem_filter.mpr ⟨hk, hp⟩⟩)⟩,
      fun h ↦ h.1⟩

/-- **Two-pass lower-bound reduction.** Folding `max` from `l i` over partial block tightened
lower bounds covering `{k | M k i < 0}` recovers `tightenLower M g l u i`. -/
theorem fold_max_blockTightenLower_eq_tightenLower [Fintype κ] [Fintype ι]
    {β : Type*} [Fintype β] (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) (i : ι)
    (rowBlocks : β → Finset κ) (hcov : ∀ k, M k i < 0 → ∃ b, k ∈ rowBlocks b) :
    Finset.univ.fold max (l i) (fun b ↦ blockTightenLower M g l u i (rowBlocks b)) =
      tightenLower M g l u i := by
  refine eq_of_forall_ge_iff fun r ↦ ?_; rw [Finset.fold_max_le, tightenLower_le_iff]
  simp only [Finset.mem_univ, true_implies, blockTightenLower_le_iff]
  refine ⟨fun ⟨hl, hb⟩ ↦ ⟨hl, fun k hk ↦ ?_⟩, fun ⟨hl, hk⟩ ↦ ⟨hl, fun b ↦ ⟨hl, fun k _ ↦ hk k⟩⟩⟩
  obtain ⟨b, hkb⟩ := hcov k hk; exact (hb b).2 k hkb hk

/-- Nonempty-block-family `sup'` two-pass lower-bound reduction. -/
theorem sup'_blockTightenLower_eq_tightenLower [Fintype κ] [Fintype ι]
    {β : Type*} [Fintype β] [Nonempty β] (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) (i : ι)
    (rowBlocks : β → Finset κ) (hcov : ∀ k, M k i < 0 → ∃ b, k ∈ rowBlocks b) :
    (Finset.univ : Finset β).sup' Finset.univ_nonempty
        (fun b ↦ blockTightenLower M g l u i (rowBlocks b)) = tightenLower M g l u i := by
  refine eq_of_forall_ge_iff fun r ↦ ?_; rw [Finset.sup'_le_iff, tightenLower_le_iff]
  simp only [Finset.mem_univ, true_implies, blockTightenLower_le_iff]
  refine ⟨fun hb ↦ ?_, fun ⟨hl, hk⟩ b ↦ ⟨hl, fun k _ ↦ hk k⟩⟩
  obtain ⟨b₀⟩ := ‹Nonempty β›; refine ⟨(hb b₀).1, fun k hk ↦ ?_⟩
  obtain ⟨b, hkb⟩ := hcov k hk; exact (hb b).2 k hkb hk

/-- **Two-pass upper-bound reduction.** Folding `min` from `u i` over partial block tightened
upper bounds covering `{k | 0 < M k i}` recovers `tightenUpper M g l u i`. -/
theorem fold_min_blockTightenUpper_eq_tightenUpper [Fintype κ] [Fintype ι]
    {β : Type*} [Fintype β] (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) (i : ι)
    (rowBlocks : β → Finset κ) (hcov : ∀ k, 0 < M k i → ∃ b, k ∈ rowBlocks b) :
    Finset.univ.fold min (u i) (fun b ↦ blockTightenUpper M g l u i (rowBlocks b)) =
      tightenUpper M g l u i := by
  refine eq_of_forall_le_iff fun r ↦ ?_; rw [Finset.le_fold_min, le_tightenUpper_iff]
  simp only [Finset.mem_univ, true_implies, le_blockTightenUpper_iff]
  refine ⟨fun ⟨hu, hb⟩ ↦ ⟨hu, fun k hk ↦ ?_⟩, fun ⟨hu, hk⟩ ↦ ⟨hu, fun b ↦ ⟨hu, fun k _ ↦ hk k⟩⟩⟩
  obtain ⟨b, hkb⟩ := hcov k hk; exact (hb b).2 k hkb hk

/-- Nonempty-block-family `inf'` two-pass upper-bound reduction. -/
theorem inf'_blockTightenUpper_eq_tightenUpper [Fintype κ] [Fintype ι]
    {β : Type*} [Fintype β] [Nonempty β] (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) (i : ι)
    (rowBlocks : β → Finset κ) (hcov : ∀ k, 0 < M k i → ∃ b, k ∈ rowBlocks b) :
    (Finset.univ : Finset β).inf' Finset.univ_nonempty
        (fun b ↦ blockTightenUpper M g l u i (rowBlocks b)) = tightenUpper M g l u i := by
  refine eq_of_forall_le_iff fun r ↦ ?_; rw [Finset.le_inf'_iff, le_tightenUpper_iff]
  simp only [Finset.mem_univ, true_implies, le_blockTightenUpper_iff]
  refine ⟨fun hb ↦ ?_, fun ⟨hu, hk⟩ b ↦ ⟨hu, fun k _ ↦ hk k⟩⟩
  obtain ⟨b₀⟩ := ‹Nonempty β›; refine ⟨(hb b₀).1, fun k hk ↦ ?_⟩
  obtain ⟨b, hkb⟩ := hcov k hk; exact (hb b).2 k hkb hk

end PartitionedReductions

section LogRadixBinning

/-- Logarithmic Radix Binning index `⌊log₂ nnz⌋`. -/
def logRadixBin (nnz : ℕ) : ℕ := Nat.log 2 nnz
lemma logRadixBin_def : logRadixBin = Nat.log 2 := rfl
@[simp, grind =]
lemma logRadixBin_apply (nnz : ℕ) : logRadixBin nnz = Nat.log 2 nnz := rfl

/-- Any positive nonzero count `nnz` satisfies `2 ^ logRadixBin nnz ≤ nnz` and
`nnz < 2 ^ (logRadixBin nnz + 1)`. -/
theorem pow_logRadixBin_le_and_lt {nnz : ℕ} (hpos : 0 < nnz) :
    2 ^ logRadixBin nnz ≤ nnz ∧ nnz < 2 ^ (logRadixBin nnz + 1) :=
  ⟨Nat.pow_log_le_self 2 hpos.ne', Nat.lt_pow_succ_log_self (by norm_num) nnz⟩

/-- `logRadixBin` is monotone in the nonzero count. -/
theorem logRadixBin_mono : Monotone logRadixBin := fun _ _ h ↦ Nat.log_mono_right h

/-- **Factor-of-2 load-balance bound.** Positive counts in the same radix bin differ by strictly
less than a factor of `2`. -/
theorem lt_two_mul_of_logRadixBin_eq {nnz₁ nnz₂ : ℕ} (h₁ : 0 < nnz₁) (h₂ : 0 < nnz₂)
    (hbin : logRadixBin nnz₁ = logRadixBin nnz₂) : nnz₁ < 2 * nnz₂ ∧ nnz₂ < 2 * nnz₁ := by
  obtain ⟨hle₁, hlt₁⟩ := pow_logRadixBin_le_and_lt h₁
  obtain ⟨hle₂, hlt₂⟩ := pow_logRadixBin_le_and_lt h₂
  rw [hbin] at hlt₁
  exact ⟨hlt₁.trans_le (by rw [Nat.pow_succ, mul_comm]; exact Nat.mul_le_mul_left 2 hle₂),
    hlt₂.trans_le (by rw [Nat.pow_succ, mul_comm, ← hbin]; exact Nat.mul_le_mul_left 2 hle₁)⟩

end LogRadixBinning

section InterleavedBuffer

/-- Bijection `Fin n × Bool ≃ Fin (2 * n)` interleaving lower (`2 * i`) and upper (`2 * i + 1`)
bounds or activities into a single contiguous buffer. -/
def interleavedBufferEquiv (n : ℕ) : Fin n × Bool ≃ Fin (2 * n) where
  toFun p := ⟨if p.2 then 2 * p.1.1 + 1 else 2 * p.1.1, by split_ifs <;> omega⟩
  invFun k := (⟨k.1 / 2, by omega⟩, decide (k.1 % 2 = 1))
  left_inv p := by rcases p with ⟨⟨i, hi⟩, b⟩; cases b <;> ext <;> simp; omega
  right_inv k := by
    ext; dsimp only; split_ifs with h <;> simp only [decide_eq_true_eq] at h <;> omega
lemma interleavedBufferEquiv_def (n : ℕ) (p : Fin n × Bool) :
    interleavedBufferEquiv n p =
      ⟨if p.2 then 2 * p.1.1 + 1 else 2 * p.1.1, by split_ifs <;> omega⟩ := rfl
@[simp, grind =]
lemma interleavedBufferEquiv_apply (n : ℕ) (p : Fin n × Bool) :
    (interleavedBufferEquiv n p).1 = if p.2 then 2 * p.1.1 + 1 else 2 * p.1.1 := rfl
@[simp, grind =]
lemma interleavedBufferEquiv_symm_apply (n : ℕ) (k : Fin (2 * n)) :
    (interleavedBufferEquiv n).symm k = (⟨k.1 / 2, by omega⟩, decide (k.1 % 2 = 1)) := rfl
/-- Lower-bound slot `(i, false)` maps to `2 * i` in the interleaved buffer. -/
lemma interleavedBufferEquiv_apply_false (n : ℕ) (i : Fin n) :
    interleavedBufferEquiv n (i, false) = ⟨2 * i.1, by omega⟩ := by ext; simp

/-- Upper-bound slot `(i, true)` maps to `2 * i + 1` in the interleaved buffer. -/
lemma interleavedBufferEquiv_apply_true (n : ℕ) (i : Fin n) :
    interleavedBufferEquiv n (i, true) = ⟨2 * i.1 + 1, by omega⟩ := by ext; simp

/-- Interleaved buffer packing `l` at even indices `2 * i` and `u` at odd indices `2 * i + 1`. -/
def interleaveVec {n : ℕ} (l u : Fin n → ℝ) (k : Fin (2 * n)) : ℝ :=
  if k.1 % 2 = 0 then l ⟨k.1 / 2, by omega⟩ else u ⟨k.1 / 2, by omega⟩
lemma interleaveVec_def {n : ℕ} (l u : Fin n → ℝ) :
    interleaveVec l u =
      fun k ↦ if k.1 % 2 = 0 then l ⟨k.1 / 2, by omega⟩ else u ⟨k.1 / 2, by omega⟩ := rfl
@[simp, grind =]
lemma interleaveVec_apply {n : ℕ} (l u : Fin n → ℝ) (k : Fin (2 * n)) :
    interleaveVec l u k =
      if k.1 % 2 = 0 then l ⟨k.1 / 2, by omega⟩ else u ⟨k.1 / 2, by omega⟩ := rfl

/-- Reading `interleaveVec l u` at `(i, false)` recovers `l i`. -/
theorem interleaveVec_interleavedBufferEquiv_false {n : ℕ} (l u : Fin n → ℝ) (i : Fin n) :
    interleaveVec l u (interleavedBufferEquiv n (i, false)) = l i := by
  have hlt := i.isLt; have hmod : (2 * i.1) % 2 = 0 := by omega
  simp only [interleaveVec_apply, interleavedBufferEquiv_apply, Bool.false_eq_true, ↓reduceIte,
    hmod]; congr 1; ext; dsimp; omega

/-- Reading `interleaveVec l u` at `(i, true)` recovers `u i`. -/
theorem interleaveVec_interleavedBufferEquiv_true {n : ℕ} (l u : Fin n → ℝ) (i : Fin n) :
    interleaveVec l u (interleavedBufferEquiv n (i, true)) = u i := by
  have hlt := i.isLt; have hmod : (2 * i.1 + 1) % 2 ≠ 0 := by omega
  simp only [interleaveVec_apply, interleavedBufferEquiv_apply, ↓reduceIte, hmod]
  congr 1; ext; dsimp; omega

end InterleavedBuffer

/-! ### Probing cache: exhaustive integer splits, warm-start, and negated-sign priority -/

section IntegerDomainSplits

/-- **Boxed midpoint split disjointness.** The midpoint half-intervals `x < (u + l) / 2` and
`(u + l) / 2 ≤ x` on `Set.Icc l u` are disjoint. -/
theorem disjoint_boxedMidpointSplit (l u : ℤ) :
    Disjoint {x : ℤ | l ≤ x ∧ x ≤ u ∧ (x : ℝ) < ((u : ℝ) + (l : ℝ)) / 2}
      {x : ℤ | l ≤ x ∧ x ≤ u ∧ ((u : ℝ) + (l : ℝ)) / 2 ≤ (x : ℝ)} := by
  rw [Set.disjoint_left]; rintro x ⟨_, _, hlt⟩ ⟨_, _, hle⟩; exact not_lt_of_ge hle hlt

/-- When `l < u`, the lower midpoint split of `[l, u]` is nonempty (witnessed by `l`). -/
theorem nonempty_boxedMidpointSplit_left {l u : ℤ} (hlu : l < u) :
    {x : ℤ | l ≤ x ∧ x ≤ u ∧ (x : ℝ) < ((u : ℝ) + (l : ℝ)) / 2}.Nonempty :=
  ⟨l, le_rfl, hlu.le, by have : (l : ℝ) < (u : ℝ) := Int.cast_lt.mpr hlu; linarith⟩

/-- When `l < u`, the upper midpoint split of `[l, u]` is nonempty (witnessed by `u`). -/
theorem nonempty_boxedMidpointSplit_right {l u : ℤ} (hlu : l < u) :
    {x : ℤ | l ≤ x ∧ x ≤ u ∧ ((u : ℝ) + (l : ℝ)) / 2 ≤ (x : ℝ)}.Nonempty :=
  ⟨u, hlu.le, le_rfl, by have : (l : ℝ) < (u : ℝ) := Int.cast_lt.mpr hlu; linarith⟩

/-- The boxed midpoint split covers the full integer interval `Set.Icc l u`. -/
theorem boxedMidpointSplit_union_eq_Icc (l u : ℤ) :
    {x : ℤ | l ≤ x ∧ x ≤ u ∧ (x : ℝ) < ((u : ℝ) + (l : ℝ)) / 2} ∪
        {x : ℤ | l ≤ x ∧ x ≤ u ∧ ((u : ℝ) + (l : ℝ)) / 2 ≤ (x : ℝ)} = Set.Icc l u := by
  ext x; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_Icc]
  refine ⟨fun h ↦ by rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> exact ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  rcases lt_or_ge (x : ℝ) (((u : ℝ) + (l : ℝ)) / 2) with hlt | hle <;>
    [exact Or.inl ⟨h1, h2, hlt⟩; exact Or.inr ⟨h1, h2, hle⟩]

/-- On `[0, 1]`, the lower midpoint split reduces exactly to `{0}`. -/
theorem boxedMidpointSplit_zero_one_left :
    {x : ℤ | (0 : ℤ) ≤ x ∧ x ≤ 1 ∧ (x : ℝ) < ((1 : ℝ) + (0 : ℝ)) / 2} = {0} := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun ⟨h0, h1, hlt⟩ ↦ ?_, fun hx ↦ by subst hx; norm_num⟩
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> [rfl; norm_num at hlt]

/-- On `[0, 1]`, the upper midpoint split reduces exactly to `{1}`. -/
theorem boxedMidpointSplit_zero_one_right :
    {x : ℤ | (0 : ℤ) ≤ x ∧ x ≤ 1 ∧ ((1 : ℝ) + (0 : ℝ)) / 2 ≤ (x : ℝ)} = {1} := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun ⟨h0, h1, hle⟩ ↦ ?_, fun hx ↦ by subst hx; norm_num⟩
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> [norm_num at hle; rfl]

/-- **One-sided integer split disjointness.** `{l}` and `{x : ℤ | l + 1 ≤ x}` are disjoint. -/
theorem disjoint_oneSidedIntSplit (l : ℤ) : Disjoint ({l} : Set ℤ) {x : ℤ | l + 1 ≤ x} := by
  rw [Set.disjoint_left]; intro x h1 h2
  rw [Set.mem_singleton_iff] at h1; rw [Set.mem_ofPred_eq] at h2; omega

/-- Both branches `{l}` and `{x : ℤ | l + 1 ≤ x}` of the one-sided integer split are nonempty. -/
theorem nonempty_oneSidedIntSplit (l : ℤ) :
    ({l} : Set ℤ).Nonempty ∧ {x : ℤ | l + 1 ≤ x}.Nonempty := ⟨⟨l, rfl⟩, ⟨l + 1, by simp⟩⟩

/-- The one-sided split `{l}` and `{x : ℤ | l + 1 ≤ x}` unions to `{x : ℤ | l ≤ x}`. -/
theorem oneSidedIntSplit_union_eq_Ici (l : ℤ) :
    ({l} : Set ℤ) ∪ {x : ℤ | l + 1 ≤ x} = {x : ℤ | l ≤ x} := by
  ext x; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]; omega

end IntegerDomainSplits

section ProbingCache

variable {α κ ι : Type*}

/-- Warm-start lower bound aggregated across a bulk `S : Finset α` of cached bounds `L_cache`. -/
def warmStartLower (S : Finset α) (l : ι → ℝ) (L_cache : α → ι → ℝ) (i : ι) : ℝ :=
  S.fold max (l i) (fun a ↦ L_cache a i)
lemma warmStartLower_def (S : Finset α) (l : ι → ℝ) (L_cache : α → ι → ℝ) :
    warmStartLower S l L_cache = fun i ↦ S.fold max (l i) (fun a ↦ L_cache a i) := rfl
@[simp, grind =]
lemma warmStartLower_apply (S : Finset α) (l : ι → ℝ) (L_cache : α → ι → ℝ) (i : ι) :
    warmStartLower S l L_cache i = S.fold max (l i) (fun a ↦ L_cache a i) := rfl

/-- Warm-start upper bound aggregated across a bulk `S : Finset α` of cached bounds `U_cache`. -/
def warmStartUpper (S : Finset α) (u : ι → ℝ) (U_cache : α → ι → ℝ) (i : ι) : ℝ :=
  S.fold min (u i) (fun a ↦ U_cache a i)
lemma warmStartUpper_def (S : Finset α) (u : ι → ℝ) (U_cache : α → ι → ℝ) :
    warmStartUpper S u U_cache = fun i ↦ S.fold min (u i) (fun a ↦ U_cache a i) := rfl
@[simp, grind =]
lemma warmStartUpper_apply (S : Finset α) (u : ι → ℝ) (U_cache : α → ι → ℝ) (i : ι) :
    warmStartUpper S u U_cache i = S.fold min (u i) (fun a ↦ U_cache a i) := rfl

/-- `warmStartLower` dominates `l`. -/
theorem le_warmStartLower (S : Finset α) (l : ι → ℝ) (L_cache : α → ι → ℝ) :
    l ≤ warmStartLower S l L_cache := fun i ↦ by
  rw [warmStartLower_apply]; exact (Finset.le_fold_max _).mpr (Or.inl le_rfl)

/-- `warmStartUpper` is dominated by `u`. -/
theorem warmStartUpper_le (S : Finset α) (u : ι → ℝ) (U_cache : α → ι → ℝ) :
    warmStartUpper S u U_cache ≤ u := fun i ↦ by
  rw [warmStartUpper_apply]; exact (Finset.fold_min_le _).mpr (Or.inl le_rfl)

private lemma mem_Icc_warmStart_of_forall_mem_Icc {l u z : ι → ℝ} {S : Finset α}
    {L_cache U_cache : α → ι → ℝ} (hz : z ∈ Set.Icc l u)
    (hcache : ∀ a ∈ S, z ∈ Set.Icc (L_cache a) (U_cache a)) :
    z ∈ Set.Icc (warmStartLower S l L_cache) (warmStartUpper S u U_cache) :=
  ⟨fun i ↦ (Finset.fold_max_le _).mpr ⟨hz.1 i, fun a ha ↦ (hcache a ha).1 i⟩,
   fun i ↦ (Finset.le_fold_min _).mpr ⟨hz.2 i, fun a ha ↦ (hcache a ha).2 i⟩⟩

/-- **Probing-cache warm-start soundness.** Every feasible `z ∈ Set.Icc l u` with `M *ᵥ z ≤ g`
in all probe sub-boxes `[lProbe a, uProbe a]` (`a ∈ S`) lies in the warm-start box from `t a`
steps of `boundPropStep M g` on each probe. -/
theorem mem_Icc_warmStart_of_probingCache [Fintype κ] [Fintype ι] {M : Matrix κ ι ℝ} {g : κ → ℝ}
    {l u : ι → ℝ} {S : Finset α} {lProbe uProbe : α → ι → ℝ} {t : α → ℕ} {z : ι → ℝ}
    (hz : z ∈ Set.Icc l u) (hgz : M *ᵥ z ≤ g)
    (hprobe : ∀ a ∈ S, z ∈ Set.Icc (lProbe a) (uProbe a)) :
    z ∈ Set.Icc
      (warmStartLower S l fun a ↦ ((boundPropStep M g)^[t a] (lProbe a, uProbe a)).1)
      (warmStartUpper S u fun a ↦ ((boundPropStep M g)^[t a] (lProbe a, uProbe a)).2) :=
  mem_Icc_warmStart_of_forall_mem_Icc hz fun a ha ↦ by
    have hmem : z ∈ {w ∈ Set.Icc (lProbe a) (uProbe a) | M *ᵥ w ≤ g} := ⟨hprobe a ha, hgz⟩
    rw [← feasibleSet_iterate_boundPropStep M g (lProbe a) (uProbe a) (t a)] at hmem; exact hmem.1

/-- **Mixed-integer probing-cache warm-start soundness.** Every `z ∈ mixedIntPoints I` in
`Set.Icc l u` with `M *ᵥ z ≤ g` in all probe sub-boxes `[lProbe a, uProbe a]` (`a ∈ S`) lies in
the warm-start box from `t a` steps of `intBoundPropStep M g I` on each probe. -/
theorem mem_Icc_warmStart_of_intProbingCache [Fintype κ] [Fintype ι] {M : Matrix κ ι ℝ}
    {g : κ → ℝ} {I : Set ι} {l u : ι → ℝ} {S : Finset α} {lProbe uProbe : α → ι → ℝ}
    {t : α → ℕ} {z : ι → ℝ} (hzI : z ∈ mixedIntPoints I) (hz : z ∈ Set.Icc l u)
    (hgz : M *ᵥ z ≤ g) (hprobe : ∀ a ∈ S, z ∈ Set.Icc (lProbe a) (uProbe a)) :
    z ∈ Set.Icc
      (warmStartLower S l fun a ↦ ((intBoundPropStep M g I)^[t a] (lProbe a, uProbe a)).1)
      (warmStartUpper S u fun a ↦ ((intBoundPropStep M g I)^[t a] (lProbe a, uProbe a)).2) :=
  mem_Icc_warmStart_of_forall_mem_Icc hz fun a ha ↦ by
    have hmem : z ∈ {w ∈ mixedIntPoints I ∩ Set.Icc (lProbe a) (uProbe a) | M *ᵥ w ≤ g} :=
      ⟨⟨hzI, hprobe a ha⟩, hgz⟩
    rw [← feasibleSet_iterate_intBoundPropStep M g I (lProbe a) (uProbe a) (t a)] at hmem
    exact hmem.1.2

/-- **Early bulk conflict detection.** If `warmStartUpper` drops strictly below `warmStartLower`
across iterated `boundPropStep M g` probe caches, no continuous feasible `z ∈ Set.Icc l u`
satisfies all probe sub-boxes `[lProbe a, uProbe a]` (`a ∈ S`). -/
theorem not_exists_feasible_of_warmStartUpper_lt_warmStartLower [Fintype κ] [Fintype ι]
    {M : Matrix κ ι ℝ} {g : κ → ℝ} {l u : ι → ℝ} {S : Finset α} {lProbe uProbe : α → ι → ℝ}
    {t : α → ℕ}
    (hconf : ∃ j,
      warmStartUpper S u (fun a ↦ ((boundPropStep M g)^[t a] (lProbe a, uProbe a)).2) j <
        warmStartLower S l (fun a ↦ ((boundPropStep M g)^[t a] (lProbe a, uProbe a)).1) j) :
    ¬ ∃ z ∈ Set.Icc l u, M *ᵥ z ≤ g ∧ ∀ a ∈ S, z ∈ Set.Icc (lProbe a) (uProbe a) := by
  rintro ⟨z, hz, hgz, hprobe⟩; rcases hconf with ⟨j, hj⟩
  have hwarm := mem_Icc_warmStart_of_probingCache (t := t) hz hgz hprobe
  exact not_lt_of_ge ((hwarm.1 j).trans (hwarm.2 j)) hj

/-- **Mixed-integer early bulk conflict detection.** If `warmStartUpper` drops strictly below
`warmStartLower` across iterated `intBoundPropStep M g I` probe caches, no mixed-integer feasible
`z ∈ mixedIntPoints I ∩ Set.Icc l u` satisfies all `[lProbe a, uProbe a]` (`a ∈ S`). -/
theorem not_exists_intFeasible_of_warmStartUpper_lt_warmStartLower [Fintype κ] [Fintype ι]
    {M : Matrix κ ι ℝ} {g : κ → ℝ} {I : Set ι} {l u : ι → ℝ} {S : Finset α}
    {lProbe uProbe : α → ι → ℝ} {t : α → ℕ}
    (hconf : ∃ j,
      warmStartUpper S u (fun a ↦ ((intBoundPropStep M g I)^[t a] (lProbe a, uProbe a)).2) j <
        warmStartLower S l (fun a ↦ ((intBoundPropStep M g I)^[t a] (lProbe a, uProbe a)).1) j) :
    ¬ ∃ z ∈ mixedIntPoints I ∩ Set.Icc l u,
      M *ᵥ z ≤ g ∧ ∀ a ∈ S, z ∈ Set.Icc (lProbe a) (uProbe a) := by
  rintro ⟨z, ⟨hzI, hz⟩, hgz, hprobe⟩; rcases hconf with ⟨j, hj⟩
  have hwarm := mem_Icc_warmStart_of_intProbingCache (t := t) hzI hz hgz hprobe
  exact not_lt_of_ge ((hwarm.1 j).trans (hwarm.2 j)) hj

/-- **Warm-start tightening dominance.** Bound propagation from `(warmStartLower, warmStartUpper)`
produces bounds at least as tight as starting from `(l, u)`. -/
theorem tighten_warmStart_dominance [Fintype κ] [Fintype ι] (M : Matrix κ ι ℝ) (g : κ → ℝ)
    (S : Finset α) (l u : ι → ℝ) (L_cache U_cache : α → ι → ℝ) :
    tightenLower M g l u ≤
        tightenLower M g (warmStartLower S l L_cache) (warmStartUpper S u U_cache) ∧
      tightenUpper M g (warmStartLower S l L_cache) (warmStartUpper S u U_cache) ≤
        tightenUpper M g l u :=
  ⟨tightenLower_mono_box M g (le_warmStartLower S l L_cache) (warmStartUpper_le S u U_cache),
    tightenUpper_anti_box M g (le_warmStartLower S l L_cache) (warmStartUpper_le S u U_cache)⟩

/-- **Warm-start feasible-set preservation.** Continuous bound propagation from the warm-start box
aggregated over iterated `boundPropStep M g` probe caches preserves the exact bulk-feasible set. -/
theorem feasibleSet_tighten_warmStart [Fintype κ] [Fintype ι] (M : Matrix κ ι ℝ) (g : κ → ℝ)
    (S : Finset α) (l u : ι → ℝ) (lProbe uProbe : α → ι → ℝ) (t : α → ℕ) :
    {z ∈ Set.Icc
        (tightenLower M g
          (warmStartLower S l fun a ↦ ((boundPropStep M g)^[t a] (lProbe a, uProbe a)).1)
          (warmStartUpper S u fun a ↦ ((boundPropStep M g)^[t a] (lProbe a, uProbe a)).2))
        (tightenUpper M g
          (warmStartLower S l fun a ↦ ((boundPropStep M g)^[t a] (lProbe a, uProbe a)).1)
          (warmStartUpper S u fun a ↦ ((boundPropStep M g)^[t a] (lProbe a, uProbe a)).2)) |
        M *ᵥ z ≤ g ∧ ∀ a ∈ S, z ∈ Set.Icc (lProbe a) (uProbe a)} =
      {z ∈ Set.Icc l u | M *ᵥ z ≤ g ∧ ∀ a ∈ S, z ∈ Set.Icc (lProbe a) (uProbe a)} := by
  ext z; refine ⟨fun ⟨hz, hgz, hprobe⟩ ↦ ⟨⟨?_, ?_⟩, hgz, hprobe⟩, fun ⟨hz, hgz, hprobe⟩ ↦ ?_⟩
  · exact ((le_warmStartLower S l _).trans (le_tightenLower M g _ _)).trans hz.1
  · exact hz.2.trans ((tightenUpper_le M g _ _).trans (warmStartUpper_le S u _))
  · exact ⟨mem_Icc_tighten_of_mulVec_le
      (mem_Icc_warmStart_of_probingCache hz hgz hprobe) hgz, hgz, hprobe⟩

/-- **Mixed-integer warm-start feasible-set preservation.** Integer-rounded bound propagation from
the warm-start box aggregated over iterated `intBoundPropStep M g I` probe caches preserves the
exact mixed-integer bulk-feasible set. -/
theorem feasibleSet_tightenInt_warmStart [Fintype κ] [Fintype ι] (M : Matrix κ ι ℝ) (g : κ → ℝ)
    (I : Set ι) (S : Finset α) (l u : ι → ℝ) (lProbe uProbe : α → ι → ℝ) (t : α → ℕ) :
    {z ∈ mixedIntPoints I ∩ Set.Icc
        (tightenIntLower M g I
          (warmStartLower S l fun a ↦ ((intBoundPropStep M g I)^[t a] (lProbe a, uProbe a)).1)
          (warmStartUpper S u fun a ↦ ((intBoundPropStep M g I)^[t a] (lProbe a, uProbe a)).2))
        (tightenIntUpper M g I
          (warmStartLower S l fun a ↦ ((intBoundPropStep M g I)^[t a] (lProbe a, uProbe a)).1)
          (warmStartUpper S u fun a ↦ ((intBoundPropStep M g I)^[t a] (lProbe a, uProbe a)).2)) |
        M *ᵥ z ≤ g ∧ ∀ a ∈ S, z ∈ Set.Icc (lProbe a) (uProbe a)} =
      {z ∈ mixedIntPoints I ∩ Set.Icc l u |
        M *ᵥ z ≤ g ∧ ∀ a ∈ S, z ∈ Set.Icc (lProbe a) (uProbe a)} := by
  ext z; refine ⟨fun ⟨⟨hzI, hz⟩, hgz, hprobe⟩ ↦ ⟨⟨hzI, ?_, ?_⟩, hgz, hprobe⟩,
    fun ⟨⟨hzI, hz⟩, hgz, hprobe⟩ ↦ ?_⟩
  · exact ((le_warmStartLower S l _).trans (le_tightenIntLower M g I _ _)).trans hz.1
  · exact hz.2.trans ((tightenIntUpper_le M g I _ _).trans (warmStartUpper_le S u _))
  · exact ⟨⟨hzI, mem_Icc_tightenInt_of_mulVec_le hzI
      (mem_Icc_warmStart_of_intProbingCache hzI hz hgz hprobe) hgz⟩, hgz, hprobe⟩

end ProbingCache

section FlippedActivity

variable {κ ι : Type*}

/-- Predicate identifying variables `i` appearing in different constraint rows with strictly
opposite signs (`∃ k₁, 0 < M k₁ i` and `∃ k₂, M k₂ i < 0`). -/
def HasNegatedSigns (M : Matrix κ ι ℝ) (i : ι) : Prop :=
  (∃ k₁, 0 < M k₁ i) ∧ (∃ k₂, M k₂ i < 0)
lemma hasNegatedSigns_def (M : Matrix κ ι ℝ) (i : ι) :
    HasNegatedSigns M i = ((∃ k₁, 0 < M k₁ i) ∧ (∃ k₂, M k₂ i < 0)) := rfl
@[simp, grind =]
lemma hasNegatedSigns_iff {M : Matrix κ ι ℝ} {i : ι} :
    HasNegatedSigns M i ↔ (∃ k₁, 0 < M k₁ i) ∧ (∃ k₂, M k₂ i < 0) := Iff.rfl

variable [Fintype ι]

/-- Flipped minimal activity of row `k` at coordinate `i`, replacing `i`'s minimal contribution by
its worst-case extreme (`u i` if `0 < M k i`, `l i` if `M k i < 0`). -/
noncomputable def flippedMinActivity (M : Matrix κ ι ℝ) (l u : ι → ℝ) (i : ι) (k : κ) : ℝ := by
  classical exact ∑ j, if j = i then
      (if 0 < M k j then M k j * u j else if M k j < 0 then M k j * l j else 0)
    else (if 0 < M k j then M k j * l j else if M k j < 0 then M k j * u j else 0)
lemma flippedMinActivity_def (M : Matrix κ ι ℝ) (l u : ι → ℝ) (i : ι) :
    flippedMinActivity M l u i = fun k ↦ let _ := Classical.propDecidable
      ∑ j, if j = i then
          (if 0 < M k j then M k j * u j else if M k j < 0 then M k j * l j else 0)
        else (if 0 < M k j then M k j * l j else if M k j < 0 then M k j * u j else 0) := rfl
@[simp, grind =]
lemma flippedMinActivity_apply (M : Matrix κ ι ℝ) (l u : ι → ℝ) (i : ι) (k : κ) :
    flippedMinActivity M l u i k = let _ := Classical.propDecidable
      ∑ j, if j = i then
          (if 0 < M k j then M k j * u j else if M k j < 0 then M k j * l j else 0)
        else (if 0 < M k j then M k j * l j else if M k j < 0 then M k j * u j else 0) := rfl

/-- Exact algebraic formula:
`flippedMinActivity M l u i k = minActivity M l u k + |M k i| * (u i - l i)`. -/
theorem flippedMinActivity_eq_minActivity_add (M : Matrix κ ι ℝ) (l u : ι → ℝ) (i : ι) (k : κ) :
    flippedMinActivity M l u i k = minActivity M l u k + |M k i| * (u i - l i) := by
  classical
  have hsingle :
      (∑ j : ι, if j = i then |M k i| * (u i - l i) else 0) = |M k i| * (u i - l i) := by simp
  rw [flippedMinActivity_apply, minActivity_apply, ← hsingle, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j = i
  · subst hj; simp only [↓reduceIte]; rcases lt_trichotomy (M k j) 0 with hneg | hzero | hpos
    · simp only [not_lt_of_gt hneg, ↓reduceIte, hneg, abs_of_neg hneg]; ring
    · simp [hzero]
    · simp only [hpos, ↓reduceIte, abs_of_pos hpos]; ring
  · simp [hj]

/-- Equivalence with swapping `l i` and `u i` in `minActivity` via `Function.update`. -/
theorem flippedMinActivity_eq_minActivity_update [DecidableEq ι] (M : Matrix κ ι ℝ)
    (l u : ι → ℝ) (i : ι) (k : κ) :
    flippedMinActivity M l u i k =
      minActivity M (Function.update l i (u i)) (Function.update u i (l i)) k := by
  rw [flippedMinActivity_apply, minActivity_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rcases eq_or_ne j i with rfl | hj <;> simp [*]

private lemma flippedMinActivity_le_mulVec_of_eq (M : Matrix κ ι ℝ) {l u z : ι → ℝ}
    (hz : z ∈ Set.Icc l u) (i : ι) (k : κ)
    (hflip : (0 < M k i → z i = u i) ∧ (M k i < 0 → z i = l i)) :
    flippedMinActivity M l u i k ≤ (M *ᵥ z) k := by
  classical
  rw [flippedMinActivity_apply, Matrix.mulVec, dotProduct]; refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hj : j = i
  · subst hj; simp only [↓reduceIte]; rcases lt_trichotomy (M k j) 0 with hneg | hzero | hpos
    · simp only [not_lt_of_gt hneg, ↓reduceIte, hneg, hflip.2 hneg, le_rfl]
    · simp [hzero]
    · simp only [hpos, ↓reduceIte, hflip.1 hpos, le_rfl]
  · simp only [hj, ↓reduceIte]; rcases lt_trichotomy (M k j) 0 with hneg | hzero | hpos
    · simp only [not_lt_of_gt hneg, ↓reduceIte, hneg]
      exact mul_le_mul_of_nonpos_left (hz.2 j) hneg.le
    · simp [hzero]
    · simp only [hpos, ↓reduceIte]; exact mul_le_mul_of_nonneg_left (hz.1 j) hpos.le

private lemma exists_mem_Icc_eq_flippedMinActivity (M : Matrix κ ι ℝ) {l u : ι → ℝ}
    (hlu : l ≤ u) (i : ι) (k : κ) :
    ∃ z ∈ Set.Icc l u, (0 < M k i → z i = u i) ∧ (M k i < 0 → z i = l i) ∧
      (M *ᵥ z) k = flippedMinActivity M l u i k := by
  classical
  let z : ι → ℝ := fun j ↦
    if j = i then (if 0 < M k j then u j else l j) else minActivityAttainer M l u k j
  refine ⟨z, ⟨fun j ↦ ?_, fun j ↦ ?_⟩, fun hpos ↦ by simp [z, hpos],
    fun hneg ↦ by simp [z, not_lt_of_gt hneg], ?_⟩
  · dsimp only [z]
    split_ifs <;> [exact hlu j; exact le_rfl; exact (minActivityAttainer_mem_Icc M hlu k).1 j]
  · dsimp only [z]
    split_ifs <;> [exact le_rfl; exact hlu j; exact (minActivityAttainer_mem_Icc M hlu k).2 j]
  · rw [Matrix.mulVec, dotProduct, flippedMinActivity_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [z]; by_cases hj : j = i
    · subst hj; rcases lt_trichotomy (M k j) 0 with hneg | hzero | hpos <;>
        [simp [not_lt_of_gt hneg, hneg]; simp [hzero]; simp [hpos]]
    · rcases lt_trichotomy (M k j) 0 with hneg | hzero | hpos <;>
        [simp [hj, minActivityAttainer_apply, not_lt_of_gt hneg, hneg]; simp [hj, hzero];
         simp [hj, minActivityAttainer_apply, hpos]]

/-- Lower bound on `(M *ᵥ z) k` when `0 < M k i` and `z i = u i`. -/
theorem flippedMinActivity_le_mulVec_of_eq_upper {M : Matrix κ ι ℝ} {l u z : ι → ℝ}
    {i : ι} {k : κ} (hpos : 0 < M k i) (hz : z ∈ Set.Icc l u) (hzi : z i = u i) :
    flippedMinActivity M l u i k ≤ (M *ᵥ z) k :=
  flippedMinActivity_le_mulVec_of_eq M hz i k ⟨fun _ ↦ hzi, fun hn ↦ False.elim (lt_asymm hpos hn)⟩

/-- **Extreme-fixing minimum characterization (`0 < M k i`).** `flippedMinActivity M l u i k`
equals the minimum of `(M *ᵥ z) k` over `z ∈ Set.Icc l u` with `z i = u i`. -/
theorem isLeast_mulVec_eq_upper_flippedMinActivity {M : Matrix κ ι ℝ} {l u : ι → ℝ}
    (hlu : l ≤ u) {i : ι} {k : κ} (hpos : 0 < M k i) :
    IsLeast ((fun z ↦ (M *ᵥ z) k) '' {z ∈ Set.Icc l u | z i = u i})
      (flippedMinActivity M l u i k) := by
  obtain ⟨z, hz, hup, _, heq⟩ := exists_mem_Icc_eq_flippedMinActivity M hlu i k
  exact ⟨⟨z, ⟨hz, hup hpos⟩, heq⟩,
    fun y ⟨w, ⟨hw, hwi⟩, hy⟩ ↦ hy ▸ flippedMinActivity_le_mulVec_of_eq_upper hpos hw hwi⟩

/-- **Extreme-fixing infeasibility characterization (`0 < M k i`).** -/
theorem lt_flippedMinActivity_iff_not_exists_eq_upper {M : Matrix κ ι ℝ} {g : κ → ℝ}
    {l u : ι → ℝ} (hlu : l ≤ u) {i : ι} {k : κ} (hpos : 0 < M k i) :
    g k < flippedMinActivity M l u i k ↔
      ¬ ∃ z ∈ Set.Icc l u, z i = u i ∧ (M *ᵥ z) k ≤ g k := by
  refine ⟨fun h ⟨z, hz, hi, hg⟩ ↦
    not_lt_of_ge ((flippedMinActivity_le_mulVec_of_eq_upper hpos hz hi).trans hg) h, fun hno ↦ ?_⟩
  obtain ⟨z, hz, hup, _, heq⟩ := exists_mem_Icc_eq_flippedMinActivity M hlu i k
  by_contra hle; exact hno ⟨z, hz, hup hpos, heq ▸ not_lt.mp hle⟩

/-- Lower bound on `(M *ᵥ z) k` when `M k i < 0` and `z i = l i`. -/
theorem flippedMinActivity_le_mulVec_of_eq_lower {M : Matrix κ ι ℝ} {l u z : ι → ℝ}
    {i : ι} {k : κ} (hneg : M k i < 0) (hz : z ∈ Set.Icc l u) (hzi : z i = l i) :
    flippedMinActivity M l u i k ≤ (M *ᵥ z) k :=
  flippedMinActivity_le_mulVec_of_eq M hz i k ⟨fun hp ↦ False.elim (lt_asymm hp hneg), fun _ ↦ hzi⟩

/-- **Extreme-fixing minimum characterization (`M k i < 0`).** `flippedMinActivity M l u i k`
equals the minimum of `(M *ᵥ z) k` over `z ∈ Set.Icc l u` with `z i = l i`. -/
theorem isLeast_mulVec_eq_lower_flippedMinActivity {M : Matrix κ ι ℝ} {l u : ι → ℝ}
    (hlu : l ≤ u) {i : ι} {k : κ} (hneg : M k i < 0) :
    IsLeast ((fun z ↦ (M *ᵥ z) k) '' {z ∈ Set.Icc l u | z i = l i})
      (flippedMinActivity M l u i k) := by
  obtain ⟨z, hz, _, hlo, heq⟩ := exists_mem_Icc_eq_flippedMinActivity M hlu i k
  exact ⟨⟨z, ⟨hz, hlo hneg⟩, heq⟩,
    fun y ⟨w, ⟨hw, hwi⟩, hy⟩ ↦ hy ▸ flippedMinActivity_le_mulVec_of_eq_lower hneg hw hwi⟩

/-- **Extreme-fixing infeasibility characterization (`M k i < 0`).** -/
theorem lt_flippedMinActivity_iff_not_exists_eq_lower {M : Matrix κ ι ℝ} {g : κ → ℝ}
    {l u : ι → ℝ} (hlu : l ≤ u) {i : ι} {k : κ} (hneg : M k i < 0) :
    g k < flippedMinActivity M l u i k ↔
      ¬ ∃ z ∈ Set.Icc l u, z i = l i ∧ (M *ᵥ z) k ≤ g k := by
  refine ⟨fun h ⟨z, hz, hi, hg⟩ ↦
    not_lt_of_ge ((flippedMinActivity_le_mulVec_of_eq_lower hneg hz hi).trans hg) h, fun hno ↦ ?_⟩
  obtain ⟨z, hz, _, hlo, heq⟩ := exists_mem_Icc_eq_flippedMinActivity M hlu i k
  by_contra hle; exact hno ⟨z, hz, hlo hneg, heq ▸ not_lt.mp hle⟩

variable [Fintype κ]

/-- Number of constraint rows violated when flipping variable `i`. -/
noncomputable def flipViolatedCount (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ)
    (i : ι) : ℕ := (Finset.univ.filter (fun k ↦ g k < flippedMinActivity M l u i k)).card
lemma flipViolatedCount_def (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) :
    flipViolatedCount M g l u =
      fun i ↦ (Finset.univ.filter (fun k ↦ g k < flippedMinActivity M l u i k)).card := rfl
@[simp, grind =]
lemma flipViolatedCount_apply (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) (i : ι) :
    flipViolatedCount M g l u i =
      (Finset.univ.filter (fun k ↦ g k < flippedMinActivity M l u i k)).card := rfl

/-- Maximum flipped-activity constraint violation. -/
noncomputable def flipMaxViolation (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ)
    (i : ι) : ℝ := Finset.univ.fold max 0 (fun k ↦ flippedMinActivity M l u i k - g k)
lemma flipMaxViolation_def (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) :
    flipMaxViolation M g l u =
      fun i ↦ Finset.univ.fold max 0 (fun k ↦ flippedMinActivity M l u i k - g k) := rfl
@[simp, grind =]
lemma flipMaxViolation_apply (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) (i : ι) :
    flipMaxViolation M g l u i =
      Finset.univ.fold max 0 (fun k ↦ flippedMinActivity M l u i k - g k) := rfl

/-- `flipMaxViolation` is always nonnegative. -/
theorem flipMaxViolation_nonneg (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) (i : ι) :
    0 ≤ flipMaxViolation M g l u i :=
  (Finset.le_fold_max _).mpr (Or.inl le_rfl)

/-- Every row's flipped residual is at most `flipMaxViolation`. -/
theorem sub_le_flipMaxViolation (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) (i : ι) (k : κ) :
    flippedMinActivity M l u i k - g k ≤ flipMaxViolation M g l u i :=
  (Finset.le_fold_max _).mpr (Or.inr ⟨k, Finset.mem_univ k, le_rfl⟩)

/-- `flipViolatedCount M g l u i = 0` iff no constraint is violated by flipping `i`. -/
theorem flipViolatedCount_eq_zero_iff (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) (i : ι) :
    flipViolatedCount M g l u i = 0 ↔ ∀ k, flippedMinActivity M l u i k ≤ g k := by
  simp only [flipViolatedCount_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_univ, true_implies, not_lt]

/-- `flipMaxViolation M g l u i = 0` iff no constraint is violated by flipping `i`. -/
theorem flipMaxViolation_eq_zero_iff (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) (i : ι) :
    flipMaxViolation M g l u i = 0 ↔ ∀ k, flippedMinActivity M l u i k ≤ g k :=
  ⟨fun h k ↦ by linarith [sub_le_flipMaxViolation M g l u i k, h], fun h ↦
    le_antisymm ((Finset.fold_max_le _).mpr ⟨le_rfl, fun k _ ↦ sub_nonpos.mpr (h k)⟩)
      (flipMaxViolation_nonneg M g l u i)⟩

/-- Positive `flipMaxViolation` holds iff `flipViolatedCount` is positive. -/
theorem flipMaxViolation_pos_iff (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) (i : ι) :
    0 < flipMaxViolation M g l u i ↔ 0 < flipViolatedCount M g l u i := by
  simp only [lt_iff_le_and_ne, flipMaxViolation_nonneg, Nat.zero_le, true_and, ne_eq,
    eq_comm (a := (0 : ℝ)), eq_comm (a := (0 : ℕ)), flipMaxViolation_eq_zero_iff,
    flipViolatedCount_eq_zero_iff]

end FlippedActivity

/-! ### Concrete non-vacuity witnesses on `benchmarkMILP` -/

section BenchmarkWitnesses

private lemma bm_g : benchmarkMILP.g = ![5, 5, 2] := rfl
private lemma bm_A (k i : Fin 3) :
    benchmarkMILP.A k i = (![![2, 2, 1], ![-2, 1, 2], ![0, 0, 0]] : Fin 3 → Fin 3 → ℝ) k i := rfl
private lemma bm_B (k : Fin 3) (j : Fin 2) :
    benchmarkMILP.B k j = (![![-1, 0], ![0, 0], ![0, 1]] : Fin 3 → Fin 2 → ℝ) k j := rfl
private lemma bm_lInt (i : Fin 3) : benchmarkMILP.lInt i = 0 := by fin_cases i <;> rfl
private lemma bm_uInt : benchmarkMILP.uInt = ![1, 2, 4] := rfl
private lemma bm_lCont (j : Fin 2) : benchmarkMILP.lCont j = 0 := by fin_cases j <;> rfl
private lemma bm_uCont (j : Fin 2) : benchmarkMILP.uCont j = 3 := by fin_cases j <;> rfl

private lemma bm_minActivity (k : Fin 3) :
    minActivity benchmarkMILP.combinedMatrix benchmarkMILP.combinedLower
      benchmarkMILP.combinedUpper k = (![-3, -2, 0] : Fin 3 → ℝ) k := by
  fin_cases k <;>
    simp only [minActivity_apply, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_two,
      MixedIntegerLinearProgram.combinedMatrix_inl, MixedIntegerLinearProgram.combinedMatrix_inr,
      MixedIntegerLinearProgram.combinedLower_inl, MixedIntegerLinearProgram.combinedLower_inr,
      MixedIntegerLinearProgram.combinedUpper_inl, MixedIntegerLinearProgram.combinedUpper_inr,
      bm_A, bm_B, bm_lInt, bm_uInt, bm_lCont, bm_uCont, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;> norm_num

/-- On `benchmarkMILP`, continuous propagation tightens `Sum.inl 2` (`x₂`) from `4` to `7 / 2`. -/
theorem benchmarkMILP_tightenUpper_inl_two :
    tightenUpper benchmarkMILP.combinedMatrix benchmarkMILP.g
        benchmarkMILP.combinedLower benchmarkMILP.combinedUpper (Sum.inl 2) = 7 / 2 := by
  have hle : tightenUpper benchmarkMILP.combinedMatrix benchmarkMILP.g
      benchmarkMILP.combinedLower benchmarkMILP.combinedUpper (Sum.inl 2) ≤ 7 / 2 := by
    refine (tightenUpper_le_impliedUpperCand _ _ _ _ (k := (1 : Fin 3)) ?_).trans ?_
    · rw [MixedIntegerLinearProgram.combinedMatrix_inl, bm_A]; norm_num
    · rw [impliedUpperCand_apply, bm_g, bm_minActivity,
        MixedIntegerLinearProgram.combinedMatrix_inl, bm_A,
        MixedIntegerLinearProgram.combinedLower_inl, bm_lInt]; norm_num
  refine le_antisymm hle (le_tightenUpper_iff.mpr ⟨?_, fun k hk ↦ ?_⟩)
  · rw [MixedIntegerLinearProgram.combinedUpper_inl, bm_uInt]; norm_num
  · fin_cases k <;>
      first
      | (rw [MixedIntegerLinearProgram.combinedMatrix_inl, bm_A] at hk; norm_num at hk; done)
      | (rw [impliedUpperCand_apply, bm_g, bm_minActivity,
          MixedIntegerLinearProgram.combinedMatrix_inl, bm_A,
          MixedIntegerLinearProgram.combinedLower_inl, bm_lInt]; norm_num)

/-- Strict upper-bound tightening witness on `benchmarkMILP` (`Sum.inl 2`, `< 4`). -/
theorem benchmarkMILP_tightenUpper_inl_two_lt :
    tightenUpper benchmarkMILP.combinedMatrix benchmarkMILP.g
        benchmarkMILP.combinedLower benchmarkMILP.combinedUpper (Sum.inl 2) <
      benchmarkMILP.combinedUpper (Sum.inl 2) := by
  rw [benchmarkMILP_tightenUpper_inl_two, MixedIntegerLinearProgram.combinedUpper_inl, bm_uInt]
  norm_num

/-- On `benchmarkMILP`, integer-rounded propagation tightens `Sum.inl 2` (`x₂`) from `4` to `3`. -/
theorem benchmarkMILP_tightenIntUpper_inl_two :
    tightenIntUpper benchmarkMILP.combinedMatrix benchmarkMILP.g (Set.range Sum.inl)
        benchmarkMILP.combinedLower benchmarkMILP.combinedUpper (Sum.inl 2) = 3 := by
  classical
  rw [tightenIntUpper_apply]; split_ifs with h
  · rw [benchmarkMILP_tightenUpper_inl_two]
    norm_num [show ⌊(7 / 2 : ℝ)⌋ = 3 from Int.floor_eq_iff.mpr (by norm_num)]
  · exact False.elim (h (Set.mem_range_self 2))

/-- Strict integer-rounded upper-bound tightening witness on `benchmarkMILP` (`Sum.inl 2`). -/
theorem benchmarkMILP_tightenIntUpper_inl_two_lt :
    tightenIntUpper benchmarkMILP.combinedMatrix benchmarkMILP.g (Set.range Sum.inl)
        benchmarkMILP.combinedLower benchmarkMILP.combinedUpper (Sum.inl 2) <
      benchmarkMILP.combinedUpper (Sum.inl 2) := by
  rw [benchmarkMILP_tightenIntUpper_inl_two, MixedIntegerLinearProgram.combinedUpper_inl, bm_uInt]
  norm_num

/-- On `benchmarkMILP`, continuous propagation tightens `Sum.inr 1` (`y₁`) from `3` to `2`. -/
theorem benchmarkMILP_tightenUpper_inr_one :
    tightenUpper benchmarkMILP.combinedMatrix benchmarkMILP.g
        benchmarkMILP.combinedLower benchmarkMILP.combinedUpper (Sum.inr 1) = 2 := by
  have hle : tightenUpper benchmarkMILP.combinedMatrix benchmarkMILP.g
      benchmarkMILP.combinedLower benchmarkMILP.combinedUpper (Sum.inr 1) ≤ 2 := by
    refine (tightenUpper_le_impliedUpperCand _ _ _ _ (k := (2 : Fin 3)) ?_).trans ?_
    · rw [MixedIntegerLinearProgram.combinedMatrix_inr, bm_B]; norm_num
    · rw [impliedUpperCand_apply, bm_g, bm_minActivity,
        MixedIntegerLinearProgram.combinedMatrix_inr, bm_B,
        MixedIntegerLinearProgram.combinedLower_inr, bm_lCont]; norm_num
  refine le_antisymm hle (le_tightenUpper_iff.mpr ⟨?_, fun k hk ↦ ?_⟩)
  · rw [MixedIntegerLinearProgram.combinedUpper_inr, bm_uCont]; norm_num
  · fin_cases k <;>
      first
      | (rw [MixedIntegerLinearProgram.combinedMatrix_inr, bm_B] at hk; norm_num at hk; done)
      | (rw [impliedUpperCand_apply, bm_g, bm_minActivity,
          MixedIntegerLinearProgram.combinedMatrix_inr, bm_B,
          MixedIntegerLinearProgram.combinedLower_inr, bm_lCont]; norm_num)

/-- Strict upper-bound tightening witness on `benchmarkMILP` (`Sum.inr 1`, `< 3`). -/
theorem benchmarkMILP_tightenUpper_inr_one_lt :
    tightenUpper benchmarkMILP.combinedMatrix benchmarkMILP.g
        benchmarkMILP.combinedLower benchmarkMILP.combinedUpper (Sum.inr 1) <
      benchmarkMILP.combinedUpper (Sum.inr 1) := by
  rw [benchmarkMILP_tightenUpper_inr_one, MixedIntegerLinearProgram.combinedUpper_inr, bm_uCont]
  norm_num

/-- Variable `Sum.inl 0` (`x₀`) of `benchmarkMILP` satisfies `HasNegatedSigns`. -/
theorem benchmarkMILP_hasNegatedSigns_inl_zero :
    HasNegatedSigns benchmarkMILP.combinedMatrix (Sum.inl 0) := by
  refine hasNegatedSigns_iff.mpr ⟨⟨0, ?_⟩, ⟨1, ?_⟩⟩ <;>
    rw [MixedIntegerLinearProgram.combinedMatrix_inl, bm_A] <;> norm_num

/-- Variable `Sum.inl 1` (`x₁`) of `benchmarkMILP` does not satisfy `HasNegatedSigns`. -/
theorem benchmarkMILP_not_hasNegatedSigns_inl_one :
    ¬ HasNegatedSigns benchmarkMILP.combinedMatrix (Sum.inl 1) := by
  rw [hasNegatedSigns_iff]; rintro ⟨_, k, hk⟩
  fin_cases k <;> rw [MixedIntegerLinearProgram.combinedMatrix_inl, bm_A] at hk <;> norm_num at hk

/-- Concrete `benchmarkMILP` probing-cache conflict witness: aggregating one step of
`intBoundPropStep` over probe `0` (fixing `x₀` to `[0, 0]`) and probe `1` (restricting `x₁` to
`[2, 2]` and `x₂` to `[2, 4]`, the upper midpoint half of `[0, 4]`) yields `warmStartUpper <
warmStartLower` at `Sum.inl 0` and certifies joint mixed-integer infeasibility. -/
theorem benchmarkMILP_probingCache_conflict_witness :
    let lProbe : Fin 2 → Fin 3 ⊕ Fin 2 → ℝ :=
      ![benchmarkMILP.combinedLower, Sum.elim ![0, 2, 2] benchmarkMILP.lCont]
    let uProbe : Fin 2 → Fin 3 ⊕ Fin 2 → ℝ :=
      ![Sum.elim ![0, 2, 4] benchmarkMILP.uCont, benchmarkMILP.combinedUpper]
    warmStartUpper Finset.univ benchmarkMILP.combinedUpper
        (fun a ↦ ((intBoundPropStep benchmarkMILP.combinedMatrix benchmarkMILP.g
          (Set.range Sum.inl))^[1] (lProbe a, uProbe a)).2) (Sum.inl 0) <
      warmStartLower Finset.univ benchmarkMILP.combinedLower
        (fun a ↦ ((intBoundPropStep benchmarkMILP.combinedMatrix benchmarkMILP.g
          (Set.range Sum.inl))^[1] (lProbe a, uProbe a)).1) (Sum.inl 0) ∧
    ¬ ∃ z ∈ mixedIntPoints (Set.range Sum.inl) ∩
        Set.Icc benchmarkMILP.combinedLower benchmarkMILP.combinedUpper,
      benchmarkMILP.combinedMatrix *ᵥ z ≤ benchmarkMILP.g ∧
        ∀ a ∈ (Finset.univ : Finset (Fin 2)), z ∈ Set.Icc (lProbe a) (uProbe a) := by
  classical
  intro lProbe uProbe
  let step := fun a ↦ (intBoundPropStep benchmarkMILP.combinedMatrix benchmarkMILP.g
    (Set.range Sum.inl))^[1] (lProbe a, uProbe a)
  have hup : warmStartUpper Finset.univ benchmarkMILP.combinedUpper
      (fun a ↦ (step a).2) (Sum.inl 0) ≤ 0 :=
    (Finset.fold_min_le _).mpr (Or.inr ⟨0, Finset.mem_univ 0,
      (tightenIntUpper_le _ _ _ (lProbe 0) (uProbe 0) (Sum.inl 0)).trans (by simp [uProbe])⟩)
  have hact : minActivity benchmarkMILP.combinedMatrix (lProbe 1) (uProbe 1) 1 = 4 := by
    simp only [lProbe, uProbe, minActivity_apply, Fintype.sum_sum_type, Fin.sum_univ_three,
      Fin.sum_univ_two, MixedIntegerLinearProgram.combinedMatrix_inl,
      MixedIntegerLinearProgram.combinedMatrix_inr, MixedIntegerLinearProgram.combinedUpper_inl,
      MixedIntegerLinearProgram.combinedUpper_inr, bm_A, bm_B, bm_lCont, bm_uInt, bm_uCont,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Sum.elim_inl,
      Sum.elim_inr]; norm_num
  have hcand : (1 / 2 : ℝ) ≤ tightenLower benchmarkMILP.combinedMatrix benchmarkMILP.g
      (lProbe 1) (uProbe 1) (Sum.inl 0) := by
    refine le_trans ?_ (impliedLowerCand_le_tightenLower _ _ (lProbe 1) (uProbe 1) (k := 1) ?_)
    · rw [impliedLowerCand_apply, bm_g, hact, MixedIntegerLinearProgram.combinedMatrix_inl, bm_A]
      simp only [uProbe, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        MixedIntegerLinearProgram.combinedUpper_inl, bm_uInt]; norm_num
    · rw [MixedIntegerLinearProgram.combinedMatrix_inl, bm_A]; norm_num
  have hlo : 1 ≤ warmStartLower Finset.univ benchmarkMILP.combinedLower
      (fun a ↦ (step a).1) (Sum.inl 0) := by
    refine (Finset.le_fold_max _).mpr (Or.inr ⟨1, Finset.mem_univ 1, ?_⟩)
    simp only [step, Function.iterate_one, intBoundPropStep_apply, tightenIntLower_apply]
    split_ifs with hmem
    · exact_mod_cast Int.one_le_ceil_iff.mpr (by linarith [hcand])
    · exact False.elim (hmem (Set.mem_range_self 0))
  have hconf : warmStartUpper Finset.univ benchmarkMILP.combinedUpper
      (fun a ↦ (step a).2) (Sum.inl 0) <
    warmStartLower Finset.univ benchmarkMILP.combinedLower
      (fun a ↦ (step a).1) (Sum.inl 0) := by linarith
  exact ⟨hconf,
    not_exists_intFeasible_of_warmStartUpper_lt_warmStartLower (t := fun _ ↦ 1) ⟨Sum.inl 0, hconf⟩⟩

end BenchmarkWitnesses

end Optimization
