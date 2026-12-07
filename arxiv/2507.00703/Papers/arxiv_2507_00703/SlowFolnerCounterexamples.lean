module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongxuan Yang, "Variational principles for
   BS dimension under amenable group actions", arXiv:2507.00703,
   https://arxiv.org/abs/2507.00703v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2507_00703.ShiftSpace
public import Papers.arxiv_2507_00703.MeasureBS

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.UnitInterval

/-!
# Slow-Følner Counterexamples for Variational Principles and Katok Packing Dimension

Constructs concrete dynamical systems on `ShiftSeq Bool` with Følner sequences of logarithmic
block length (`¬ (|F n| / log n → ∞)`), proving under standard Lean axioms that the unrepaired
statements documented in `README.md#formalization-notes` (`arXiv:2507.00703v2`) fail
without the superlogarithmic Følner growth hypothesis:

- `exists_compact_slowFolner_counterexample_billing1_and_m1`: joint compact counterexample to
  `Theorem \ref{billing-1}(1)`, `Theorem \ref{thm3.5}`, and `Theorem \ref{main thm1}` (`=\ref{m1}`).
- `exists_slowFolner_counterexample_prop213`: counterexample to `Proposition \ref{prop 2.13}` using
  an independent 1-bit-per-block Bernoulli product measure.
-/

public section

open Dynamics ENNReal Filter MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2507_00703

open scoped NNReal Pointwise symmDiff Papers.arxiv_2507_00703

section SlowFolnerBlocks

private lemma orbitPotentialSum_one {G X : Type*} [TopologicalSpace X] [Monoid G] [MulAction G X]
    (F : Finset G) (x : X) : orbitPotentialSum F (1 : C(X, ℝ)) x = (F.card : ℝ) := by
  rw [orbitPotentialSum_apply]; simp

private lemma iInf_nnreal_eq_zero_of_forall_pos {P : ℝ≥0 → Prop} (hP : ∀ r : ℝ≥0, 0 < r → P r) :
    (⨅ (r : ℝ≥0) (_ : P r), (r : ℝ≥0∞)) = 0 :=
  nonpos_iff_eq_zero.mp (le_of_forall_gt_imp_ge_of_dense fun η hη ↦ by
    rcases eq_or_ne η ⊤ with rfl | htop
    · exact le_top
    lift η to ℝ≥0 using htop; exact iInf₂_le η (hP η (by exact_mod_cast hη)))

private lemma le_of_altBSDim_cover {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MulAction (Multiplicative ℤ) X] [ContinuousConstSMul (Multiplicative ℤ) X]
    (F : ℕ → Finset (Multiplicative ℤ)) (H : Set X) (ε : ℝ) (hε : 0 < ε) (b : ℝ) (hb : 0 < b)
    (c : ℝ) (hc : 0 < c)
    (hcov : ∀ s : ℝ≥0, (s : ℝ) < b →
      ENNReal.ofReal c ≤ altBSPremeasure F (1 : C(X, ℝ)) H (s : ℝ) 0 ε) :
    ENNReal.ofReal b ≤ bsDim F (1 : C(X, ℝ)) H := by
  rw [bsDim_eq_altBSDim F (fun _ ↦ zero_lt_one) H, altBSDim_def]
  refine le_trans ?_ (le_iSup₂ (f := fun e (_ : 0 < e) ↦ altBSScaleDim F 1 H e) ε hε)
  rw [altBSScaleDim_def]; refine le_iInf₂ fun s hs0 ↦ ?_; by_contra! hlt
  have hs_lt : (s : ℝ) < b := (ENNReal.ofReal_lt_ofReal_iff hb).mp (ENNReal.ofReal_coe_nnreal ▸ hlt)
  rw [altBSMeasure_def] at hs0
  exact (ENNReal.ofReal_pos.mpr hc |>.trans_le
    ((hcov s hs_lt).trans (le_iSup (fun N ↦ altBSPremeasure F 1 H (s : ℝ) N ε) 0))).ne' hs0

private def blockStart (T : ℕ → ℕ) : ℕ → ℕ | 0 => 0 | m + 1 => blockStart T m + T m
private lemma strictMono_blockStart {T : ℕ → ℕ} (hT : ∀ m, 0 < T m) : StrictMono (blockStart T) :=
  strictMono_nat_of_lt_succ fun m ↦ by change blockStart T m < blockStart T m + T m; linarith [hT m]
private noncomputable def blockLevel (T : ℕ → ℕ) (hT : ∀ m, 0 < T m) (n : ℕ) : ℕ :=
  Nat.find (⟨n + 1, (Nat.lt_succ_self n).trans_le
    ((strictMono_blockStart hT).id_le (n + 1))⟩ : ∃ k, n < blockStart T k) - 1
private lemma blockStart_level_bounds {T : ℕ → ℕ} (hT : ∀ m, 0 < T m) (n : ℕ) :
    blockStart T (blockLevel T hT n) ≤ n ∧ n < blockStart T (blockLevel T hT n + 1) := by
  let h : ∃ k, n < blockStart T k :=
    ⟨n + 1, (Nat.lt_succ_self n).trans_le ((strictMono_blockStart hT).id_le (n + 1))⟩
  have hspec := Nat.find_spec h
  have hpos : 0 < Nat.find h := by
    by_contra h0; simp [Nat.eq_zero_of_not_pos h0, blockStart] at hspec
  change blockStart T (Nat.find h - 1) ≤ n ∧ n < blockStart T (Nat.find h - 1 + 1)
  rw [Nat.sub_add_cancel hpos]; exact ⟨not_lt.mp (Nat.find_min h (by omega)), hspec⟩
private lemma blockLevel_eq_of_mem_Ico {T : ℕ → ℕ} (hT : ∀ m, 0 < T m) {m n : ℕ}
    (hn : n ∈ Finset.Ico (blockStart T m) (blockStart T (m + 1))) : blockLevel T hT n = m := by
  rw [Finset.mem_Ico] at hn; have hb := blockStart_level_bounds hT n; by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt <;> linarith [(strictMono_blockStart hT).monotone ‹_›]
private lemma blockLevel_mono {T : ℕ → ℕ} (hT : ∀ m, 0 < T m) : Monotone (blockLevel T hT) :=
  fun _ _ hmn ↦ Nat.lt_succ_iff.mp ((strictMono_blockStart hT).lt_iff_lt.mp
    ((blockStart_level_bounds hT _).1.trans_lt (hmn.trans_lt (blockStart_level_bounds hT _).2)))
private lemma tendsto_blockLevel {T : ℕ → ℕ} (hT : ∀ m, 0 < T m) :
    Tendsto (blockLevel T hT) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨blockStart T b, fun n hn ↦ Nat.lt_succ_iff.mp
    ((strictMono_blockStart hT).lt_iff_lt.mp (hn.trans_lt (blockStart_level_bounds hT n).2))⟩

private noncomputable def spacedGap (L : ℕ → ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => spacedGap L n + (L n : ℤ) + 4 * (n : ℤ) + 20
private lemma spacedGap_step_le (L : ℕ → ℕ) {a b : ℕ} (hab : a < b) :
    spacedGap L a + (L a : ℤ) + 4 * (b - 1 : ℕ) + 20 ≤ spacedGap L b := by
  induction b with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
    · dsimp only [spacedGap]; omega
    · have := ih hlt; dsimp only [spacedGap]; omega
private lemma spacedGap_sep (L : ℕ → ℕ) {n k : ℕ} (hne : k ≠ n) {a b : ℤ}
    (ha : a ∈ Finset.Ico (spacedGap L n) (spacedGap L n + (L n : ℤ)))
    (hb : b ∈ Finset.Ico (spacedGap L k) (spacedGap L k + (L k : ℤ))) :
    2 * (n : ℤ) + 16 ≤ |a - b| := by
  rw [Finset.mem_Ico] at ha hb
  rcases lt_or_gt_of_ne hne with hkn | hnk
  · have := spacedGap_step_le L hkn; rw [abs_of_nonneg (by omega)]; omega
  · have := spacedGap_step_le L hnk; rw [abs_of_neg (by omega)]; omega
private lemma strictMono_spacedGap (L : ℕ → ℕ) : StrictMono (spacedGap L) :=
  strictMono_nat_of_lt_succ fun n ↦ by dsimp only [spacedGap]; omega

private lemma exists_two_div_pow_lt {ε : ℝ} (hε : 0 < ε) : ∃ R : ℕ, 2 / (2 : ℝ) ^ R < ε := by
  obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  rw [one_div, inv_pow] at hR
  exact ⟨R, by linarith [mul_lt_mul_of_pos_left hR two_pos,
    show 2 / (2 : ℝ) ^ R = 2 * ((2 : ℝ) ^ R)⁻¹ by ring]⟩

end SlowFolnerBlocks

section SlowFolnerBillingAndM1

private def slowCount (m : ℕ) : ℕ := (m + 4) * 2 ^ (m + 2)
private lemma slowCount_pos (m : ℕ) : 0 < slowCount m := by dsimp only [slowCount]; positivity
private def slowStart : ℕ → ℕ := blockStart slowCount
private noncomputable def slowLevel : ℕ → ℕ := blockLevel slowCount slowCount_pos
private noncomputable def slowLen (n : ℕ) : ℕ := slowLevel n + 2
private noncomputable def slowGap : ℕ → ℤ := spacedGap slowLen
private noncomputable def slowIco (n : ℕ) : Finset ℤ :=
  Finset.Ico (slowGap n) (slowGap n + (slowLen n : ℤ))
private noncomputable def slowFolner (n : ℕ) : Finset (Multiplicative ℤ) :=
  (slowIco n).image Multiplicative.ofAdd

private lemma card_slowFolner (n : ℕ) : (slowFolner n).card = slowLen n := by
  rw [slowFolner, Finset.card_image_of_injective _ Multiplicative.ofAdd.injective, slowIco,
    Int.card_Ico]; omega

private lemma isFolnerSeq_slowFolner : IsFolnerSeq slowFolner :=
  isFolnerSeq_interval slowGap slowLen (fun n ↦ by dsimp only [slowLen]; omega)
    ((tendsto_add_atTop_nat 2).comp (tendsto_blockLevel slowCount_pos))

private def zeroShift : ShiftSeq Bool := ⟨fun _ ↦ false⟩

private def slowSet : Set (ShiftSeq Bool) :=
  {x : ShiftSeq Bool | (∀ j : ℤ, (∀ n : ℕ, j ∉ slowIco n) → x.val j = false) ∧
    ∀ m : ℕ, slowCount m - 2 ^ (m + 2) ≤ ((Finset.Ico (slowStart m) (slowStart (m + 1))).filter
      (fun n ↦ ∀ j ∈ slowIco n, x.val j = false)).card}

private lemma zeroShift_mem_slowSet : zeroShift ∈ slowSet := by
  refine ⟨fun _ _ ↦ rfl, fun m ↦ ?_⟩
  rw [Finset.filter_true_of_mem (fun _ _ _ _ ↦ rfl), Nat.card_Ico,
    show slowStart (m + 1) - slowStart m = slowCount m by dsimp only [slowStart, blockStart]; omega]
  exact Nat.sub_le _ _

private lemma isClosed_slowSet : IsClosed slowSet := by
  have h1 : IsClosed {x : ShiftSeq Bool | ∀ j : ℤ, (∀ n : ℕ, j ∉ slowIco n) → x.val j = false} := by
    rw [show {x : ShiftSeq Bool | ∀ j : ℤ, (∀ n : ℕ, j ∉ slowIco n) → x.val j = false} =
        ⋂ (j : ℤ) (_ : ∀ n : ℕ, j ∉ slowIco n), {x : ShiftSeq Bool | x.val j = false} by ext; simp]
    exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ isClosed_shiftSeq_coord_eq j false
  have h2 : ∀ m : ℕ, IsOpen {x : ShiftSeq Bool |
      ((Finset.Ico (slowStart m) (slowStart (m + 1))).filter
        (fun n ↦ ∀ j ∈ slowIco n, x.val j = false)).card < slowCount m - 2 ^ (m + 2)} := fun m ↦ by
    rw [isOpen_iff_mem_nhds]; intro x hx
    refine ((eventually_all_finset ((Finset.Ico (slowStart m) (slowStart (m + 1))).biUnion
        slowIco)).mpr fun j _ ↦ ((continuous_apply j).comp
      (shiftSeqHomeomorph Bool).continuous).continuousAt.preimage_mem_nhds
      ((isOpen_discrete {b : Bool | b = x.val j}).mem_nhds
        (show ((fun p : ℤ → Bool ↦ p j) ∘ shiftSeqHomeomorph Bool) x = x.val j by
          simp))).mono fun y hy ↦ ?_
    have hfeq : (Finset.Ico (slowStart m) (slowStart (m + 1))).filter
        (fun n ↦ ∀ j ∈ slowIco n, y.val j = false) =
        (Finset.Ico (slowStart m) (slowStart (m + 1))).filter
          (fun n ↦ ∀ j ∈ slowIco n, x.val j = false) :=
      Finset.filter_congr fun n hn ↦ forall₂_congr fun j hj ↦ by
        have hval : y.val j = x.val j := by simpa using hy j (Finset.mem_biUnion.mpr ⟨n, hn, hj⟩)
        exact eq_iff_eq_cancel_right.mpr (by rw [hval])
    change ((Finset.Ico (slowStart m) (slowStart (m + 1))).filter _).card < _; rwa [hfeq]
  rw [show slowSet = {x : ShiftSeq Bool | ∀ j : ℤ, (∀ n : ℕ, j ∉ slowIco n) → x.val j = false} ∩
      ⋂ m : ℕ, {x : ShiftSeq Bool | ((Finset.Ico (slowStart m) (slowStart (m + 1))).filter
        (fun n ↦ ∀ j ∈ slowIco n, x.val j = false)).card < slowCount m - 2 ^ (m + 2)}ᶜ by
    ext; simp [slowSet]]
  exact h1.inter (isClosed_iInter fun m ↦ (h2 m).isClosed_compl)

private lemma mem_bowenBall_zeroShift_of_zero_block {x : ShiftSeq Bool} (hx : x ∈ slowSet)
    {R n : ℕ} (hRn : R ≤ n) {ε : ℝ} (hRε : 2 / (2 : ℝ) ^ R < ε)
    (hblock : ∀ j ∈ slowIco n, x.val j = false) :
    x ∈ actionBowenBall (slowFolner n : Set (Multiplicative ℤ)) zeroShift ε :=
  mem_actionBowenBall_iff.mpr fun _ hg ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hg) with ⟨a, ha, rfl⟩
    refine (dist_shiftSeq_bool_le_of_eq_on_Icc R fun r hr ↦ ?_).trans_lt hRε
    simp only [shiftSeq_smul_val, toAdd_ofAdd, zeroShift]
    by_cases hmem : r + a ∈ slowIco n
    · exact hblock (r + a) hmem
    · refine hx.1 (r + a) fun k hk ↦ ?_
      have := spacedGap_sep slowLen (fun h : k = n ↦ by subst h; exact hmem hk) ha hk
      have : |a - (r + a)| ≤ (R : ℤ) := by
        rw [show a - (r + a) = -r by ring, abs_neg, abs_le]; omega
      omega

private lemma lowerLocalMeasureBS_dirac_zeroShift_eq_zero {x : ShiftSeq Bool} (hx : x ∈ slowSet) :
    lowerLocalMeasureBS slowFolner (1 : C(ShiftSeq Bool, ℝ)) (Measure.dirac zeroShift) x = 0 := by
  rw [lowerLocalMeasureBS_def, ENNReal.iSup_eq_zero]; intro ε; rw [ENNReal.iSup_eq_zero]; intro hε
  obtain ⟨R, hRε⟩ := exists_two_div_pow_lt hε; rw [lowerLocalMeasureBSAtScale_def]
  refine nonpos_iff_eq_zero.mp (Filter.liminf_le_of_frequently_le' (Filter.frequently_atTop.mpr
    fun N ↦ ?_))
  let m := max N R
  have hpos : 0 < ((Finset.Ico (slowStart m) (slowStart (m + 1))).filter
      (fun n ↦ ∀ j ∈ slowIco n, x.val j = false)).card := by
    have hle := hx.2 m; dsimp only [slowCount] at hle
    have : 2 ^ (m + 2) < (m + 4) * 2 ^ (m + 2) := lt_mul_of_one_lt_left (by positivity) (by omega)
    omega
  obtain ⟨n, hn⟩ := Finset.card_pos.mp hpos; rw [Finset.mem_filter, Finset.mem_Ico] at hn
  have hm_le : m ≤ n := ((strictMono_blockStart slowCount_pos).id_le m).trans hn.1.1
  refine ⟨n, (le_max_left N R).trans hm_le, le_of_eq ?_⟩
  have hxz := mem_bowenBall_zeroShift_of_zero_block hx ((le_max_right N R).trans hm_le) hRε hn.2
  have hzx : zeroShift ∈ actionBowenBall (slowFolner n : Set (Multiplicative ℤ)) x ε :=
    mem_actionBowenBall_iff.mpr fun g hg ↦ by
      rw [dist_comm]; exact mem_actionBowenBall_iff.mp hxz g hg
  rw [localMeasureBSRatio_def, Measure.dirac_apply' _
    (isOpen_actionBowenBall (slowFolner n).finite_toSet x ε).measurableSet,
    Set.indicator_of_mem hzx, Pi.one_apply, ENNReal.log_one, neg_zero, EReal.toENNReal_zero,
    ENNReal.zero_div]

private lemma katokBSDim_slowFolner_eq_zero (μ : Measure (ShiftSeq Bool))
    [IsProbabilityMeasure μ] (hμH : μ slowSet = 1) :
    katokBSDim slowFolner (1 : C(ShiftSeq Bool, ℝ)) μ = 0 := by
  rw [katokBSDim_def, ENNReal.iSup_eq_zero]; intro ε; rw [ENNReal.iSup_eq_zero]; intro hε
  rw [katokBSScaleDim_def, ENNReal.iSup_eq_zero]; intro δ; rw [ENNReal.iSup_eq_zero]; intro hδ
  rw [katokBSScaleThreshold_def]; refine iInf_nnreal_eq_zero_of_forall_pos fun r hr ↦ ?_
  have hr_pos : 0 < (r : ℝ) := by exact_mod_cast hr
  rw [katokBSMeasure_def, ENNReal.iSup_eq_zero]; intro N
  obtain ⟨R, hRε⟩ := exists_two_div_pow_lt hε; obtain ⟨M₁, hM₁⟩ := exists_nat_gt (1 / δ)
  refine nonpos_iff_eq_zero.mp (le_of_forall_gt_imp_ge_of_dense fun η hη ↦ ?_)
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp
    (((tendsto_ofReal_exp_neg_mul_add hr_pos 2).eventually (gt_mem_nhds hη)).mono fun _ h ↦ h.le)
  let m := max (max N R) (max M₁ M₂); let Bm := Finset.Ico (slowStart m) (slowStart (m + 1))
  let Bball : ℕ → Set (ShiftSeq Bool) := fun n ↦
    actionBowenBall (slowFolner n : Set (Multiplicative ℤ)) zeroShift ε
  have hmeas : ∀ n, MeasurableSet (Bball n) := fun n ↦
    (isOpen_actionBowenBall (slowFolner n).finite_toSet zeroShift ε).measurableSet
  have hsum_ge : ((slowCount m - 2 ^ (m + 2) : ℕ) : ℝ≥0∞) ≤ ∑ n ∈ Bm, μ (Bball n) := by
    have hlint : ∑ n ∈ Bm, μ (Bball n) =
        ∫⁻ x, (∑ n ∈ Bm, (Bball n).indicator (1 : ShiftSeq Bool → ℝ≥0∞) x) ∂μ := by
      symm; induction Bm using Finset.cons_induction with
      | empty => simp
      | cons a s _ ih =>
        simp only [Finset.sum_cons]
        rw [lintegral_add_left (measurable_one.indicator (hmeas a)),
          lintegral_indicator_one (hmeas a), ih]
    rw [hlint]; refine ((by rw [setLIntegral_const, hμH, mul_one] :
      ((slowCount m - 2 ^ (m + 2) : ℕ) : ℝ≥0∞) =
      ∫⁻ _ in slowSet, ((slowCount m - 2 ^ (m + 2) : ℕ) : ℝ≥0∞) ∂μ).trans_le
      (setLIntegral_mono (Finset.measurable_sum Bm fun n _ ↦ measurable_one.indicator (hmeas n))
        fun x hx ↦ ?_)).trans (lintegral_mono' Measure.restrict_le_self le_rfl)
    let p : ℕ → Prop := fun n ↦ ∀ j ∈ slowIco n, x.val j = false
    let Zx := Bm.filter p
    refine ((by exact_mod_cast hx.2 m : _ ≤ (Zx.card : ℝ≥0∞)).trans_eq ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset p Bm) fun _ _ _ ↦ bot_le)
    rw [show (Zx.card : ℝ≥0∞) = ∑ _n ∈ Zx, (1 : ℝ≥0∞) by simp]
    exact Finset.sum_congr rfl fun n hn ↦ (Set.indicator_of_mem
      (mem_bowenBall_zeroShift_of_zero_block hx (((le_max_right N R).trans (le_max_left _ _)).trans
        (((strictMono_blockStart slowCount_pos).id_le m).trans
          (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1))
      hRε (Finset.mem_filter.mp hn).2) (1 : ShiftSeq Bool → ℝ≥0∞)).symm
  have hex_n : ∃ n ∈ Bm, ENNReal.ofReal (1 - δ) < μ (Bball n) := by
    by_contra! hall
    have hcard_Bm : Bm.card = slowCount m := by
      dsimp only [Bm, slowStart, blockStart]; rw [Nat.card_Ico]; omega
    have hsum_le : ∑ n ∈ Bm, μ (Bball n) ≤ (slowCount m : ℝ≥0∞) * ENNReal.ofReal (1 - δ) :=
      (Finset.sum_le_sum hall).trans_eq (by rw [Finset.sum_const, hcard_Bm, nsmul_eq_mul])
    have hsub_eq : slowCount m - 2 ^ (m + 2) = (m + 3) * 2 ^ (m + 2) := by
      dsimp only [slowCount]; have : (m + 4) * 2 ^ (m + 2) = (m + 3) * 2 ^ (m + 2) + 2 ^ (m + 2) :=
        by ring
      omega
    have hlt_real : (slowCount m : ℝ) * (1 - δ) < ((slowCount m - 2 ^ (m + 2) : ℕ) : ℝ) := by
      have hm1 : (M₁ : ℝ) ≤ m := by
        exact_mod_cast (le_max_left M₁ M₂).trans (le_max_right (max N R) _)
      have hmul : 1 < ((m : ℝ) + 4) * δ := by
        have h2 := mul_lt_mul_of_pos_right (by linarith : 1 / δ < (m : ℝ) + 4) hδ.1
        rwa [div_mul_cancel₀ 1 hδ.1.ne'] at h2
      rw [hsub_eq]; dsimp only [slowCount]; push_cast
      have hpow2 : (0 : ℝ) < 2 ^ (m + 2) := by positivity
      nlinarith
    have hlt_enn : (slowCount m : ℝ≥0∞) * ENNReal.ofReal (1 - δ) <
        ((slowCount m - 2 ^ (m + 2) : ℕ) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast (slowCount m),
        ← ENNReal.ofReal_natCast (slowCount m - 2 ^ (m + 2)),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by rw [hsub_eq]; positivity)).mpr hlt_real
    exact not_lt_of_ge (hsum_ge.trans hsum_le) hlt_enn
  obtain ⟨n₀, hn₀Bm, hn₀cov⟩ := hex_n
  let u : ℕ → Option (ShiftSeq Bool × ℕ) := fun k ↦ if k = 0 then some (zeroShift, n₀) else none
  have huN : ∀ i p, u i = some p → N ≤ p.2 := fun i p hi ↦ by
    dsimp only [u] at hi; split_ifs at hi with hk; cases hi
    exact ((le_max_left N R).trans (le_max_left _ _)).trans
      (((strictMono_blockStart slowCount_pos).id_le m).trans (Finset.mem_Ico.mp hn₀Bm).1)
  have hucov : ENNReal.ofReal (1 - δ) <
      μ (⋃ i, ⋃ p ∈ u i, actionBowenBall (slowFolner p.2 : Set (Multiplicative ℤ)) p.1 ε) :=
    hn₀cov.trans_le (measure_mono fun _ hy ↦ mem_iUnion.mpr ⟨0, by dsimp only [u]; simpa [Bball]⟩)
  rw [katokBSPremeasure_def]; refine (iInf_le_of_le u (iInf₂_le huN hucov)).trans ?_
  rw [tsum_eq_single 0 (fun k hk ↦ by dsimp only [u]; simp [hk])]
  dsimp only [u]; simp only [↓reduceIte, orbitPotentialSum_one, card_slowFolner]
  rw [show slowLen n₀ = m + 2 by
    dsimp only [slowLen, slowLevel]; rw [blockLevel_eq_of_mem_Ico slowCount_pos hn₀Bm]]
  push_cast; exact hM₂ m ((le_max_right M₁ M₂).trans (le_max_right _ _))

private lemma log_two_le_bsDim_slowSet :
    ENNReal.ofReal (Real.log 2) ≤ bsDim slowFolner (1 : C(ShiftSeq Bool, ℝ)) slowSet := by
  refine le_of_altBSDim_cover slowFolner slowSet (1 / 2) (by norm_num) (Real.log 2)
    (Real.log_pos one_lt_two) (1 / 4) (by norm_num) fun s hs_lt ↦ ?_
  rw [altBSPremeasure_def]; refine le_iInf fun u ↦ le_iInf fun _ ↦ le_iInf fun hcov ↦ ?_
  by_contra! hcost; classical
  let term : ℕ → ℝ≥0∞ := fun i ↦ match u i with
    | none => 0
    | some p => ENNReal.ofReal (Real.exp (-(s : ℝ) * orbitPotentialSum (slowFolner p.2) 1 p.1))
  have hcost' : ∑' i : ℕ, term i < ENNReal.ofReal (1 / 4) :=
    (tsum_congr fun i ↦ by cases h : u i <;> simp [term, h]).trans_lt hcost
  have hex_Sm : ∀ m : ℕ, ∃ Sm : Finset ℕ,
      (∀ i, (∃ p, u i = some p ∧ p.2 ∈ Finset.Ico (slowStart m) (slowStart (m + 1))) ↔ i ∈ Sm) ∧
        Sm.card < 2 ^ (m + 2) := fun m ↦ by
    let P : Set ℕ := {i | ∃ p, u i = some p ∧ p.2 ∈ Finset.Ico (slowStart m) (slowStart (m + 1))}
    let cm : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(s : ℝ) * ((m : ℝ) + 2)))
    have hcm_le : ∀ i ∈ P, cm ≤ term i := by
      rintro i ⟨p, hpi, hpBm⟩
      have hlen : slowLen p.2 = m + 2 := by
        dsimp only [slowLen, slowLevel]; rw [blockLevel_eq_of_mem_Ico slowCount_pos hpBm]
      have hteq : term i =
          ENNReal.ofReal (Real.exp (-(s : ℝ) * orbitPotentialSum (slowFolner p.2) 1 p.1)) := by
        dsimp only [term]; rw [hpi]
      rw [hteq, orbitPotentialSum_one, card_slowFolner, hlen]; push_cast; exact le_rfl
    have hfin : P.Finite := by
      by_contra hinf
      obtain ⟨F, hFP, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf
        (Nat.ceil (1 / Real.exp (-(s : ℝ) * ((m : ℝ) + 2))) + 1)
      have hsum_F : (F.card : ℝ≥0∞) * cm ≤ ∑' i : ℕ, term i :=
        (by rw [Finset.sum_const, nsmul_eq_mul] : _ = ∑ _i ∈ F, cm).trans_le
          ((Finset.sum_le_sum fun i hi ↦ hcm_le i (hFP hi)).trans (sum_le_tsum F))
      have hgt1 : ENNReal.ofReal (1 / 4) < (F.card : ℝ≥0∞) * cm := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hFcard]
        have hexp_pos : 0 < Real.exp (-(s : ℝ) * ((m : ℝ) + 2)) := Real.exp_pos _
        have hmul := mul_le_mul_of_nonneg_right
          (Nat.le_ceil (1 / Real.exp (-(s : ℝ) * ((m : ℝ) + 2)))) hexp_pos.le
        rw [div_mul_cancel₀ 1 hexp_pos.ne'] at hmul
        refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_; push_cast; nlinarith
      exact not_lt_of_ge hsum_F (hcost'.trans hgt1)
    let Sm := hfin.toFinset; refine ⟨Sm, fun i ↦ hfin.mem_toFinset.symm, ?_⟩
    have hsum_Sm : (Sm.card : ℝ≥0∞) * cm < ENNReal.ofReal (1 / 4) :=
      ((by rw [Finset.sum_const, nsmul_eq_mul] : _ = ∑ _i ∈ Sm, cm).trans_le
        ((Finset.sum_le_sum fun i hi ↦ hcm_le i (hfin.mem_toFinset.mp hi)).trans
          (sum_le_tsum Sm))).trans_lt hcost'
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hsum_Sm
    have hreal := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hsum_Sm
    rw [neg_mul, Real.exp_neg] at hreal
    have hexp_pos : 0 < Real.exp ((s : ℝ) * ((m : ℝ) + 2)) := Real.exp_pos _
    have h1 : (Sm.card : ℝ) < (1 / 4) * Real.exp ((s : ℝ) * ((m : ℝ) + 2)) := by
      have := mul_lt_mul_of_pos_right hreal hexp_pos
      rwa [mul_assoc, inv_mul_cancel₀ hexp_pos.ne', mul_one] at this
    have h2 : Real.exp ((s : ℝ) * ((m : ℝ) + 2)) ≤ 2 ^ (m + 2) := by
      refine (Real.exp_le_exp.mpr ?_).trans_eq (Real.exp_log (by positivity))
      rw [Real.log_pow]; push_cast; nlinarith [show (0 : ℝ) ≤ (m : ℝ) + 2 by positivity]
    exact_mod_cast (by nlinarith [pow_pos (zero_lt_two' ℝ) (m + 2)] : (Sm.card : ℝ) < 2 ^ (m + 2))
  choose Sm hSm_iff hSm_card using hex_Sm
  let hit : ℕ → Bool := fun n ↦ decide (∃ i ∈ Sm (slowLevel n), ∃ p, u i = some p ∧ p.2 = n)
  have hex_word : ∀ n : ℕ, ∃ w : Fin (slowLen n) → Bool,
      ∀ i ∈ Sm (slowLevel n), ∀ p, u i = some p → p.2 = n →
        ∃ k : Fin (slowLen n), w k ≠ p.1.val (slowGap n + (k.1 : ℤ)) := fun n ↦ by
    let wordOf : ℕ → (Fin (slowLen n) → Bool) := fun i k ↦
      match u i with | none => false | some p => p.1.val (slowGap n + (k.1 : ℤ))
    obtain ⟨w, hwW⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := (Sm (slowLevel n)).image wordOf)
      (t := (Finset.univ : Finset (Fin (slowLen n) → Bool)))
      (by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          exact Finset.card_image_le.trans_lt (hSm_card (slowLevel n)))
    refine ⟨w, fun i hi p hup _ ↦ ?_⟩
    obtain ⟨k, hk⟩ := Function.ne_iff.mp
      (fun heq : w = wordOf i ↦ hwW.2 (heq ▸ Finset.mem_image_of_mem wordOf hi))
    exact ⟨k, by dsimp only [wordOf] at hk; rwa [hup] at hk⟩
  choose word hword using hex_word
  let x : ShiftSeq Bool := ⟨fun j ↦
    if h : ∃ n : ℕ, j ∈ slowIco n then
      if hit h.choose then word h.choose ⟨(j - slowGap h.choose).toNat, by
        have := Finset.mem_Ico.mp h.choose_spec; omega⟩
      else false
    else false⟩
  have hx_block : ∀ n : ℕ, ∀ k : Fin (slowLen n),
      x.val (slowGap n + (k.1 : ℤ)) = if hit n then word n k else false := fun n k ↦ by
    have hmem_n : slowGap n + (k.1 : ℤ) ∈ slowIco n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hex_j : ∃ n' : ℕ, slowGap n + (k.1 : ℤ) ∈ slowIco n' := ⟨n, hmem_n⟩
    have hch : hex_j.choose = n := by
      by_contra hne
      have := spacedGap_sep slowLen hne hmem_n hex_j.choose_spec; rw [sub_self, abs_zero] at this
      omega
    dsimp only [x]; rw [dite_eq_left hex_j]
    have hgen : ∀ (m : ℕ) (hm : slowGap n + (k.1 : ℤ) ∈ slowIco m), m = n →
        (if hit m then word m ⟨(slowGap n + (k.1 : ℤ) - slowGap m).toNat, by
          have := Finset.mem_Ico.mp hm; omega⟩ else false) =
          (if hit n then word n k else false) := by
      rintro m hm rfl; by_cases hh : hit m
      · simp only [hh, ↓reduceIte]; congr 1; ext; dsimp only; omega
      · simp [hh]
    exact hgen hex_j.choose hex_j.choose_spec hch
  have hxH : x ∈ slowSet := by
    refine ⟨fun j hj ↦ by dsimp only [x]; exact dite_eq_right fun ⟨n, hn⟩ ↦ hj n hn, fun m ↦ ?_⟩
    let Bm := Finset.Ico (slowStart m) (slowStart (m + 1))
    let Am := (Sm m).image fun i ↦ match u i with | none => 0 | some p => p.2
    have hsub : Bm \ Am ⊆ Bm.filter (fun n ↦ ∀ j ∈ slowIco n, x.val j = false) := fun n hn ↦ by
      rw [Finset.mem_sdiff] at hn; refine Finset.mem_filter.mpr ⟨hn.1, fun j hj ↦ ?_⟩
      have hnhit : hit n = false := Bool.eq_false_iff.mpr fun htrue ↦ by
        rcases of_decide_eq_true htrue with ⟨i, hiSm, p, hup, hpn⟩
        have hlv : slowLevel n = m := blockLevel_eq_of_mem_Ico slowCount_pos hn.1
        change i ∈ Sm (slowLevel n) at hiSm; rw [hlv] at hiSm
        exact hn.2 (Finset.mem_image.mpr ⟨i, hiSm, by simp [hup, hpn]⟩)
      let kf : Fin (slowLen n) := ⟨(j - slowGap n).toNat, by
        have hj' := Finset.mem_Ico.mp hj; omega⟩
      have hval := hx_block n kf
      rw [show slowGap n + (kf.1 : ℤ) = j by
        have hj' := Finset.mem_Ico.mp hj; dsimp only [kf]; omega, hnhit] at hval
      simpa using hval
    have hAm : Am.card ≤ (Sm m).card := Finset.card_image_le
    have hBm : Bm.card = slowCount m := by
      dsimp only [Bm, slowStart, blockStart]; rw [Nat.card_Ico]; omega
    have h1 := Finset.card_sdiff_add_card_inter Bm Am
    have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := Bm) (s₂ := Am))
    have h3 := Finset.card_le_card hsub; have h4 := hSm_card m
    change slowCount m - 2 ^ (m + 2) ≤ (Bm.filter _).card; omega
  rcases mem_iUnion.mp (hcov hxH) with ⟨i, hi⟩
  cases hup : u i with
  | none => simp [hup] at hi
  | some p =>
    rw [hup] at hi
    have hxB : x ∈ actionBowenBall (slowFolner p.2 : Set (Multiplicative ℤ)) p.1 (1 / 2) := by
      simpa using hi
    have hiSm : i ∈ Sm (slowLevel p.2) := (hSm_iff (slowLevel p.2) i).mp
      ⟨p, hup, Finset.mem_Ico.mpr (blockStart_level_bounds slowCount_pos p.2)⟩
    obtain ⟨k, hwk⟩ := hword p.2 i hiSm p hup rfl
    have hxv := hx_block p.2 k
    rw [show hit p.2 = true from decide_eq_true ⟨i, hiSm, p, hup, rfl⟩] at hxv
    simp only [↓reduceIte] at hxv
    have hg_mem : Multiplicative.ofAdd (slowGap p.2 + (k.1 : ℤ)) ∈
        (slowFolner p.2 : Set (Multiplicative ℤ)) := Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨slowGap p.2 + (k.1 : ℤ), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩)
    have hdist := (dist_zero_le_dist_shiftSeq _ _).trans_lt
      (mem_actionBowenBall_iff.mp hxB _ hg_mem)
    simp only [shiftSeq_smul_val, toAdd_ofAdd, zero_add] at hdist
    rw [dist_bool_eq_ite, ite_eq_right (hxv ▸ hwk)] at hdist; linarith

/-- Joint compact counterexample on `(Multiplicative ℤ, ShiftSeq Bool)` with `Φ = 1` and a Følner
sequence of logarithmic block length (`¬ (|F n| / log n → ∞)`): there exist a Følner sequence `F`,
a nonempty compact subset `H`, and a Borel probability measure `μ₀` supported on `H` such that:
1. `∀ x ∈ H, lowerLocalMeasureBS F 1 μ₀ x = 0`, yet `bsDim F 1 H ≥ log 2 > 0`;
2. for **every** Borel probability measure `μ` with `μ H = 1`,
   `lowerMeasureBSDim F 1 μ = 0`, `measureBSDim F 1 μ = 0`, and `katokBSDim F 1 μ = 0`, so all
   three variational suprema over `{μ | μ H = 1}` equal `0 < log 2 ≤ bsDim F 1 H`. -/
theorem exists_compact_slowFolner_counterexample_billing1_and_m1 :
    ∃ (F : ℕ → Finset (Multiplicative ℤ)) (H : Set (ShiftSeq Bool))
      (μ₀ : Measure (ShiftSeq Bool)),
      IsFolnerSeq F ∧ IsCompact H ∧ H.Nonempty ∧
      IsProbabilityMeasure μ₀ ∧ μ₀ H = 1 ∧
      (∀ x ∈ H, lowerLocalMeasureBS F (1 : C(ShiftSeq Bool, ℝ)) μ₀ x = 0) ∧
      (∀ μ : Measure (ShiftSeq Bool), IsProbabilityMeasure μ → μ H = 1 →
        lowerMeasureBSDim F (1 : C(ShiftSeq Bool, ℝ)) μ = 0 ∧
        measureBSDim F (1 : C(ShiftSeq Bool, ℝ)) μ = 0 ∧
        katokBSDim F (1 : C(ShiftSeq Bool, ℝ)) μ = 0) ∧
      ENNReal.ofReal (Real.log 2) ≤ bsDim F (1 : C(ShiftSeq Bool, ℝ)) H := by
  refine ⟨slowFolner, slowSet, Measure.dirac zeroShift, isFolnerSeq_slowFolner,
    isClosed_slowSet.isCompact, ⟨zeroShift, zeroShift_mem_slowSet⟩,
    Measure.dirac.isProbabilityMeasure, ?_, fun _ hx ↦
      lowerLocalMeasureBS_dirac_zeroShift_eq_zero hx, fun μ hμ hμH ↦ ?_, log_two_le_bsDim_slowSet⟩
  · rw [Measure.dirac_apply' _ isClosed_slowSet.measurableSet,
      Set.indicator_of_mem zeroShift_mem_slowSet, Pi.one_apply]
  · have hne : ∀ n, (slowFolner n).Nonempty := fun n ↦
      Finset.card_pos.mp (by rw [card_slowFolner]; dsimp only [slowLen]; omega)
    have hk0 := katokBSDim_slowFolner_eq_zero μ hμH
    exact ⟨nonpos_iff_eq_zero.mp
      ((lowerMeasureBSDim_le_katokBSDim hne (fun _ ↦ zero_lt_one) μ).trans_eq hk0),
      (measureBSDim_eq_katokBSDim slowFolner (fun _ ↦ zero_lt_one) μ).trans hk0, hk0⟩

end SlowFolnerBillingAndM1

section SlowFolnerProp213

private def packCount (m : ℕ) : ℕ := 3 ^ (m + 1)
private lemma packCount_pos (m : ℕ) : 0 < packCount m := by dsimp only [packCount]; positivity
private def packStart : ℕ → ℕ := blockStart packCount
private noncomputable def packLevel : ℕ → ℕ := blockLevel packCount packCount_pos
private noncomputable def packLen (n : ℕ) : ℕ := packLevel n + 1
private noncomputable def packGap : ℕ → ℤ := spacedGap packLen
private noncomputable def packFolner (n : ℕ) : Finset (Multiplicative ℤ) :=
  (Finset.Ico (packGap n) (packGap n + (packLen n : ℤ))).image Multiplicative.ofAdd

private lemma card_packFolner (n : ℕ) : (packFolner n).card = packLen n := by
  rw [packFolner, Finset.card_image_of_injective _ Multiplicative.ofAdd.injective, Int.card_Ico]
  omega

private lemma isFolnerSeq_packFolner : IsFolnerSeq packFolner :=
  isFolnerSeq_interval packGap packLen (fun n ↦ by dsimp only [packLen]; omega)
    ((tendsto_add_atTop_nat 1).comp (tendsto_blockLevel packCount_pos))

private noncomputable def packParam (n : ℕ) : unitInterval :=
  ⟨Real.exp (-(packLen n : ℝ)), (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (by linarith [show (0 : ℝ) ≤ packLen n by positivity])⟩

private noncomputable def packCoordMeas (j : ℤ) : Measure Bool :=
  let _ := Classical.propDecidable
  if h : ∃ n, j = packGap n then bernoulliMeasure true false (packParam h.choose)
  else Measure.dirac false

private lemma isProbabilityMeasure_packCoordMeas (j : ℤ) :
    IsProbabilityMeasure (packCoordMeas j) := by
  let _ := Classical.propDecidable; dsimp only [packCoordMeas]; split_ifs <;> infer_instance

private noncomputable def packMeas : Measure (ShiftSeq Bool) :=
  let _ := isProbabilityMeasure_packCoordMeas
  (Measure.infinitePi packCoordMeas).map (shiftSeqHomeomorph Bool).symm

private lemma isProbabilityMeasure_packMeas : IsProbabilityMeasure packMeas :=
  let _ := isProbabilityMeasure_packCoordMeas
  (Measure.isProbabilityMeasure_map_iff
    (shiftSeqHomeomorph Bool).symm.measurable.aemeasurable).mpr inferInstance

private noncomputable def packSupp : Set (ShiftSeq Bool) :=
  {x : ShiftSeq Bool | ∀ j : ℤ, (∀ n : ℕ, j ≠ packGap n) → x.val j = false}

private lemma packMeas_map_coord (j : ℤ) (b : Bool) :
    packMeas {x : ShiftSeq Bool | x.val j = b} = packCoordMeas j {b} :=
  let _ := isProbabilityMeasure_packCoordMeas
  by simpa [packMeas] using (shiftSeq_bool_infinitePi_map_pi_eq packCoordMeas {j}
    (fun _ ↦ {b})).trans (Finset.prod_singleton _ _)

private lemma packMeas_supp : packMeas packSupp = 1 := by
  let _ := isProbabilityMeasure_packCoordMeas; have _ := isProbabilityMeasure_packMeas
  have hmeas_S : MeasurableSet packSupp := by
    rw [show packSupp = ⋂ (j : ℤ) (_ : ∀ n : ℕ, j ≠ packGap n),
        {x : ShiftSeq Bool | x.val j = false} by ext; simp [packSupp]]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      (isClosed_shiftSeq_coord_eq j false).measurableSet
  have hcompl0 : packMeas packSuppᶜ = 0 := by
    rw [show packSuppᶜ = ⋃ (j : ℤ) (_ : ∀ n : ℕ, j ≠ packGap n),
        {x : ShiftSeq Bool | x.val j = true} by ext; simp [packSupp]]
    refine nonpos_iff_eq_zero.mp ((measure_iUnion_le _).trans ?_)
    have hj0 : ∀ j : ℤ,
        packMeas (⋃ (_ : ∀ n : ℕ, j ≠ packGap n), {x : ShiftSeq Bool | x.val j = true}) = 0 :=
      fun j ↦ by
        by_cases hj : ∀ n : ℕ, j ≠ packGap n
        · rw [show (⋃ (_ : ∀ n : ℕ, j ≠ packGap n), {x : ShiftSeq Bool | x.val j = true}) =
              {x : ShiftSeq Bool | x.val j = true} by ext; simp [hj], packMeas_map_coord,
            show packCoordMeas j = Measure.dirac false by
              dsimp only [packCoordMeas]; exact dite_eq_right (fun ⟨n, hn⟩ ↦ hj n hn)]
          simp [Measure.dirac_apply' _
            (MeasurableSet.of_discrete : MeasurableSet ({true} : Set Bool))]
        · rw [show (⋃ (_ : ∀ n : ℕ, j ≠ packGap n), {x : ShiftSeq Bool | x.val j = true}) = ∅ by
            ext; simp [hj], measure_empty]
    simp_rw [hj0, tsum_zero, le_rfl]
  have h := measure_compl hmeas_S (measure_ne_top packMeas _); rw [hcompl0, measure_univ] at h
  exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp h.symm)

private lemma one_le_upperMeasureBSDim_packMeas :
    1 ≤ upperMeasureBSDim packFolner (1 : C(ShiftSeq Bool, ℝ)) packMeas := by
  let _ := isProbabilityMeasure_packCoordMeas; have _ := isProbabilityMeasure_packMeas
  let A : ℕ → Set (ShiftSeq Bool) := fun n ↦ {x : ShiftSeq Bool | x.val (packGap n) = true}
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦
    (isClosed_shiftSeq_coord_eq (packGap n) true).measurableSet
  have hA_val : ∀ n, packMeas (A n) = ENNReal.ofReal (Real.exp (-(packLen n : ℝ))) := fun n ↦ by
    dsimp only [A]; rw [packMeas_map_coord]
    have hcm : packCoordMeas (packGap n) = bernoulliMeasure true false (packParam n) := by
      dsimp only [packCoordMeas]; have hex : ∃ m, packGap n = packGap m := ⟨n, rfl⟩
      rw [dite_eq_left hex]; congr 2
      exact (strictMono_spacedGap packLen).injective hex.choose_spec.symm
    rw [hcm, bernoulliMeasure_apply_of_mem_of_notMem _ MeasurableSet.of_discrete rfl (by simp)]
    simp only [packParam]; rw [ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le]; rfl
  have hA_indep : iIndepSet A packMeas := by
    rw [iIndepSet_iff_meas_biInter hA_meas]; intro s
    have hpre : (⋂ n ∈ s, A n) =
        {x : ShiftSeq Bool | ∀ j ∈ s.image packGap, x.val j ∈ ({true} : Set Bool)} := by
      ext; simp [A]
    rw [hpre, packMeas, shiftSeq_bool_infinitePi_map_pi_eq packCoordMeas (s.image packGap)
        (fun _ ↦ {true}),
      Finset.prod_image (f := fun j ↦ packCoordMeas j {true}) (g := packGap)
        (fun a _ b _ h ↦ (strictMono_spacedGap packLen).injective h)]
    exact Finset.prod_congr rfl fun n _ ↦ (packMeas_map_coord (packGap n) true).symm
  have hsum_top : (∑' n : ℕ, packMeas (A n)) = ⊤ := by
    rw [ENNReal.tsum_eq_iSup_nat]; refine eq_top_iff.mpr (le_iSup_iff.mpr fun b hb ↦ ?_)
    by_contra! hlt; obtain ⟨K, hK⟩ := exists_nat_gt b.toReal
    let S := (Finset.range K).biUnion fun m ↦ Finset.Ico (packStart m) (packStart (m + 1))
    have hdisj : (Finset.range K : Set ℕ).PairwiseDisjoint
        (fun m ↦ Finset.Ico (packStart m) (packStart (m + 1))) := fun a _ b _ hab ↦
      Finset.disjoint_left.mpr fun n ha hb ↦ hab
        ((blockLevel_eq_of_mem_Ico packCount_pos ha).symm.trans
          (blockLevel_eq_of_mem_Ico packCount_pos hb))
    have hK_le : (K : ℝ≥0∞) ≤ ∑ n ∈ S, packMeas (A n) := by
      rw [Finset.sum_biUnion hdisj]
      refine le_trans (by simp : (K : ℝ≥0∞) ≤ ∑ _m ∈ Finset.range K, (1 : ℝ≥0∞))
        (Finset.sum_le_sum fun m _ ↦ ?_)
      have hcard : (Finset.Ico (packStart m) (packStart (m + 1))).card = 3 ^ (m + 1) := by
        dsimp only [packStart, blockStart]; rw [Nat.card_Ico]; simp [packCount]
      have hterm : ∀ n ∈ Finset.Ico (packStart m) (packStart (m + 1)),
          packMeas (A n) = ENNReal.ofReal (Real.exp (-((m : ℝ) + 1))) := fun n hn ↦ by
        rw [hA_val n]; dsimp only [packLen, packLevel]
        rw [blockLevel_eq_of_mem_Ico packCount_pos hn]; push_cast; rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_pow,
        Nat.cast_ofNat, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show -((m : ℝ) + 1) = -(((m + 1 : ℕ) : ℝ) * 1) by push_cast; ring,
        Real.exp_neg, Real.exp_nat_mul, ← inv_pow, ← mul_pow]
      exact one_le_pow₀ ((div_eq_mul_inv (3 : ℝ) (Real.exp 1)) ▸
        (one_le_div (Real.exp_pos 1)).mpr Real.exp_one_lt_three.le)
    obtain ⟨M, hM⟩ := Finset.exists_nat_subset_range S
    have hKb : b < (K : ℝ≥0∞) := by lift b to ℝ≥0 using hlt.ne; exact_mod_cast hK
    exact not_lt_of_ge ((hK_le.trans (Finset.sum_le_sum_of_subset hM)).trans (hb M)) hKb
  have hlim : packMeas (limsup A atTop) = 1 :=
    ProbabilityTheory.measure_limsup_eq_one hA_meas hA_indep hsum_top
  have hpt : ∀ x ∈ limsup A atTop, 1 ≤ upperLocalMeasureBS packFolner 1 packMeas x := fun x hx ↦ by
    rw [upperLocalMeasureBS_def]
    refine le_trans ?_ (le_iSup₂ (f := fun e (_ : 0 < e) ↦
      upperLocalMeasureBSAtScale packFolner 1 packMeas e x) (1 / 2 : ℝ) (by norm_num))
    rw [upperLocalMeasureBSAtScale_def]
    refine le_limsup_of_frequently_le (Filter.frequently_atTop.mpr fun N ↦ ?_)
    obtain ⟨n, hnN, hxn⟩ :=
      (Filter.frequently_atTop.mp (Filter.mem_limsup_iff_frequently_mem.mp hx)) N
    refine ⟨n, hnN, ?_⟩
    have hsub : actionBowenBall (packFolner n : Set (Multiplicative ℤ)) x (1 / 2) ⊆ A n :=
      fun y hy ↦ by
        have hg : Multiplicative.ofAdd (packGap n) ∈ (packFolner n : Set (Multiplicative ℤ)) :=
          Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨packGap n, Finset.mem_Ico.mpr
            ⟨le_rfl, by dsimp only [packLen]; omega⟩, rfl⟩)
        have hdist := (dist_zero_le_dist_shiftSeq _ _).trans_lt (mem_actionBowenBall_iff.mp hy _ hg)
        simp only [shiftSeq_smul_val, toAdd_ofAdd, zero_add, dist_bool_eq_ite] at hdist
        by_contra hne; simp only [A, mem_ofPred_eq] at hne hxn
        rw [hxn, ite_eq_right (fun h ↦ False.elim (hne h))] at hdist; linarith
    have hlog_ge : ((packLen n : ℝ) : EReal) ≤ -ENNReal.log
        (packMeas (actionBowenBall (packFolner n : Set (Multiplicative ℤ)) x (1 / 2))) := by
      have hm := ENNReal.log_monotone ((measure_mono hsub).trans_eq (hA_val n))
      rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at hm
      have hneg := EReal.neg_le_neg_iff.mpr hm; rwa [← EReal.coe_neg, neg_neg] at hneg
    rw [localMeasureBSRatio_def, orbitPotentialSum_one, card_packFolner, ENNReal.ofReal_natCast]
    have h1 : (packLen n : ℝ≥0∞) ≤
        (-ENNReal.log (packMeas
          (actionBowenBall (packFolner n : Set (Multiplicative ℤ)) x (1 / 2)))).toENNReal := by
      have h2 := EReal.toENNReal_le_toENNReal hlog_ge
      rwa [show ((packLen n : ℝ) : EReal) = ((packLen n : ℝ≥0∞) : EReal) by simp,
        EReal.toENNReal_coe] at h2
    exact (ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr (by
      dsimp only [packLen]; omega))) (Or.inl (ENNReal.natCast_ne_top _))).mpr
      (by rw [one_mul]; exact h1)
  rw [upperMeasureBSDim_def]
  exact ((by rw [setLIntegral_const, hlim, mul_one] : (1 : ℝ≥0∞) =
    ∫⁻ _ in limsup A atTop, (1 : ℝ≥0∞) ∂packMeas).trans_le
    (setLIntegral_mono (measurable_upperLocalMeasureBS packFolner 1 packMeas) hpt)).trans
    (lintegral_mono' Measure.restrict_le_self le_rfl)

private lemma packSupp_eq_false_near {m R : ℕ} {a k : ℤ} {x : ShiftSeq Bool} (hx : x ∈ packSupp)
    (hRm : R ≤ m) (ha : a ∈ Finset.Ico (packGap m) (packGap m + (packLen m : ℤ)))
    (hk : k.natAbs ≤ R) (hgap : k + a ≠ packGap m) : x.val (k + a) = false :=
  hx _ fun m' hm' ↦ by
    by_cases hmp : m' = m
    · exact hgap (hmp ▸ hm')
    · have hsep := spacedGap_sep packLen hmp ha
        (Finset.mem_Ico.mpr ⟨le_rfl, by dsimp only [packLen]; omega⟩)
      have : |a - (k + a)| ≤ (R : ℤ) := by
        rw [show a - (k + a) = -k by ring, abs_neg, abs_le]; omega
      dsimp only [packGap] at hm'; rw [← hm'] at hsep; omega

private lemma packSupp_twoPoint_mem_ball {p₁ p₂ : ShiftSeq Bool × ℕ} {R : ℕ} {ε : ℝ}
    (hRε : 2 / (2 : ℝ) ^ R < ε) (hne : p₁.2 ≠ p₂.2) (hp₁ : p₁.1 ∈ packSupp)
    (hp₂ : p₂.1 ∈ packSupp) (hR₁ : R ≤ p₁.2) (hR₂ : R ≤ p₂.2) :
    let y : ShiftSeq Bool := ⟨fun j ↦
      if j = packGap p₁.2 then p₁.1.val j else if j = packGap p₂.2 then p₂.1.val j else false⟩
    y ∈ actionBowenClosedBall (packFolner p₁.2 : Set (Multiplicative ℤ)) p₁.1 ε ∧
      y ∈ actionBowenClosedBall (packFolner p₂.2 : Set (Multiplicative ℤ)) p₂.1 ε := by
  intro y
  have aux : ∀ (q₁ q₂ : ShiftSeq Bool × ℕ) (hq₁ : q₁.1 ∈ packSupp) (hRq₁ : R ≤ q₁.2)
      (hqp : q₁.2 ≠ q₂.2) (hydef : ∀ j, y.val j =
        if j = packGap q₁.2 then q₁.1.val j else if j = packGap q₂.2 then q₂.1.val j else false),
      y ∈ actionBowenClosedBall (packFolner q₁.2 : Set (Multiplicative ℤ)) q₁.1 ε :=
    fun q₁ q₂ hq₁ hRq₁ hqp hydef ↦ mem_actionBowenClosedBall_iff.mpr fun g hg ↦ by
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hg) with ⟨a, ha, rfl⟩
      refine (dist_shiftSeq_bool_le_of_eq_on_Icc R fun k hk ↦ ?_).trans hRε.le
      simp only [shiftSeq_smul_val, toAdd_ofAdd]; rw [hydef]; split_ifs with h1 h2
      · rfl
      · have hsep := spacedGap_sep packLen hqp.symm ha
          (Finset.mem_Ico.mpr ⟨le_rfl, by dsimp only [packLen]; omega⟩)
        have : |a - (k + a)| ≤ (R : ℤ) := by
          rw [show a - (k + a) = -k by ring, abs_neg, abs_le]; omega
        dsimp only [packGap] at h2; rw [← h2] at hsep; omega
      · exact (packSupp_eq_false_near hq₁ hRq₁ ha hk h1).symm
  exact ⟨aux p₁ p₂ hp₁ hR₁ hne (fun _ ↦ rfl), aux p₂ p₁ hp₂ hR₂ hne.symm fun j ↦ by
    dsimp only [y]; by_cases h1 : j = packGap p₁.2 <;> by_cases h2 : j = packGap p₂.2
    · exact False.elim (hne ((strictMono_spacedGap packLen).injective (h1.symm.trans h2)))
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, ite_eq_right h1]⟩

private lemma katokBSPackingDim_packMeas_eq_zero :
    katokBSPackingDim packFolner (1 : C(ShiftSeq Bool, ℝ)) packMeas = 0 := by
  let _ := isProbabilityMeasure_packCoordMeas; have _ := isProbabilityMeasure_packMeas
  rw [katokBSPackingDim_def, ENNReal.iSup_eq_zero]; intro ε; rw [ENNReal.iSup_eq_zero]; intro hε
  rw [katokBSPackingScaleDim_def, ENNReal.iSup_eq_zero]; intro δ
  rw [ENNReal.iSup_eq_zero]; intro hδ; rw [katokBSPackingThreshold_def]
  refine iInf_nnreal_eq_zero_of_forall_pos fun r hr ↦ ?_
  have hr_pos : 0 < (r : ℝ) := by exact_mod_cast hr
  rw [katokBSPackingPremeasure_def]
  have hcov_S : ENNReal.ofReal (1 - δ) ≤ packMeas (⋃ _ : ℕ, packSupp) := by
    rw [iUnion_const, packMeas_supp]; exact ENNReal.ofReal_le_one.mpr (by linarith [hδ.1])
  refine nonpos_iff_eq_zero.mp
    ((iInf_le_of_le (fun _ : ℕ ↦ packSupp) (iInf_le _ hcov_S)).trans_eq ?_)
  rw [tsum_eq_zero_iff]; intro _; obtain ⟨R, hRε⟩ := exists_two_div_pow_lt hε
  rw [altBSPackingMeasure_def]
  refine nonpos_iff_eq_zero.mp (le_of_forall_gt_imp_ge_of_dense fun η hη ↦ ?_)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (((tendsto_ofReal_exp_neg_mul_add hr_pos 1).comp (tendsto_blockLevel packCount_pos)).eventually
      (gt_mem_nhds (ENNReal.div_pos hη.ne' (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))))
  refine (iInf_le _ (max R N₁)).trans ?_; rw [altBSPackingPremeasure_def]
  refine iSup_le fun u ↦ iSup_le fun huN ↦ iSup_le fun hudisj ↦ ?_
  let φ : {i : ℕ // (u i).isSome} → Bool := fun i ↦
    (Option.get (u i.1) i.2).1.val (packGap (Option.get (u i.1) i.2).2)
  have hφ_inj : Function.Injective φ := fun i₁ i₂ heq ↦ by
    by_contra hne
    let p₁ := Option.get (u i₁.1) i₁.2; let p₂ := Option.get (u i₂.1) i₂.2
    have hp₁ : u i₁.1 = some p₁ := (Option.some_get i₁.2).symm
    have hp₂ : u i₂.1 = some p₂ := (Option.some_get i₂.2).symm
    have hmem₁ := huN i₁.1 p₁ hp₁; have hmem₂ := huN i₂.1 p₂ hp₂
    have hdisj := hudisj (Subtype.coe_injective.ne hne) p₁ hp₁ p₂ hp₂
    by_cases hpne : p₁.2 = p₂.2
    · have hval : p₁.1.val (packGap p₁.2) = p₂.1.val (packGap p₁.2) := by
        simpa [φ, p₁, p₂, hpne] using heq
      have hin₂ : p₁.1 ∈ actionBowenClosedBall (packFolner p₂.2 : Set (Multiplicative ℤ))
          p₂.1 ε := mem_actionBowenClosedBall_iff.mpr fun g hg ↦ by
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hg) with ⟨a, ha, rfl⟩
        refine (dist_shiftSeq_bool_le_of_eq_on_Icc R fun k hk ↦ ?_).trans hRε.le
        simp only [shiftSeq_smul_val, toAdd_ofAdd]; by_cases hgap : k + a = packGap p₁.2
        · rw [hgap, hval]
        · exact (packSupp_eq_false_near hmem₁.2 ((le_max_left R N₁).trans hmem₁.1) (hpne ▸ ha)
            hk hgap).trans (packSupp_eq_false_near hmem₂.2 ((le_max_left R N₁).trans hmem₂.1)
              ha hk (hpne ▸ hgap)).symm
      exact Set.disjoint_left.mp hdisj (mem_actionBowenClosedBall_self _ p₁.1 hε.le) hin₂
    · obtain ⟨hy₁, hy₂⟩ := packSupp_twoPoint_mem_ball hRε hpne hmem₁.2 hmem₂.2
        ((le_max_left R N₁).trans hmem₁.1) ((le_max_left R N₁).trans hmem₂.1)
      exact Set.disjoint_left.mp hdisj hy₁ hy₂
  let ft : Fintype {i : ℕ // (u i).isSome} := Fintype.ofInjective φ hφ_inj
  let S := (@Finset.univ {i : ℕ // (u i).isSome} ft).map ⟨Subtype.val, Subtype.val_injective⟩
  have hScard : S.card ≤ 2 := by
    rw [Finset.card_map, Finset.card_univ]
    exact (@Fintype.card_le_of_injective _ _ ft _ φ hφ_inj).trans_eq Fintype.card_bool
  rw [tsum_eq_sum (s := S) (fun i hi ↦ by
    have hnone : ¬ (u i).isSome := fun hs ↦ hi (Finset.mem_map.mpr
      ⟨⟨i, hs⟩, @Finset.mem_univ _ ft _, rfl⟩)
    cases h : u i with | none => rfl | some _ => simp [h] at hnone)]
  have hterm_le : ∀ i ∈ S, (match u i with
      | none => 0
      | some p => ENNReal.ofReal (Real.exp (-(r : ℝ) * orbitPotentialSum (packFolner p.2) 1 p.1))) ≤
      ENNReal.ofReal (Real.exp (-(r : ℝ) * ((packLevel N₁ : ℝ) + 1))) := fun i _ ↦ by
    cases h : u i with
    | none => exact bot_le
    | some p =>
      dsimp only; rw [orbitPotentialSum_one (packFolner p.2) p.1, card_packFolner]
      have hle := blockLevel_mono packCount_pos ((le_max_right R N₁).trans (huN i p h).1)
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      dsimp only [packLen]; push_cast
      exact mul_le_mul_of_nonpos_left (by exact_mod_cast Nat.add_le_add_right hle 1)
        (neg_nonpos.mpr hr_pos.le)
  have hcost : (∑ i ∈ S, match u i with
      | none => 0
      | some p => ENNReal.ofReal (Real.exp (-(r : ℝ) * orbitPotentialSum (packFolner p.2) 1 p.1))) ≤
      η := (Finset.sum_le_sum hterm_le).trans (by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul' (by exact_mod_cast hScard) (hN₁ N₁ le_rfl).le).trans_eq
      (ENNReal.mul_div_cancel (by norm_num) (by norm_num)))
  convert hcost using 2; cases u _ <;> rfl

/-- Counterexample to `Proposition \ref{prop 2.13}` without superlogarithmic Følner growth:
on `(Multiplicative ℤ, ShiftSeq Bool)` with `Φ = 1`, there exist a Følner sequence `F` and a Borel
probability measure `μ` such that `katokBSPackingDim F 1 μ = 0 < 1 ≤ upperMeasureBSDim F 1 μ`. -/
theorem exists_slowFolner_counterexample_prop213 :
    ∃ (F : ℕ → Finset (Multiplicative ℤ)) (μ : Measure (ShiftSeq Bool)),
      IsFolnerSeq F ∧ IsProbabilityMeasure μ ∧
      katokBSPackingDim F (1 : C(ShiftSeq Bool, ℝ)) μ = 0 ∧
      1 ≤ upperMeasureBSDim F (1 : C(ShiftSeq Bool, ℝ)) μ := by
  let _ := isProbabilityMeasure_packCoordMeas
  exact ⟨packFolner, packMeas, isFolnerSeq_packFolner, isProbabilityMeasure_packMeas,
    katokBSPackingDim_packMeas_eq_zero, one_le_upperMeasureBSDim_packMeas⟩

end SlowFolnerProp213

end Papers.arxiv_2507_00703
