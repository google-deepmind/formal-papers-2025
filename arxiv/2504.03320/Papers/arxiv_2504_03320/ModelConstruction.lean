module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neil Thapen, "On the consistency of
   stronger lower bounds for NEXP", arXiv:2504.03320, https://arxiv.org/abs/2504.03320, DOI:
   https://doi.org/10.46298/lmcs-21(4:23)2025. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03320.ForcingTransfer
public import Papers.arxiv_2504_03320.PHP
import Mathlib.Tactic.Linarith

/-!
# Generic PHP forcing chain, Truth Lemma, and the forcing model `ForcingModel`

This module completes the model construction of Thapen (2025), Section 3:
- Enumerates all countable forcing tasks `(G1)` (pigeon totality), `(G2)` (tree decision),
  `(G3)` (switching-lemma tree representation), and `(G4)` (binary-search induction) in `MStar`.
- Constructs the generic chain `chain : ℕ → ChainState` preserving `mNs - |r| ≥ 2^(nNs / C)`.
- Defines the generic PHP relation `RGen` on `CutElem` and proves the Truth Lemma `truth_lemma`
  and bounded induction `relFormula_ind` for all `RelFormula` ($\Sigma^b_\infty(R, \vec U)$).
- Packages the forcing model `ForcingModel : TwoSortedStruct CutElem DefSet` whose second-sort
  objects are all `RelFormula`-definable subsets of `CutElem` with parameters, and proves:
  - `forcingModel_models_V02 : ForcingModel.Models V02`,
  - `forcingModel_models_forallSigmaTilde1b1True : ForcingModel.Models ForallSigmaTilde1b1True`,
  - `forcingModel_negPhp : negPhpFormula.Realize ForcingModel ![aCut] ![RDefSet]`,
  - `forcingModel_comp_slice` and `ZDefSet` for Lemma 2.2.
-/

public section

namespace Papers.arxiv_2504_03320

open FirstOrder Language

/-! ## Helper arithmetic bounds on `MStar` for forcing steps -/

private theorem ms_one_eq_mul_pow_zero :
    msOne = msMul (msNat 1) (msPow nNs (msNat 0)) := by
  have ht := transfer_univ (k := 1)
    (m1 =' mMul (mnat 1) (mPow (mv 0) (mnat 0)))
    (fun v => by
      simp only [BoundedFormula.realize_bdEqual, realize_m1_nat, realize_mMul_nat,
        realize_mPow_nat, realize_mnat_nat, realize_mv_nat]
      simp) ![nNs]
  simp only [BoundedFormula.realize_bdEqual, realize_m1_ms, realize_mMul_ms,
    realize_mPow_ms, realize_mnat_ms, realize_mv_ms] at ht
  exact ht

private theorem ms_pow_eq_one_mul_pow (d : ℕ) :
    msPow nNs (msNat d) = msMul (msNat 1) (msPow nNs (msNat d)) := by
  have ht := transfer_univ (k := 1)
    (mPow (mv 0) (mnat d) =' mMul (mnat 1) (mPow (mv 0) (mnat d)))
    (fun v => by
      simp only [BoundedFormula.realize_bdEqual, realize_mMul_nat, realize_mPow_nat,
        realize_mnat_nat, realize_mv_nat]
      simp) ![nNs]
  simp only [BoundedFormula.realize_bdEqual, realize_mMul_ms, realize_mPow_ms,
    realize_mnat_ms, realize_mv_ms] at ht
  exact ht

private theorem ms_binSearch_cost_le {z : MStar} {k d : ℕ} (hk : 1 ≤ k)
    (hz : msLt z (msTwoPow (msPow nNs (msNat k)))) :
    msLe (msMul (msAdd (msLen z) (msNat 2)) (msPow nNs (msNat d)))
      (msMul (msNat 3) (msPow nNs (msNat (k + d)))) := by
  have hlen : msLe (msLen z) (msPow nNs (msNat k)) := ms_len_le_of_lt_twoPow hz
  have ht := transfer_univ (k := 2)
    (mLe (mnat 2) (mv 0) ⟹ mLe (mv 1) (mPow (mv 0) (mnat k)) ⟹
      mLe (mMul (mAdd (mv 1) (mnat 2)) (mPow (mv 0) (mnat d)))
        (mMul (mnat 3) (mPow (mv 0) (mnat (k + d)))))
    (fun v => by
      simp only [BoundedFormula.realize_imp, realize_mLe_nat, realize_mMul_nat, realize_mAdd_nat,
        realize_mPow_nat, realize_mnat_nat, realize_mv_nat]
      intro hn hl
      have h2le : 2 ≤ v 0 ^ k := by
        calc 2 ≤ v 0 := hn
          _ = v 0 ^ 1 := (pow_one _).symm
          _ ≤ v 0 ^ k := Nat.pow_le_pow_right (by omega) hk
      have hadd : v 1 + 2 ≤ 3 * v 0 ^ k := by omega
      calc (v 1 + 2) * v 0 ^ d ≤ (3 * v 0 ^ k) * v 0 ^ d := Nat.mul_le_mul_right _ hadd
        _ = 3 * (v 0 ^ k * v 0 ^ d) := Nat.mul_assoc _ _ _
        _ = 3 * v 0 ^ (k + d) := by rw [← pow_add]) ![nNs, msLen z]
  simp only [BoundedFormula.realize_imp, realize_mLe_ms, realize_mMul_ms, realize_mAdd_ms,
    realize_mPow_ms, realize_mnat_ms, realize_mv_ms] at ht
  exact ht (msNat_lt_n_ns 2).1 hlen

private theorem ms_add_one_le_of_lt {x y : MStar} (h : msLt x y) : msLe (msAdd x msOne) y := by
  have ht := transfer_univ (k := 2)
    (mLt (mv 0) (mv 1) ⟹ mLe (mAdd (mv 0) m1) (mv 1))
    (fun v => by
      simp only [BoundedFormula.realize_imp, realize_mLt_nat, realize_mLe_nat, realize_mAdd_nat,
        realize_m1_nat, realize_mv_nat]
      omega) ![x, y]
  simp only [BoundedFormula.realize_imp, realize_mLt_ms, realize_mLe_ms, realize_mAdd_ms,
    realize_m1_ms, realize_mv_ms] at ht
  exact ht h

private theorem ms_lt_add_one_iff_lt_m_ns {h : MStar} :
    msLt (msAdd h msOne) (msTwoPow nNs) ↔ msLt h mNs := by
  have ht := transfer_univ (k := 2)
    (mLe m1 (mv 0) ⟹
      ((mLt (mAdd (mv 1) m1) (mTwoPow (mv 0))) ⟹ mLt (mv 1) (mSub (mTwoPow (mv 0)) m1)) ⊓
      ((mLt (mv 1) (mSub (mTwoPow (mv 0)) m1)) ⟹ mLt (mAdd (mv 1) m1) (mTwoPow (mv 0))))
    (fun v => by
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_mLe_nat,
        realize_mLt_nat, realize_mAdd_nat, realize_mSub_nat, realize_mTwoPow_nat, realize_m1_nat,
        realize_mv_nat]
      intro h1
      have h2 : 1 ≤ 2 ^ v 0 := Nat.one_le_two_pow
      exact ⟨by omega, by omega⟩) ![nNs, h]
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_mLe_ms,
    realize_mLt_ms, realize_mAdd_ms, realize_mSub_ms, realize_mTwoPow_ms, realize_m1_ms,
    realize_mv_ms] at ht
  have h1 := ht (by rw [← msNat_one]; exact (msNat_lt_n_ns 1).1)
  exact ⟨h1.1, h1.2⟩

private theorem ms_one_le_twoPow_n_ns : msLe msOne (msTwoPow nNs) := by
  have ht := transfer_univ (k := 1) (mLe m1 (mTwoPow (mv 0)))
    (fun v => by
      simp only [realize_mLe_nat, realize_m1_nat, realize_mTwoPow_nat, realize_mv_nat]
      exact Nat.one_le_two_pow) ![nNs]
  simp only [realize_mLe_ms, realize_m1_ms, realize_mTwoPow_ms, realize_mv_ms] at ht
  exact ht

private theorem ms_zero_le (x : MStar) : msLe msZero x := by
  have ht := transfer_univ (k := 1) (mLe m0 (mv 0))
    (fun v => Nat.zero_le (v 0)) ![x]
  simp only [realize_mLe_ms, realize_m0_ms, realize_mv_ms] at ht
  exact ht

private theorem ms_room_after_cost {r r' cost : MStar} {a d C : ℕ} (hC : 1 ≤ C)
    (hroom : msLe (msTwoPow (msDiv nNs (msNat C))) (msSub mNs (msMatchCard mNs r)))
    (hcard' : msLe (msMatchCard mNs r') (msAdd (msMatchCard mNs r) cost))
    (hcost : msLe cost (msMul (msNat a) (msPow nNs (msNat d)))) :
    msLe (msTwoPow (msDiv nNs (msNat (2 * C)))) (msSub mNs (msMatchCard mNs r')) := by
  have h1 := ms_sub_poly_ge_twoPow_div a d C hC (msSub mNs (msMatchCard mNs r)) hroom
  have h2 : msLe (msSub (msSub mNs (msMatchCard mNs r))
      (msMul (msNat a) (msPow nNs (msNat d))))
      (msSub (msSub mNs (msMatchCard mNs r)) cost) :=
    ms_sub_le_sub_of_le hcost
  have h3 : msLe (msSub (msSub mNs (msMatchCard mNs r)) cost)
      (msSub mNs (msMatchCard mNs r')) := by
    rw [← ms_sub_add_eq_sub_sub]
    exact ms_sub_le_sub_of_le hcard'
  exact msLe_trans h1 (msLe_trans h2 h3)

private theorem eval_natConst_ms {ar : ℕ} (v : Fin ar → MStar) (k : ℕ) :
    (BATerm.natConst k).eval msArithStruct v = msNat k := by
  have ht := transfer_univ (k := ar)
    (batToMetaTerm (fun i => mv i) (BATerm.natConst k) =' mnat k)
    (fun w => by
      simp only [BoundedFormula.realize_bdEqual, realize_batToMetaTerm_nat, realize_mnat_nat,
        realize_mv_nat, eval_natConst_std]) v
  simp only [BoundedFormula.realize_bdEqual, realize_batToMetaTerm_ms, realize_mnat_ms,
    realize_mv_ms] at ht
  exact ht

/-! ## Countable task enumerations and the generic forcing chain `(G1)`–`(G4)` -/

private abbrev TaskG1 := MStar
private abbrev TaskG2 := MStar × ℕ
private abbrev TaskG3 := (Σ ar : ℕ, RelFormula ar) × ℕ
private abbrev TaskG4 := Σ ar : ℕ, RelFormula (ar + 1) × ℕ × MStar × (Fin ar → MStar)

private instance : Nonempty TaskG1 := ⟨msZero⟩
private instance : Nonempty TaskG2 := ⟨(msZero, 0)⟩
private instance : Nonempty TaskG3 := ⟨(⟨0, .bot⟩, 0)⟩
private instance : Nonempty TaskG4 := ⟨⟨0, .bot, 0, msZero, Fin.elim0⟩⟩

private noncomputable def enumG1 : ℕ → TaskG1 :=
  (exists_surjective_nat TaskG1).choose
private theorem enumG1_surj : Function.Surjective enumG1 :=
  (exists_surjective_nat TaskG1).choose_spec

private noncomputable def enumG2 : ℕ → TaskG2 :=
  (exists_surjective_nat TaskG2).choose
private theorem enumG2_surj : Function.Surjective enumG2 :=
  (exists_surjective_nat TaskG2).choose_spec

private noncomputable def enumG3 : ℕ → TaskG3 :=
  (exists_surjective_nat TaskG3).choose
private theorem enumG3_surj : Function.Surjective enumG3 :=
  (exists_surjective_nat TaskG3).choose_spec

private noncomputable def enumG4 : ℕ → TaskG4 :=
  (exists_surjective_nat TaskG4).choose
private theorem enumG4_surj : Function.Surjective enumG4 :=
  (exists_surjective_nat TaskG4).choose_spec

/-- State of the generic forcing chain at step `s`: a partial matching code `r` on `mNs`
with remaining capacity at least `2^(nNs / C)`. -/
private structure ChainState where
  r : MStar
  C : ℕ
  hC : 1 ≤ C
  hr : msIsMatch mNs r
  hroom : msLe (msTwoPow (msDiv nNs (msNat C))) (msSub mNs (msMatchCard mNs r))

private noncomputable def chain0 : ChainState where
  r := msMatchEmpty mNs
  C := 2
  hC := by omega
  hr := (ms_empty_match mNs).1
  hroom := by
    rw [(ms_empty_match mNs).2, ms_sub_zero]
    exact ms_m_ns_ge_twoPow_half

private noncomputable def chainStepG1 (st : ChainState) (p : TaskG1) : ChainState :=
  @dite _ (msLt p (msAdd mNs msOne)) (Classical.propDecidable _)
    (fun hp =>
      have hcard_lt : msLt (msMatchCard mNs st.r) mNs :=
        ms_lt_of_sub_pos (msLt_of_lt_of_le (ms_zero_lt_twoPow _) st.hroom)
      have hspec := ms_extPigeon st.hr hcard_lt hp
      { r := msExtPigeonMatch mNs st.r p
        C := 2 * st.C
        hC := by have := st.hC; omega
        hr := hspec.1
        hroom := ms_room_after_cost st.hC st.hroom hspec.2.2.1
          (by rw [← ms_one_eq_mul_pow_zero]; exact msLe_refl _) })
    (fun _ => st)

private noncomputable def chainStepG2 (st : ChainState) (td : TaskG2) : ChainState :=
  @dite _ (msIsTree mNs td.1 ∧ msLe (msTreeDepth mNs td.1) (msPow nNs (msNat td.2)))
    (Classical.propDecidable _)
    (fun htd =>
      have hroom_t : msLe (msTreeDepth mNs td.1) (msSub mNs (msMatchCard mNs st.r)) := by
        have h1 : msLe (msTreeDepth mNs td.1) (msMul (msNat 1) (msPow nNs (msNat td.2))) := by
          rw [← ms_pow_eq_one_mul_pow]; exact htd.2
        exact msLe_trans h1 (msLe_trans (ms_poly_lt_twoPow_div 1 td.2 st.C st.hC).1 st.hroom)
      have hspec := ms_decideTree htd.1 st.hr hroom_t
      { r := msDecideTreeMatch mNs td.1 st.r
        C := 2 * st.C
        hC := by have := st.hC; omega
        hr := hspec.1
        hroom := ms_room_after_cost st.hC st.hroom hspec.2.2.1
          (by rw [← ms_pow_eq_one_mul_pow]; exact htd.2) })
    (fun _ => st)

private noncomputable def chainStepG3 (st : ChainState) (task : TaskG3) : ChainState :=
  @dite _ (1 ≤ task.2) (Classical.propDecidable _)
    (fun hk =>
      have hspec := ms_switch_match task.1.2 task.2 st.C hk st.hC st.r st.hr st.hroom
      { r := msSwitchMatch task.1.2 task.2 st.C nNs st.r
        C := switchC task.1.2 task.2 st.C
        hC := (switch_spec task.1.2 task.2 st.C hk st.hC).1
        hr := hspec.1
        hroom := hspec.2.2 })
    (fun _ => st)

private noncomputable def chainStepG4 (st : ChainState) (task : TaskG4) : ChainState :=
  let ⟨_, φ, k, z, w⟩ := task
  @dite _ (1 ≤ k ∧ msLt z (msTwoPow (msPow nNs (msNat k))) ∧
      ∀ i, msLt (w i) (msTwoPow (msPow nNs (msNat k))))
    (Classical.propDecidable _)
    (fun h =>
      have hsw := ms_switch_match φ k st.C h.1 st.hC st.r st.hr st.hroom
      have hfam := ms_switchFam φ k st.C h.1 st.hC st.r z w st.hr st.hroom h.2.1 h.2.2
      have hC1 : 1 ≤ switchC φ k st.C := (switch_spec φ k st.C h.1 st.hC).1
      let r₁ := msSwitchMatch φ k st.C nNs st.r
      let f := msSwitchFam φ k st.C nNs st.r z w
      let d₁ := switchD φ k st.C
      have hcost := ms_binSearch_cost_le (d := d₁) h.1 h.2.1
      have hroom_bs : msLe (msMul (msAdd (msLen z) (msNat 2)) (msPow nNs (msNat d₁)))
          (msSub mNs (msMatchCard mNs r₁)) :=
        msLe_trans hcost
          (msLe_trans (ms_poly_lt_twoPow_div 3 (k + d₁) (switchC φ k st.C) hC1).1 hsw.2.2)
      have hbs := ms_binSearch hfam.1 hsw.1 hroom_bs
      { r := msBinSearchMatch mNs z (msPow nNs (msNat d₁)) f r₁
        C := 2 * switchC φ k st.C
        hC := by omega
        hr := hbs.1
        hroom := ms_room_after_cost hC1 hsw.2.2 hbs.2.2.1 hcost })
    (fun _ => st)

private noncomputable def chainStep (s : ℕ) (st : ChainState) : ChainState :=
  match s % 4 with
  | 0 => chainStepG1 st (enumG1 (s / 4))
  | 1 => chainStepG2 st (enumG2 (s / 4))
  | 2 => chainStepG3 st (enumG3 (s / 4))
  | _ => chainStepG4 st (enumG4 (s / 4))

private noncomputable def chain : ℕ → ChainState
  | 0 => chain0
  | s + 1 => chainStep s (chain s)

private theorem chainStepG1_ext (st : ChainState) (p : TaskG1) :
    msMatchExt mNs (chainStepG1 st p).r st.r := by
  unfold chainStepG1
  split_ifs with hp
  · have hcard_lt : msLt (msMatchCard mNs st.r) mNs :=
      ms_lt_of_sub_pos (msLt_of_lt_of_le (ms_zero_lt_twoPow _) st.hroom)
    exact (ms_extPigeon st.hr hcard_lt hp).2.1
  · exact ms_matchExt_refl st.hr

private theorem chainStepG2_ext (st : ChainState) (td : TaskG2) :
    msMatchExt mNs (chainStepG2 st td).r st.r := by
  unfold chainStepG2
  split_ifs with htd
  · have hroom_t : msLe (msTreeDepth mNs td.1) (msSub mNs (msMatchCard mNs st.r)) := by
      have h1 : msLe (msTreeDepth mNs td.1) (msMul (msNat 1) (msPow nNs (msNat td.2))) := by
        rw [← ms_pow_eq_one_mul_pow]; exact htd.2
      exact msLe_trans h1 (msLe_trans (ms_poly_lt_twoPow_div 1 td.2 st.C st.hC).1 st.hroom)
    exact (ms_decideTree htd.1 st.hr hroom_t).2.1
  · exact ms_matchExt_refl st.hr

private theorem chainStepG3_ext (st : ChainState) (task : TaskG3) :
    msMatchExt mNs (chainStepG3 st task).r st.r := by
  unfold chainStepG3
  split_ifs with hk
  · exact (ms_switch_match task.1.2 task.2 st.C hk st.hC st.r st.hr st.hroom).2.1
  · exact ms_matchExt_refl st.hr

private theorem chainStepG4_ext (st : ChainState) (task : TaskG4) :
    msMatchExt mNs (chainStepG4 st task).r st.r := by
  rcases task with ⟨ar, φ, k, z, w⟩
  unfold chainStepG4
  dsimp only
  split_ifs with h
  · have hsw := ms_switch_match φ k st.C h.1 st.hC st.r st.hr st.hroom
    have hfam := ms_switchFam φ k st.C h.1 st.hC st.r z w st.hr st.hroom h.2.1 h.2.2
    have hC1 : 1 ≤ switchC φ k st.C := (switch_spec φ k st.C h.1 st.hC).1
    have hcost := ms_binSearch_cost_le (d := switchD φ k st.C) h.1 h.2.1
    have hroom_bs := msLe_trans hcost
      (msLe_trans (ms_poly_lt_twoPow_div 3 (k + switchD φ k st.C) _ hC1).1 hsw.2.2)
    have hbs := ms_binSearch hfam.1 hsw.1 hroom_bs
    exact ms_matchExt_trans hbs.2.1 hsw.2.1
  · exact ms_matchExt_refl st.hr

private theorem chain_step_ext (s : ℕ) : msMatchExt mNs (chain (s + 1)).r (chain s).r := by
  change msMatchExt mNs (chainStep s (chain s)).r (chain s).r
  unfold chainStep
  split
  · exact chainStepG1_ext _ _
  · exact chainStepG2_ext _ _
  · exact chainStepG3_ext _ _
  · exact chainStepG4_ext _ _

private theorem chain_ext_le {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    msMatchExt mNs (chain s₂).r (chain s₁).r := by
  induction h with
  | refl => exact ms_matchExt_refl (chain s₁).hr
  | step _ ih => exact ms_matchExt_trans (chain_step_ext _) ih

private theorem exists_step_G1 (p : MStar) (hp : msLt p (msAdd mNs msOne)) :
    ∃ s h, msMatchEdge mNs (chain s).r p h := by
  obtain ⟨q, hq⟩ := enumG1_surj p
  let s := 4 * q
  have hmod : s % 4 = 0 := by omega
  have hdiv : s / 4 = q := by omega
  have hcard_lt : msLt (msMatchCard mNs (chain s).r) mNs :=
    ms_lt_of_sub_pos (msLt_of_lt_of_le (ms_zero_lt_twoPow _) (chain s).hroom)
  have hspec := ms_extPigeon (chain s).hr hcard_lt hp
  refine ⟨s + 1, msExtPigeonHole mNs (chain s).r p, ?_⟩
  have hr_eq : (chain (s + 1)).r = msExtPigeonMatch mNs (chain s).r p := by
    change (chainStep s (chain s)).r = _
    simp only [chainStep, hmod, hdiv, hq]
    unfold chainStepG1
    rw [dite_eq_left_of_eq_true (eq_true hp)]
  rw [hr_eq]
  exact hspec.2.2.2

private theorem exists_step_G2 (t : MStar) (d : ℕ) (ht : msIsTree mNs t)
    (hd : msLe (msTreeDepth mNs t) (msPow nNs (msNat d))) :
    ∃ s b, msTreeReaches mNs t (chain s).r b := by
  obtain ⟨q, hq⟩ := enumG2_surj (t, d)
  let s := 4 * q + 1
  have hmod : s % 4 = 1 := by omega
  have hdiv : s / 4 = q := by omega
  have hroom_t : msLe (msTreeDepth mNs t) (msSub mNs (msMatchCard mNs (chain s).r)) := by
    have h1 : msLe (msTreeDepth mNs t) (msMul (msNat 1) (msPow nNs (msNat d))) := by
      rw [← ms_pow_eq_one_mul_pow]; exact hd
    exact msLe_trans h1
      (msLe_trans (ms_poly_lt_twoPow_div 1 d (chain s).C (chain s).hC).1 (chain s).hroom)
  have hspec := ms_decideTree ht (chain s).hr hroom_t
  refine ⟨s + 1, msDecideTreeVal mNs t (chain s).r, ?_⟩
  have hr_eq : (chain (s + 1)).r = msDecideTreeMatch mNs t (chain s).r := by
    change (chainStep s (chain s)).r = _
    simp only [chainStep, hmod, hdiv, hq]
    unfold chainStepG2
    rw [dite_eq_left_of_eq_true (eq_true ⟨ht, hd⟩)]
  rw [hr_eq]
  exact hspec.2.2.2

private theorem exists_step_G4 {ar : ℕ} (φ : RelFormula (ar + 1)) (k : ℕ) (hk : 1 ≤ k)
    (z : MStar) (w : Fin ar → MStar)
    (hz : msLt z (msTwoPow (msPow nNs (msNat k))))
    (hw : ∀ i, msLt (w i) (msTwoPow (msPow nNs (msNat k)))) :
    ∃ (s : ℕ) (r₁ : MStar) (d : ℕ) (f : MStar),
      msMatchExt mNs (chain s).r r₁ ∧
      (∀ x, msLe x z →
        msTreeRep φ mNs (msPow nNs (msNat d)) r₁ (msFamGet mNs z f x) (Fin.cons x w)) ∧
      (msTreeReaches mNs (msFamGet mNs z f msZero) (chain s).r msZero ∨
       msTreeReaches mNs (msFamGet mNs z f z) (chain s).r msOne ∨
       ∃ y, msLt y z ∧
         msTreeReaches mNs (msFamGet mNs z f y) (chain s).r msOne ∧
         msTreeReaches mNs (msFamGet mNs z f (msAdd y msOne)) (chain s).r msZero) := by
  obtain ⟨q, hq⟩ := enumG4_surj ⟨ar, φ, k, z, w⟩
  let s := 4 * q + 3
  have hmod : s % 4 = 3 := by omega
  have hdiv : s / 4 = q := by omega
  let st := chain s
  have hsw := ms_switch_match φ k st.C hk st.hC st.r st.hr st.hroom
  have hfam := ms_switchFam φ k st.C hk st.hC st.r z w st.hr st.hroom hz hw
  have hC1 : 1 ≤ switchC φ k st.C := (switch_spec φ k st.C hk st.hC).1
  let r₁ := msSwitchMatch φ k st.C nNs st.r
  let f := msSwitchFam φ k st.C nNs st.r z w
  let d₁ := switchD φ k st.C
  have hcost := ms_binSearch_cost_le (d := d₁) hk hz
  have hroom_bs : msLe (msMul (msAdd (msLen z) (msNat 2)) (msPow nNs (msNat d₁)))
      (msSub mNs (msMatchCard mNs r₁)) :=
    msLe_trans hcost (msLe_trans (ms_poly_lt_twoPow_div 3 (k + d₁) _ hC1).1 hsw.2.2)
  have hbs := ms_binSearch hfam.1 hsw.1 hroom_bs
  have hr_eq : (chain (s + 1)).r = msBinSearchMatch mNs z (msPow nNs (msNat d₁)) f r₁ := by
    change (chainStep s st).r = _
    simp only [chainStep, hmod, hdiv, hq]
    unfold chainStepG4
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true ⟨hk, hz, hw⟩)]
  refine ⟨s + 1, r₁, d₁, f, ?_, hfam.2, ?_⟩
  · rw [hr_eq]; exact hbs.2.1
  · rw [hr_eq]
    rcases hbs.2.2.2 with h0 | hz1 | ⟨hylt, hy1, hy0⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl hz1)
    · exact Or.inr (Or.inr ⟨msBinSearchWit mNs z (msPow nNs (msNat d₁)) f r₁, hylt, hy1, hy0⟩)

/-! ## Generic relation `RGen`, Truth Lemma, and `RelFormula` induction -/

/-- The pure-arithmetic cut structure (used to evaluate `BATerm` and `RelFormula` without
circularity with `DefSet`). -/
@[expose] noncomputable def msCutArith : TwoSortedStruct CutElem Unit :=
  mkCutStruct ⟨()⟩ (fun _ _ => False)

/-- The standard oracles restricted to `CutElem`. -/
@[expose] def cutOracles (k : ℕ) (x : CutElem) : Prop :=
  msOracle k x.1

/-- The generic PHP relation $R_{\mathrm{gen}}$ defined as the union of all edges appearing along
the generic forcing chain `chain`. -/
def RGen (x : CutElem) : Prop :=
  ∃ s p h, x.1 = msPair p h ∧ msMatchEdge mNs (chain s).r p h

private theorem r_gen_pair_iff {p h : MStar} (x : CutElem) (hx : x.1 = msPair p h) :
    RGen x ↔ ∃ s, msMatchEdge mNs (chain s).r p h := by
  constructor
  · rintro ⟨s, p', h', heq, hedge⟩
    rw [hx] at heq
    obtain ⟨rfl, rfl⟩ := msPair_injective heq
    exact ⟨s, hedge⟩
  · rintro ⟨s, hedge⟩
    exact ⟨s, p, h, hx, hedge⟩

private theorem eval_bat_msCutArith {n : ℕ} (v : Fin n → CutElem) (t : BATerm n) :
    (t.eval msCutArith v).1 = t.eval msArithStruct (fun i => (v i).1) :=
  eval_bat_mkCutStruct _ _ v t

/-- Truth Lemma for `RelFormula` over `RGen`: if a decision tree `T` represents `φ(v)` over a
condition `r` extended by `(chain s').r`, and `T` reaches leaf `1` (resp. `0`) under `(chain s').r`,
then `φ(v)` holds (resp. fails) in `(CutElem, cutOracles, RGen)`. -/
private theorem truth_lemma {ar : ℕ} (φ : RelFormula ar) :
    ∀ {d : ℕ} {r T : MStar} {s' : ℕ} {v : Fin ar → CutElem},
      msMatchExt mNs (chain s').r r →
      msTreeRep φ mNs (msPow nNs (msNat d)) r T (fun i => (v i).1) →
      (msTreeReaches mNs T (chain s').r msOne →
        φ.eval msCutArith cutOracles RGen v) ∧
      (msTreeReaches mNs T (chain s').r msZero →
        ¬ φ.eval msCutArith cutOracles RGen v) := by
  induction φ with
  | eq t₁ t₂ =>
    intro d r T s' v hext hrep
    have h := ms_treeRep_eq hrep hext
    rw [RelFormula.eval_eq]
    refine ⟨fun h1 => Subtype.ext ?_, fun h0 heq => h.2 h0 ?_⟩
    · rw [eval_bat_msCutArith, eval_bat_msCutArith]; exact h.1 h1
    · rw [← eval_bat_msCutArith, ← eval_bat_msCutArith]; exact congrArg Subtype.val heq
  | le t₁ t₂ =>
    intro d r T s' v hext hrep
    have h := ms_treeRep_le hrep hext
    change (msTreeReaches mNs T (chain s').r msOne →
        msLe (t₁.eval msCutArith v).1 (t₂.eval msCutArith v).1) ∧
      (msTreeReaches mNs T (chain s').r msZero →
        ¬ msLe (t₁.eval msCutArith v).1 (t₂.eval msCutArith v).1)
    simp only [eval_bat_msCutArith]
    exact h
  | memU k t =>
    intro d r T s' v hext hrep
    have h := ms_treeRep_memU hrep hext
    simp only [RelFormula.eval_memU, cutOracles, eval_bat_msCutArith]
    exact h
  | memR t =>
    intro d r T s' v hext hrep
    rw [RelFormula.eval_memR]
    constructor
    · intro hr1
      have hmt := ms_treeRep_memR_true hrep hext hr1
      refine ⟨s', _, _, ?_, hmt.2⟩
      rw [eval_bat_msCutArith]; exact hmt.1
    · intro hr0 hmem
      rcases hmem with ⟨s₂, p, h, hpair, hedge⟩
      rw [eval_bat_msCutArith] at hpair
      have hbd := ms_matchEdge_bounds hedge
      have hmf := ms_treeRep_memR_false hrep hext hr0 hbd.1 hbd.2 hpair
      let s₃ := max s' s₂
      have hm1 := ms_matchEdge_mono (chain_ext_le (le_max_left s' s₂)) hmf.2
      have hm2 := ms_matchEdge_mono (chain_ext_le (le_max_right s' s₂)) hedge
      exact hmf.1 (ms_matchEdge_single hm1 hm2)
  | bot =>
    intro d r T s' v hext hrep
    exact ⟨fun hr1 => (ms_treeRep_bot hrep hext hr1).elim, fun _ h => h⟩
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro d r T s' v hext hrep
    obtain ⟨hrep1, hrep2, htr, hfl⟩ := ms_treeRep_imp hrep
    have h1 := ih₁ hext hrep1
    have h2 := ih₂ hext hrep2
    rw [RelFormula.eval_imp]
    constructor
    · intro hr1 hφ1
      rcases htr (chain s').r hext hr1 with h10 | h21
      · exact (h1.2 h10 hφ1).elim
      · exact h2.1 h21
    · intro hr0 himp
      obtain ⟨h11, h20⟩ := hfl (chain s').r hext hr0
      exact h2.2 h20 (himp (h1.1 h11))
  | bAllNum bnd ψ ih =>
    intro d r T s' v hext hrep
    rw [RelFormula.eval_bAllNum]
    constructor
    · intro hr1 a ⟨hle, hne⟩
      have halt : msLt a.1 (bnd.eval msArithStruct (fun i => (v i).1)) := by
        have hv := eval_bat_msCutArith v bnd
        exact ⟨hv ▸ hle, fun heq => hne (Subtype.ext (heq.trans hv.symm))⟩
      have hsub := ms_treeRep_bAllNum_sub hrep halt
      have hisTree := ms_treeRep_isTree hsub
      obtain ⟨s₂, b, hreach2⟩ := exists_step_G2 _ d hisTree.1 hisTree.2
      let s₃ := max s' s₂
      have hext3 : msMatchExt mNs (chain s₃).r (chain s').r :=
        chain_ext_le (le_max_left s' s₂)
      have hreach3 : msTreeReaches mNs (msBAllSub bnd ψ mNs (msPow nNs (msNat d)) r T a.1
          (fun i => (v i).1)) (chain s₃).r b :=
        ms_treeReaches_mono (chain_ext_le (le_max_right s' s₂)) hreach2
      rcases ms_treeReaches_bool hreach3 with hb0 | hb1
      · rw [hb0] at hreach3
        exact (ms_treeRep_bAllNum_true hrep hext hr1 halt hext3 hreach3).elim
      · rw [hb1] at hreach3
        have hcons : (fun i => (Fin.cons (α := fun _ => CutElem) a v i).1) =
            Fin.cons a.1 (fun i => (v i).1) := by
          ext i; refine Fin.cases rfl (fun _ => rfl) i
        rw [← hcons] at hsub
        exact (ih (ms_matchExt_trans hext3 hext) hsub).1 hreach3
    · intro hr0 hall
      obtain ⟨hxlt, hreach0⟩ := ms_treeRep_bAllNum_false hrep hext hr0
      let x := msBAllWit bnd ψ mNs (msPow nNs (msNat d)) r T (chain s').r (fun i => (v i).1)
      let hbnd_cut : CutElem := bnd.eval msCutArith v
      have hxle_cut : msLe x hbnd_cut.1 := by
        dsimp only [hbnd_cut]; rw [eval_bat_msCutArith]; exact hxlt.1
      let xCut : CutElem := ⟨x, cut_downward hxle_cut⟩
      have hx_lt_bnd :
          msCutArith.le xCut (bnd.eval msCutArith v) ∧ xCut ≠ bnd.eval msCutArith v := by
        refine ⟨hxle_cut, fun heq => hxlt.2 ?_⟩
        have hval := congrArg Subtype.val heq
        rwa [eval_bat_msCutArith] at hval
      have hsub := ms_treeRep_bAllNum_sub hrep hxlt
      have hcons : (fun i => (Fin.cons (α := fun _ => CutElem) xCut v i).1) =
          Fin.cons x (fun i => (v i).1) := by
        ext i; refine Fin.cases rfl (fun _ => rfl) i
      rw [← hcons] at hsub
      exact (ih hext hsub).2 hreach0 (hall xCut hx_lt_bnd)

/-- Bounded induction for every `RelFormula` on `(CutElem, cutOracles, RGen)`. -/
theorem relFormula_ind {ar : ℕ} (φ : RelFormula (ar + 1)) (v : Fin ar → CutElem) (z : CutElem)
    (h0 : φ.eval msCutArith cutOracles RGen (Fin.cons cutZero v))
    (hstep : ∀ y : CutElem, (msLe y.1 z.1 ∧ y ≠ z) →
      φ.eval msCutArith cutOracles RGen (Fin.cons y v) →
      φ.eval msCutArith cutOracles RGen (Fin.cons (cutAdd y cutOne) v)) :
    φ.eval msCutArith cutOracles RGen (Fin.cons z v) := by
  obtain ⟨k, hk, hbd⟩ := cut_exists_common_bound (Fin.cons z v)
  have hz : msLt z.1 (msTwoPow (msPow nNs (msNat k))) := hbd 0
  have hw : ∀ i : Fin ar, msLt (v i).1 (msTwoPow (msPow nNs (msNat k))) := fun i => hbd i.succ
  obtain ⟨s, r₁, d, f, hext, hfam, hcases⟩ :=
    exists_step_G4 φ k hk z.1 (fun i => (v i).1) hz hw
  have hcons_val : ∀ x : CutElem,
      (fun i => (Fin.cons (α := fun _ => CutElem) x v i).1) =
        Fin.cons x.1 (fun i => (v i).1) :=
    fun x => by ext i; refine Fin.cases rfl (fun _ => rfl) i
  rcases hcases with hzero | htop | ⟨y, hylt, hy1, hy0⟩
  · have hrep0 : msTreeRep φ mNs (msPow nNs (msNat d)) r₁ (msFamGet mNs z.1 f msZero)
        (fun i => (Fin.cons (α := fun _ => CutElem) cutZero v i).1) := by
      rw [hcons_val cutZero]; exact hfam msZero (ms_zero_le z.1)
    exact ((truth_lemma φ hext hrep0).2 hzero h0).elim
  · have hrepz : msTreeRep φ mNs (msPow nNs (msNat d)) r₁ (msFamGet mNs z.1 f z.1)
        (fun i => (Fin.cons (α := fun _ => CutElem) z v i).1) := by
      rw [hcons_val z]; exact hfam z.1 (msLe_refl z.1)
    exact (truth_lemma φ hext hrepz).1 htop
  · let yCut : CutElem := ⟨y, cut_downward hylt.1⟩
    have hy_le : msLe y z.1 := hylt.1
    have hy1_le : msLe (msAdd y msOne) z.1 := ms_add_one_le_of_lt hylt
    have hrepy : msTreeRep φ mNs (msPow nNs (msNat d)) r₁ (msFamGet mNs z.1 f y)
        (fun i => (Fin.cons (α := fun _ => CutElem) yCut v i).1) := by
      rw [hcons_val yCut]; exact hfam y hy_le
    have hrepy1 : msTreeRep φ mNs (msPow nNs (msNat d)) r₁
        (msFamGet mNs z.1 f (msAdd y msOne))
        (fun i => (Fin.cons (α := fun _ => CutElem) (cutAdd yCut cutOne) v i).1) := by
      rw [hcons_val (cutAdd yCut cutOne)]; exact hfam (msAdd y msOne) hy1_le
    have hφy := (truth_lemma φ hext hrepy).1 hy1
    have hnφy1 := (truth_lemma φ hext hrepy1).2 hy0
    exact (hnφy1 (hstep yCut ⟨hy_le, fun heq => hylt.2 (congrArg Subtype.val heq)⟩ hφy)).elim

/-! ## Definable sets `DefSet`, `ForcingModel`, and compilation of `Σ^{1,b}_0` formulas -/

/-- Second-sort objects of `ForcingModel`: sets of `CutElem` definable by a `RelFormula`
($\Sigma^b_\infty(R, \vec U)$) with parameters from `CutElem`. -/
structure DefSet where
  /-- Number of first-order parameters from `CutElem`. -/
  ar : ℕ
  /-- Defining relativized bounded formula with `ar + 1` free variables. -/
  form : RelFormula (ar + 1)
  /-- Tuple of parameters from `CutElem`. -/
  params : Fin ar → CutElem

/-- Membership of `x : CutElem` in a definable set `A : DefSet`. -/
@[expose] def defSetMem (x : CutElem) (A : DefSet) : Prop :=
  A.form.eval msCutArith cutOracles RGen (Fin.cons x A.params)

/-- The two-sorted forcing model `ForcingModel` on `(CutElem, DefSet)`. -/
@[expose] noncomputable def ForcingModel : TwoSortedStruct CutElem DefSet :=
  mkCutStruct ⟨⟨0, .bot, Fin.elim0⟩⟩ defSetMem

/-- Evaluating a `BATerm` in `ForcingModel` agrees with its value in `msArithStruct`. -/
theorem eval_bat_forcing_val {n : ℕ} (t : BATerm n) (v : Fin n → CutElem) :
    (t.eval ForcingModel v).1 = t.eval msArithStruct (fun i => (v i).1) :=
  eval_bat_mkCutStruct _ _ v t

private def totalParams : ∀ {m : ℕ}, (Fin m → DefSet) → ℕ
  | 0, _ => 0
  | _ + 1, V => (V 0).ar + totalParams (fun j => V j.succ)

private def paramOffset : ∀ {m : ℕ}, (Fin m → DefSet) → Fin m → ℕ
  | 0, _, j => Fin.elim0 j
  | _ + 1, V, j => Fin.cases 0 (fun j' => (V 0).ar + paramOffset (fun k => V k.succ) j') j

private theorem paramOffset_add_le : ∀ {m : ℕ} (V : Fin m → DefSet) (j : Fin m),
    paramOffset V j + (V j).ar ≤ totalParams V
  | 0, _, j => Fin.elim0 j
  | _ + 1, V, j => by
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp [paramOffset, totalParams]
    · simp only [paramOffset, totalParams, Fin.cases_succ]
      have ih := paramOffset_add_le (fun k => V k.succ) j'
      omega

private def packParams : ∀ {m : ℕ} (V : Fin m → DefSet), Fin (totalParams V) → CutElem
  | 0, _, i => Fin.elim0 i
  | _ + 1, V, i => Fin.append (V 0).params (packParams (fun j => V j.succ)) i

private theorem packParams_get : ∀ {m : ℕ} (V : Fin m → DefSet) (j : Fin m) (r : Fin (V j).ar)
    (idx : Fin (totalParams V)), idx.1 = paramOffset V j + r.1 →
    packParams V idx = (V j).params r
  | 0, _, j, _, _, _ => Fin.elim0 j
  | _ + 1, V, j, r, idx, hidx => by
    refine Fin.cases (motive := fun j => ∀ (r : Fin (V j).ar) (idx : Fin (totalParams V)),
      idx.1 = paramOffset V j + r.1 → packParams V idx = (V j).params r)
      (fun r idx hidx => ?_) (fun j' r idx hidx => ?_) j r idx hidx
    · have h1 : idx = Fin.castAdd (totalParams (fun k => V k.succ)) r := by
        ext; simpa [paramOffset] using hidx
      rw [h1]; exact Fin.append_left _ _ _
    · have hlt : paramOffset (fun k => V k.succ) j' + r.1 < totalParams (fun k => V k.succ) :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.2 _) (paramOffset_add_le (fun k => V k.succ) j')
      let idx' : Fin (totalParams (fun k => V k.succ)) :=
        ⟨paramOffset (fun k => V k.succ) j' + r.1, hlt⟩
      have h1 : idx = Fin.natAdd (V 0).ar idx' := by
        ext; simp only [Fin.val_natAdd, idx']
        simp only [paramOffset, Fin.cases_succ] at hidx; omega
      rw [h1]
      exact (Fin.append_right _ _ _).trans (packParams_get (fun k => V k.succ) j' r idx' rfl)

private def compileFormula {m : ℕ} (V : Fin m → DefSet) :
    ∀ {n : ℕ}, Formula n m → RelFormula (n + totalParams V)
  | _, .eq t₁ t₂ => .eq (t₁.relabel (Fin.castAdd _)) (t₂.relabel (Fin.castAdd _))
  | _, .le t₁ t₂ => .le (t₁.relabel (Fin.castAdd _)) (t₂.relabel (Fin.castAdd _))
  | n, .mem t j =>
    (V j).form.substNum
      (Fin.cons (α := fun _ => BATerm (n + totalParams V)) (t.relabel (Fin.castAdd _))
        (fun r : Fin (V j).ar =>
          BATerm.var ⟨n + (paramOffset V j + r.1), by
            have h1 := paramOffset_add_le V j; have h2 := r.2; omega⟩))
  | _, .bot => .bot
  | _, .imp φ ψ => .imp (compileFormula V φ) (compileFormula V ψ)
  | n, .allNum (.imp (.imp (.imp (.le _ bndW) _) _) ψ) =>
    .bAllNum ((bndW.subst0 BATerm.zero).relabel (Fin.castAdd _))
      ((compileFormula V ψ).relabel (Fin.cast (Nat.succ_add n (totalParams V))))
  | _, .allNum _ => .bot
  | _, .allSet _ => .bot

private theorem fin_cons_append_cast {α : Type*} {n p : ℕ} (a : α)
    (v : Fin n → α) (ps : Fin p → α) :
    Fin.cons (α := fun _ => α) a (Fin.append v ps) ∘ Fin.cast (Nat.succ_add n p) =
      Fin.append (Fin.cons a v) ps := by
  ext ⟨k, hk⟩
  by_cases h0 : k = 0
  · subst h0
    have hL : Fin.cast (Nat.succ_add n p) (⟨0, hk⟩ : Fin (n + 1 + p)) = 0 := rfl
    have hR : (⟨0, hk⟩ : Fin (n + 1 + p)) = Fin.castAdd p (0 : Fin (n + 1)) := rfl
    change Fin.cons (α := fun _ => α) a (Fin.append v ps)
      (Fin.cast (Nat.succ_add n p) ⟨0, hk⟩) = _
    rw [hL, hR, Fin.cons_zero, Fin.append_left, Fin.cons_zero]
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hL : Fin.cast (Nat.succ_add n p) (⟨k' + 1, hk⟩ : Fin (n + 1 + p)) =
        Fin.succ ⟨k', by omega⟩ := rfl
    change Fin.cons (α := fun _ => α) a (Fin.append v ps)
      (Fin.cast (Nat.succ_add n p) ⟨k' + 1, hk⟩) = _
    rw [hL, Fin.cons_succ]
    by_cases hkn : k' < n
    · have h1 : (⟨k', by omega⟩ : Fin (n + p)) = Fin.castAdd p ⟨k', hkn⟩ := rfl
      have h2 : (⟨k' + 1, hk⟩ : Fin (n + 1 + p)) =
          Fin.castAdd p (Fin.succ ⟨k', hkn⟩) := rfl
      rw [h1, h2, Fin.append_left, Fin.append_left, Fin.cons_succ]
    · have h1 : (⟨k', by omega⟩ : Fin (n + p)) = Fin.natAdd n ⟨k' - n, by omega⟩ := by
        ext; dsimp; omega
      have h2 : (⟨k' + 1, hk⟩ : Fin (n + 1 + p)) =
          Fin.natAdd (n + 1) ⟨k' - n, by omega⟩ := by
        ext; dsimp; omega
      rw [h1, h2, Fin.append_right, Fin.append_right]

private theorem eval_bat_forcing_eq_arith {n : ℕ} (v : Fin n → CutElem) (t : BATerm n) :
    t.eval ForcingModel v = t.eval msCutArith v := by
  apply Subtype.ext
  rw [ForcingModel, msCutArith, eval_bat_mkCutStruct, eval_bat_mkCutStruct]

private theorem eval_pair_ms {ar : ℕ} (v : Fin ar → MStar) (t₁ t₂ : BATerm ar) :
    (BATerm.pair t₁ t₂).eval msArithStruct v =
      msPair (t₁.eval msArithStruct v) (t₂.eval msArithStruct v) := by
  have ht := transfer_univ (k := ar)
    (batToMetaTerm (fun i => mv i) (BATerm.pair t₁ t₂) ='
      mPair (batToMetaTerm (fun i => mv i) t₁) (batToMetaTerm (fun i => mv i) t₂))
    (fun w => by
      simp only [BoundedFormula.realize_bdEqual, realize_batToMetaTerm_nat, realize_mPair_nat,
        realize_mv_nat, eval_pair_std]) v
  simp only [BoundedFormula.realize_bdEqual, realize_batToMetaTerm_ms, realize_mPair_ms,
    realize_mv_ms] at ht
  exact ht

private theorem pairVal_msCutArith_val (i j : CutElem) :
    (pairVal msCutArith i j).1 = msPair i.1 j.1 := by
  have h : pairVal msCutArith i j =
      (BATerm.pair (BATerm.var (n := 2) 0) (BATerm.var 1)).eval msCutArith ![i, j] := rfl
  rw [h, eval_bat_msCutArith, eval_pair_ms]
  rfl

private theorem pairVal_forcing_val (i j : CutElem) :
    (pairVal ForcingModel i j).1 = msPair i.1 j.1 := by
  have h : pairVal ForcingModel i j =
      (BATerm.pair (BATerm.var (n := 2) 0) (BATerm.var 1)).eval ForcingModel ![i, j] := rfl
  rw [h, eval_bat_forcing_eq_arith, eval_bat_msCutArith, eval_pair_ms]
  rfl

private theorem compileFormula_eval {n m : ℕ} (V : Fin m → DefSet) {φ : Formula n m}
    (hσ : IsSigma1b0 φ) (v : Fin n → CutElem) :
    (compileFormula V φ).eval msCutArith cutOracles RGen (Fin.append v (packParams V)) ↔
      φ.Realize ForcingModel v V := by
  induction hσ with
  | eq t₁ t₂ =>
    simp only [compileFormula, RelFormula.eval_eq, Formula.realize_eq, BATerm.eval_relabel,
      eval_bat_forcing_eq_arith]
    have hcomp : Fin.append v (packParams V) ∘ Fin.castAdd (totalParams V) = v := by
      ext i; simp [Fin.append_left]
    rw [hcomp]
  | le t₁ t₂ =>
    simp only [compileFormula, RelFormula.eval_le, Formula.realize_le, BATerm.eval_relabel,
      eval_bat_forcing_eq_arith]
    have hcomp : Fin.append v (packParams V) ∘ Fin.castAdd (totalParams V) = v := by
      ext i; simp [Fin.append_left]
    rw [hcomp]; rfl
  | @mem n' m' t j =>
    simp only [compileFormula, RelFormula.eval_substNum, Formula.realize_mem]
    have hvec : (fun i : Fin ((V j).ar + 1) =>
        BATerm.eval msCutArith (Fin.append v (packParams V))
          (Fin.cons (α := fun _ => BATerm (n' + totalParams V))
            (t.relabel (Fin.castAdd (totalParams V)))
            (fun r : Fin (V j).ar =>
              BATerm.var ⟨n' + (paramOffset V j + r.1), by
                have h1 := paramOffset_add_le V j; have h2 := r.2; omega⟩) i)) =
        Fin.cons (t.eval ForcingModel v) (V j).params := by
      ext i
      refine Fin.cases ?_ (fun r => ?_) i
      · simp only [Fin.cons_zero, BATerm.eval_relabel, eval_bat_forcing_eq_arith]
        congr 1; ext a; simp [Fin.append_left]
      · simp only [Fin.cons_succ, BATerm.eval_var]
        have hidx : (⟨n' + (paramOffset V j + r.1), by
            have h1 := paramOffset_add_le V j; have h2 := r.2; omega⟩ :
            Fin (n' + totalParams V)) =
            Fin.natAdd n' ⟨paramOffset V j + r.1,
              Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.2 _) (paramOffset_add_le V j)⟩ := rfl
        rw [hidx, Fin.append_right]
        exact packParams_get V j r _ rfl
    rw [hvec]; rfl
  | bot => rfl
  | imp _ _ ih₁ ih₂ =>
    simp only [compileFormula, RelFormula.eval_imp, Formula.realize_imp, ih₁ V v, ih₂ V v]
  | @bAllNum n' m' bnd ψ _ ih =>
    rw [Formula.realize_bAllNum]
    have hcomp_eq : compileFormula V (Formula.bAllNum bnd ψ) =
        RelFormula.bAllNum ((bnd.weaken.subst0 BATerm.zero).relabel (Fin.castAdd _))
          ((compileFormula V ψ).relabel (Fin.cast (Nat.succ_add n' (totalParams V)))) := rfl
    rw [hcomp_eq]
    simp only [RelFormula.eval_bAllNum, RelFormula.eval_relabel, BATerm.eval_relabel,
      BATerm.eval_subst0, BATerm.eval_weaken]
    have hcomp : Fin.append v (packParams V) ∘ Fin.castAdd (totalParams V) = v := by
      ext i; simp [Fin.append_left]
    rw [hcomp, ← eval_bat_forcing_eq_arith]
    refine forall_congr' fun a => imp_congr_right fun _ => ?_
    rw [fin_cons_append_cast, ih V (Fin.cons a v)]

/-! ## Satisfaction of `V02`, `∀Σ̃¹ᵇ₁(ℕ)`, `¬PHP`, and `compFormula` in `ForcingModel` -/

/-- `ForcingModel` satisfies all axioms of $V^0_2 = \mathrm{BASIC} + \Sigma^{1,b}_0\text{-IND} +
\Sigma^{1,b}_0\text{-CA}$. -/
theorem forcingModel_models_V02 : ForcingModel.Models V02 := by
  intro σ hσ
  rcases hσ with (hB | ⟨n, m, φ, hsig, rfl⟩) | ⟨n, m, φ, hsig, rfl⟩
  · exact cut_models_BASIC _ _ σ hB
  · rw [realize_indAxiom]
    intro v V z h0 hstep
    let ψ : RelFormula ((n + totalParams V) + 1) :=
      (compileFormula V φ).relabel (Fin.cast (Nat.succ_add n (totalParams V)))
    have hiff : ∀ x : CutElem,
        ψ.eval msCutArith cutOracles RGen (Fin.cons x (Fin.append v (packParams V))) ↔
        φ.Realize ForcingModel (Fin.cons x v) V := fun x => by
      simp only [ψ, RelFormula.eval_relabel, fin_cons_append_cast]
      exact compileFormula_eval V hsig (Fin.cons x v)
    exact (hiff z).mp (relFormula_ind ψ (Fin.append v (packParams V)) z ((hiff cutZero).mpr h0)
      (fun y hy hφy => (hiff (cutAdd y cutOne)).mpr (hstep y hy ((hiff y).mp hφy))))
  · rw [realize_caAxiom]
    intro v V b
    let Y : DefSet :=
      ⟨n + totalParams V,
        (compileFormula V φ).relabel (Fin.cast (Nat.succ_add n (totalParams V))),
        Fin.append v (packParams V)⟩
    refine ⟨Y, fun x _ => ?_⟩
    change Y.form.eval msCutArith cutOracles RGen (Fin.cons x Y.params) ↔ _
    simp only [Y, RelFormula.eval_relabel, fin_cons_append_cast]
    exact compileFormula_eval V hsig (Fin.cons x v)

private noncomputable def cutPackTuple : ∀ {r : ℕ}, (Fin r → CutElem) → CutElem
  | 0, _ => cutZero
  | _ + 1, v => pairVal msCutArith (v 0) (cutPackTuple (fun i => v i.succ))

private theorem cutPackTuple_val : ∀ {r : ℕ} (v : Fin r → CutElem),
    (cutPackTuple v).1 = msPackTuple (fun i => (v i).1)
  | 0, _ => rfl
  | _ + 1, v => by
    change (pairVal msCutArith (v 0) (cutPackTuple (fun i => v i.succ))).1 =
      msPair (v 0).1 (msPackTuple (fun i => (v i.succ).1))
    rw [pairVal_msCutArith_val, cutPackTuple_val]

/-- `ForcingModel` satisfies every sentence in $\forall\tilde\Sigma^{1,b}_1(\mathbb{N})$. -/
theorem forcingModel_models_forallSigmaTilde1b1True :
    ForcingModel.Models ForallSigmaTilde1b1True := by
  intro σ hσ
  rcases hσ with ⟨⟨r, k, ψ, hsig, rfl⟩, htrue⟩
  rw [Formula.realize_allNumIter] at htrue ⊢
  intro v
  rw [Formula.realize_exSetIter]
  have hsat : ∀ w : Fin r → ℕ, ∃ V : Fin k → BddSet, ψ.Realize StdModel w V := fun w =>
    (Formula.realize_exSetIter StdModel w ψ).mp (htrue w)
  let V : Fin k → DefSet := fun j =>
    ⟨1, .memU (oracleIdxOf ψ)
        (BATerm.pair (BATerm.natConst j.1) (BATerm.pair (BATerm.var 1) (BATerm.var 0))),
      ![cutPackTuple v]⟩
  refine ⟨V, cut_oracle_forallSigmaTilde1b1 _ _ ψ hsig hsat v V fun j y => ?_⟩
  change msOracle (oracleIdxOf ψ)
      ((BATerm.pair (BATerm.natConst j.1) (BATerm.pair (BATerm.var 1) (BATerm.var 0))).eval
        msCutArith (Fin.cons y ![cutPackTuple v])).1 ↔ _
  rw [eval_bat_msCutArith, eval_pair_ms, eval_pair_ms, eval_natConst_ms]
  change msOracle (oracleIdxOf ψ) (msPair (msNat j.1) (msPair (cutPackTuple v).1 y.1)) ↔ _
  rw [cutPackTuple_val]

/-- The nonstandard number $a = 2^{n_{\mathrm{ns}}} \in \mathrm{CutElem}$ at which `RDefSet`
violates $\mathrm{PHP}$. -/
@[expose] noncomputable def aCut : CutElem :=
  ⟨msTwoPow nNs, ⟨2, by omega, ms_twoPow_n_ns_lt_pow2⟩⟩

/-- The definable set $R \in \mathrm{DefSet}$ corresponding to the generic relation `RGen`. -/
@[expose] def RDefSet : DefSet :=
  ⟨0, .memR (BATerm.var 0), Fin.elim0⟩

private theorem ms_lt_twoPow_of_lt_m_ns {h : MStar} (hh : msLt h mNs) :
    msLt h (msTwoPow nNs) := by
  have ht := transfer_univ (k := 2)
    (mLt (mv 1) (mSub (mTwoPow (mv 0)) m1) ⟹ mLt (mv 1) (mTwoPow (mv 0)))
    (fun v => by
      simp only [BoundedFormula.realize_imp, realize_mLt_nat, realize_mSub_nat,
        realize_mTwoPow_nat, realize_m1_nat, realize_mv_nat]
      omega) ![nNs, h]
  simp only [BoundedFormula.realize_imp, realize_mLt_ms, realize_mSub_ms,
    realize_mTwoPow_ms, realize_m1_ms, realize_mv_ms] at ht
  exact ht hh

/-- In `ForcingModel`, `RDefSet` witnesses $\neg\mathrm{PHP}(2^{n_{\mathrm{ns}}}, R)$. -/
theorem forcingModel_negPhp :
    negPhpFormula.Realize ForcingModel ![aCut] ![RDefSet] := by
  rw [realize_negPhpFormula]
  have hmem_pair : ∀ (i j : CutElem),
      ForcingModel.mem (pairVal ForcingModel i j) RDefSet ↔
      ∃ s, msMatchEdge mNs (chain s).r i.1 j.1 := fun i j =>
    r_gen_pair_iff (pairVal ForcingModel i j) (pairVal_forcing_val i j)
  have hlt_a : ∀ (x : CutElem),
      (ForcingModel.le x aCut ∧ x ≠ aCut) ↔ msLt x.1 (msTwoPow nNs) := fun x =>
    ⟨fun ⟨hle, hne⟩ => ⟨hle, fun heq => hne (Subtype.ext heq)⟩,
     fun ⟨hle, hne⟩ => ⟨hle, fun heq => hne (congrArg Subtype.val heq)⟩⟩
  refine ⟨ms_one_le_twoPow_n_ns, ?_, ?_, ?_⟩
  · -- Totality on [0, 2^n)
    intro i hi
    have hip : msLt i.1 (msAdd mNs msOne) := by
      rw [ms_m_ns_add_one]; exact (hlt_a i).mp hi
    obtain ⟨s, h, hedge⟩ := exists_step_G1 i.1 hip
    have hbd := ms_matchEdge_bounds hedge
    have hlt_two : msLt h (msTwoPow nNs) := ms_lt_twoPow_of_lt_m_ns hbd.2
    let hCut : CutElem := ⟨h, cut_downward (x := h) (y := aCut) hlt_two.1⟩
    have hh1 : msLt (msAdd h msOne) (msTwoPow nNs) := ms_lt_add_one_iff_lt_m_ns.mpr hbd.2
    refine ⟨hCut, (hlt_a hCut).mpr hlt_two, ?_, (hmem_pair i hCut).mpr ⟨s, hedge⟩⟩
    exact ⟨hh1.1, fun heq => hh1.2 (congrArg Subtype.val heq)⟩
  · -- Single-valuedness
    intro i _ j₁ _ j₂ _ _ _ h1 h2
    obtain ⟨s₁, he1⟩ := (hmem_pair i j₁).mp h1
    obtain ⟨s₂, he2⟩ := (hmem_pair i j₂).mp h2
    let s := max s₁ s₂
    have he1' := ms_matchEdge_mono (chain_ext_le (le_max_left s₁ s₂)) he1
    have he2' := ms_matchEdge_mono (chain_ext_le (le_max_right s₁ s₂)) he2
    exact Subtype.ext (ms_matchEdge_single he1' he2')
  · -- Injectivity
    intro i₁ _ i₂ _ j _ _ h1 h2
    obtain ⟨s₁, he1⟩ := (hmem_pair i₁ j).mp h1
    obtain ⟨s₂, he2⟩ := (hmem_pair i₂ j).mp h2
    let s := max s₁ s₂
    have he1' := ms_matchEdge_mono (chain_ext_le (le_max_left s₁ s₂)) he1
    have he2' := ms_matchEdge_mono (chain_ext_le (le_max_right s₁ s₂)) he2
    exact Subtype.ext (ms_matchEdge_inj he1' he2')

/-- Definable set encoding the computation of machine `e` for `t` steps via `msOracle 0`. -/
@[expose] def compDefSet (e t : CutElem) : DefSet :=
  ⟨2, .memU 0 (BATerm.pair (BATerm.var 2) (BATerm.pair (BATerm.var 1) (BATerm.var 0))), ![e, t]⟩

/-- For every `e, t : CutElem`, `compDefSet e t` satisfies `compFormula(e, t, W)` in
`ForcingModel`. -/
theorem forcingModel_compDefSet (e t : CutElem) :
    compFormula.Realize ForcingModel ![e, t] ![compDefSet e t] := by
  refine cut_oracle0_comp _ _ e t (compDefSet e t) fun y => ?_
  change msOracle 0 ((BATerm.pair (BATerm.var 2)
      (BATerm.pair (BATerm.var 1) (BATerm.var 0))).eval msCutArith (Fin.cons y ![e, t])).1 ↔ _
  rw [eval_bat_msCutArith, eval_pair_ms, eval_pair_ms]
  rfl

/-- Single definable relation `ZDefSet t` whose `e`-th slice `{ y | ⟨e, y⟩ ∈ ZDefSet t }`
equals `compDefSet e t` (used in Lemma 2.2). -/
@[expose] def ZDefSet (t : CutElem) : DefSet :=
  ⟨1, .memU 0 (BATerm.pair (BATerm.var 1) (BATerm.var 0)), ![t]⟩

/-- For every `e, t, y : CutElem`, `⟨e, y⟩ ∈ ZDefSet t ↔ y ∈ compDefSet e t`. -/
theorem mem_Z_defSet_pair_iff (e t y : CutElem) :
    ForcingModel.mem (pairVal ForcingModel e y) (ZDefSet t) ↔
      ForcingModel.mem y (compDefSet e t) := by
  change msOracle 0 ((BATerm.pair (BATerm.var 1) (BATerm.var 0)).eval msCutArith
      (Fin.cons (pairVal ForcingModel e y) ![t])).1 ↔
    msOracle 0 ((BATerm.pair (BATerm.var 2) (BATerm.pair (BATerm.var 1) (BATerm.var 0))).eval
      msCutArith (Fin.cons y ![e, t])).1
  rw [eval_bat_msCutArith, eval_bat_msCutArith, eval_pair_ms, eval_pair_ms, eval_pair_ms]
  change msOracle 0 (msPair t.1 (pairVal ForcingModel e y).1) ↔
    msOracle 0 (msPair t.1 (msPair e.1 y.1))
  rw [pairVal_forcing_val]

end Papers.arxiv_2504_03320
