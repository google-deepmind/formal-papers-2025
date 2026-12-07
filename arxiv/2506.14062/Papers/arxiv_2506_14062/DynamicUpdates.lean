module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lilith Orion Hafner, Adriano Meligrana,
   "Exact and Efficient Sampling from Dynamic Discrete Distributions with Finite-Precision
   Weights", arXiv:2506.14062 (v2), https://arxiv.org/abs/2506.14062. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14062.Amortization
public import Papers.arxiv_2506_14062.DynamicSamplerState
public import Papers.arxiv_2506_14062.IntraLevel
public import Papers.arxiv_2506_14062.Model
public import Papers.arxiv_2506_14062.ShiftPolicy

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamic Weight Updates, Banded Summary Repair, and Amortized Space/Time Guarantees

Formalizes incremental dynamic weight deletions and insertions on `EBUSSampler`, Appendix B banded
summary restoration under downward global shifts, amortized $O(1)$ update work, dynamic $O(n)$
space preservation, and $O(n)$ single-pass construction (`arXiv:2506.14062v2`) in Lean with standard
Lean axioms.

## Main declarations
- `EBUSSampler`: `updateWeight`, `updateWeight_table`, `updateWeight_resizeMoves`,
  `updateWeight_weights`, `updateWeight_G_none`, `updateWeight_G_some`,
  `updateWeight_summaryUpdates_le`, `applyWeightUpdates`, `applyWeightUpdates_summaryUpdates_le`,
  `applyWeightUpdates_resizeMoves_le`, `applyWeightUpdates_totalWork_le`,
  `applyWeightUpdates_space_le`, `ofWeights`, `ofWeights_weights`, `ofWeights_resizeMoves_le`,
  `ofWeights_summaryUpdates_le`, `ofWeights_space_le`.

## Source correspondence
- `lineno-lipics-v2021-sample-article.tex`:
  - Sections 3.3–3.5 (`thm:global-shift-adjustments`, `thm:max-updated-levels`,
    and `thm:main-guarantee`).
  - Appendix B (`sec:restoration-levels`: `lem:exact-downward-shift`,
    `cor:repair-downward-shift`).

## Formalization notes
Downward-shift summary repair uses pre-insertion shift safety `s.isSafeShift` on `s.weights` for
untouched levels rather than post-insertion safety of `max G G'`; see
`Papers/arxiv-2506.14062/README.md` (`## Formalization Notes`, item 2).
-/

public section

namespace Papers.arxiv_2506_14062

open scoped BigOperators

namespace EBUSSampler

private abbrev Fmt (S : ShiftSchedule) (eMin : ℤ) : FloatFormat := S.toFloatFormat eMin

private abbrev fmtIdx (S : ShiftSchedule) (eMin : ℤ) (i : Fin S.N) : Fin (Fmt S eMin).N :=
  ⟨i.1, i.2⟩

private lemma option_normalizedWeight_eq_of_map {fmt : FloatFormat}
    {o₁ o₂ : Option (NormalizedWeight fmt)}
    (h : o₁.map (fun w ↦ (w.level, w.sig)) = o₂.map (fun w ↦ (w.level, w.sig))) : o₁ = o₂ :=
  Option.map_injective (fun _ _ hw ↦ by
    injection hw with hl hs; ext; exacts [congrArg Fin.val hl, hs]) h

section
variable {S : ShiftSchedule} {eMin : ℤ} {n : ℕ}

private lemma act_le {fmt : FloatFormat} (w : Fin n → Option (NormalizedWeight fmt)) :
    activeCount w ≤ n := (Finset.card_le_univ _).trans (by simp)

private abbrev rawUpd (u : Fin n × Option (NormalizedWeight (Fmt S eMin))) :
    Fin n × Option (Fin S.N × ℕ) := (u.1, u.2.map fun w ↦ (w.level, w.sig))

private abbrev rawVec (f : Fin n → Option (NormalizedWeight (Fmt S eMin))) (j : Fin n) :
    Option (Fin S.N × ℕ) := (f j).map fun w ↦ (w.level, w.sig)

private lemma sigSum_eq (s : EBUSSampler S eMin n) (i : Fin S.N) :
    s.sigSum i = levelSigSum s.weights ((Fmt S eMin).levelExp (fmtIdx S eMin i)) :=
  s.sigSum_eq_levelSigSum i

private lemma approx_eq (s : EBUSSampler S eMin n) (i : Fin S.N) :
    s.approx i = approxLevelWeight s.weights s.G ((Fmt S eMin).levelExp (fmtIdx S eMin i)) :=
  s.approx_eq_approxLevelWeight i

private lemma sum_update_eq_sub_add {N : ℕ} (f : Fin N → ℕ) (i₀ : Fin N) (v : ℕ) :
    ∑ i : Fin N, Function.update f i₀ v i = (∑ i : Fin N, f i) - f i₀ + v := by
  classical
  have h1 := Finset.add_sum_erase Finset.univ (Function.update f i₀ v) (Finset.mem_univ i₀)
  have h2 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)
  have hcongr : ∑ i ∈ Finset.univ.erase i₀, Function.update f i₀ v i =
      ∑ i ∈ Finset.univ.erase i₀, f i :=
    Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.mem_erase.mp hi).1 v f
  rw [Function.update_self, hcongr] at h1
  omega

private lemma two_pow_le_sum_two_pow_add_one {b : ℕ} (hb : 2 ≤ b) :
    2 ^ b ≤ ∑ k ∈ Finset.range b, (2 ^ k + 1) := by
  induction b with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 1 with rfl | hne
    · norm_num [Finset.sum_range_succ]
    · rw [Finset.sum_range_succ]; have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      have := ih (by omega); omega

private lemma card_nonunit_band_le_two_mul_b_sub_one (s : EBUSSampler S eMin n)
    (hne : 0 < activeCount s.weights) (hact : activeCount s.weights < 2 ^ S.b)
    (hsafe : IsSafeShift (Fmt S eMin) s.weights s.G) :
    (Finset.univ.filter fun i : Fin S.N ↦
      1 < s.approx i ∧
      unitBucketThreshold (Fmt S eMin) s.G (activeCount s.weights) ≤
          (Fmt S eMin).levelExp (fmtIdx S eMin i) ∧
        (Fmt S eMin).levelExp (fmtIdx S eMin i) ≤ topNonemptyLevelExp s.weights hne).card ≤
      2 * S.b - 1 := by
  classical
  set lam := topNonemptyLevelExp s.weights hne
  set R_old := Finset.univ.filter fun i : Fin S.N ↦
    1 < s.approx i ∧
    unitBucketThreshold (Fmt S eMin) s.G (activeCount s.weights) ≤
        (Fmt S eMin).levelExp (fmtIdx S eMin i) ∧
      (Fmt S eMin).levelExp (fmtIdx S eMin i) ≤ lam
  have hlamG := topNonemptyLevelExp_add_safe_le_zero (S := S) (eMin := eMin) s.weights hne hsafe
  have hlog_lt : Nat.log 2 (activeCount s.weights) < (Fmt S eMin).b :=
    log_activeCount_lt_b (S := S) (eMin := eMin) s.weights hne hact
  have hb6 : 6 ≤ S.b := S.six_le_b
  have hb_eq : (Fmt S eMin).b = S.b := rfl
  rcases lt_or_eq_of_le hlamG with hneg | hzero
  · have hlo : lam - 2 * (S.b : ℤ) + 2 ≤
        unitBucketThreshold (Fmt S eMin) s.G (activeCount s.weights) := by
      rw [unitBucketThreshold_def]; omega
    refine le_trans (Finset.card_le_card fun i hi ↦ ?_)
      (card_levelExp_between_le S eMin (lam - 2 * (S.b : ℤ) + 2) lam (2 * S.b - 1) (by omega))
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, le_trans hlo hi.2.2.1, hi.2.2.2⟩
  · have hR_le : R_old.card ≤ 2 * S.b :=
      le_trans (Finset.card_le_card fun i hi ↦ by
        rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.2⟩)
        (card_levelBand_le_two_mul_b s.weights hne hact hsafe)
    by_contra hnot_lt
    push Not at hnot_lt
    have hR_eq : R_old.card = 2 * S.b := by omega
    let ψ : Fin S.N → ℕ := fun i ↦ (lam - (Fmt S eMin).levelExp (fmtIdx S eMin i)).toNat
    have hψ_img : R_old.image ψ = Finset.range (2 * S.b) :=
      Finset.eq_of_subset_of_card_le (fun m hm ↦ by
        rcases Finset.mem_image.mp hm with ⟨i, hiR, rfl⟩
        have hi := (Finset.mem_filter.mp hiR).2.2
        rw [unitBucketThreshold_def] at hi
        rw [Finset.mem_range]; dsimp [ψ]; omega)
        (by rw [Finset.card_image_of_injOn (fun i₁ hi₁ i₂ hi₂ heq ↦ by
              have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hi₁)).2.2.2
              have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hi₂)).2.2.2
              dsimp [ψ] at heq
              simp only [FloatFormat.levelExp_def] at h1 h2 heq
              ext; omega),
            Finset.card_range, hR_eq])
    have hex_k : ∀ k : ℕ, k < S.b →
        ∃ i ∈ R_old, (Fmt S eMin).levelExp (fmtIdx S eMin i) = lam - ((S.b + k : ℕ) : ℤ) :=
      fun k hk ↦ by
        rcases Finset.mem_image.mp (by rw [hψ_img, Finset.mem_range]; omega :
          S.b + k ∈ R_old.image ψ) with ⟨i, hiR, hψi⟩
        have hi := (Finset.mem_filter.mp hiR).2.2
        dsimp [ψ] at hψi
        exact ⟨i, hiR, by omega⟩
    choose g hg_mem hg_exp using fun x : Fin S.b ↦ hex_k x.val x.isLt
    have hg_inj : Function.Injective g := fun x₁ x₂ heq ↦ by
      have h1' := hg_exp x₁; have h2' := hg_exp x₂; rw [heq] at h1'; ext; omega
    let itemCnt : Fin S.N → ℕ := fun i ↦
      (Finset.univ.filter fun j : Fin n ↦
        ∃ w, s.weights j = some w ∧ w.level = fmtIdx S eMin i).card
    have hsum_cnt : ∑ i : Fin S.N, itemCnt i = activeCount s.weights := by
      rw [activeCount_def]
      simp_rw [itemCnt, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      cases hw : s.weights j with
      | none => simp
      | some w =>
        simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq, exists_eq_left']
        rw [Finset.sum_eq_single ⟨w.level.1, w.level.2⟩
          (fun i _ hi ↦ by
            split_ifs with h
            · exact absurd (Fin.ext (congrArg Fin.val h).symm) hi
            · rfl)
          (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))]
        split_ifs with h
        · rfl
        · exact absurd (Fin.ext rfl) h
    have hg_cnt : ∀ x : Fin S.b, 2 ^ x.val + 1 ≤ itemCnt (g x) := fun x ↦ by
      have hgt1 : 1 < s.approx (g x) := (Finset.mem_filter.mp (hg_mem x)).2.1
      rw [s.approx_eq (g x)] at hgt1
      have hpos : 0 < levelSigSum s.weights ((Fmt S eMin).levelExp (fmtIdx S eMin (g x))) := by
        by_contra h0
        have h0' : levelSigSum s.weights ((Fmt S eMin).levelExp (fmtIdx S eMin (g x))) = 0 := by
          omega
        rw [approxLevelWeight_eq_zero_of_sigSum_zero s.G h0'] at hgt1; omega
      have hmass_ge1 :
          (1 : ℝ) ≤ levelExactWeight s.weights ((Fmt S eMin).levelExp (fmtIdx S eMin (g x))) *
            (2 : ℝ) ^ s.G := by
        have h2' : (2 : ℝ) ≤ (approxLevelWeight s.weights s.G
            ((Fmt S eMin).levelExp (fmtIdx S eMin (g x))) : ℝ) := Nat.ofNat_le_cast.mpr hgt1
        linarith [(approxLevelWeight_bounds_of_pos s.G hpos).1]
      rw [levelExactWeight_mul_two_zpow, show (Fmt S eMin).levelExp (fmtIdx S eMin (g x)) + s.G =
        -((S.b + x.val : ℕ) : ℤ) by rw [hg_exp x]; omega, zpow_neg, zpow_natCast,
        ← div_eq_mul_inv, one_le_div (by positivity)] at hmass_ge1
      have hpow_le_ss :
          2 ^ (S.b + x.val) ≤
            levelSigSum s.weights ((Fmt S eMin).levelExp (fmtIdx S eMin (g x))) := by
        exact_mod_cast hmass_ge1
      have hss_le : levelSigSum s.weights ((Fmt S eMin).levelExp (fmtIdx S eMin (g x))) ≤
          itemCnt (g x) * (2 ^ S.b - 1) := by
        calc levelSigSum s.weights ((Fmt S eMin).levelExp (fmtIdx S eMin (g x)))
            = ∑ j : Fin n, itemLevelSig (s.weights j)
                ((Fmt S eMin).levelExp (fmtIdx S eMin (g x))) := rfl
          _ ≤ ∑ j : Fin n, (if ∃ w, s.weights j = some w ∧ w.level = fmtIdx S eMin (g x)
                then 2 ^ S.b - 1 else 0) := Finset.sum_le_sum fun j _ ↦ by
              cases hw : s.weights j with
              | none => simp
              | some w =>
                simp only [itemLevelSig_some, NormalizedWeight.exp_def, FloatFormat.levelExp_inj,
                  Option.some.injEq, exists_eq_left']
                split_ifs with heq
                · exact Nat.le_pred_of_lt w.sig_lt
                · exact Nat.zero_le _
          _ = itemCnt (g x) * (2 ^ S.b - 1) := by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      have hcnt_pos : 0 < itemCnt (g x) := by
        by_contra h0; have h0' : itemCnt (g x) = 0 := by omega
        rw [h0', zero_mul] at hss_le; omega
      have hpow_lt_cnt : 2 ^ x.val * 2 ^ S.b < itemCnt (g x) * 2 ^ S.b := by
        rw [← Nat.pow_add, Nat.add_comm]
        exact lt_of_le_of_lt (le_trans hpow_le_ss hss_le)
          (Nat.mul_lt_mul_of_pos_left
            (by have := Nat.pow_pos (a := 2) (n := S.b) (by norm_num); omega)
            hcnt_pos)
      have := Nat.lt_of_mul_lt_mul_right hpow_lt_cnt; omega
    have hsum_le : ∑ k ∈ Finset.range S.b, (2 ^ k + 1) ≤ activeCount s.weights := by
      rw [Finset.sum_range (fun k ↦ 2 ^ k + 1), ← hsum_cnt]
      exact le_trans (Finset.sum_le_sum fun x _ ↦ hg_cnt x)
        (le_trans (Finset.sum_image (f := itemCnt) (fun x _ y _ h ↦ hg_inj h)).symm.le
          (Finset.sum_le_sum_of_subset (Finset.subset_univ _)))
    have := two_pow_le_sum_two_pow_add_one (by omega : 2 ≤ S.b); omega

private lemma tableWeights_insertItem (p : DynArrayPolicy) (t : DynamicBucketTable S.N n)
    (hn : NormalizedEntries S t) (j : Fin n) (w : NormalizedWeight (Fmt S eMin))
    (h0 : t.locator j = none) : tableWeights (eMin := eMin) (t.insertItem p j w.level w.sig h0).1
      (hnorm_insertItem p t hn j w h0) =
      Function.update (tableWeights (eMin := eMin) t hn) j (some w) := by
  funext k; apply option_normalizedWeight_eq_of_map; rw [map_level_sig_tableWeights]
  by_cases hkj : k = j
  · subst hkj; rw [t.insertItem_itemWeight_self p k w.level w.sig h0, Function.update_self]; rfl
  · rw [t.insertItem_itemWeight_ne p j w.level w.sig h0 hkj, Function.update_of_ne hkj,
      map_level_sig_tableWeights]
private noncomputable def deleteWeight (p : DynArrayPolicy) (s : EBUSSampler S eMin n)
    (j : Fin n) : EBUSSampler S eMin n × ℕ × ℕ :=
  match h : s.table.locator j with
  | none => (s, 0, 0)
  | some (i₀, p₀) =>
    have hp₀ : p₀ < (s.table.entries i₀).length := ((s.table.hloc j i₀ p₀).mp h).1
    let d := s.table.deleteItem p j
    let ss' := s.sigSum i₀ - ((s.table.entries i₀)[p₀]'hp₀).1
    let s_del := updateSingleLevel s d.1 (hnorm_deleteItem p s.table s.hnorm j) i₀ ss'
      (fun i ↦ by
        have hdel := s.table.deleteItem_levelSigSumOfTable p j i
        rw [s.table.itemWeight_of_locator_some h, ← s.hsigSum i] at hdel
        dsimp only at hdel
        by_cases hi : i = i₀
        · subst hi
          simp only [Function.update_self, ↓reduceIte] at hdel ⊢
          exact hdel.symm
        · simp only [Function.update_of_ne hi, hi, ↓reduceIte, Nat.sub_zero] at hdel ⊢
          exact hdel.symm)
      (by
        have hle_A : approxOfSigSum S eMin s.G i₀ ss' ≤ s.approx i₀ := by
          rw [s.happrox i₀]
          exact approxOfSigSum_mono (Nat.sub_le _ _)
        have hA_le_tot : s.approx i₀ ≤ s.totalApprox := by
          rw [s.htotalApprox]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
        have := s.hsafe
        omega)
    (s_del, d.2, 1)
private lemma deleteWeight_table_and_moves (p : DynArrayPolicy) (s : EBUSSampler S eMin n)
    (j : Fin n) :
    (deleteWeight p s j).1.table = (s.table.deleteItem p j).1 ∧
      (deleteWeight p s j).2.1 = (s.table.deleteItem p j).2 := by
  dsimp only [deleteWeight]
  split
  · next h =>
    have hd : s.table.deleteItem p j = (s.table, 0) :=
      DynamicBucketTable.deleteItem_of_locator_none p s.table h
    rw [hd]; exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
private lemma deleteWeight_locator_self (p : DynArrayPolicy) (s : EBUSSampler S eMin n)
    (j : Fin n) : (deleteWeight p s j).1.table.locator j = none := by
  rw [(deleteWeight_table_and_moves p s j).1]
  exact s.table.deleteItem_locator_self p j
private lemma deleteWeight_weights (p : DynArrayPolicy) (s : EBUSSampler S eMin n)
    (j : Fin n) : (deleteWeight p s j).1.weights = Function.update s.weights j none := by
  funext k; apply option_normalizedWeight_eq_of_map
  rw [(deleteWeight p s j).1.map_level_sig_weights k, (deleteWeight_table_and_moves p s j).1]
  by_cases hkj : k = j
  · subst hkj; simp
  · rw [s.table.deleteItem_itemWeight_ne p j hkj, Function.update_of_ne hkj,
      s.map_level_sig_weights k]
private lemma deleteWeight_G (p : DynArrayPolicy) (s : EBUSSampler S eMin n)
    (j : Fin n) : (deleteWeight p s j).1.G = s.G := by
  dsimp only [deleteWeight]; split <;> rfl
private lemma deleteWeight_summaryUpdates_le_one (p : DynArrayPolicy) (s : EBUSSampler S eMin n)
    (j : Fin n) : (deleteWeight p s j).2.2 ≤ 1 := by
  dsimp only [deleteWeight]; split <;> simp
private lemma weights_eq_none_of_activeItemCount_zero (s : EBUSSampler S eMin n)
    (h0 : s.table.activeItemCount = 0) (k : Fin n) : s.weights k = none := by
  by_contra hsome; have hpos : 0 < activeCount s.weights := Finset.card_pos.mpr
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, Option.isSome_iff_ne_none.mpr hsome⟩⟩
  rw [s.activeCount_weights, h0] at hpos; omega
private lemma levelSigSum_insertInactive_other (s : EBUSSampler S eMin n) {j : Fin n}
    (hl : s.table.locator j = none) (w : NormalizedWeight (Fmt S eMin)) {r : ℤ} (hr : r ≠ w.exp) :
    levelSigSum (Function.update s.weights j (some w)) r = levelSigSum s.weights r := by
  have h0 : s.weights j = none := option_normalizedWeight_eq_of_map
    (by rw [s.map_level_sig_weights j, s.table.itemWeight_of_locator_none hl]; rfl)
  rw [levelSigSum_def, levelSigSum_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hkj : k = j; { subst hkj; simp [h0, hr.symm] }; simp [Function.update_of_ne hkj]
private noncomputable def insShift (s : EBUSSampler S eMin n) (j : Fin n)
    (w : NormalizedWeight (Fmt S eMin)) : ℤ := if s.table.activeItemCount = 0 then
  initShift S w.exp else eagerUpdateShift S (Function.update s.weights j (some w)) s.G w.exp
private lemma insertInactive_safe (s : EBUSSampler S eMin n) (j : Fin n)
    (w : NormalizedWeight (Fmt S eMin)) (hnone : s.table.locator j = none) :
    IsSafeShift (Fmt S eMin) (Function.update s.weights j (some w)) (insShift s j w) := by
  set w_new := Function.update s.weights j (some w); dsimp only [insShift]; split_ifs with h0
  · have hall := s.weights_eq_none_of_activeItemCount_zero h0
    have hact1 : activeCount w_new = 1 := by
      rw [activeCount_def, show (Finset.univ.filter fun k : Fin n ↦ (w_new k).isSome) = {j} by
        ext k; by_cases hkj : k = j <;> simp [w_new, hkj, hall], Finset.card_singleton]
    have hne_new : 0 < activeCount w_new := by omega
    have hss (i : Fin (Fmt S eMin).N) :
        levelSigSum w_new ((Fmt S eMin).levelExp i) = if i = w.level then w.sig else 0 := by
      rw [levelSigSum_def, Finset.sum_eq_single j (fun k _ hkj ↦ by simp [w_new, hkj, hall k])
        (by simp)]
      simp only [w_new, Function.update_self, itemLevelSig_some, NormalizedWeight.exp_def,
        FloatFormat.levelExp_inj, eq_comm]
    have htop : topNonemptyLevelIdx w_new hne_new = w.level := le_antisymm
      (Finset.max'_le _ _ _ fun i hi ↦ by rw [mem_nonemptyLevelIndices_iff, hss i] at hi
                                          split_ifs at hi with h; exacts [h.le, by omega])
      (le_topNonemptyLevelIdx_of_pos w_new hne_new (by
        rw [hss w.level, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]; exact w.sig_pos))
    rw [← show topNonemptyLevelExp w_new hne_new = w.exp by
      rw [topNonemptyLevelExp_def, htop, NormalizedWeight.exp_def]]
    exact (initShift_isSafe_and_isGood S w_new hne_new hact1).1
  · exact eagerUpdateShift_isSafe S s.isSafeShift fun r hr ↦
      (s.levelSigSum_insertInactive_other hnone w hr).le
private noncomputable def insertInactiveWeight (p : DynArrayPolicy) (s : EBUSSampler S eMin n)
    (j : Fin n) (w : NormalizedWeight (Fmt S eMin)) (hnone : s.table.locator j = none) :
    EBUSSampler S eMin n × ℕ × ℕ :=
  let wLvl : Fin S.N := ⟨w.level.1, w.level.2⟩
  let ins := s.table.insertItem p j wLvl w.sig hnone
  let sigSum' : Fin S.N → ℕ := Function.update s.sigSum wLvl (s.sigSum wLvl + w.sig)
  let G' := insShift s j w
  have hnorm' : NormalizedEntries S ins.1 := hnorm_insertItem p s.table s.hnorm j w hnone
  have hsig' : ∀ i : Fin S.N, sigSum' i = ins.1.levelSigSumOfTable i := fun i ↦ by
    have hins := s.table.insertItem_levelSigSumOfTable p j wLvl w.sig hnone i
    rw [← s.hsigSum i] at hins
    dsimp only [sigSum']
    by_cases hi : i = wLvl
    · subst hi
      simp only [Function.update_self, ↓reduceIte] at hins ⊢
      exact hins.symm
    · simp only [Function.update_of_ne hi, hi, ↓reduceIte, add_zero] at hins ⊢
      exact hins.symm
  have htw : tableWeights (eMin := eMin) ins.1 hnorm' = Function.update s.weights j (some w) := by
    rw [← s.tableWeights_self]
    exact tableWeights_insertItem p s.table s.hnorm j w hnone
  have hsafe_G' : IsSafeShift (Fmt S eMin) (tableWeights (eMin := eMin) ins.1 hnorm') G' := by
    rw [htw]
    exact insertInactive_safe s j w hnone
  if h0 : s.table.activeItemCount = 0 then
    have hall_none := s.weights_eq_none_of_activeItemCount_zero h0
    have hall_sig0 : ∀ i : Fin S.N, s.sigSum i = 0 := fun i ↦ by
      rw [s.sigSum_eq i, levelSigSum_def]
      exact Finset.sum_eq_zero fun k _ ↦ by simp [hall_none k]
    let approx' : Fin S.N → ℕ :=
      Function.update (fun _ ↦ 0) wLvl (approxOfSigSum S eMin G' wLvl w.sig)
    let totalApprox' : ℕ := approxOfSigSum S eMin G' wLvl w.sig
    let s' : EBUSSampler S eMin n :=
      { table := ins.1
        sigSum := sigSum'
        approx := approx'
        totalApprox := totalApprox'
        G := G'
        hnorm := hnorm'
        hsigSum := hsig'
        happrox := fun i ↦ by
          by_cases hi : i = wLvl
          · subst hi
            simp only [approx', sigSum', Function.update_self, hall_sig0, zero_add]
            rfl
          · simp only [approx', sigSum', Function.update_of_ne hi, hall_sig0]
            rfl
        htotalApprox := by
          dsimp only [approx', totalApprox']
          rw [sum_update_eq_sub_add]
          simp
        hsafe := by
          have htot_eq : totalApprox' =
              totalApproxWeight (tableWeights (eMin := eMin) ins.1 hnorm') G' := by
            dsimp only [totalApprox']
            rw [← show ∑ i : Fin S.N, approx' i = approxOfSigSum S eMin G' wLvl w.sig by
              dsimp only [approx']; rw [sum_update_eq_sub_add]; simp]
            rw [totalApproxWeight_def]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hsig_i : sigSum' i =
                levelSigSum (tableWeights (eMin := eMin) ins.1 hnorm')
                  ((Fmt S eMin).levelExp (fmtIdx S eMin i)) :=
              (hsig' i).trans (levelSigSumOfTable_eq_levelSigSum ins.1 hnorm' (fmtIdx S eMin i))
            have hrhs : approxLevelWeight (tableWeights (eMin := eMin) ins.1 hnorm') G'
                ((Fmt S eMin).levelExp i) = approxOfSigSum S eMin G' i (sigSum' i) := by
              have hfeq : ((Fmt S eMin).levelExp i) =
                  ((Fmt S eMin).levelExp (fmtIdx S eMin i)) := rfl
              rw [hfeq, hsig_i, approxOfSigSum_eq_approxLevelWeight]
            rw [hrhs]
            by_cases hi : i = wLvl
            · subst hi
              simp only [approx', sigSum', Function.update_self, hall_sig0, zero_add]
            · simp only [approx', sigSum', Function.update_of_ne hi, hall_sig0]
              rfl
          rw [htot_eq]
          exact hsafe_G' }
    (s', ins.2, 1)
  else if hGeq : G' = s.G then
    let s' := updateSingleLevel s ins.1 hnorm' wLvl (s.sigSum wLvl + w.sig) hsig'
      (by
        have htot_eq : s.totalApprox - s.approx wLvl +
            approxOfSigSum S eMin s.G wLvl (s.sigSum wLvl + w.sig) =
            totalApproxWeight (tableWeights (eMin := eMin) ins.1 hnorm') G' := by
          rw [s.htotalApprox, ← sum_update_eq_sub_add, totalApproxWeight_def]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hsig_i : sigSum' i =
              levelSigSum (tableWeights (eMin := eMin) ins.1 hnorm')
                ((Fmt S eMin).levelExp (fmtIdx S eMin i)) :=
            (hsig' i).trans (levelSigSumOfTable_eq_levelSigSum ins.1 hnorm' (fmtIdx S eMin i))
          have hrhs : approxLevelWeight (tableWeights (eMin := eMin) ins.1 hnorm') G'
              ((Fmt S eMin).levelExp i) = approxOfSigSum S eMin s.G i (sigSum' i) := by
            have hfeq : ((Fmt S eMin).levelExp i) =
                ((Fmt S eMin).levelExp (fmtIdx S eMin i)) := rfl
            rw [hfeq, ← hGeq, hsig_i, approxOfSigSum_eq_approxLevelWeight]
          rw [hrhs]
          by_cases hi : i = wLvl
          · subst hi
            simp only [sigSum', Function.update_self]
          · simp only [sigSum', Function.update_of_ne hi]
            exact s.happrox i
        rw [htot_eq]
        exact hsafe_G')
    (s', ins.2, 1)
  else
    have hG_le : G' ≤ s.G := by
      dsimp only [G', insShift]
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h0 h)]
      exact eagerUpdateShift_le S s.G w.exp s.isSafeShift fun r hr ↦
        (s.levelSigSum_insertInactive_other hnone w hr).le
    have hG_lt : G' < s.G := lt_of_le_of_ne hG_le hGeq
    have hne_old : 0 < activeCount s.weights := by
      rw [s.activeCount_weights]; exact Nat.pos_of_ne_zero h0
    let R_old : Finset (Fin S.N) := Finset.univ.filter fun i : Fin S.N ↦
      1 < s.approx i ∧
      unitBucketThreshold (Fmt S eMin) s.G (activeCount s.weights) ≤
          (Fmt S eMin).levelExp (fmtIdx S eMin i) ∧
        (Fmt S eMin).levelExp (fmtIdx S eMin i) ≤ topNonemptyLevelExp s.weights hne_old
    let R : Finset (Fin S.N) := insert wLvl R_old
    let repairAt : Fin S.N → ℕ := fun i ↦
      if i = wLvl then approxOfSigSum S eMin G' wLvl (sigSum' wLvl)
      else if (Fmt S eMin).levelExp (fmtIdx S eMin i) <
          unitBucketThreshold (Fmt S eMin) G' (activeCount s.weights)
      then if s.sigSum i = 0 then 0 else 1
      else if s.sigSum i = 0 then 0 else (s.approx i - 1) / 2 ^ (s.G - G').toNat + 1
    let s' := repairBand ins.1 hnorm' sigSum' hsig' s.approx s.totalApprox s.htotalApprox
      G' R repairAt
      (fun i _ ↦ by
        dsimp only [repairAt]
        by_cases hiw : i = wLvl
        · subst hiw
          rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
        · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hiw h)]
          have hsig_i : sigSum' i =
              levelSigSum s.weights ((Fmt S eMin).levelExp (fmtIdx S eMin i)) := by
            dsimp only [sigSum']
            rw [Function.update_of_ne hiw, s.sigSum_eq i]
          rw [hsig_i, approxOfSigSum_eq_approxLevelWeight]
          by_cases hlt : (Fmt S eMin).levelExp (fmtIdx S eMin i) <
              unitBucketThreshold (Fmt S eMin) G' (activeCount s.weights)
          · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hlt),
              repair_downward_shift_low s.weights hne_old hlt, ← s.sigSum_eq i]
          · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hlt h),
              repair_downward_shift_high s.weights hG_lt
                ((Fmt S eMin).levelExp (fmtIdx S eMin i)),
              ← s.sigSum_eq i, ← s.approx_eq i])
      (fun i hi ↦ by
        have hiw : i ≠ wLvl := fun h ↦ hi (h ▸ Finset.mem_insert_self wLvl R_old)
        have hiR : i ∉ R_old := fun h ↦ hi (Finset.mem_insert_of_mem h)
        have hsig_i : sigSum' i =
            levelSigSum s.weights ((Fmt S eMin).levelExp (fmtIdx S eMin i)) := by
          dsimp only [sigSum']
          rw [Function.update_of_ne hiw, s.sigSum_eq i]
        rw [hsig_i, approxOfSigSum_eq_approxLevelWeight]
        by_cases happrox1 : 1 < s.approx i
        · rw [s.approx_eq i]
          have hi' : ¬ (unitBucketThreshold (Fmt S eMin) s.G (activeCount s.weights) ≤
              (Fmt S eMin).levelExp (fmtIdx S eMin i) ∧
              (Fmt S eMin).levelExp (fmtIdx S eMin i) ≤
                topNonemptyLevelExp s.weights hne_old) := fun hmem ↦
            hiR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, happrox1, hmem⟩)
          rcases not_and_or.mp hi' with hlt | hgt
          · rw [not_le] at hlt
            have hmin : (Fmt S eMin).levelExp (fmtIdx S eMin i) <
                min (unitBucketThreshold (Fmt S eMin) s.G (activeCount s.weights))
                  (unitBucketThreshold (Fmt S eMin) G' (activeCount s.weights)) := by
              rw [min_unitBucketThreshold_eq, max_eq_left hG_lt.le]
              exact hlt
            exact (approxLevelWeight_eq_of_lt_min_threshold s.weights hne_old s.G G' _ hmin).1
          · rw [not_le] at hgt
            have h0_ss := levelSigSum_eq_zero_of_topNonemptyLevelExp_lt s.weights hne_old hgt
            rw [approxLevelWeight_eq_zero_of_sigSum_zero s.G h0_ss,
              approxLevelWeight_eq_zero_of_sigSum_zero G' h0_ss]
        · push Not at happrox1
          have hA_eq := s.approx_eq i
          by_cases hss0 : levelSigSum s.weights ((Fmt S eMin).levelExp (fmtIdx S eMin i)) = 0
          · have hA0 : s.approx i = 0 :=
              hA_eq.trans ((approxLevelWeight_eq_zero_iff _ _ _).mpr hss0)
            rw [hA0, approxLevelWeight_eq_zero_of_sigSum_zero G' hss0]
          · have hpos_ss : 0 < levelSigSum s.weights ((Fmt S eMin).levelExp (fmtIdx S eMin i)) :=
              Nat.pos_of_ne_zero hss0
            have hA_ge1 : 1 ≤ s.approx i := by
              rw [hA_eq, approxLevelWeight_eq_of_sigSum_pos s.G hpos_ss]; omega
            have hA1 : s.approx i = 1 := by omega
            have hG'_ge1 : 1 ≤ approxLevelWeight s.weights G'
                ((S.toFloatFormat eMin).levelExp ⟨i.1, i.2⟩) := by
              rw [approxLevelWeight_eq_of_sigSum_pos G' hpos_ss]; omega
            have hG'_le : approxLevelWeight s.weights G'
                ((S.toFloatFormat eMin).levelExp ⟨i.1, i.2⟩) ≤ s.approx i := by
              rw [hA_eq]; exact approxLevelWeight_mono_shift s.weights hG_lt.le _
            omega)
      hsafe_G'
    (s', ins.2, R.card)
@[simp] private lemma insertInactiveWeight_table (p : DynArrayPolicy) (s : EBUSSampler S eMin n)
    (j : Fin n) (w : NormalizedWeight (Fmt S eMin)) (h0 : s.table.locator j = none) :
    (insertInactiveWeight p s j w h0).1.table = (s.table.insertItem p j w.level w.sig h0).1 := by
  dsimp only [insertInactiveWeight]
  split
  · rfl
  · split <;> rfl
private lemma insertInactiveWeight_moves (p : DynArrayPolicy) (s : EBUSSampler S eMin n)
    (j : Fin n) (w : NormalizedWeight (Fmt S eMin)) (h0 : s.table.locator j = none) :
    (insertInactiveWeight p s j w h0).2.1 = (s.table.insertItem p j w.level w.sig h0).2 := by
  dsimp only [insertInactiveWeight]
  split
  · rfl
  · split <;> rfl
private lemma insertInactiveWeight_G (p : DynArrayPolicy) (s : EBUSSampler S eMin n)
    (j : Fin n) (w : NormalizedWeight (Fmt S eMin)) (h0 : s.table.locator j = none) :
    (insertInactiveWeight p s j w h0).1.G = insShift s j w := by
  dsimp only [insertInactiveWeight]
  split
  · rfl
  · split
    · next hG => exact hG.symm
    · rfl
private lemma insertInactiveWeight_summaryUpdates_le (p : DynArrayPolicy)
    (s : EBUSSampler S eMin n) (j : Fin n) (w : NormalizedWeight (Fmt S eMin))
    (hnone : s.table.locator j = none) (hn : n < 2 ^ S.b) :
    (insertInactiveWeight p s j w hnone).2.2 ≤ 2 * S.b := by
  have hb6 := S.six_le_b
  by_cases h0 : s.table.activeItemCount = 0
  · rw [insertInactiveWeight, dite_eq_left h0]; dsimp only; omega
  · rw [insertInactiveWeight, dite_eq_right h0]
    by_cases hGeq : insShift s j w = s.G
    · rw [dite_eq_left hGeq]; dsimp only; omega
    · rw [dite_eq_right hGeq]
      have hne_old : 0 < activeCount s.weights := by
        rw [s.activeCount_weights]; exact Nat.pos_of_ne_zero h0
      dsimp only
      have hR := card_nonunit_band_le_two_mul_b_sub_one s hne_old
        ((act_le s.weights).trans_lt hn) s.isSafeShift
      have hins := Finset.card_insert_le (⟨w.level.1, w.level.2⟩ : Fin S.N)
        (Finset.univ.filter fun i : Fin S.N ↦
          1 < s.approx i ∧
          unitBucketThreshold (Fmt S eMin) s.G (activeCount s.weights) ≤
              (Fmt S eMin).levelExp (fmtIdx S eMin i) ∧
            (Fmt S eMin).levelExp (fmtIdx S eMin i) ≤ topNonemptyLevelExp s.weights hne_old)
      omega
/-- Single-weight dynamic update executing Section 3.4 and Rules 1–4 of global shift policy. -/
noncomputable def updateWeight (p : DynArrayPolicy) (s : EBUSSampler S eMin n) (j : Fin n)
    (newW : Option (NormalizedWeight (S.toFloatFormat eMin))) : EBUSSampler S eMin n × ℕ × ℕ :=
  let s_del := deleteWeight p s j; match newW with
  | none => s_del | some w =>
    let ins := insertInactiveWeight p s_del.1 j w (deleteWeight_locator_self p s j)
    (ins.1, s_del.2.1 + ins.2.1, s_del.2.2 + ins.2.2)
private lemma insertItem_congr_table {N n : ℕ} (p : DynArrayPolicy)
    {t₁ t₂ : DynamicBucketTable N n} (ht : t₁ = t₂) (j : Fin n) (ℓ : Fin N) (σ : ℕ)
    (h₁ : t₁.locator j = none) (h₂ : t₂.locator j = none) :
    t₁.insertItem p j ℓ σ h₁ = t₂.insertItem p j ℓ σ h₂ := by
  subst ht; rfl
/-- `updateWeight` updates `table` identically to `DynamicBucketTable.updateItem`. -/
@[simp, grind =] theorem updateWeight_table (p : DynArrayPolicy) (s : EBUSSampler S eMin n)
    (j : Fin n) (newW : Option (NormalizedWeight (S.toFloatFormat eMin))) :
    (s.updateWeight p j newW).1.table =
      (s.table.updateItem p j (newW.map fun w ↦ (w.level, w.sig))).1 := by
  cases newW with
  | none => exact (deleteWeight_table_and_moves p s j).1
  | some w =>
    change (insertInactiveWeight p (deleteWeight p s j).1 j w _).1.table =
      ((s.table.deleteItem p j).1.insertItem p j w.level w.sig
        (s.table.deleteItem_locator_self p j)).1
    rw [insertInactiveWeight_table]
    exact congrArg Prod.fst (insertItem_congr_table p (deleteWeight_table_and_moves p s j).1
      j w.level w.sig _ _)
/-- Resizing element moves incurred by `updateWeight` match `DynamicBucketTable.updateItem`. -/
@[simp, grind =] theorem updateWeight_resizeMoves (p : DynArrayPolicy) (s : EBUSSampler S eMin n)
    (j : Fin n) (newW : Option (NormalizedWeight (S.toFloatFormat eMin))) :
    (s.updateWeight p j newW).2.1 =
      (s.table.updateItem p j (newW.map fun w ↦ (w.level, w.sig))).2 := by
  cases newW with
  | none => exact (deleteWeight_table_and_moves p s j).2
  | some w =>
    change (deleteWeight p s j).2.1 +
        (insertInactiveWeight p (deleteWeight p s j).1 j w _).2.1 =
      (s.table.deleteItem p j).2 +
        ((s.table.deleteItem p j).1.insertItem p j w.level w.sig
          (s.table.deleteItem_locator_self p j)).2
    rw [(deleteWeight_table_and_moves p s j).2, insertInactiveWeight_moves]
    exact congrArg (_ + Prod.snd ·) (insertItem_congr_table p
      (deleteWeight_table_and_moves p s j).1 j w.level w.sig _ _)
/-- `updateWeight` updates the logical weight configuration via `Function.update`. -/
@[simp, grind =] theorem updateWeight_weights (p : DynArrayPolicy) (s : EBUSSampler S eMin n)
    (j : Fin n) (newW : Option (NormalizedWeight (S.toFloatFormat eMin))) :
    (s.updateWeight p j newW).1.weights = Function.update s.weights j newW := by
  funext k; apply option_normalizedWeight_eq_of_map
  rw [(s.updateWeight p j newW).1.map_level_sig_weights k, s.updateWeight_table p j newW,
    s.table.updateItem_itemWeight p j (newW.map fun w ↦ (w.level, w.sig)) k]
  by_cases hkj : k = j; { subst hkj; simp }
  rw [Function.update_of_ne hkj, Function.update_of_ne hkj, s.map_level_sig_weights k]
/-- Deleting item `j` via `updateWeight p j none` leaves the global shift `G` unchanged (Rule 4). -/
@[simp, grind =] theorem updateWeight_G_none (p : DynArrayPolicy) (s : EBUSSampler S eMin n)
    (j : Fin n) : (s.updateWeight p j none).1.G = s.G :=
  deleteWeight_G p s j
/-- Updating item `j` to `some w` sets `G` via Rule 1 when deleting `j` empties the sampler and
via Rules 2–3 (`eagerUpdateShift`) otherwise. -/
theorem updateWeight_G_some (p : DynArrayPolicy) (s : EBUSSampler S eMin n) (j : Fin n)
    (w : NormalizedWeight (S.toFloatFormat eMin)) :
    (s.updateWeight p j (some w)).1.G =
      if activeCount (Function.update s.weights j none) = 0 then initShift S w.exp
      else eagerUpdateShift S (Function.update s.weights j (some w)) s.G w.exp := by
  change (insertInactiveWeight p (deleteWeight p s j).1 j w _).1.G = _
  rw [insertInactiveWeight_G]
  dsimp only [insShift]
  have hact : (deleteWeight p s j).1.table.activeItemCount =
      activeCount (Function.update s.weights j none) := by
    rw [← (deleteWeight p s j).1.activeCount_weights]
    exact congrArg activeCount (deleteWeight_weights p s j)
  have hw_upd : Function.update (deleteWeight p s j).1.weights j (some w) =
      Function.update s.weights j (some w) := by
    rw [deleteWeight_weights p s j, Function.update_idem]
  rw [hact, hw_upd, deleteWeight_G]
/-- When `n < 2 ^ S.b`, a single weight update modifies at most `2 * S.b + 1` summaries. -/
theorem updateWeight_summaryUpdates_le (p : DynArrayPolicy) (s : EBUSSampler S eMin n) (j : Fin n)
    (newW : Option (NormalizedWeight (S.toFloatFormat eMin))) (hn : n < 2 ^ S.b) :
    (s.updateWeight p j newW).2.2 ≤ 2 * S.b + 1 := by
  have hdel := deleteWeight_summaryUpdates_le_one p s j
  rcases newW with _ | w; · exact hdel.trans (by omega)
  exact (Nat.add_le_add hdel (insertInactiveWeight_summaryUpdates_le p (deleteWeight p s j).1 j w
    (deleteWeight_locator_self p s j) hn)).trans (by omega)
/-- Execute a sequence of logical weight updates on `EBUSSampler`. -/
noncomputable def applyWeightUpdates (p : DynArrayPolicy) : EBUSSampler S eMin n →
    List (Fin n × Option (NormalizedWeight (S.toFloatFormat eMin))) → EBUSSampler S eMin n × ℕ × ℕ
  | s, [] => (s, 0, 0)
  | s, (j, w) :: us =>
      let step := s.updateWeight p j w; let rest := applyWeightUpdates p step.1 us
      (rest.1, step.2.1 + rest.2.1, step.2.2 + rest.2.2)
/-- Unfolding formula for `EBUSSampler.applyWeightUpdates` on `[]`. -/
@[simp, grind =] lemma applyWeightUpdates_nil (p : DynArrayPolicy) (s : EBUSSampler S eMin n) :
    s.applyWeightUpdates p [] = (s, 0, 0) := by rfl
/-- Unfolding formula for `EBUSSampler.applyWeightUpdates` on `u :: us`. -/
@[simp, grind =] lemma applyWeightUpdates_cons (p : DynArrayPolicy) (s : EBUSSampler S eMin n)
    (u : Fin n × Option (NormalizedWeight (S.toFloatFormat eMin)))
    (us : List (Fin n × Option (NormalizedWeight (S.toFloatFormat eMin)))) :
    s.applyWeightUpdates p (u :: us) = let step := s.updateWeight p u.1 u.2
      let r := step.1.applyWeightUpdates p us; (r.1, step.2.1 + r.2.1, step.2.2 + r.2.2) := by rfl
private lemma applyWeightUpdates_table_and_moves (p : DynArrayPolicy) (s₀ : EBUSSampler S eMin n)
    (us : List (Fin n × Option (NormalizedWeight (Fmt S eMin)))) :
    (s₀.applyWeightUpdates p us).1.table =
        (DynamicBucketTable.applyUpdates p s₀.table (us.map rawUpd)).1 ∧
      (s₀.applyWeightUpdates p us).2.1 =
        (DynamicBucketTable.applyUpdates p s₀.table (us.map rawUpd)).2 := by
  induction us generalizing s₀ with
  | nil => exact ⟨rfl, rfl⟩
  | cons u us ih =>
    rcases u with ⟨j, w⟩; obtain ⟨htbl, hmov⟩ := ih (s₀.updateWeight p j w).1
    rw [s₀.updateWeight_table p j w] at htbl hmov; refine ⟨htbl, ?_⟩
    simp only [applyWeightUpdates_cons, s₀.updateWeight_resizeMoves p j w]
    exact congrArg (_ + ·) hmov
/-- Across `updates`, total summary repairs are at most `(2 * S.b + 1) * updates.length`. -/
theorem applyWeightUpdates_summaryUpdates_le (p : DynArrayPolicy) (s₀ : EBUSSampler S eMin n)
    (us : List (Fin n × Option (NormalizedWeight (S.toFloatFormat eMin)))) (hn : n < 2 ^ S.b) :
    (s₀.applyWeightUpdates p us).2.2 ≤ (2 * S.b + 1) * us.length := by
  induction us generalizing s₀ with
  | nil => simp
  | cons u us ih =>
    simp only [applyWeightUpdates_cons, List.length_cons]
    exact (Nat.add_le_add (s₀.updateWeight_summaryUpdates_le p u.1 u.2 hn) (ih _)).trans
      (by ring_nf; rfl)
/-- Amortized resizing element-move bound across `updates` on `EBUSSampler`. -/
theorem applyWeightUpdates_resizeMoves_le (p : DynArrayPolicy) (s₀ : EBUSSampler S eMin n)
    (updates : List (Fin n × Option (NormalizedWeight (S.toFloatFormat eMin)))) :
    ((s₀.applyWeightUpdates p updates).2.1 : ℝ) ≤ multiLevelPotential p.threshold
      s₀.table.bucketBuffer + (4 / (1 - 2 * p.threshold)) * (updates.length : ℝ) := by
  rw [(applyWeightUpdates_table_and_moves p s₀ updates).2, ← List.length_map rawUpd]
  exact DynamicBucketTable.updateSeq_moves_le p s₀.table (updates.map rawUpd)
/-- Combined $O(1)$ amortized total update work bound (`thm:main-guarantee`). -/
theorem applyWeightUpdates_totalWork_le (p : DynArrayPolicy) (s₀ : EBUSSampler S eMin n)
    (us : List (Fin n × Option (NormalizedWeight (S.toFloatFormat eMin)))) (hn : n < 2 ^ S.b) :
    ((s₀.applyWeightUpdates p us).2.2 : ℝ) + ((s₀.applyWeightUpdates p us).2.1 : ℝ) +
      2 * (us.length : ℝ) ≤ multiLevelPotential p.threshold s₀.table.bucketBuffer +
      ((2 * (S.b : ℝ) + 3) + 4 / (1 - 2 * p.threshold)) * (us.length : ℝ) := by
  have hsum : ((s₀.applyWeightUpdates p us).2.2 : ℝ) ≤ (2 * S.b + 1) * us.length := by
    exact_mod_cast s₀.applyWeightUpdates_summaryUpdates_le p us hn
  linarith [s₀.applyWeightUpdates_resizeMoves_le p us]
/-- Dynamic $O(n)$ space preservation across arbitrary update sequences under an eager policy. -/
theorem applyWeightUpdates_space_le (p : DynArrayPolicy) (hp : p.IsEager) (ht : 0 < p.threshold)
    {s₀ : EBUSSampler S eMin n} (hb : s₀.table.HasBoundedCapacity p)
    (updates : List (Fin n × Option (NormalizedWeight (S.toFloatFormat eMin)))) :
    let s_final := (s₀.applyWeightUpdates p updates).1
    s_final.table.HasBoundedCapacity p ∧ ∑ i : Fin S.N, s_final.table.cap i ≤
      S.N + Nat.ceil (1 / p.threshold) * activeCount s_final.weights ∧
      ∑ i : Fin S.N, s_final.table.cap i ≤ S.N + Nat.ceil (1 / p.threshold) * n := by
  dsimp only; set s_final := (s₀.applyWeightUpdates p updates).1
  have hb_f : s_final.table.HasBoundedCapacity p := by
    rw [(applyWeightUpdates_table_and_moves p s₀ updates).1]
    exact DynamicBucketTable.applyUpdates_hasBoundedCapacity p hp ht hb _
  refine ⟨hb_f, ?_, hb_f.sum_cap_le ht⟩
  rw [s_final.activeCount_weights]; exact hb_f.sum_cap_le_activeItemCount ht
end
private noncomputable def ofWeightsAux (p : DynArrayPolicy) (S : ShiftSchedule) (eMin : ℤ) {n : ℕ}
    (initW : Fin n → Option (NormalizedWeight (Fmt S eMin))) : (js : List (Fin n)) → js.Nodup →
    (s : EBUSSampler S eMin n) → (∀ j ∈ js, s.table.locator j = none) →
    EBUSSampler S eMin n × ℕ × ℕ
  | [], _, s, _ => (s, 0, 0)
  | j :: js, hnd, s, hnone =>
    let hnd' := List.nodup_cons.mp hnd; let step := match initW j with
      | none => (s, 0, 0) | some w => insertInactiveWeight p s j w (hnone j (by simp))
    let rest := ofWeightsAux p S eMin initW js hnd'.2 step.1 fun k hk ↦ by
      have hkj : k ≠ j := fun heq ↦ hnd'.1 (heq ▸ hk)
      dsimp only [step]; split; · exact hnone k (by simp [hk])
      next w _ => rw [insertInactiveWeight_table]; exact (congrFun (s.table.insertItem_locator p j
        w.level w.sig (hnone j (by simp))) k).trans ((ite_eq_right_iff.mpr fun h ↦
          False.elim (hkj h)).trans (hnone k (by simp [hk])))
    (rest.1, step.2.1 + rest.2.1, step.2.2 + rest.2.2)
private lemma ofWeightsAux_table_and_moves (p : DynArrayPolicy) (S : ShiftSchedule) (eMin : ℤ)
    {n : ℕ} (initW : Fin n → Option (NormalizedWeight (Fmt S eMin))) (js : List (Fin n))
    (hnd : js.Nodup) (s : EBUSSampler S eMin n) (hs : ∀ j ∈ js, s.table.locator j = none)
    (t : DynamicBucketTable S.N n) (hst : s.table = t) (ht : ∀ j ∈ js, t.locator j = none) :
    (ofWeightsAux p S eMin initW js hnd s hs).1.table =
      (DynamicBucketTable.ofWeightsAux p (rawVec initW) js hnd t ht).1 ∧
    (ofWeightsAux p S eMin initW js hnd s hs).2.1 =
      (DynamicBucketTable.ofWeightsAux p (rawVec initW) js hnd t ht).2 := by
  induction js generalizing s t with
  | nil => exact ⟨hst, rfl⟩
  | cons j js ih =>
    have hnd' := List.nodup_cons.mp hnd; dsimp only [ofWeightsAux]
    refine ⟨(ih hnd'.2 _ _ _ ?_ _).1, congrArg₂ (· + ·) ?_ (ih hnd'.2 _ _ _ ?_ _).2⟩ <;>
      (subst hst; split <;> split <;> simp_all only [rawVec, Option.map_none, Option.map_some,
        reduceCtorEq, Option.some.injEq, insertInactiveWeight_table,
          insertInactiveWeight_moves]) <;>
      (rcases Prod.mk.inj ‹_› with ⟨rfl, rfl⟩; rfl)
private lemma ofWeightsAux_summaryUpdates_le (p : DynArrayPolicy) (S : ShiftSchedule) (eMin : ℤ)
    {n : ℕ} (initW : Fin n → Option (NormalizedWeight (Fmt S eMin))) (js : List (Fin n))
    (hnd : js.Nodup) (s : EBUSSampler S eMin n) (hs : ∀ j ∈ js, s.table.locator j = none)
    (hn : n < 2 ^ S.b) :
    (ofWeightsAux p S eMin initW js hnd s hs).2.2 ≤ 2 * S.b * js.length := by
  induction js generalizing s with
  | nil => simp [ofWeightsAux]
  | cons j js ih =>
    dsimp only [ofWeightsAux]; refine le_trans (Nat.add_le_add (b := 2 * S.b) ?_
      (ih (List.nodup_cons.mp hnd).2 _ _)) (by simp [List.length_cons]; ring_nf; rfl)
    rcases initW j with _ | w; · exact Nat.zero_le _
    exact insertInactiveWeight_summaryUpdates_le p s j w _ hn
/-- Construct an `EBUSSampler S eMin n` in a single pass over `Fin n` from `initWeights`. -/
noncomputable def ofWeights (p : DynArrayPolicy) (S : ShiftSchedule) (eMin : ℤ) {n : ℕ}
    (initWeights : Fin n → Option (NormalizedWeight (S.toFloatFormat eMin))) :
    EBUSSampler S eMin n × ℕ × ℕ := ofWeightsAux p S eMin initWeights (List.finRange n)
  (List.nodup_finRange n) (empty S eMin n) (fun _ _ ↦ by simp only [empty_table]; rfl)
private lemma ofWeights_tm (p : DynArrayPolicy) (S : ShiftSchedule) (eMin : ℤ) {n : ℕ}
    (initW : Fin n → Option (NormalizedWeight (Fmt S eMin))) :
    (ofWeights p S eMin initW).1.table = (DynamicBucketTable.ofWeights p (rawVec initW)).1 ∧
      (ofWeights p S eMin initW).2.1 = (DynamicBucketTable.ofWeights p (rawVec initW)).2 :=
  ofWeightsAux_table_and_moves p S eMin initW (List.finRange n) (List.nodup_finRange n)
    (empty S eMin n) (fun _ _ ↦ by simp only [empty_table]; rfl) (DynamicBucketTable.empty S.N n)
    (by simp) (fun _ _ ↦ rfl)
/-- Single-pass construction faithfully represents `initWeights`. -/
@[simp, grind =] theorem ofWeights_weights (p : DynArrayPolicy) (S : ShiftSchedule) (eMin : ℤ)
    {n : ℕ} (initWeights : Fin n → Option (NormalizedWeight (S.toFloatFormat eMin))) :
    (ofWeights p S eMin initWeights).1.weights = initWeights := by
  funext j; apply option_normalizedWeight_eq_of_map
  rw [(ofWeights p S eMin initWeights).1.map_level_sig_weights j,
    (ofWeights_tm p S eMin initWeights).1]; exact DynamicBucketTable.ofWeights_itemWeight p _ j
/-- Single-pass construction incurs `≤ ((S.N : ℝ) + 2 * n) / (1 - 2 * p.threshold)` moves. -/
theorem ofWeights_resizeMoves_le (p : DynArrayPolicy) (S : ShiftSchedule) (eMin : ℤ) {n : ℕ}
    (initWeights : Fin n → Option (NormalizedWeight (S.toFloatFormat eMin))) :
    ((ofWeights p S eMin initWeights).2.1 : ℝ) ≤
      ((S.N : ℝ) + 2 * (n : ℝ)) / (1 - 2 * p.threshold) := by
  rw [(ofWeights_tm p S eMin initWeights).2]; exact DynamicBucketTable.ofWeights_moves_le p _
/-- When `n < 2 ^ S.b`, single-pass construction performs `≤ 2 * S.b * n` summary updates. -/
theorem ofWeights_summaryUpdates_le (p : DynArrayPolicy) (S : ShiftSchedule) (eMin : ℤ) {n : ℕ}
    (initWeights : Fin n → Option (NormalizedWeight (S.toFloatFormat eMin))) (hn : n < 2 ^ S.b) :
    (ofWeights p S eMin initWeights).2.2 ≤ 2 * S.b * n := by
  simpa [ofWeights] using ofWeightsAux_summaryUpdates_le p S eMin initWeights (List.finRange n)
    (List.nodup_finRange n) (empty S eMin n) (fun _ _ ↦ by simp only [empty_table]; rfl) hn
/-- Under an eager policy with `0 < p.threshold`, `ofWeights` satisfies `HasBoundedCapacity p`
and total bucket capacity `≤ S.N + ⌈1 / p.threshold⌉₊ * n`. -/
theorem ofWeights_space_le (p : DynArrayPolicy) (hp : p.IsEager) (ht : 0 < p.threshold)
    (S : ShiftSchedule) (eMin : ℤ) {n : ℕ}
    (initWeights : Fin n → Option (NormalizedWeight (S.toFloatFormat eMin))) :
    let s := (ofWeights p S eMin initWeights).1
    s.table.HasBoundedCapacity p ∧
      ∑ i : Fin S.N, s.table.cap i ≤ S.N + Nat.ceil (1 / p.threshold) * n := by
  dsimp only; rw [(ofWeights_tm p S eMin initWeights).1]
  exact ⟨DynamicBucketTable.ofWeights_hasBoundedCapacity p hp ht _,
    DynamicBucketTable.ofWeights_totalCap_le p hp ht _⟩
end EBUSSampler
end Papers.arxiv_2506_14062
