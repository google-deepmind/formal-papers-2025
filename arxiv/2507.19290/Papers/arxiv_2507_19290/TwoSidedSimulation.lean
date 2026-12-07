module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Amsel, Pratyush Avi, Tyler Chen, Feyza
   Duman Keles, Chinmay Hegde, Cameron Musco, Christopher Musco, David Persson, "Query Efficient
   Structured Matrix Learning", arXiv:2507.19290 (v2), https://arxiv.org/abs/2507.19290.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19290.TwoSidedSimEvents

import all Papers.arxiv_2507_19290.HutchinsonSketching
import all Papers.arxiv_2507_19290.QueryModel
import all Papers.arxiv_2507_19290.TwoSidedSimAlg
import all Papers.arxiv_2507_19290.TwoSidedSimEvents
import all Papers.arxiv_2507_19290.TwoSidedSimParams
import all Papers.arxiv_2507_19290.TwoSidedSimTrace
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Two-Sided Simulation Accuracy and Known-`M` Main Theorem

Proves the deterministic accuracy guarantee on the good event (`core_accuracy_on_good`), the main
known-`M` two-sided simulation theorem (`thm_main_opt_known`, `exists_two_sided_sim_alg`) for
`\label{thm:main_opt_known}` (`main.tex` L486–635), and the
parameter erratum witness `alg_two_sided_simulation_q_erratum`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2507_19290

/-! ### 1. Deterministic Accuracy on the Good Event -/

section Accuracy

private lemma corePickJStar_fst_true_spec {n K r ℓ q m : ℕ} (hr : 0 < r) (hq : 0 < q)
    (hK : 0 < K) (mat : Fin K → Matrix (Fin n) (Fin n) ℝ) (ε M : ℝ) (mask : Fin K → Bool)
    (W : Matrix (Fin m) (Fin n) ℝ) (Ψ : Matrix (Fin n) (Fin m) ℝ)
    (Rmat : Fin r → Matrix (Fin n) (Fin ℓ) ℝ) (u : Fin q → Fin K.factorial)
    (hpk : (corePickJStar hr hq hK mat ε M mask W Ψ Rmat u).1 = true) :
    (1 + ε / 6) * M <
      (coreRepPair hq hK mat mask W Ψ
        (Rmat (corePickJStar hr hq hK mat ε M mask W Ψ Rmat u).2) u).1 := by
  classical
  rw [corePickJStar_def] at hpk ⊢
  dsimp only at hpk ⊢
  split_ifs at hpk ⊢ with hex
  have hspec := finPickFirstTrue_spec r hr _ hex
  simpa [decide_eq_true_eq] using hspec

private lemma corePickJStar_fst_false_spec {n K r ℓ q m : ℕ} (hr : 0 < r) (hq : 0 < q)
    (hK : 0 < K) (mat : Fin K → Matrix (Fin n) (Fin n) ℝ) (ε M : ℝ) (mask : Fin K → Bool)
    (W : Matrix (Fin m) (Fin n) ℝ) (Ψ : Matrix (Fin n) (Fin m) ℝ)
    (Rmat : Fin r → Matrix (Fin n) (Fin ℓ) ℝ) (u : Fin q → Fin K.factorial)
    (hpk : (corePickJStar hr hq hK mat ε M mask W Ψ Rmat u).1 = false) (j : Fin r) :
    (coreRepPair hq hK mat mask W Ψ (Rmat j) u).1 ≤ (1 + ε / 6) * M := by
  classical
  rw [corePickJStar_def] at hpk
  dsimp only at hpk
  split_ifs at hpk with hex
  push Not at hex
  exact not_lt.mp fun hlt ↦ (hex j) (decide_eq_true hlt)

private lemma mul_left_sketch_sub_eq {n m ℓ : ℕ} (Ψ : Matrix (Fin n) (Fin m) ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin n) (Fin ℓ) ℝ) :
    (Ψᵀ * A) * R - Ψᵀ * B * R = Ψᵀ * ((A - B) * R) := by
  rw [Matrix.mul_assoc Ψᵀ A R, Matrix.mul_assoc Ψᵀ B R, ← Matrix.mul_sub, ← Matrix.sub_mul]

/-- Deterministic `(3 + ε) * M` approximation guarantee for `twoSidedCoreAlg` outside the four
failure events (`CoreBadOpt`, `CoreBadCand`, `CoreBadLeft`, `CoreBadSamp`). -/
theorem core_accuracy_on_good {n : ℕ} {F : Finset (Matrix (Fin n) (Fin n) ℝ)}
    (hF16 : 16 ≤ F.card) {ε δ M : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (A B_opt : Matrix (Fin n) (Fin n) ℝ) (hBopt_mem : B_opt ∈ F)
    (hBopt : (open scoped Matrix.Norms.Frobenius in ‖A - B_opt‖) ≤ M)
    (ω : TwoSidedCoreSpace F ε δ)
    (hOpt : ω ∉ CoreBadOpt F ε δ M A B_opt)
    (hCand : ω ∉ CoreBadCand F ε δ M A)
    (hLeft : ω ∉ CoreBadLeft F (Finset.card_pos.mp (by omega)) ε δ M A)
    (hSamp : ω ∉ CoreBadSamp F (Finset.card_pos.mp (by omega)) ε δ M A) :
    (open scoped Matrix.Norms.Frobenius in
      ‖A - (twoSidedCoreAlg F (Finset.card_pos.mp (by omega)) ε δ M).run ω A‖) ≤
        (3 + ε) * M := by
  let hF : F.Nonempty := Finset.card_pos.mp (by omega)
  let s := twoSidedCoreRounds F; let r := twoSidedCoreRightSketches F
  let q := twoSidedCoreSampleSize F δ
  let hr := twoSidedCoreRightSketches_pos F; let hq := twoSidedCoreSampleSize_pos F δ
  let mat : Fin F.card → Matrix (Fin n) (Fin n) ℝ := fun idx ↦ (finsetIdx F idx).1
  let Ψ := coreLeftSketch F ε δ ω.2
  let Rsk := fun a b ↦ coreRightSketch F ε δ ω.1.1 a b
  let st := idealState hr hq hF.card_pos mat ε M A Ψ Rsk ω.1.2
  have hM_nn : 0 ≤ M :=
    le_trans (open scoped Matrix.Norms.Frobenius in norm_nonneg (A - B_opt)) hBopt
  obtain ⟨⟨_, _, _, hF_lt_pow⟩, _, _, _, _⟩ := core_param_bounds hF16 hε0 hε1 hδ0 hδ1
  let idx_opt := (finsetIdx F).symm ⟨B_opt, hBopt_mem⟩
  have hmat_opt : mat idx_opt = B_opt :=
    congrArg Subtype.val ((finsetIdx F).apply_symm_apply ⟨B_opt, hBopt_mem⟩)
  have hgoodOpt (i : Fin (s + 1)) (j : Fin r) :
      (open scoped Matrix.Norms.Frobenius in ‖(A - B_opt) * Rsk i j‖) ≤ (1 + ε / 12) * M :=
    not_lt.mp fun hlt ↦ hOpt ⟨i, j, hlt⟩
  have hgoodCand (i : Fin (s + 1)) (B : Matrix (Fin n) (Fin n) ℝ) (hBF : B ∈ F)
      (hB : ∀ j : Fin r, (open scoped Matrix.Norms.Frobenius in ‖(A - B) * Rsk i j‖) ≤
        (3 + 3 * ε / 4) * M) :
      (open scoped Matrix.Norms.Frobenius in ‖A - B‖) ≤ (3 + ε) * M :=
    not_lt.mp fun hlt ↦ hCand ⟨i, B, hBF, hlt, hB⟩
  have hgoodLeft (i : Fin (s + 1)) (jSeq : Fin i.1 → Fin r) (j : Fin r) (t : Fin q) :
      let mask := branchMask hF.card_pos mat ε M A Rsk i.1 i.isLt.le jSeq
      let B := mat (maskSampleIdx hF.card_pos mask (ω.1.2 i t))
      let C := (A - B) * Rsk i j
      (1 - ε / 16) * (open scoped Matrix.Norms.Frobenius in ‖C‖) ≤
        (open scoped Matrix.Norms.Frobenius in ‖Ψᵀ * C‖) ∧
      (open scoped Matrix.Norms.Frobenius in ‖Ψᵀ * C‖) ≤
        (1 + ε / 16) * (open scoped Matrix.Norms.Frobenius in ‖C‖) :=
    not_not.mp fun hnot ↦ hLeft ⟨i, jSeq, j, t, hnot⟩
  have hgoodSamp (i : Fin (s + 1)) :
      (st i.1 i.isLt.le).1 = false → (maskSet (st i.1 i.isLt.le).2.2).Nonempty →
      ∀ j : Fin r,
        let S' := (maskSet (st i.1 i.isLt.le).2.2).filter fun idx ↦
          (open scoped Matrix.Norms.Frobenius in ‖(A - mat idx) * Rsk i j‖) ≤ (1 + ε / 12) * M
        (∀ t : Fin q, maskSampleIdx hF.card_pos (st i.1 i.isLt.le).2.2 (ω.1.2 i t) ∉ S') →
        2 ^ s * S'.card < (maskSet (st i.1 i.isLt.le).2.2).card := by
    intro h1 h2 j S' hall
    by_contra hle; push Not at hle
    exact hSamp (Set.mem_iUnion.mpr ⟨i, h1, h2, j, hle, hall⟩)
  have hopt_surv : ∀ (t : ℕ) (ht : t ≤ s + 1), (st t ht).2.2 idx_opt = true := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have ih' := ih (Nat.le_of_succ_le ht)
      change (coreNextState hr hq hF.card_pos mat ε M (st t (Nat.le_of_succ_le ht)) (Ψᵀ * A) Ψ
        (Rsk ⟨t, ht⟩) (ω.1.2 ⟨t, ht⟩) (fun j ↦ A * Rsk ⟨t, ht⟩ j)).2.2 idx_opt = true
      rw [coreNextState_def]
      dsimp only
      split_ifs
      · exact ih'
      · simp only [ih', Bool.true_and]
        exact decide_eq_true (by rw [← Matrix.sub_mul, hmat_opt]; exact hgoodOpt ⟨t, ht⟩ _)
      · exact ih'
  have hmask_ne (t : ℕ) (ht : t ≤ s + 1) : (maskSet (st t ht).2.2).Nonempty :=
    ⟨idx_opt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hopt_surv t ht⟩⟩
  have hleft_active (i : Fin (s + 1)) (hact : (st i.1 i.isLt.le).1 = false)
      (j : Fin r) (t : Fin q) :
      let B := mat (maskSampleIdx hF.card_pos (st i.1 i.isLt.le).2.2 (ω.1.2 i t))
      let C := (A - B) * Rsk i j
      (1 - ε / 16) * (open scoped Matrix.Norms.Frobenius in ‖C‖) ≤
        (open scoped Matrix.Norms.Frobenius in ‖Ψᵀ * C‖) ∧
      (open scoped Matrix.Norms.Frobenius in ‖Ψᵀ * C‖) ≤
        (1 + ε / 16) * (open scoped Matrix.Norms.Frobenius in ‖C‖) := by
    obtain ⟨jSeq, hjSeq⟩ := idealState_mask_eq_branchMask hr hq hF.card_pos mat ε M A Ψ Rsk
      ω.1.2 i.1 i.isLt.le hact
    have h := hgoodLeft i jSeq j t
    dsimp only at h ⊢
    rwa [hjSeq]
  have hshrink : ∀ (t : ℕ) (ht : t ≤ s + 1),
      (st t ht).1 = false → 2 ^ (t * s) * (maskSet (st t ht).2.2).card ≤ F.card := by
    intro t
    induction t with
    | zero =>
      intro _ _
      rw [maskSet_def]
      simpa [Fintype.card_fin] using
        Finset.card_filter_le (Finset.univ : Finset (Fin F.card)) _
    | succ t ih_rec =>
      intro ht hact1
      have ht_le : t ≤ s + 1 := Nat.le_of_succ_le ht
      let prev := st t ht_le; let i : Fin (s + 1) := ⟨t, ht⟩
      let pick := corePickJStar hr hq hF.card_pos mat ε M prev.2.2 (Ψᵀ * A) Ψ (Rsk i) (ω.1.2 i)
      have hst_eq : st (t + 1) ht = coreNextState hr hq hF.card_pos mat ε M prev (Ψᵀ * A) Ψ
          (Rsk i) (ω.1.2 i) (fun j ↦ A * Rsk i j) := rfl
      have hprev_f : prev.1 = false := by
        by_contra hnt
        have hp : prev.1 = true := Bool.eq_true_of_not_eq_false hnt
        have h1 : (st (t + 1) ht).1 = true := by
          rw [hst_eq, coreNextState_def]; simp [hp]
        exact absurd (h1.symm.trans hact1) (by simp)
      have hpk_t : pick.1 = true := by
        by_contra hnf
        have hpf : pick.1 = false := Bool.eq_false_iff.mpr hnf
        have hpf' : (corePickJStar hr hq hF.card_pos mat ε M prev.2.2 (Ψᵀ * A) Ψ (Rsk i)
            (ω.1.2 i)).1 = false := hpf
        have h1 : (st (t + 1) ht).1 = true := by
          rw [hst_eq, coreNextState_def]; simp [hprev_f, hpf']
        exact absurd (h1.symm.trans hact1) (by simp)
      have hpk_t' : (corePickJStar hr hq hF.card_pos mat ε M prev.2.2 (Ψᵀ * A) Ψ (Rsk i)
          (ω.1.2 i)).1 = true := hpk_t
      have ih := ih_rec ht_le hprev_f
      have hrep_gt := corePickJStar_fst_true_spec hr hq hF.card_pos mat ε M prev.2.2 (Ψᵀ * A) Ψ
        (Rsk i) (ω.1.2 i) hpk_t
      let S' := (maskSet prev.2.2).filter fun idx ↦
        (open scoped Matrix.Norms.Frobenius in ‖(A - mat idx) * Rsk i pick.2‖) ≤ (1 + ε / 12) * M
      have hmiss (t_s : Fin q) : maskSampleIdx hF.card_pos prev.2.2 (ω.1.2 i t_s) ∉ S' := by
        let idx := maskSampleIdx hF.card_pos prev.2.2 (ω.1.2 i t_s)
        have hmin := (finArgminPair_mem_and_min q hq
          (fun t' ↦ open scoped Matrix.Norms.Frobenius in
            ‖(Ψᵀ * A) * Rsk i pick.2 -
              Ψᵀ * mat (maskSampleIdx hF.card_pos prev.2.2 (ω.1.2 i t')) * Rsk i pick.2‖)
          (fun t' ↦ maskSampleIdx hF.card_pos prev.2.2 (ω.1.2 i t'))).choose_spec.2 t_s
        have hpair_le : (coreRepPair hq hF.card_pos mat prev.2.2 (Ψᵀ * A) Ψ (Rsk i pick.2)
            (ω.1.2 i)).1 ≤ (open scoped Matrix.Norms.Frobenius in
              ‖Ψᵀ * ((A - mat idx) * Rsk i pick.2)‖) := by
          have heq := (finArgminPair_mem_and_min q hq
            (fun t' ↦ open scoped Matrix.Norms.Frobenius in
              ‖(Ψᵀ * A) * Rsk i pick.2 -
                Ψᵀ * mat (maskSampleIdx hF.card_pos prev.2.2 (ω.1.2 i t')) * Rsk i pick.2‖)
            (fun t' ↦ maskSampleIdx hF.card_pos prev.2.2 (ω.1.2 i t'))).choose_spec.1
          change (finArgminPair _ _ _ _).1 ≤ _
          rw [heq, ← mul_left_sketch_sub_eq Ψ A (mat idx) (Rsk i pick.2)]
          exact hmin
        have hL := (hleft_active i hprev_f pick.2 t_s).2
        have hmul_c : (1 + ε / 12) * (1 + ε / 16) ≤ 1 + ε / 6 := by nlinarith
        have hlt_mul : (1 + ε / 16) * ((1 + ε / 12) * M) <
            (1 + ε / 16) * (open scoped Matrix.Norms.Frobenius in
              ‖(A - mat idx) * Rsk i pick.2‖) :=
          calc (1 + ε / 16) * ((1 + ε / 12) * M)
              = ((1 + ε / 12) * (1 + ε / 16)) * M := by ring
            _ ≤ (1 + ε / 6) * M := mul_le_mul_of_nonneg_right hmul_c hM_nn
            _ < (coreRepPair hq hF.card_pos mat prev.2.2 (Ψᵀ * A) Ψ (Rsk i pick.2)
                (ω.1.2 i)).1 := hrep_gt
            _ ≤ (open scoped Matrix.Norms.Frobenius in
                ‖Ψᵀ * ((A - mat idx) * Rsk i pick.2)‖) := hpair_le
            _ ≤ (1 + ε / 16) * (open scoped Matrix.Norms.Frobenius in
                ‖(A - mat idx) * Rsk i pick.2‖) := hL
        have hgt_M : (1 + ε / 12) * M <
            (open scoped Matrix.Norms.Frobenius in ‖(A - mat idx) * Rsk i pick.2‖) :=
          lt_of_mul_lt_mul_left hlt_mul (by positivity)
        intro hmem
        exact not_le_of_gt hgt_M (Finset.mem_filter.mp hmem).2
      have hlt_S' := hgoodSamp i hprev_f (hmask_ne t ht_le) pick.2 hmiss
      have hmask_eq : maskSet (st (t + 1) ht).2.2 = S' := by
        ext idx
        dsimp only [S']
        rw [hst_eq, coreNextState_def]
        simp only [hprev_f, Bool.false_eq_true, ↓reduceIte, hpk_t', maskSet_def,
          Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, decide_eq_true_eq,
          Matrix.sub_mul]
        rfl
      rw [hmask_eq]
      calc 2 ^ ((t + 1) * s) * S'.card
          = 2 ^ (t * s) * (2 ^ s * S'.card) := by
              rw [add_mul, one_mul, pow_add]; ring
        _ ≤ 2 ^ (t * s) * (maskSet prev.2.2).card := Nat.mul_le_mul_left _ hlt_S'.le
        _ ≤ F.card := ih
  have hterm : (st (s + 1) le_rfl).1 = true := by
    by_contra hnt
    have hnf : (st (s + 1) le_rfl).1 = false := Bool.eq_false_iff.mpr hnt
    have hsh := hshrink (s + 1) le_rfl hnf
    have h1 : 1 ≤ (maskSet (st (s + 1) le_rfl).2.2).card := (hmask_ne (s + 1) le_rfl).card_pos
    have hpow_le : 2 ^ ((s + 1) * s) ≤ F.card :=
      (Nat.mul_one (2 ^ ((s + 1) * s))).symm.trans_le
        ((Nat.mul_le_mul_left (2 ^ ((s + 1) * s)) h1).trans hsh)
    have hpow_r : (2 : ℝ) ^ ((s + 1) * s) ≤ (F.card : ℝ) := by exact_mod_cast hpow_le
    linarith
  have hacc : ∀ (t : ℕ) (ht : t ≤ s + 1), (st t ht).1 = true →
      (open scoped Matrix.Norms.Frobenius in ‖A - mat (st t ht).2.1‖) ≤ (3 + ε) * M := by
    intro t
    induction t with
    | zero =>
      intro _ h0
      simp only [st, idealState_zero] at h0
      exact absurd h0 (by decide)
    | succ t ih_acc =>
      intro ht hdone
      have ht_le : t ≤ s + 1 := Nat.le_of_succ_le ht
      let prev := st t ht_le; let i : Fin (s + 1) := ⟨t, ht⟩
      let pick := corePickJStar hr hq hF.card_pos mat ε M prev.2.2 (Ψᵀ * A) Ψ (Rsk i) (ω.1.2 i)
      have hst_eq : st (t + 1) ht = coreNextState hr hq hF.card_pos mat ε M prev (Ψᵀ * A) Ψ
          (Rsk i) (ω.1.2 i) (fun j ↦ A * Rsk i j) := rfl
      by_cases hp : prev.1 = true
      · have heq : st (t + 1) ht = prev := by
          rw [hst_eq, coreNextState_def]; simp [hp]
        rw [heq]; exact ih_acc ht_le hp
      · have hpf : prev.1 = false := Bool.eq_false_iff.mpr hp
        have hpk_f : pick.1 = false := by
          by_contra hnt
          have hpt : (corePickJStar hr hq hF.card_pos mat ε M prev.2.2 (Ψᵀ * A) Ψ (Rsk i)
              (ω.1.2 i)).1 = true := Bool.eq_true_of_not_eq_false hnt
          have hfalse : (st (t + 1) ht).1 = false := by
            rw [hst_eq, coreNextState_def]; simp [hpf, hpt]
          exact absurd (hdone.symm.trans hfalse) (by simp)
        have hpk_f' : (corePickJStar hr hq hF.card_pos mat ε M prev.2.2 (Ψᵀ * A) Ψ (Rsk i)
            (ω.1.2 i)).1 = false := hpk_f
        have hidx_eq : (st (t + 1) ht).2.1 =
            coreBestIdx hr hq hF.card_pos mat prev.2.2 (Ψᵀ * A) Ψ (Rsk i) (ω.1.2 i) := by
          rw [hst_eq, coreNextState_def]; simp [hpf, hpk_f']
        let idx_best := coreBestIdx hr hq hF.card_pos mat prev.2.2 (Ψᵀ * A) Ψ (Rsk i) (ω.1.2 i)
        let B_tilde := mat idx_best
        have hspec := maskBestIdx_spec hF.card_pos prev.2.2 (hmask_ne t ht_le)
          fun idx ↦ finMax r hr fun j ↦ open scoped Matrix.Norms.Frobenius in
            ‖mat (coreRepPair hq hF.card_pos mat prev.2.2 (Ψᵀ * A) Ψ (Rsk i j) (ω.1.2 i)).2 *
              Rsk i j - mat idx * Rsk i j‖
        have hBtilde_mem : B_tilde ∈ F := (finsetIdx F idx_best).2
        have hrep_err (j : Fin r) :
            let rj := (coreRepPair hq hF.card_pos mat prev.2.2 (Ψᵀ * A) Ψ (Rsk i j) (ω.1.2 i)).2
            (open scoped Matrix.Norms.Frobenius in ‖(A - mat rj) * Rsk i j‖) ≤ (1 + ε / 4) * M := by
          have hpair_le := corePickJStar_fst_false_spec hr hq hF.card_pos mat ε M prev.2.2
            (Ψᵀ * A) Ψ (Rsk i) (ω.1.2 i) hpk_f j
          obtain ⟨t₀, ht₀_eq, _⟩ := finArgminPair_mem_and_min q hq
            (fun t' ↦ open scoped Matrix.Norms.Frobenius in
              ‖(Ψᵀ * A) * Rsk i j -
                Ψᵀ * mat (maskSampleIdx hF.card_pos prev.2.2 (ω.1.2 i t')) * Rsk i j‖)
            (fun t' ↦ maskSampleIdx hF.card_pos prev.2.2 (ω.1.2 i t'))
          have hrj_eq : (coreRepPair hq hF.card_pos mat prev.2.2 (Ψᵀ * A) Ψ (Rsk i j)
              (ω.1.2 i)).2 = maskSampleIdx hF.card_pos prev.2.2 (ω.1.2 i t₀) :=
            congrArg Prod.snd ht₀_eq
          have hval_eq : (coreRepPair hq hF.card_pos mat prev.2.2 (Ψᵀ * A) Ψ (Rsk i j)
              (ω.1.2 i)).1 = (open scoped Matrix.Norms.Frobenius in
                ‖Ψᵀ * ((A - mat (maskSampleIdx hF.card_pos prev.2.2 (ω.1.2 i t₀))) *
                  Rsk i j)‖) := by
            change (finArgminPair _ _ _ _).1 = _
            rw [ht₀_eq, ← mul_left_sketch_sub_eq Ψ A _ (Rsk i j)]
          have hL := (hleft_active i hpf j t₀).1
          rw [hrj_eq]
          have h1ε_pos : 0 < 1 - ε / 16 := by linarith
          have hfac : 1 + ε / 6 ≤ (1 - ε / 16) * (1 + ε / 4) := by nlinarith
          have hmul_le : (1 - ε / 16) * (open scoped Matrix.Norms.Frobenius in
              ‖(A - mat (maskSampleIdx hF.card_pos prev.2.2 (ω.1.2 i t₀))) * Rsk i j‖) ≤
              (1 - ε / 16) * ((1 + ε / 4) * M) :=
            calc (1 - ε / 16) * (open scoped Matrix.Norms.Frobenius in
                ‖(A - mat (maskSampleIdx hF.card_pos prev.2.2 (ω.1.2 i t₀))) * Rsk i j‖)
                ≤ (open scoped Matrix.Norms.Frobenius in
                  ‖Ψᵀ * ((A - mat (maskSampleIdx hF.card_pos prev.2.2 (ω.1.2 i t₀))) *
                    Rsk i j)‖) := hL
              _ = (coreRepPair hq hF.card_pos mat prev.2.2 (Ψᵀ * A) Ψ (Rsk i j)
                  (ω.1.2 i)).1 := hval_eq.symm
              _ ≤ (1 + ε / 6) * M := hpair_le
              _ ≤ ((1 - ε / 16) * (1 + ε / 4)) * M :=
                  mul_le_mul_of_nonneg_right hfac hM_nn
              _ = (1 - ε / 16) * ((1 + ε / 4) * M) := by ring
          exact le_of_mul_le_mul_left hmul_le h1ε_pos
        have hopt_proxy_le : finMax r hr (fun j ↦ open scoped Matrix.Norms.Frobenius in
            ‖mat (coreRepPair hq hF.card_pos mat prev.2.2 (Ψᵀ * A) Ψ (Rsk i j) (ω.1.2 i)).2 *
              Rsk i j - B_opt * Rsk i j‖) ≤ (2 + ε / 2) * M := by
          refine (finMax_le_iff r hr _ _).mpr fun j ↦ ?_
          let rj := (coreRepPair hq hF.card_pos mat prev.2.2 (Ψᵀ * A) Ψ (Rsk i j) (ω.1.2 i)).2
          open scoped Matrix.Norms.Frobenius in
          have hdiff : mat rj * Rsk i j - B_opt * Rsk i j =
              (A - B_opt) * Rsk i j - (A - mat rj) * Rsk i j := by
            rw [Matrix.sub_mul, Matrix.sub_mul]; abel
          calc (open scoped Matrix.Norms.Frobenius in ‖mat rj * Rsk i j - B_opt * Rsk i j‖)
              = (open scoped Matrix.Norms.Frobenius in
                  ‖(A - B_opt) * Rsk i j - (A - mat rj) * Rsk i j‖) := by rw [hdiff]
            _ ≤ (open scoped Matrix.Norms.Frobenius in ‖(A - B_opt) * Rsk i j‖) +
                  (open scoped Matrix.Norms.Frobenius in ‖(A - mat rj) * Rsk i j‖) :=
                norm_sub_le _ _
            _ ≤ (1 + ε / 12) * M + (1 + ε / 4) * M := add_le_add (hgoodOpt i j) (hrep_err j)
            _ ≤ (2 + ε / 2) * M := by nlinarith
        have htilde_proxy : ∀ j : Fin r,
            (open scoped Matrix.Norms.Frobenius in
              ‖mat (coreRepPair hq hF.card_pos mat prev.2.2 (Ψᵀ * A) Ψ (Rsk i j) (ω.1.2 i)).2 *
                Rsk i j - B_tilde * Rsk i j‖) ≤ (2 + ε / 2) * M := by
          refine (finMax_le_iff r hr _ _).mp ?_
          have hmin_opt := hspec.2 idx_opt
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hopt_surv t ht_le⟩)
          change finMax r hr (fun j ↦ open scoped Matrix.Norms.Frobenius in
              ‖mat (coreRepPair hq hF.card_pos mat prev.2.2 (Ψᵀ * A) Ψ (Rsk i j) (ω.1.2 i)).2 *
                Rsk i j - B_tilde * Rsk i j‖) ≤ _
          refine hmin_opt.trans ?_
          simpa only [hmat_opt] using hopt_proxy_le
        have hcand_bound : ∀ j : Fin r,
            (open scoped Matrix.Norms.Frobenius in ‖(A - B_tilde) * Rsk i j‖) ≤
              (3 + 3 * ε / 4) * M := by
          intro j
          let rj := (coreRepPair hq hF.card_pos mat prev.2.2 (Ψᵀ * A) Ψ (Rsk i j) (ω.1.2 i)).2
          open scoped Matrix.Norms.Frobenius in
          have hsum : (A - B_tilde) * Rsk i j =
              (A - mat rj) * Rsk i j + (mat rj * Rsk i j - B_tilde * Rsk i j) := by
            rw [Matrix.sub_mul, Matrix.sub_mul]; abel
          calc (open scoped Matrix.Norms.Frobenius in ‖(A - B_tilde) * Rsk i j‖)
              ≤ (open scoped Matrix.Norms.Frobenius in ‖(A - mat rj) * Rsk i j‖) +
                  (open scoped Matrix.Norms.Frobenius in ‖mat rj * Rsk i j - B_tilde * Rsk i j‖) :=
                hsum ▸ norm_add_le _ _
            _ ≤ (1 + ε / 4) * M + (2 + ε / 2) * M := add_le_add (hrep_err j) (htilde_proxy j)
            _ = (3 + 3 * ε / 4) * M := by ring
        rw [hidx_eq]
        exact hgoodCand i B_tilde hBtilde_mem hcand_bound
  have hrun := twoSidedCoreAlg_run_eq_idealState F hF ε δ M ω A
  dsimp only at hrun
  rw [hrun]
  split_ifs with hif
  · exact hacc (s + 1) le_rfl hif
  · exact absurd hterm hif

end Accuracy

/-! ### 2. Main Known-`M` Theorem and Erratum -/

section MainTheorem

private lemma measurable_run_left {n m : ℕ} {Ω Out : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Out]
    {alg : AdaptiveMatvecAlg n m Ω Out} (halg : alg.IsMeasurable)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    Measurable fun ω : Ω ↦ alg.run ω A :=
  halg.measurable_run.comp (measurable_id.prodMk measurable_const)

private lemma twoSidedSimAlg_run_le_one {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) (ε δ M : ℝ) (h1 : F.card ≤ 1) (ω : TwoSidedSimSpace F ε δ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (twoSidedSimAlg F hF ε δ M).run ω A = (finsetIdx F ⟨0, hF.card_pos⟩).1 := by
  rw [twoSidedSimAlg_of_card_le_one F hF ε δ M h1, AdaptiveMatvecAlg.run_castQueries,
    AdaptiveMatvecAlg.run_def]

private lemma twoSidedSimAlg_run_lt_sixteen {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) (ε δ M : ℝ) (h1 : ¬ F.card ≤ 1) (h16 : F.card < 16)
    (ω : TwoSidedSimSpace F ε δ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (twoSidedSimAlg F hF ε δ M).run ω A = (oneSidedHutchAlg F hF ε δ).run ω.1 A := by
  rw [twoSidedSimAlg_of_card_lt_sixteen F hF ε δ M h1 h16, AdaptiveMatvecAlg.run_castQueries,
    AdaptiveMatvecAlg.run_comap]

private lemma twoSidedSimAlg_run_sixteen_le {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) (ε δ M : ℝ) (h16 : 16 ≤ F.card)
    (ω : TwoSidedSimSpace F ε δ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (twoSidedSimAlg F hF ε δ M).run ω A = (twoSidedCoreAlg F hF ε δ M).run ω.2 A := by
  rw [twoSidedSimAlg_of_sixteen_le_card F hF ε δ M h16, AdaptiveMatvecAlg.run_castQueries,
    AdaptiveMatvecAlg.run_comap]

/-- **Known-`M` Two-Sided Simulation (`\label{thm:main_opt_known}`, `main.tex` L486–635)**:
for every nonempty finite matrix family `F`, `ε, δ ∈ (0, 1)`, target matrix `A`, and `M ≥ optFrob`,
`twoSidedSimAlg` returns `B̃ ∈ F` satisfying `‖A - B̃‖_F ≤ (3 + ε) * M` with probability
strictly greater than `1 - δ`. -/
theorem thm_main_opt_known {n : ℕ} {F : Finset (Matrix (Fin n) (Fin n) ℝ)} (hF : F.Nonempty)
    {ε δ M : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hM : optFrob A F ≤ M) :
    1 - δ < (twoSidedSimMeasure F ε δ).real
      {ω | (twoSidedSimAlg F hF ε δ M).run ω A ∈ F ∧
        (open scoped Matrix.Norms.Frobenius in
          ‖A - (twoSidedSimAlg F hF ε δ M).run ω A‖) ≤ (3 + ε) * M} := by
  have hM_nn : 0 ≤ M := (optFrob_nonneg A F).trans hM
  by_cases h1 : F.card ≤ 1
  · have huniv :
        {ω : TwoSidedSimSpace F ε δ | (twoSidedSimAlg F hF ε δ M).run ω A ∈ F ∧
          (open scoped Matrix.Norms.Frobenius in
            ‖A - (twoSidedSimAlg F hF ε δ M).run ω A‖) ≤ (3 + ε) * M} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true,
        twoSidedSimAlg_run_le_one F hF ε δ M h1]
      refine ⟨(finsetIdx F ⟨0, hF.card_pos⟩).2, ?_⟩
      obtain ⟨B_opt, hBopt_mem, hBopt_norm⟩ := exists_mem_frobenius_norm_eq_optFrob A hF
      let e := finsetIdx F
      have heq_idx : (⟨0, hF.card_pos⟩ : Fin F.card) = e.symm ⟨B_opt, hBopt_mem⟩ :=
        Fin.ext (by have := (e.symm ⟨B_opt, hBopt_mem⟩).isLt; omega)
      change (open scoped Matrix.Norms.Frobenius in ‖A - (e ⟨0, hF.card_pos⟩).1‖) ≤ (3 + ε) * M
      rw [heq_idx, congrArg Subtype.val (e.apply_symm_apply ⟨B_opt, hBopt_mem⟩), hBopt_norm]
      nlinarith
    rw [huniv, probReal_univ]; linarith
  · by_cases h16 : F.card < 16
    · have hmeas_run : Measurable fun ω₁ : Fin (oneSidedHutchQueries F ε δ) × Fin n → ℝ ↦
          (oneSidedHutchAlg F hF ε δ).run ω₁ A :=
        measurable_run_left (isMeasurable_oneSidedHutchAlg F hF ε δ) A
      let S₁ : Set (Fin (oneSidedHutchQueries F ε δ) × Fin n → ℝ) :=
        {ω₁ | (oneSidedHutchAlg F hF ε δ).run ω₁ A ∈ F ∧
          (open scoped Matrix.Norms.Frobenius in
            ‖A - (oneSidedHutchAlg F hF ε δ).run ω₁ A‖) ≤ (1 + ε) * optFrob A F}
      have hS₁_meas : MeasurableSet S₁ :=
        (hmeas_run (Finset.measurableSet F)).inter
          (measurableSet_le (measurable_frobeniusNorm _ fun a b ↦
            measurable_const.sub ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp
              hmeas_run))) measurable_const)
      have hmp : MeasurePreserving (Prod.fst : TwoSidedSimSpace F ε δ → _)
          (twoSidedSimMeasure F ε δ) (rademacherSketchMeasure n (oneSidedHutchQueries F ε δ)) :=
        measurePreserving_fst
      have hsub : Prod.fst ⁻¹' S₁ ⊆
          {ω : TwoSidedSimSpace F ε δ | (twoSidedSimAlg F hF ε δ M).run ω A ∈ F ∧
            (open scoped Matrix.Norms.Frobenius in
              ‖A - (twoSidedSimAlg F hF ε δ M).run ω A‖) ≤ (3 + ε) * M} := by
        intro ω ⟨hmem, hnorm⟩
        simp only [Set.mem_ofPred_eq, twoSidedSimAlg_run_lt_sixteen F hF ε δ M h1 h16]
        refine ⟨hmem, hnorm.trans ?_⟩
        calc (1 + ε) * optFrob A F ≤ (1 + ε) * M := mul_le_mul_of_nonneg_left hM (by linarith)
          _ ≤ (3 + ε) * M := mul_le_mul_of_nonneg_right (by linarith) hM_nn
      have hpre : (twoSidedSimMeasure F ε δ).real (Prod.fst ⁻¹' S₁) =
          (rademacherSketchMeasure n (oneSidedHutchQueries F ε δ)).real S₁ := by
        rw [measureReal_def, hmp.measure_preimage hS₁_meas.nullMeasurableSet, ← measureReal_def]
      exact (clm_one_sided_hutch hF hε0 hε1 hδ0 hδ1 A).trans_le
        (hpre ▸ measureReal_mono hsub (measure_ne_top _ _))
    · have hF16 : 16 ≤ F.card := Nat.le_of_not_lt h16
      obtain ⟨B_opt, hBopt_mem, hBopt_norm⟩ := exists_mem_frobenius_norm_eq_optFrob A hF
      have hBopt : (open scoped Matrix.Norms.Frobenius in ‖A - B_opt‖) ≤ M :=
        hBopt_norm.le.trans hM
      let Good₂ : Set (TwoSidedCoreSpace F ε δ) :=
        {ω₂ | (twoSidedCoreAlg F hF ε δ M).run ω₂ A ∈ F ∧
          (open scoped Matrix.Norms.Frobenius in
            ‖A - (twoSidedCoreAlg F hF ε δ M).run ω₂ A‖) ≤ (3 + ε) * M}
      have hmeas_run : Measurable fun ω₂ : TwoSidedCoreSpace F ε δ ↦
          (twoSidedCoreAlg F hF ε δ M).run ω₂ A :=
        measurable_run_left (isMeasurable_twoSidedCoreAlg F hF ε δ M) A
      have hGood₂_meas : MeasurableSet Good₂ :=
        (hmeas_run (Finset.measurableSet F)).inter
          (measurableSet_le (measurable_frobeniusNorm _ fun a b ↦
            measurable_const.sub ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp
              hmeas_run))) measurable_const)
      let Bad := CoreBadOpt F ε δ M A B_opt ∪ CoreBadCand F ε δ M A ∪
        CoreBadLeft F hF ε δ M A ∪ CoreBadSamp F hF ε δ M A
      have hcompl_sub : Good₂ᶜ ⊆ Bad := by
        intro ω₂ hω₂
        by_contra hnb
        have h1' : ω₂ ∉ CoreBadOpt F ε δ M A B_opt := fun h ↦ hnb (Or.inl (Or.inl (Or.inl h)))
        have h2' : ω₂ ∉ CoreBadCand F ε δ M A := fun h ↦ hnb (Or.inl (Or.inl (Or.inr h)))
        have h3' : ω₂ ∉ CoreBadLeft F hF ε δ M A := fun h ↦ hnb (Or.inl (Or.inr h))
        have h4' : ω₂ ∉ CoreBadSamp F hF ε δ M A := fun h ↦ hnb (Or.inr h)
        exact hω₂ ⟨twoSidedCoreAlg_run_mem F hF ε δ M ω₂ A,
          core_accuracy_on_good hF16 hε0 hε1 hδ0 hδ1 A B_opt hBopt_mem hBopt ω₂ h1' h2' h3' h4'⟩
      have hbad_lt : (twoSidedCoreMeasure F ε δ).real Bad < δ := by
        have hOpt := coreBadOpt_real_lt hF16 hε0 hε1 hδ0 hδ1 A B_opt hBopt
        have hCand := coreBadCand_real_lt (M := M) hF16 hε0 hε1 hδ0 hδ1 A
        have hLeft := coreBadLeft_real_le (M := M) hF16 hε0 hε1 hδ0 hδ1 A
        have hSamp := coreBadSamp_real_le (M := M) hF16 hε0 hε1 hδ0 hδ1 A
        have h1' : (twoSidedCoreMeasure F ε δ).real
            (CoreBadOpt F ε δ M A B_opt ∪ CoreBadCand F ε δ M A) ≤
            (twoSidedCoreMeasure F ε δ).real (CoreBadOpt F ε δ M A B_opt) +
              (twoSidedCoreMeasure F ε δ).real (CoreBadCand F ε δ M A) :=
          measureReal_union_le _ _
        have h2' : (twoSidedCoreMeasure F ε δ).real
            (CoreBadOpt F ε δ M A B_opt ∪ CoreBadCand F ε δ M A ∪ CoreBadLeft F hF ε δ M A) ≤
            (twoSidedCoreMeasure F ε δ).real
              (CoreBadOpt F ε δ M A B_opt ∪ CoreBadCand F ε δ M A) +
              (twoSidedCoreMeasure F ε δ).real (CoreBadLeft F hF ε δ M A) :=
          measureReal_union_le _ _
        have h3' : (twoSidedCoreMeasure F ε δ).real Bad ≤
            (twoSidedCoreMeasure F ε δ).real
              (CoreBadOpt F ε δ M A B_opt ∪ CoreBadCand F ε δ M A ∪ CoreBadLeft F hF ε δ M A) +
              (twoSidedCoreMeasure F ε δ).real (CoreBadSamp F hF ε δ M A) :=
          measureReal_union_le _ _
        linarith
      have hGood₂_gt : 1 - δ < (twoSidedCoreMeasure F ε δ).real Good₂ := by
        have hcompl_lt : (twoSidedCoreMeasure F ε δ).real Good₂ᶜ < δ :=
          (measureReal_mono hcompl_sub (measure_ne_top _ _)).trans_lt hbad_lt
        rw [measureReal_compl hGood₂_meas, probReal_univ] at hcompl_lt
        linarith
      have hmp : MeasurePreserving (Prod.snd : TwoSidedSimSpace F ε δ → _)
          (twoSidedSimMeasure F ε δ) (twoSidedCoreMeasure F ε δ) :=
        measurePreserving_snd
      have hsub : Prod.snd ⁻¹' Good₂ ⊆
          {ω : TwoSidedSimSpace F ε δ | (twoSidedSimAlg F hF ε δ M).run ω A ∈ F ∧
            (open scoped Matrix.Norms.Frobenius in
              ‖A - (twoSidedSimAlg F hF ε δ M).run ω A‖) ≤ (3 + ε) * M} := by
        intro ω hω
        change (twoSidedCoreAlg F hF ε δ M).run ω.2 A ∈ F ∧
          (open scoped Matrix.Norms.Frobenius in
            ‖A - (twoSidedCoreAlg F hF ε δ M).run ω.2 A‖) ≤ (3 + ε) * M at hω
        exact ⟨by rw [twoSidedSimAlg_run_sixteen_le F hF ε δ M hF16]; exact hω.1,
          by rw [twoSidedSimAlg_run_sixteen_le F hF ε δ M hF16]; exact hω.2⟩
      have hpre : (twoSidedSimMeasure F ε δ).real (Prod.snd ⁻¹' Good₂) =
          (twoSidedCoreMeasure F ε δ).real Good₂ := by
        rw [measureReal_def, hmp.measure_preimage hGood₂_meas.nullMeasurableSet, ← measureReal_def]
      exact hGood₂_gt.trans_le (hpre ▸ measureReal_mono hsub (measure_ne_top _ _))

/-- Existential formulation of `\label{thm:main_opt_known}` (`main.tex` L486–493). -/
theorem exists_two_sided_sim_alg {n : ℕ} {F : Finset (Matrix (Fin n) (Fin n) ℝ)} (hF : F.Nonempty)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ M : ℝ,
      ∃ (m : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (alg : AdaptiveMatvecAlg n m Ω (Matrix (Fin n) (Fin n) ℝ)),
        IsProbabilityMeasure P ∧ alg.IsMeasurable ∧
        (m : ℝ) ≤ 2000000 * Real.sqrt (Real.log (F.card : ℝ)) *
          Real.log (max 2 (Real.log (F.card : ℝ)) / δ) / ε ^ 2 ∧
        (16 ≤ F.card ∨ δ ≤ 1 / 2 →
          (m : ℝ) ≤ 2000000 * Real.sqrt (Real.log (F.card : ℝ)) *
            Real.log (Real.log (F.card : ℝ) / δ) / ε ^ 2) ∧
        ∀ A : Matrix (Fin n) (Fin n) ℝ, optFrob A F ≤ M →
          1 - δ < P.real {ω | alg.run ω A ∈ F ∧
            (open scoped Matrix.Norms.Frobenius in ‖A - alg.run ω A‖) ≤ (3 + ε) * M} :=
  fun M ↦
    ⟨twoSidedSimQueries F ε δ, TwoSidedSimSpace F ε δ, inferInstance,
      twoSidedSimMeasure F ε δ, twoSidedSimAlg F hF ε δ M, inferInstance,
      isMeasurable_twoSidedSimAlg F hF ε δ M,
      (twoSidedSimQueries_le hF hε0 hε1 hδ0 hδ1).1,
      (twoSidedSimQueries_le hF hε0 hε1 hδ0 hδ1).2,
      fun A hM ↦ thm_main_opt_known hF hε0 hε1 hδ0 hδ1 A hM⟩

/-- **Source erratum check (`\label{alg:two_sided_simulation}`, L454 & L614)**:
(1) when `|F| = 3` and `δ = 9 / 10`, the paper's `q = 2 ^ (1.5 * √(log |F|) * log (log |F| / δ))`
satisfies `q < 2 ^ √(log |F|)` (so `exp (-q / 2 ^ √(log |F|))` cannot beat `O(δ / log^{1.5} |F|)`),
and (2) when `|F| = 16` and `δ = 1 / 10`, the RHS `1 / (δ * (log |F|)^{3/2})` on L614 exceeds `1`
because `δ` was inverted relative to `δ^{3/2} / (log |F|)^{3/2}`. -/
theorem alg_two_sided_simulation_q_erratum :
    (2 : ℝ) ^ (1.5 * Real.sqrt (Real.log (3 : ℝ)) *
      Real.log (Real.log (3 : ℝ) / (9 / 10 : ℝ))) < (2 : ℝ) ^ Real.sqrt (Real.log (3 : ℝ)) ∧
    1 < 1 / ((1 / 10 : ℝ) * (Real.log (16 : ℝ)) ^ (3 / 2 : ℝ)) := by
  have hlog3_gt1 : 1 < Real.log (3 : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have hlog3_lt : Real.log (3 : ℝ) < 5 / 4 := by
    have hexp_gt : (3 : ℝ) < Real.exp (5 / 4) := by
      have hpow : (3 : ℝ) ^ (4 : ℕ) < (Real.exp (5 / 4)) ^ (4 : ℕ) := by
        calc (3 : ℝ) ^ (4 : ℕ) = 81 := by norm_num
          _ < (2.7 : ℝ) ^ (5 : ℕ) := by norm_num
          _ < (Real.exp 1) ^ (5 : ℕ) :=
              pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9) (by norm_num)
                (by norm_num)
          _ = Real.exp 5 := (Real.exp_nat_mul 1 5).symm.trans (by norm_num)
          _ = Real.exp ((4 : ℕ) * (5 / 4 : ℝ)) := by norm_num
          _ = (Real.exp (5 / 4)) ^ (4 : ℕ) := Real.exp_nat_mul (5 / 4) 4
      exact lt_of_pow_lt_pow_left₀ 4 (Real.exp_pos _).le hpow
    calc Real.log (3 : ℝ) < Real.log (Real.exp (5 / 4)) := Real.log_lt_log (by norm_num) hexp_gt
      _ = 5 / 4 := Real.log_exp _
  have hratio_gt1 : 1 < Real.log (3 : ℝ) / (9 / 10 : ℝ) := by
    rw [one_lt_div (by norm_num)]; linarith
  have hlog_ratio_lt : Real.log (Real.log (3 : ℝ) / (9 / 10 : ℝ)) < 7 / 18 :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans_lt (by linarith)
  have hsqrt_pos : 0 < Real.sqrt (Real.log (3 : ℝ)) := Real.sqrt_pos.mpr (by linarith)
  have hexp_lt :
      1.5 * Real.sqrt (Real.log (3 : ℝ)) * Real.log (Real.log (3 : ℝ) / (9 / 10 : ℝ)) <
        Real.sqrt (Real.log (3 : ℝ)) := by
    nlinarith
  have hq_lt := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp_lt
  have hlog16_pos : 0 < Real.log (16 : ℝ) := Real.log_pos (by norm_num)
  have hlog16_lt : Real.log (16 : ℝ) < 2.8 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  have hpow32_lt : (Real.log (16 : ℝ)) ^ (3 / 2 : ℝ) < 10 := by
    have hsq : ((Real.log (16 : ℝ)) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) < (10 : ℝ) ^ (2 : ℕ) := by
      have h1 : ((Real.log (16 : ℝ)) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = (Real.log (16 : ℝ)) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlog16_pos.le]
        norm_num
      rw [h1]
      calc (Real.log (16 : ℝ)) ^ (3 : ℕ) < (2.8 : ℝ) ^ (3 : ℕ) :=
            pow_lt_pow_left₀ hlog16_lt hlog16_pos.le (by norm_num)
        _ < (10 : ℝ) ^ (2 : ℕ) := by norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  have hden_pos : 0 < (1 / 10 : ℝ) * (Real.log (16 : ℝ)) ^ (3 / 2 : ℝ) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos hlog16_pos _)
  exact ⟨hq_lt, (one_lt_div hden_pos).mpr (by linarith)⟩

end MainTheorem

end Papers.arxiv_2507_19290
