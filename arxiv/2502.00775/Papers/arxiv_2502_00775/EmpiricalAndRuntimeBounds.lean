module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artavazd Maranjyan, El Mehdi Saad, Peter
   Richtárik, Francesco Orabona, "ATA: Adaptive Task Allocation for Efficient Resource
   Management in Distributed Machine Learning", arXiv:2502.00775 (v2),
   https://arxiv.org/abs/2502.00775. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00775.RegretBounds

/-!
# Empirical ATA Regret (`thm:main2`), Runtime Bounds (`cor:main`), and Non-Vacuity

Formalization of the repaired regret bound for `ATA-Empirical` (`thm:main2`), its specialization
to `1 ≤ η`, the total expected computation time guarantees (`cor:main`) for both `ATA` and
`ATA-Empirical`, and a concrete Rademacher product-measure witness instantiating the full
theorem suite (`arXiv:2502.00775v2`).

## Main declarations

* `Papers.arxiv_2502_00775.ataEmpRegretLogCoeff`, `ataEmpRegretBound`: worker-level
  logarithmic coefficient and total repaired regret bound for `ATA-Empirical`.
* `Papers.arxiv_2502_00775.thm_main2_repaired`: repaired `ATA-Empirical` regret bound with
  `max ((η μ_i)^2) (η μ_i Δ_i)`.
* `Papers.arxiv_2502_00775.thm_main2_of_one_le_eta`: exact `η^2 μ_i^2` `ATA-Empirical` bound
  when `1 ≤ η`.
* `Papers.arxiv_2502_00775.cor_main_ata`, `cor_main_ata_empirical`: total expected computation
  time bounds (`cor:main`).
* `Papers.arxiv_2502_00775.rademacher_thm_main_and_cor_main`: non-degenerate Rademacher
  product-measure instantiation of `thm_main_repaired`, `thm_main2_repaired`, `cor_main_ata`, and
  `cor_main_ata_empirical`.

## Source correspondence

* `Sections/algorithm.tex`: `\label{cor:main}`, `ATA-Empirical` runtime claim.
* `Sections/theoretical.tex`: `\label{thm:main2}`.
* `Sections/appendix_Mehdi.tex`: `\label{proof:thm:main2}`, `\label{sec:proof_2}`.

## Formalization Notes

* `Sections/theoretical.tex`, `thm:main2` / `Sections/appendix_Mehdi.tex`, `proof:thm:main2`: the
  un-repaired `η^2 μ_i^2` regret coefficient fails when `η μ_i ≪ Δ_i` because controlling the
  `2 ln(2 k^2) / K_{i,k}` term in `C_{i,k}` requires `Ω(η μ_i ln K / Δ_i)` pulls (repaired with
  `max ((η μ_i)^2) (η μ_i Δ_i)` in `thm_main2_repaired`; refuted in
  `Papers.arxiv_2502_00775.Counterexamples`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2502_00775

/-! ### Repaired regret bound for `ATA-Empirical` (`thm:main2`) -/

section RepairedThmMain2

/-- Worker-`i` logarithmic coefficient in the repaired `ATA-Empirical` regret bound
(`thm:main2`). -/
def ataEmpRegretLogCoeff {n : ℕ} (B : ℕ) (μ_vec : Fin n → ℝ) (η : ℝ) (i : Fin n) : ℝ :=
  let L_star := proxyLoss (RAS μ_vec B) μ_vec
  let m : ℝ := ((RAS μ_vec B i + overAllocStep μ_vec B i : ℕ) : ℝ)
  let delta := μ_vec i - L_star / m
  max ((η * μ_vec i) ^ 2) (η * μ_vec i * delta) * (m * ((B : ℝ) * μ_vec i - L_star)) /
    (m * μ_vec i - L_star) ^ 2

/-- Definitional expansion of `ataEmpRegretLogCoeff`. -/
lemma ataEmpRegretLogCoeff_def {n : ℕ} (B : ℕ) (μ_vec : Fin n → ℝ) (η : ℝ) (i : Fin n) :
    ataEmpRegretLogCoeff B μ_vec η i =
      let L_star := proxyLoss (RAS μ_vec B) μ_vec
      let m : ℝ := ((RAS μ_vec B i + overAllocStep μ_vec B i : ℕ) : ℝ)
      let delta := μ_vec i - L_star / m
      max ((η * μ_vec i) ^ 2) (η * μ_vec i * delta) * (m * ((B : ℝ) * μ_vec i - L_star)) /
        (m * μ_vec i - L_star) ^ 2 := by rfl

lemma ataEmpRegretLogCoeff_nonneg {n : ℕ} (B : ℕ) {μ_vec : Fin n → ℝ} (hμ : ∀ i, 0 ≤ μ_vec i)
    (η : ℝ) (i : Fin n) : 0 ≤ ataEmpRegretLogCoeff B μ_vec η i := by
  rw [ataEmpRegretLogCoeff_def]
  have h1 : 0 ≤ max ((η * μ_vec i) ^ 2) (η * μ_vec i * (μ_vec i -
      proxyLoss (RAS μ_vec B) μ_vec /
        ((RAS μ_vec B i + overAllocStep μ_vec B i : ℕ) : ℝ))) :=
    (sq_nonneg _).trans (le_max_left _ _)
  have h2 : 0 ≤ (B : ℝ) * μ_vec i - proxyLoss (RAS μ_vec B) μ_vec :=
    sub_nonneg.mpr (proxyLoss_ras_le_mul hμ i)
  positivity

/-- Repaired `ATA-Empirical` cumulative proxy-regret upper bound (`thm:main2`) using
`max ((η μ_i)^2) (η μ_i Δ_i)` and numerical constant `555`. -/
def ataEmpRegretBound {n : ℕ} (B : ℕ) (μ_vec : Fin n → ℝ) (η : ℝ) (K : ℕ) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    let L_star := proxyLoss (RAS μ_vec B) μ_vec
    let M_max := Finset.univ.sup' h fun i ↦ (B : ℝ) * μ_vec i - L_star
    2 * (n : ℝ) * M_max +
      555 * (∑ i : Fin n, ataEmpRegretLogCoeff B μ_vec η i) * Real.log (K : ℝ)
  else 0

/-- Definitional expansion of `ataEmpRegretBound` when `0 < n`. -/
lemma ataEmpRegretBound_eq {n : ℕ} (hn : 0 < n) (B : ℕ) (μ_vec : Fin n → ℝ) (η : ℝ) (K : ℕ) :
    ataEmpRegretBound B μ_vec η K =
      let L_star := proxyLoss (RAS μ_vec B) μ_vec
      let M_max := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        fun i ↦ (B : ℝ) * μ_vec i - L_star
      2 * (n : ℝ) * M_max +
        555 * (∑ i : Fin n, ataEmpRegretLogCoeff B μ_vec η i) * Real.log (K : ℝ) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  simp [ataEmpRegretBound, hne]

private lemma ataEmp_badRound_count_le {n B : ℕ} {η : ℝ} (hη : 0 ≤ η)
    {Ω : Type*} {X : (Fin n × ℕ × Fin B) → Ω → ℝ} {μ_vec : Fin n → ℝ}
    (hμ_pos : ∀ i, 0 < μ_vec i) {K : ℕ} (hK : 2 ≤ K) {r : ℕ} (hr : r < K) {ω : Ω}
    (hgood : ω ∉ ataEmpBadEventAll n B η X μ_vec r) {i : Fin n}
    (htrig : badTrigger n B (ataEmpLCB η) μ_vec (fun p ↦ X p ω) r i) :
    let L_star := proxyLoss (RAS μ_vec B) μ_vec
    let m : ℝ := ((RAS μ_vec B i + overAllocStep μ_vec B i : ℕ) : ℝ)
    let delta := μ_vec i - L_star / m
    (badTriggerCount n B (ataEmpLCB η) μ_vec (fun p ↦ X p ω) r i : ℝ) ≤
      185 * max ((η * μ_vec i) ^ 2) (η * μ_vec i * delta) * m * Real.log (2 * (K : ℝ) ^ 2) /
        (m * μ_vec i - L_star) ^ 2 := by
  intro L_star m delta
  have hμ_nn : ∀ u, 0 ≤ μ_vec u := fun u ↦ (hμ_pos u).le
  set x : (Fin n × ℕ × Fin B) → ℝ := fun p ↦ X p ω
  set a : Fin n → ℕ := ataEmpAlloc n B η x r
  set H : ℝ := 185 * max ((η * μ_vec i) ^ 2) (η * μ_vec i * delta) * m *
    Real.log (2 * (K : ℝ) ^ 2) / (m * μ_vec i - L_star) ^ 2
  by_contra! hgt
  obtain ⟨hμi_pos, h_over_i, j, hji_ne, hj_short⟩ :=
    badTrigger_overAlloc_and_shortfall hμ_nn htrig
  have h1_le_k : 1 ≤ overAllocStep μ_vec B i := one_le_overAllocStep hμi_pos
  have hm_ge1 : (1 : ℝ) ≤ m := by
    dsimp only [m]; exact_mod_cast (by omega : 1 ≤ RAS μ_vec B i + overAllocStep μ_vec B i)
  have hm_pos : 0 < m := by linarith
  have hL_star_nn : 0 ≤ L_star := proxyLoss_nonneg hμ_nn
  have hstrict : L_star < m * μ_vec i := by
    simpa [m, Nat.cast_add] using proxyLoss_lt_add_overAllocStep hμ_nn B hμi_pos
  have hden_eq : m * μ_vec i - L_star = m * delta := by
    dsimp only [delta]; field_simp [hm_pos.ne']
  have hdelta_pos : 0 < delta := by
    have : 0 < m * delta := by rw [← hden_eq]; linarith
    exact pos_of_mul_pos_right this hm_pos.le
  have hH_nn : 0 ≤ H := by
    have h1 : 0 ≤ max ((η * μ_vec i) ^ 2) (η * μ_vec i * delta) :=
      (sq_nonneg _).trans (le_max_left _ _)
    have hKpos : (1 : ℝ) ≤ 2 * (K : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      nlinarith
    have hlogK : 0 ≤ Real.log (2 * (K : ℝ) ^ 2) := Real.log_nonneg hKpos
    positivity
  have hN_pos : 1 ≤ badTriggerCount n B (ataEmpLCB η) μ_vec x r i := by
    have h0 : (0 : ℝ) < (badTriggerCount n B (ataEmpLCB η) μ_vec x r i : ℝ) :=
      hH_nn.trans_lt hgt
    exact Nat.cast_pos.mp h0
  have hKmul := overAllocStep_mul_le_protocolCount_of_badTrigger hμ_nn (lcb := ataEmpLCB η) x r i
  rw [← ataEmpCount_def] at hKmul
  set Kir : ℕ := ataEmpCount n B η x r i
  have hKir_pos : 0 < Kir := by
    calc 0 < 1 * 1 := one_pos
      _ ≤ badTriggerCount n B (ataEmpLCB η) μ_vec x r i *
            (RAS μ_vec B i + overAllocStep μ_vec B i) :=
          Nat.mul_le_mul hN_pos (by omega)
      _ ≤ Kir := hKmul
  have hKir_r : (0 : ℝ) < (Kir : ℝ) := Nat.cast_pos.mpr hKir_pos
  have hKir_gt : H * m < (Kir : ℝ) := by
    have hKmul_r : (badTriggerCount n B (ataEmpLCB η) μ_vec x r i : ℝ) * m ≤ (Kir : ℝ) := by
      dsimp only [m]
      exact_mod_cast hKmul
    exact (mul_lt_mul_of_pos_right hgt hm_pos).trans_le hKmul_r
  have hHm_eq : H * m =
      185 * max ((η * μ_vec i) ^ 2) (η * μ_vec i * delta) *
        Real.log (2 * (K : ℝ) ^ 2) / delta ^ 2 := by
    dsimp only [H]
    rw [hden_eq]
    field_simp [hm_pos.ne', hdelta_pos.ne']
  rw [hHm_eq] at hKir_gt
  set q : ℝ := η * ataEmpRad r Kir
  have hq_nn : 0 ≤ q := mul_nonneg hη (ataEmpRad_nonneg r Kir)
  have hq_le : q ≤ 3 / 19 * (delta / μ_vec i) := by
    rcases hη.eq_or_lt with rfl | hη_pos
    · dsimp only [q]; rw [zero_mul]; positivity
    · have hημ_pos : 0 < η * μ_vec i := mul_pos hη_pos hμi_pos
      set LK : ℝ := Real.log (2 * (K : ℝ) ^ 2)
      set Lr : ℝ := Real.log (2 * ((r + 1 : ℕ) : ℝ) ^ 2)
      have hLr_nn : 0 ≤ Lr := log_two_mul_round_nonneg r
      have hLr_le : Lr ≤ LK := log_two_mul_round_le hr
      have hratio1 : Lr / (Kir : ℝ) < delta ^ 2 / (185 * (η * μ_vec i) ^ 2) := by
        have h1 : 185 * (η * μ_vec i) ^ 2 * LK / delta ^ 2 < (Kir : ℝ) := by
          refine lt_of_le_of_lt ?_ hKir_gt
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
            (hLr_nn.trans hLr_le)) (sq_nonneg _)
        have h2 : LK / (Kir : ℝ) < delta ^ 2 / (185 * (η * μ_vec i) ^ 2) := by
          rw [div_lt_div_iff₀ hKir_r (by positivity)]
          have h3 := (div_lt_iff₀ (sq_pos_of_pos hdelta_pos)).mp h1
          linarith
        exact (div_le_div_of_nonneg_right hLr_le hKir_r.le).trans_lt h2
      have hratio2 : Lr / (Kir : ℝ) < delta / (185 * (η * μ_vec i)) := by
        have h1 : 185 * (η * μ_vec i * delta) * LK / delta ^ 2 < (Kir : ℝ) := by
          refine lt_of_le_of_lt ?_ hKir_gt
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
            (hLr_nn.trans hLr_le)) (sq_nonneg _)
        have h2 : LK / (Kir : ℝ) < delta / (185 * (η * μ_vec i)) := by
          rw [div_lt_div_iff₀ hKir_r (by positivity)]
          have h3 := (div_lt_iff₀ (sq_pos_of_pos hdelta_pos)).mp h1
          nlinarith
        exact (div_le_div_of_nonneg_right hLr_le hKir_r.le).trans_lt h2
      have hsqrt_lt : 2 * √(Lr / (Kir : ℝ)) < 517 / 3515 * (delta / (η * μ_vec i)) := by
        have hsq : (2 * √(Lr / (Kir : ℝ))) ^ 2 < (517 / 3515 * (delta / (η * μ_vec i))) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hLr_nn hKir_r.le)]
          have h1 := mul_lt_mul_of_pos_left hratio1 (by norm_num : (0 : ℝ) < 4)
          have h2 : 4 * (delta ^ 2 / (185 * (η * μ_vec i) ^ 2)) ≤
              (517 / 3515) ^ 2 * (delta / (η * μ_vec i)) ^ 2 := by
            have hcoef : (4 : ℝ) / 185 ≤ (517 / 3515) ^ 2 := by norm_num
            have hsq_pos : 0 ≤ (delta / (η * μ_vec i)) ^ 2 := sq_nonneg _
            calc 4 * (delta ^ 2 / (185 * (η * μ_vec i) ^ 2))
                = (4 / 185) * (delta / (η * μ_vec i)) ^ 2 := by ring
              _ ≤ (517 / 3515) ^ 2 * (delta / (η * μ_vec i)) ^ 2 :=
                  mul_le_mul_of_nonneg_right hcoef hsq_pos
          norm_num at h1 ⊢
          linarith
        nlinarith [Real.sqrt_nonneg (Lr / (Kir : ℝ)), div_pos hdelta_pos hημ_pos]
      have hrad_lt : ataEmpRad r Kir < 3 / 19 * (delta / (η * μ_vec i)) := by
        rw [ataEmpRad_def]
        change 2 * √(Lr / (Kir : ℝ)) + 2 * (Lr / (Kir : ℝ)) < 3 / 19 * (delta / (η * μ_vec i))
        have hlin_lt : 2 * (Lr / (Kir : ℝ)) < 2 / 185 * (delta / (η * μ_vec i)) := by
          have := mul_lt_mul_of_pos_left hratio2 (by norm_num : (0 : ℝ) < 2)
          exact this.trans_eq (by ring)
        linarith
      have hmul := mul_lt_mul_of_pos_left hrad_lt hη_pos
      refine hmul.le.trans_eq ?_
      field_simp [hη_pos.ne', hμi_pos.ne']
  have hdelta_le_mu : delta ≤ μ_vec i := by
    dsimp only [delta]
    linarith [div_nonneg hL_star_nn hm_pos.le]
  have hq_le_319 : q ≤ 3 / 19 := by
    have hdiv1 : delta / μ_vec i ≤ 1 := (div_le_one hμi_pos).mpr hdelta_le_mu
    linarith [mul_le_mul_of_nonneg_left hdiv1 (by norm_num : (0 : ℝ) ≤ 3 / 19)]
  have hq_le_qtr : q ≤ 1 / 4 := by linarith
  have hnot_i : ¬ (0 < Kir ∧ (μ_vec i < ataEmpScores n B η x r i ∨
      (q ≤ 1 / 4 ∧ ataEmpUCB η r Kir (ataEmpEmpMean n B η x r i) < μ_vec i))) := by
    intro hbad
    apply hgood
    rw [ataEmpBadEventAll_def, Set.mem_iUnion]
    refine ⟨i, ?_⟩
    rw [ataEmpBadEvent_def, Set.mem_ofPred_eq]
    exact hbad
  have hsi_le_mu : ataEmpScores n B η x r i ≤ μ_vec i := by
    by_contra! hgt_s
    exact hnot_i ⟨hKir_pos, Or.inl hgt_s⟩
  have hmu_le_ucb : μ_vec i ≤ ataEmpUCB η r Kir (ataEmpEmpMean n B η x r i) := by
    by_contra! hlt_u
    exact hnot_i ⟨hKir_pos, Or.inr ⟨hq_le_qtr, hlt_u⟩⟩
  set μhat := ataEmpEmpMean n B η x r i
  set s_i := ataEmpScores n B η x r i
  have hucb_eq : ataEmpUCB η r Kir μhat = μhat * (1 + 4 / 3 * q) := by
    rw [ataEmpUCB_def]
    simp only [hKir_pos.ne', ↓reduceIte]
    dsimp only [q]
    ring
  rw [hucb_eq] at hmu_le_ucb
  have h1q_pos : 0 < 1 + 4 / 3 * q := by linarith
  have hμhat_pos : 0 < μhat := by
    by_contra! hle
    have hmul : μhat * (1 + 4 / 3 * q) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle h1q_pos.le
    linarith
  have h1mq_pos : 0 < 1 - q := by linarith
  have hsi_eq : s_i = μhat * (1 - q) := by
    dsimp only [s_i]
    rw [ataEmpScores_def, protocolScores_def, ataEmpLCB_def, ← ataEmpCount_def, ← ataEmpEmpMean_def]
    change (if Kir = 0 then 0 else max 0 (μhat * (1 - q))) = μhat * (1 - q)
    simp only [hKir_pos.ne', ↓reduceIte]
    exact max_eq_right (mul_nonneg hμhat_pos.le h1mq_pos.le)
  have hμhat_le : μhat ≤ 19 / 16 * μ_vec i := by
    have h16 : 16 / 19 * μhat ≤ μhat * (1 - q) := by nlinarith [hμhat_pos, hq_le_319]
    have h1 : 16 / 19 * μhat ≤ μ_vec i := h16.trans (hsi_eq ▸ hsi_le_mu)
    linarith
  have h5_lt : 5 * (μhat - s_i) < delta := by
    have hdiff : μhat - s_i = q * μhat := by rw [hsi_eq]; ring
    rw [hdiff]
    calc 5 * (q * μhat) ≤ 5 * ((3 / 19 * (delta / μ_vec i)) * (19 / 16 * μ_vec i)) := by
          have h1 : 0 ≤ q * μhat := mul_nonneg hq_nn hμhat_pos.le
          have h2 : q * μhat ≤ (3 / 19 * (delta / μ_vec i)) * (19 / 16 * μ_vec i) :=
            mul_le_mul hq_le hμhat_le hμhat_pos.le (by positivity)
          linarith
      _ = 15 / 16 * delta := by field_simp [hμi_pos.ne']; ring
      _ < delta := by linarith
  have hai_ge : m ≤ (a i : ℝ) := by
    rw [← ataEmpAlloc_def] at h_over_i
    dsimp only [m, a]
    exact_mod_cast h_over_i
  have hai_pos : (0 : ℝ) < (a i : ℝ) := hm_pos.trans_le hai_ge
  have hdiv_le : L_star / (a i : ℝ) ≤ L_star / m :=
    div_le_div_of_nonneg_left hL_star_nn hm_pos hai_ge
  have hgap : L_star < (a i : ℝ) * (μ_vec i + 5 * s_i - 5 * μhat) := by
    have hlt1 : L_star / (a i : ℝ) < μ_vec i + 5 * s_i - 5 * μhat := by
      dsimp only [delta] at h5_lt; linarith
    calc L_star = (a i : ℝ) * (L_star / (a i : ℝ)) := by field_simp [hai_pos.ne']
      _ < (a i : ℝ) * (μ_vec i + 5 * s_i - 5 * μhat) := mul_lt_mul_of_pos_left hlt1 hai_pos
  have hstep_le : μ_vec i + 5 * s_i - 5 * μhat ≤ s_i := by
    have hid : μ_vec i + 5 * s_i - 5 * μhat = s_i + (μ_vec i - μhat * (1 + 4 * q)) := by
      rw [hsi_eq]; ring
    rw [hid]
    have hle1 : μhat * (1 + 4 / 3 * q) ≤ μhat * (1 + 4 * q) := by
      nlinarith [hμhat_pos, hq_nn]
    linarith
  have hsj_le : ataEmpScores n B η x r j ≤ μ_vec j := by
    rw [ataEmpScores_def, protocolScores_def, ataEmpLCB_def, ← ataEmpCount_def, ← ataEmpEmpMean_def]
    by_cases hKj : ataEmpCount n B η x r j = 0
    · simp only [hKj, ↓reduceIte]
      exact hμ_nn j
    · have hKj_pos : 0 < ataEmpCount n B η x r j := Nat.pos_of_ne_zero hKj
      by_contra! hgt_j
      apply hgood
      rw [ataEmpBadEventAll_def, Set.mem_iUnion]
      refine ⟨j, ?_⟩
      rw [ataEmpBadEvent_def, Set.mem_ofPred_eq]
      refine ⟨hKj_pos, Or.inl ?_⟩
      rw [ataEmpScores_def, protocolScores_def, ataEmpLCB_def, ← ataEmpCount_def,
        ← ataEmpEmpMean_def]
      exact hgt_j
  have h_aj_le : ((a j + 1 : ℕ) : ℝ) ≤ (RAS μ_vec B j : ℝ) := by
    rw [← ataEmpAlloc_def] at hj_short
    exact_mod_cast hj_short
  have h_bal := ras_balanced (B := B) (x := ataEmpScores n B η x r)
    (fun u ↦ by rw [ataEmpScores_def, protocolScores_def]; exact ataEmpLCB_nonneg η r _ _) j i
  have h_contra : ((a j : ℝ) + 1) * ataEmpScores n B η x r j < (a i : ℝ) * s_i :=
    calc ((a j : ℝ) + 1) * ataEmpScores n B η x r j
        ≤ ((a j : ℝ) + 1) * μ_vec j :=
          mul_le_mul_of_nonneg_left hsj_le (by positivity)
      _ ≤ (RAS μ_vec B j : ℝ) * μ_vec j :=
          mul_le_mul_of_nonneg_right (by simpa [Nat.cast_add, Nat.cast_one] using h_aj_le)
            (hμ_nn j)
      _ ≤ L_star := mul_le_proxyLoss (RAS μ_vec B) μ_vec j
      _ < (a i : ℝ) * (μ_vec i + 5 * s_i - 5 * μhat) := hgap
      _ ≤ (a i : ℝ) * s_i := mul_le_mul_of_nonneg_left hstep_le hai_pos.le
  have ha_eq : a = RAS (ataEmpScores n B η x r) B := by
    dsimp only [a]
    rw [ataEmpAlloc_def, protocolAlloc_def]
    congr 1; ext u; rw [ataEmpScores_def]
  rw [← ha_eq] at h_bal
  dsimp only [s_i] at h_contra
  linarith

/-- **Repaired `ATA-Empirical` cumulative proxy regret bound (`thm:main2`)**: for all `K : ℕ`,
under nonnegative task times with positive means `μ_i > 0` and relative `ψ_1` ratio `≤ η`,
`R_K ≤ 2 n max_i (B μ_i - ℓ(\bar a, μ)) + 555 ∑_i (max ((η μ_i)^2) (η μ_i Δ_i) (\bar a_i + k_i)
(B μ_i - ℓ(\bar a, μ)) / ((\bar a_i + k_i) μ_i - ℓ(\bar a, μ))^2) ln K`. -/
theorem thm_main2_repaired {n B : ℕ} (hn : 0 < n) (hB : 0 < B) {η : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : (Fin n × ℕ × Fin B) → Ω → ℝ} (hX_meas : ∀ p, Measurable (X p))
    (hX_indep : iIndepFun X P) (hX_nonneg : ∀ p, 0 ≤ᵐ[P] X p)
    {μ_vec : Fin n → ℝ} (hμ_pos : ∀ i, 0 < μ_vec i)
    (hX_mem : ∀ p, MemOrliczPsi 1 (X p) P) (hX_mean : ∀ p, ∫ ω, X p ω ∂P = μ_vec p.1)
    (hX_η : ∀ p, psiOrliczNorm 1 (fun ω ↦ X p ω - μ_vec p.1) P ≤ η * μ_vec p.1) (K : ℕ) :
    proxyRegret (B := B) (fun r ω ↦ ataEmpAlloc n B η (fun p ↦ X p ω) r) μ_vec P K ≤
      ataEmpRegretBound B μ_vec η K := by
  have hμ_nn : ∀ i, 0 ≤ μ_vec i := fun i ↦ (hμ_pos i).le
  have hη : 0 ≤ η := by
    have p0 : Fin n × ℕ × Fin B := (⟨0, hn⟩, 0, ⟨0, hB⟩)
    have h0 := (psiOrliczNorm_nonneg 1 (fun ω ↦ X p0 ω - μ_vec p0.1) P).trans (hX_η p0)
    have hm : 0 < μ_vec p0.1 := hμ_pos p0.1
    nlinarith
  rw [ataEmpRegretBound_eq hn]
  simp only [ataEmpAlloc_def]
  by_cases hK : K ≤ 1
  · have hbase := proxyRegret_le_of_badRound_threshold hn (P := P) (measurable_ataEmpLCB η)
      hX_meas hμ_nn K (fun _ ↦ ∅) (fun _ ↦ MeasurableSet.empty) (by simp)
      (fun r ↦ by simp only [measureReal_empty]; positivity) ∅ measure_empty (fun _ ↦ 0)
      (fun _ ↦ le_rfl) fun r hr ω _ _ i _ ↦ by
        have hr0 : r = 0 := by omega
        subst hr0
        simp
    have hlogK : Real.log (K : ℝ) = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hK with rfl | rfl <;> simp
    simpa [hlogK] using hbase
  · have hK2 : 2 ≤ K := by omega
    set L_star := proxyLoss (RAS μ_vec B) μ_vec
    let m : Fin n → ℝ := fun i ↦ ((RAS μ_vec B i + overAllocStep μ_vec B i : ℕ) : ℝ)
    let delta : Fin n → ℝ := fun i ↦ μ_vec i - L_star / m i
    let H : Fin n → ℝ := fun i ↦
      185 * max ((η * μ_vec i) ^ 2) (η * μ_vec i * delta i) * m i * Real.log (2 * (K : ℝ) ^ 2) /
        (m i * μ_vec i - L_star) ^ 2
    have hKpos : (1 : ℝ) ≤ 2 * (K : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
      nlinarith
    have hlogK_nn : 0 ≤ Real.log (2 * (K : ℝ) ^ 2) := Real.log_nonneg hKpos
    have hH_nn : ∀ i : Fin n, 0 ≤ H i := fun i ↦ by
      have h1 : 0 ≤ max ((η * μ_vec i) ^ 2) (η * μ_vec i * delta i) :=
        (sq_nonneg _).trans (le_max_left _ _)
      positivity
    have hE0 : P.real (ataEmpBadEventAll n B η X μ_vec 0) = 0 := by
      rw [ataEmpBadEventAll_zero, measureReal_empty]
    have hbase := proxyRegret_le_of_badRound_threshold hn (P := P) (measurable_ataEmpLCB η)
      hX_meas hμ_nn K (ataEmpBadEventAll n B η X μ_vec)
      (measurableSet_ataEmpBadEventAll η hX_meas μ_vec) hE0
      (measureReal_ataEmpBadEventAll_le hB hX_meas hX_indep hX_nonneg hμ_pos hX_mem hX_mean hX_η)
      ∅ measure_empty H hH_nn fun r hr ω _ hgood i htrig ↦
        ataEmp_badRound_count_le hη hμ_pos hK2 hr hgood htrig
    have hsum_le : ∑ i : Fin n, ((B : ℝ) * μ_vec i - L_star) * H i ≤
        555 * (∑ i : Fin n, ataEmpRegretLogCoeff B μ_vec η i) * Real.log (K : ℝ) := by
      calc ∑ i : Fin n, ((B : ℝ) * μ_vec i - L_star) * H i
          ≤ ∑ i : Fin n, 555 * ataEmpRegretLogCoeff B μ_vec η i * Real.log (K : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have heq : ((B : ℝ) * μ_vec i - L_star) * H i =
                185 * ataEmpRegretLogCoeff B μ_vec η i * Real.log (2 * (K : ℝ) ^ 2) := by
              dsimp only [H]
              rw [ataEmpRegretLogCoeff_def]
              dsimp only [L_star, m, delta]
              ring
            rw [heq]
            have hcoeff_nn : 0 ≤ 185 * ataEmpRegretLogCoeff B μ_vec η i :=
              mul_nonneg (by norm_num) (ataEmpRegretLogCoeff_nonneg B hμ_nn η i)
            calc 185 * ataEmpRegretLogCoeff B μ_vec η i * Real.log (2 * (K : ℝ) ^ 2)
                ≤ 185 * ataEmpRegretLogCoeff B μ_vec η i * (3 * Real.log (K : ℝ)) :=
                  mul_le_mul_of_nonneg_left (log_two_mul_sq_le_three_log hK2) hcoeff_nn
              _ = 555 * ataEmpRegretLogCoeff B μ_vec η i * Real.log (K : ℝ) := by ring
        _ = 555 * (∑ i : Fin n, ataEmpRegretLogCoeff B μ_vec η i) * Real.log (K : ℝ) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
    exact hbase.trans (add_le_add le_rfl hsum_le)

/-- Exact `η^2 μ_i^2` regret bound (`thm:main2`) whenever `1 ≤ η`. -/
theorem thm_main2_of_one_le_eta {n B : ℕ} (hn : 0 < n) (hB : 0 < B) {η : ℝ} (hη : 1 ≤ η)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : (Fin n × ℕ × Fin B) → Ω → ℝ} (hX_meas : ∀ p, Measurable (X p))
    (hX_indep : iIndepFun X P) (hX_nonneg : ∀ p, 0 ≤ᵐ[P] X p)
    {μ_vec : Fin n → ℝ} (hμ_pos : ∀ i, 0 < μ_vec i)
    (hX_mem : ∀ p, MemOrliczPsi 1 (X p) P) (hX_mean : ∀ p, ∫ ω, X p ω ∂P = μ_vec p.1)
    (hX_η : ∀ p, psiOrliczNorm 1 (fun ω ↦ X p ω - μ_vec p.1) P ≤ η * μ_vec p.1) (K : ℕ) :
    let L_star := proxyLoss (RAS μ_vec B) μ_vec
    let M_max := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      fun i ↦ (B : ℝ) * μ_vec i - L_star
    let m : Fin n → ℝ := fun i ↦ ((RAS μ_vec B i + overAllocStep μ_vec B i : ℕ) : ℝ)
    proxyRegret (B := B) (fun r ω ↦ ataEmpAlloc n B η (fun p ↦ X p ω) r) μ_vec P K ≤
      2 * (n : ℝ) * M_max +
        555 * η ^ 2 * (∑ i : Fin n, μ_vec i ^ 2 * (m i * ((B : ℝ) * μ_vec i - L_star)) /
          (m i * μ_vec i - L_star) ^ 2) * Real.log (K : ℝ) := by
  intro L_star M_max m
  have hμ_nn : ∀ i, 0 ≤ μ_vec i := fun i ↦ (hμ_pos i).le
  have hmain := thm_main2_repaired hn hB hX_meas hX_indep hX_nonneg hμ_pos hX_mem hX_mean hX_η K
  rw [ataEmpRegretBound_eq hn] at hmain
  refine hmain.trans_eq ?_
  have hsum_eq : ∑ i : Fin n, ataEmpRegretLogCoeff B μ_vec η i =
      η ^ 2 * ∑ i : Fin n, μ_vec i ^ 2 * (m i * ((B : ℝ) * μ_vec i - L_star)) /
        (m i * μ_vec i - L_star) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ataEmpRegretLogCoeff_def]
    dsimp only [L_star, m]
    have hL_nn : 0 ≤ L_star := proxyLoss_nonneg hμ_nn
    have hm_nn : 0 ≤ m i := Nat.cast_nonneg _
    have hdelta_le : μ_vec i - L_star / m i ≤ η * μ_vec i := by
      have : 0 ≤ L_star / m i := div_nonneg hL_nn hm_nn
      nlinarith [hμ_nn i]
    have hημ_nn : 0 ≤ η * μ_vec i := by nlinarith [hμ_nn i]
    have hmax_eq : max ((η * μ_vec i) ^ 2) (η * μ_vec i * (μ_vec i - L_star / m i)) =
        (η * μ_vec i) ^ 2 := max_eq_left (by nlinarith)
    rw [hmax_eq]
    ring
  rw [hsum_eq]
  ring

end RepairedThmMain2

/-! ### Total expected computation time guarantees (`cor:main`) and joint non-vacuity -/

section CorMainAndNonVacuity

private lemma totalExpectedTime_protocolAlloc_le {n B : ℕ} (hn : 0 < n) (hB : 0 < B)
    {lcb : ℕ → ℕ → ℝ → ℝ} (hlcb_meas : ∀ q m, Measurable (lcb q m))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : (Fin n × ℕ × Fin B) → Ω → ℝ} (hX_meas : ∀ p, Measurable (X p))
    (hX_indep : iIndepFun X P) {μ_vec : Fin n → ℝ} (hμ_nn : ∀ i, 0 ≤ μ_vec i)
    (hX_mem : ∀ p, MemOrliczPsi 1 (X p) P) (hX_mean : ∀ p, ∫ ω, X p ω ∂P = μ_vec p.1)
    {η : ℝ} (hX_η : ∀ p, psiOrliczNorm 1 (fun ω ↦ X p ω - μ_vec p.1) P ≤ η * μ_vec p.1)
    {K : ℕ} {R : ℝ} (hreg : proxyRegret (B := B)
      (fun r ω ↦ protocolAlloc n B lcb (fun p ↦ X p ω) r) μ_vec P K ≤ R)
    (hR0 : (∀ i, μ_vec i = 0) → R = 0) :
    totalExpectedTime (fun r ω ↦ protocolAlloc n B lcb (fun p ↦ X p ω) r) X P K ≤
      (1 + 4 * η * Real.log (B : ℝ)) * minExpectedRoundTime hn X P K +
        (1 + 4 * η * Real.log (B : ℝ)) * R := by
  let a : ℕ → Ω → Fin n → ℕ := fun r ω ↦ protocolAlloc n B lcb (fun p ↦ X p ω) r
  have hC_sum : totalExpectedTime a X P K ≤
      (1 + 4 * η * Real.log (B : ℝ)) *
        ∑ r ∈ Finset.range K, ∫ ω, proxyLoss (a r ω) μ_vec ∂P := by
    rw [totalExpectedTime_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ ↦
      integral_actualTime_protocolAlloc_le hn hB hlcb_meas hX_meas hX_indep hμ_nn hX_mem
        hX_mean hX_η r
  have hsum_L : ∑ r ∈ Finset.range K, ∫ ω, proxyLoss (a r ω) μ_vec ∂P =
      (K : ℝ) * proxyLoss (RAS μ_vec B) μ_vec + proxyRegret (B := B) a μ_vec P K := by
    rw [proxyRegret_eq_sub]; ring
  rw [hsum_L] at hC_sum
  by_cases hμ0 : ∀ i : Fin n, μ_vec i = 0
  · have hX_ae0 : ∀ p, X p =ᵐ[P] 0 := fun p ↦ by
      have h0 : psiOrliczNorm 1 (X p) P = 0 := by
        have hsub : (fun ω ↦ X p ω - μ_vec p.1) = X p := by ext ω; simp [hμ0 p.1]
        have hle := hX_η p
        rw [hsub, hμ0 p.1, mul_zero] at hle
        exact le_antisymm hle (psiOrliczNorm_nonneg 1 _ P)
      exact ae_eq_zero_of_psiOrliczNorm_one_eq_zero (hX_meas p).aestronglyMeasurable (hX_mem p) h0
    have hact0_all : ∀ r : ℕ, ∀ᵐ ω ∂P, ∀ b : Fin n → ℕ,
        actualTime b (fun i u ↦ X (i, r, u) ω) = 0 := fun r ↦ by
      have hall := (eventually_all_finset (Finset.univ : Finset (Fin n))).mpr fun i _ ↦
        (eventually_all_finset (Finset.univ : Finset (Fin B))).mpr fun u _ ↦ hX_ae0 (i, r, u)
      filter_upwards [hall] with ω hω b
      have hle : |actualTime b (fun i u ↦ X (i, r, u) ω)| ≤
          ∑ i : Fin n, ∑ u : Fin B, |X (i, r, u) ω| :=
        abs_actualTime_le_sum b (fun i u ↦ X (i, r, u) ω)
      have hsum0 : ∑ i : Fin n, ∑ u : Fin B, |X (i, r, u) ω| = 0 :=
        Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun u hu ↦ by
          rw [hω i hi u hu, Pi.zero_apply, abs_zero]
      rw [hsum0] at hle
      exact abs_nonpos_iff.mp hle
    have htot0 : totalExpectedTime a X P K = 0 := by
      rw [totalExpectedTime_def]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hsub : (fun ω ↦ actualTime (a r ω) (fun i u ↦ X (i, r, u) ω)) =ᵐ[P] 0 := by
        filter_upwards [hact0_all r] with ω hω
        exact hω (a r ω)
      rw [integral_congr_ae hsub]
      simp
    have hmin0 : minExpectedRoundTime hn X P K = 0 := by
      rw [minExpectedRoundTime_def]
      have hinf0 : (ActionFinset n B).inf' (actionFinset_nonempty hn)
          (fun b ↦ ∫ ω, actualTime b (fun i u ↦ X (i, 0, u) ω) ∂P) = 0 := by
        refine le_antisymm ?_ ?_
        · obtain ⟨b₀, hb₀⟩ := actionFinset_nonempty (B := B) hn
          refine (Finset.inf'_le _ hb₀).trans_eq ?_
          have hb0 : (fun ω ↦ actualTime b₀ (fun i u ↦ X (i, 0, u) ω)) =ᵐ[P] 0 := by
            filter_upwards [hact0_all 0] with ω hω
            exact hω b₀
          rw [integral_congr_ae hb0]
          simp
        · refine Finset.le_inf' _ _ fun b _ ↦ ?_
          have hb0 : (fun ω ↦ actualTime b (fun i u ↦ X (i, 0, u) ω)) =ᵐ[P] 0 := by
            filter_upwards [hact0_all 0] with ω hω
            exact hω b
          rw [integral_congr_ae hb0]
          simp
      rw [hinf0, mul_zero]
    have hR : R = 0 := hR0 hμ0
    rw [htot0, hmin0, hR]
    norm_num
  · push Not at hμ0
    obtain ⟨i_pos, hi_pos_ne⟩ := hμ0
    have hi_pos : 0 < μ_vec i_pos := lt_of_le_of_ne (hμ_nn i_pos) (Ne.symm hi_pos_ne)
    have hη_nn : 0 ≤ η := by
      let p0 : Fin n × ℕ × Fin B := (i_pos, 0, ⟨0, hB⟩)
      have hle := (psiOrliczNorm_nonneg 1 (fun ω ↦ X p0 ω - μ_vec p0.1) P).trans (hX_η p0)
      nlinarith
    have h1B : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    have hlogB_nn : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg h1B
    have hfac_nn : 0 ≤ 1 + 4 * η * Real.log (B : ℝ) := by positivity
    have hmin := proxyLoss_ras_le_minExpectedRoundTime hn hB hX_meas hX_mem hμ_nn hX_mean hX_η K
    have hsum_le : (K : ℝ) * proxyLoss (RAS μ_vec B) μ_vec + proxyRegret (B := B) a μ_vec P K ≤
        minExpectedRoundTime hn X P K + R := add_le_add hmin hreg
    calc totalExpectedTime a X P K
        ≤ (1 + 4 * η * Real.log (B : ℝ)) *
            ((K : ℝ) * proxyLoss (RAS μ_vec B) μ_vec + proxyRegret (B := B) a μ_vec P K) :=
          hC_sum
      _ ≤ (1 + 4 * η * Real.log (B : ℝ)) * (minExpectedRoundTime hn X P K + R) :=
          mul_le_mul_of_nonneg_left hsum_le hfac_nn
      _ = (1 + 4 * η * Real.log (B : ℝ)) * minExpectedRoundTime hn X P K +
            (1 + 4 * η * Real.log (B : ℝ)) * R := by ring

/-- **Total expected computation time bound for `ATA` (`cor:main`)**:
`C_K ≤ (1 + 4 η ln B) C_K^* + (1 + 4 η ln B) R_K^{\mathrm{bound}}`. -/
theorem cor_main_ata {n B : ℕ} (hn : 0 < n) (hB : 0 < B) {α η : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : (Fin n × ℕ × Fin B) → Ω → ℝ} (hX_meas : ∀ p, Measurable (X p))
    (hX_indep : iIndepFun X P) {μ_vec : Fin n → ℝ} (hμ_nn : ∀ i, 0 ≤ μ_vec i)
    (hX_mem : ∀ p, MemOrliczPsi 1 (X p) P) (hX_mean : ∀ p, ∫ ω, X p ω ∂P = μ_vec p.1)
    (hX_α : ∀ p, psiOrliczNorm 1 (fun ω ↦ X p ω - μ_vec p.1) P ≤ α)
    (hX_η : ∀ p, psiOrliczNorm 1 (fun ω ↦ X p ω - μ_vec p.1) P ≤ η * μ_vec p.1)
    (K : ℕ) :
    totalExpectedTime (fun r ω ↦ ataAlloc n B α (fun p ↦ X p ω) r) X P K ≤
      (1 + 4 * η * Real.log (B : ℝ)) * minExpectedRoundTime hn X P K +
        (1 + 4 * η * Real.log (B : ℝ)) * ataRegretBound B μ_vec α K := by
  have hreg := thm_main_repaired hn hB hX_meas hX_indep hμ_nn hX_mem hX_mean hX_α K
  simp only [ataAlloc_def] at hreg ⊢
  refine totalExpectedTime_protocolAlloc_le hn hB (measurable_ataLCB α) hX_meas hX_indep hμ_nn
    hX_mem hX_mean hX_η hreg fun hμ0 ↦ ?_
  rw [ataRegretBound_eq hn]
  have hL0 : proxyLoss (RAS μ_vec B) μ_vec = 0 := by
    obtain ⟨i, hi⟩ := exists_eq_proxyLoss hn (RAS μ_vec B) μ_vec
    rw [← hi, hμ0 i, mul_zero]
  have hM0 : Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      (fun i ↦ (B : ℝ) * μ_vec i - proxyLoss (RAS μ_vec B) μ_vec) = 0 := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      rw [hL0, hμ0 i, mul_zero, sub_zero]
    · refine le_trans (le_of_eq ?_)
        (Finset.le_sup' (fun i ↦ (B : ℝ) * μ_vec i - proxyLoss (RAS μ_vec B) μ_vec)
          (Finset.mem_univ ⟨0, hn⟩))
      rw [hL0, hμ0 ⟨0, hn⟩, mul_zero, sub_zero]
  have hsum0 : ∑ i : Fin n, ataRegretLogCoeff B μ_vec α i = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [ataRegretLogCoeff_def, hL0, hμ0 i]
      simp
  dsimp only
  rw [hM0, hsum0]
  ring

/-- **Total expected computation time bound for `ATA-Empirical` (`cor:main` analogue)**:
`C_K ≤ (1 + 4 η ln B) C_K^* + (1 + 4 η ln B) R_K^{\mathrm{emp}}`. -/
theorem cor_main_ata_empirical {n B : ℕ} (hn : 0 < n) (hB : 0 < B) {η : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : (Fin n × ℕ × Fin B) → Ω → ℝ} (hX_meas : ∀ p, Measurable (X p))
    (hX_indep : iIndepFun X P) (hX_nonneg : ∀ p, 0 ≤ᵐ[P] X p)
    {μ_vec : Fin n → ℝ} (hμ_pos : ∀ i, 0 < μ_vec i)
    (hX_mem : ∀ p, MemOrliczPsi 1 (X p) P) (hX_mean : ∀ p, ∫ ω, X p ω ∂P = μ_vec p.1)
    (hX_η : ∀ p, psiOrliczNorm 1 (fun ω ↦ X p ω - μ_vec p.1) P ≤ η * μ_vec p.1) (K : ℕ) :
    totalExpectedTime (fun r ω ↦ ataEmpAlloc n B η (fun p ↦ X p ω) r) X P K ≤
      (1 + 4 * η * Real.log (B : ℝ)) * minExpectedRoundTime hn X P K +
        (1 + 4 * η * Real.log (B : ℝ)) * ataEmpRegretBound B μ_vec η K := by
  have hμ_nn : ∀ i, 0 ≤ μ_vec i := fun i ↦ (hμ_pos i).le
  have hreg := thm_main2_repaired hn hB hX_meas hX_indep hX_nonneg hμ_pos hX_mem hX_mean hX_η K
  simp only [ataEmpAlloc_def] at hreg ⊢
  refine totalExpectedTime_protocolAlloc_le hn hB (measurable_ataEmpLCB η) hX_meas hX_indep
    hμ_nn hX_mem hX_mean hX_η hreg fun hμ0 ↦ ?_
  exact absurd (hμ0 ⟨0, hn⟩) (hμ_pos ⟨0, hn⟩).ne'

/-- **Joint non-vacuity instantiation** of `thm_main_repaired`, `thm_main2_repaired`,
`cor_main_ata`, and `cor_main_ata_empirical` on the non-degenerate product-measure Rademacher
system with `n ≥ 2`, `B ≥ 1`, `μ_i = i + 1`, `ε_i = 1/2`, and `α = η = 1`. -/
theorem rademacher_thm_main_and_cor_main {n B : ℕ} (hn : 2 ≤ n) (hB : 1 ≤ B) (K : ℕ) :
    let μ_vec : Fin n → ℝ := fun i ↦ (i : ℝ) + 1
    let ε_vec : Fin n → ℝ := fun _ ↦ 1 / 2
    let P := rademacherProductMeasure n B
    let X := rademacherTaskTime (B := B) μ_vec ε_vec
    proxyRegret (B := B) (fun r ω ↦ ataAlloc n B 1 (fun p ↦ X p ω) r) μ_vec P K ≤
        ataRegretBound B μ_vec 1 K ∧
      proxyRegret (B := B) (fun r ω ↦ ataEmpAlloc n B 1 (fun p ↦ X p ω) r) μ_vec P K ≤
        ataEmpRegretBound B μ_vec 1 K ∧
      totalExpectedTime (fun r ω ↦ ataAlloc n B 1 (fun p ↦ X p ω) r) X P K ≤
        (1 + 4 * 1 * Real.log (B : ℝ)) * minExpectedRoundTime (by omega) X P K +
          (1 + 4 * 1 * Real.log (B : ℝ)) * ataRegretBound B μ_vec 1 K ∧
      totalExpectedTime (fun r ω ↦ ataEmpAlloc n B 1 (fun p ↦ X p ω) r) X P K ≤
        (1 + 4 * 1 * Real.log (B : ℝ)) * minExpectedRoundTime (by omega) X P K +
          (1 + 4 * 1 * Real.log (B : ℝ)) * ataEmpRegretBound B μ_vec 1 K ∧
      proxyLoss (RAS μ_vec B) μ_vec < (B : ℝ) * μ_vec ⟨1, by omega⟩ := by
  intro μ_vec ε_vec P X
  obtain ⟨_, hX_meas, hX_indep, hX_nonneg, hμ_pos, hX_mem, hX_mean, hX_α, hX_η, hgap⟩ :=
    rademacher_model_nonvacuity (n := n) (B := B) hn hB
  have hμ_nn : ∀ i, 0 ≤ μ_vec i := fun i ↦ (hμ_pos i).le
  have hn0 : 0 < n := by omega
  have hB0 : 0 < B := by omega
  exact ⟨thm_main_repaired hn0 hB0 hX_meas hX_indep hμ_nn hX_mem hX_mean hX_α K,
    thm_main2_repaired hn0 hB0 hX_meas hX_indep hX_nonneg hμ_pos hX_mem hX_mean hX_η K,
    cor_main_ata hn0 hB0 hX_meas hX_indep hμ_nn hX_mem hX_mean hX_α hX_η K,
    cor_main_ata_empirical hn0 hB0 hX_meas hX_indep hX_nonneg hμ_pos hX_mem hX_mean hX_η K,
    hgap⟩

end CorMainAndNonVacuity

end Papers.arxiv_2502_00775

end
