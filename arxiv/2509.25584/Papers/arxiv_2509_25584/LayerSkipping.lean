module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Hartman, Vidhata Jayaraman, Moulik
   Choraria, Akhil Bhimaraju, Lav R. Varshney, "Skip-It? Theoretical Conditions for Layer
   Skipping in Vision-Language Models", arXiv:2509.25584 (v1), https://arxiv.org/abs/2509.25584.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_25584.Definitions

import Mathlib.Algebra.Field.GeomSum

/-!
# Layer Skipping Error Bounds for Vision-Language Models

Formalization of the Late Entry and Early Exit error bounds from Hartman, Jayaraman, Choraria,
Bhimaraju, and Varshney, "Skip-It? Theoretical Conditions for Layer Skipping in Vision-Language
Models" (`arXiv:2509.25584v1`).

## Main declarations

- `Papers.arxiv_2509_25584.lateEntry_error_le_sum`: general error bound for Late Entry layer
  skipping in terms of the truncated geometric series `∑ k ∈ Finset.range L, lam ^ k`.
- `Papers.arxiv_2509_25584.lateEntry_error_le_of_one`: Late Entry error bound when the text
  Lipschitz constant is `1`.
- `Papers.arxiv_2509_25584.lateEntry_error_le_of_ne_one`: closed-form Late Entry error bound
  when `lam ≠ 1`.
- `Papers.arxiv_2509_25584.earlyExit_error_le_sum`: general error bound for Early Exit layer
  skipping in terms of `∑ k ∈ Finset.range (n - L - 1), lam ^ k`.
- `Papers.arxiv_2509_25584.earlyExit_error_le_of_one`: Early Exit error bound when the text
  Lipschitz constant is `1`.
- `Papers.arxiv_2509_25584.earlyExit_error_le_of_ne_one`: closed-form Early Exit error bound
  when `lam ≠ 1`.

## Source correspondence

- Theorem 6 (`example_paper.tex:856–870`) in `arXiv:2509.25584v1`: `lateEntry_error_le_sum`,
  `lateEntry_error_le_of_one`, `lateEntry_error_le_of_ne_one`
- Lemma 5 (`example_paper.tex:899–904`) in `arXiv:2509.25584v1`: `earlyExit_error_le_sum`,
  `earlyExit_error_le_of_one`, `earlyExit_error_le_of_ne_one`

## Formalization notes

- Theorem 6 (`example_paper.tex:856–870`) and Lemma 5 (`example_paper.tex:899–904`) state
  closed-form quotients `(lam ^ L - 1) / (lam - 1)` and `(lam ^ (n - L - 1) - 1) / (lam - 1)`
  without explicitly excluding the removable singularity `lam = 1` (which evaluates to `0` under
  Lean's division-by-zero totalization). We formalize the general truncated geometric-sum bounds
  for all `0 ≤ lam` (`lateEntry_error_le_sum`, `earlyExit_error_le_sum`), the exact `lam = 1`
  specializations (`lateEntry_error_le_of_one`, `earlyExit_error_le_of_one`), and the closed-form
  quotient bounds under `lam ≠ 1` (`lateEntry_error_le_of_ne_one`, `earlyExit_error_le_of_ne_one`).
-/

public section

namespace Papers.arxiv_2509_25584

private lemma norm_withLp_two_le {V T : Type*} [SeminormedAddCommGroup V]
    [SeminormedAddCommGroup T] (x : WithLp 2 (V × T)) : ‖x‖ ≤ ‖x.fst‖ + ‖x.snd‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (norm_nonneg _) (norm_nonneg _), ?_⟩
  nlinarith [norm_nonneg x.fst, norm_nonneg x.snd]

private lemma add_mul_geom_sum (δ lam : ℝ) (m : ℕ) :
    δ + lam * (δ * ∑ k ∈ Finset.range m, lam ^ k) =
      δ * ∑ k ∈ Finset.range (m + 1), lam ^ k := by
  rw [Finset.sum_range_succ', pow_zero, mul_add, mul_one, mul_left_comm lam δ,
    Finset.mul_sum, add_comm]
  simp_rw [← pow_succ']

/-! ### Late Entry error bound -/

section LateEntry

private lemma lateEntry_vis_norm_le {V T : Type*} [NormedAddCommGroup V]
    (layers : ℕ → VlmLayer V T) (x₀ : WithLp 2 (V × T)) {L : ℕ} (hL1 : 1 ≤ L) {ε : ℝ}
    (h_vis : ∀ k ∈ Finset.Ico 1 L,
      ‖(vlmForward layers x₀ k).fst - (vlmForward layers x₀ (k + 1)).fst‖ ≤ ε) :
    ‖(vlmForward layers x₀ L).fst - (vlmForward layers x₀ 1).fst‖ ≤ ((L - 1 : ℕ) : ℝ) * ε := by
  suffices h : ∀ m : ℕ, 1 + m ≤ L →
      ‖(vlmForward layers x₀ (1 + m)).fst - (vlmForward layers x₀ 1).fst‖ ≤ (m : ℝ) * ε by
    simpa [Nat.add_sub_of_le hL1] using h (L - 1) (by omega)
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have hm_le : 1 + m ≤ L := by omega
    have hmem : 1 + m ∈ Finset.Ico 1 L := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hadd : 1 + (m + 1) = (1 + m) + 1 := by omega
    calc
      ‖(vlmForward layers x₀ (1 + (m + 1))).fst - (vlmForward layers x₀ 1).fst‖
          ≤ ‖(vlmForward layers x₀ (1 + m + 1)).fst - (vlmForward layers x₀ (1 + m)).fst‖ +
              ‖(vlmForward layers x₀ (1 + m)).fst - (vlmForward layers x₀ 1).fst‖ := by
            rw [hadd]
            exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖(vlmForward layers x₀ (1 + m)).fst - (vlmForward layers x₀ (1 + m + 1)).fst‖ +
            ‖(vlmForward layers x₀ (1 + m)).fst - (vlmForward layers x₀ 1).fst‖ := by
            rw [norm_sub_rev]
      _ ≤ ε + (m : ℝ) * ε := add_le_add (h_vis (1 + m) hmem) (ih hm_le)
      _ = ((m + 1 : ℕ) : ℝ) * ε := by push_cast; ring

private lemma lateEntry_text_norm_le {V T : Type*} [NormedAddCommGroup V] [NormedAddCommGroup T]
    (layers : ℕ → VlmLayer V T) (x₀ : WithLp 2 (V × T)) {L : ℕ} {lam δ : ℝ}
    (hlam_nn : 0 ≤ lam)
    (h_lip : ∀ k < L, ∀ v t₁ t₂,
      ‖(layers k).text v t₁ - (layers k).text v t₂‖ ≤ lam * ‖t₁ - t₂‖)
    (h_dep : ∀ k < L, ∀ t,
      ‖(layers k).text 0 t - (layers k).text (vlmForward layers x₀ k).fst t‖ ≤ δ) :
    ∀ l ≤ L,
      ‖(vlmForward layers x₀ l).snd - vlmLateEntryText layers x₀.snd l‖ ≤
        δ * ∑ k ∈ Finset.range l, lam ^ k := by
  intro l hl
  induction l with
  | zero => simp
  | succ l ih =>
    have hl_lt : l < L := hl
    have hl_le : l ≤ L := Nat.le_of_lt hl_lt
    have hdep_l := h_dep l hl_lt (vlmForward layers x₀ l).snd
    have hlip_l := h_lip l hl_lt 0 (vlmForward layers x₀ l).snd
      (vlmLateEntryText layers x₀.snd l)
    have hih := ih hl_le
    calc
      ‖(vlmForward layers x₀ (l + 1)).snd - vlmLateEntryText layers x₀.snd (l + 1)‖
          = ‖(layers l).text (vlmForward layers x₀ l).fst (vlmForward layers x₀ l).snd -
              (layers l).text 0 (vlmLateEntryText layers x₀.snd l)‖ := by simp
      _ ≤ ‖(layers l).text (vlmForward layers x₀ l).fst (vlmForward layers x₀ l).snd -
            (layers l).text 0 (vlmForward layers x₀ l).snd‖ +
          ‖(layers l).text 0 (vlmForward layers x₀ l).snd -
            (layers l).text 0 (vlmLateEntryText layers x₀.snd l)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖(layers l).text 0 (vlmForward layers x₀ l).snd -
            (layers l).text (vlmForward layers x₀ l).fst (vlmForward layers x₀ l).snd‖ +
          ‖(layers l).text 0 (vlmForward layers x₀ l).snd -
            (layers l).text 0 (vlmLateEntryText layers x₀.snd l)‖ := by rw [norm_sub_rev]
      _ ≤ δ + lam * ‖(vlmForward layers x₀ l).snd - vlmLateEntryText layers x₀.snd l‖ :=
          add_le_add hdep_l hlip_l
      _ ≤ δ + lam * (δ * ∑ k ∈ Finset.range l, lam ^ k) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hih hlam_nn)
      _ = δ * ∑ k ∈ Finset.range (l + 1), lam ^ k := add_mul_geom_sum δ lam l

/-- Error bound for Late Entry layer skipping at layer `L` in terms of the truncated geometric
series `∑ k ∈ Finset.range L, lam ^ k`. -/
theorem lateEntry_error_le_sum {V T : Type*} [NormedAddCommGroup V] [NormedAddCommGroup T]
    (layers : ℕ → VlmLayer V T) (x₀ : WithLp 2 (V × T)) {L n : ℕ} (hL1 : 1 ≤ L) (hLn : L ≤ n)
    {μ lam ε δ : ℝ} (hμ_nn : 0 ≤ μ) (hlam_nn : 0 ≤ lam)
    (hφ : ∀ u v : WithLp 2 (V × T),
      ‖vlmTail layers L n u - vlmTail layers L n v‖ ≤ μ * ‖u - v‖)
    (h_lip : ∀ k < L, ∀ v t₁ t₂,
      ‖(layers k).text v t₁ - (layers k).text v t₂‖ ≤ lam * ‖t₁ - t₂‖)
    (h_vis : ∀ k ∈ Finset.Ico 1 L,
      ‖(vlmForward layers x₀ k).fst - (vlmForward layers x₀ (k + 1)).fst‖ ≤ ε)
    (h_dep : ∀ k < L, ∀ t,
      ‖(layers k).text 0 t - (layers k).text (vlmForward layers x₀ k).fst t‖ ≤ δ) :
    ‖vlmForward layers x₀ n - vlmLateEntryOutput layers L n x₀‖ ≤
      μ * (((L - 1 : ℕ) : ℝ) * ε + δ * ∑ k ∈ Finset.range L, lam ^ k) := by
  let x_skip : WithLp 2 (V × T) :=
    WithLp.toLp 2 ((vlmForward layers x₀ 1).fst, vlmLateEntryText layers x₀.snd L)
  have hvis : ‖(vlmForward layers x₀ L - x_skip).fst‖ ≤ ((L - 1 : ℕ) : ℝ) * ε := by
    simpa [WithLp.sub_fst, x_skip] using lateEntry_vis_norm_le layers x₀ hL1 h_vis
  have htext : ‖(vlmForward layers x₀ L - x_skip).snd‖ ≤
      δ * ∑ k ∈ Finset.range L, lam ^ k := by
    simpa [WithLp.sub_snd, x_skip] using
      lateEntry_text_norm_le layers x₀ hlam_nn h_lip h_dep L le_rfl
  calc
    ‖vlmForward layers x₀ n - vlmLateEntryOutput layers L n x₀‖
        = ‖vlmTail layers L n (vlmForward layers x₀ L) - vlmTail layers L n x_skip‖ := by
          rw [vlmTail_vlmForward layers x₀ hLn, vlmLateEntryOutput_def]
    _ ≤ μ * ‖vlmForward layers x₀ L - x_skip‖ := hφ (vlmForward layers x₀ L) x_skip
    _ ≤ μ * (‖(vlmForward layers x₀ L - x_skip).fst‖ +
          ‖(vlmForward layers x₀ L - x_skip).snd‖) :=
        mul_le_mul_of_nonneg_left (norm_withLp_two_le _) hμ_nn
    _ ≤ μ * (((L - 1 : ℕ) : ℝ) * ε + δ * ∑ k ∈ Finset.range L, lam ^ k) :=
        mul_le_mul_of_nonneg_left (add_le_add hvis htext) hμ_nn

/-- Error bound for Late Entry layer skipping at layer `L` when the text update maps are
`1`-Lipschitz in the text argument (`lam = 1`). -/
theorem lateEntry_error_le_of_one {V T : Type*} [NormedAddCommGroup V] [NormedAddCommGroup T]
    (layers : ℕ → VlmLayer V T) (x₀ : WithLp 2 (V × T)) {L n : ℕ} (hL1 : 1 ≤ L) (hLn : L ≤ n)
    {μ ε δ : ℝ} (hμ_nn : 0 ≤ μ)
    (hφ : ∀ u v : WithLp 2 (V × T),
      ‖vlmTail layers L n u - vlmTail layers L n v‖ ≤ μ * ‖u - v‖)
    (h_lip : ∀ k < L, ∀ v t₁ t₂,
      ‖(layers k).text v t₁ - (layers k).text v t₂‖ ≤ ‖t₁ - t₂‖)
    (h_vis : ∀ k ∈ Finset.Ico 1 L,
      ‖(vlmForward layers x₀ k).fst - (vlmForward layers x₀ (k + 1)).fst‖ ≤ ε)
    (h_dep : ∀ k < L, ∀ t,
      ‖(layers k).text 0 t - (layers k).text (vlmForward layers x₀ k).fst t‖ ≤ δ) :
    ‖vlmForward layers x₀ n - vlmLateEntryOutput layers L n x₀‖ ≤
      μ * (((L - 1 : ℕ) : ℝ) * ε + δ * (L : ℝ)) := by
  have hsum := lateEntry_error_le_sum layers x₀ hL1 hLn hμ_nn zero_le_one hφ
    (fun k hk v t₁ t₂ ↦ by simpa using h_lip k hk v t₁ t₂) h_vis h_dep
  simpa using hsum

/-- Closed-form error bound for Late Entry layer skipping at layer `L` when `lam ≠ 1`. -/
theorem lateEntry_error_le_of_ne_one {V T : Type*} [NormedAddCommGroup V] [NormedAddCommGroup T]
    (layers : ℕ → VlmLayer V T) (x₀ : WithLp 2 (V × T)) {L n : ℕ} (hL1 : 1 ≤ L) (hLn : L ≤ n)
    {μ lam ε δ : ℝ} (hμ_nn : 0 ≤ μ) (hlam_nn : 0 ≤ lam) (hlam_ne : lam ≠ 1)
    (hφ : ∀ u v : WithLp 2 (V × T),
      ‖vlmTail layers L n u - vlmTail layers L n v‖ ≤ μ * ‖u - v‖)
    (h_lip : ∀ k < L, ∀ v t₁ t₂,
      ‖(layers k).text v t₁ - (layers k).text v t₂‖ ≤ lam * ‖t₁ - t₂‖)
    (h_vis : ∀ k ∈ Finset.Ico 1 L,
      ‖(vlmForward layers x₀ k).fst - (vlmForward layers x₀ (k + 1)).fst‖ ≤ ε)
    (h_dep : ∀ k < L, ∀ t,
      ‖(layers k).text 0 t - (layers k).text (vlmForward layers x₀ k).fst t‖ ≤ δ) :
    ‖vlmForward layers x₀ n - vlmLateEntryOutput layers L n x₀‖ ≤
      μ * (((L - 1 : ℕ) : ℝ) * ε + δ * ((lam ^ L - 1) / (lam - 1))) := by
  have hsum := lateEntry_error_le_sum layers x₀ hL1 hLn hμ_nn hlam_nn hφ h_lip h_vis h_dep
  rwa [geom_sum_eq hlam_ne L] at hsum

end LateEntry

/-! ### Early Exit error bound -/

section EarlyExit

private lemma earlyExit_vis_norm_le {V T : Type*} [NormedAddCommGroup V]
    (layers : ℕ → VlmLayer V T) (x₀ : WithLp 2 (V × T)) {L n : ℕ} (hLn : L < n) {εv : ℝ}
    (h_vis : ∀ k ∈ Finset.Ico L n,
      ‖(vlmForward layers x₀ (k + 1)).fst - (vlmForward layers x₀ k).fst‖ ≤ εv) :
    ‖(vlmForward layers x₀ n).fst - (vlmForward layers x₀ L).fst‖ ≤ ((n - L : ℕ) : ℝ) * εv := by
  suffices h : ∀ m : ℕ, L + m ≤ n →
      ‖(vlmForward layers x₀ (L + m)).fst - (vlmForward layers x₀ L).fst‖ ≤ (m : ℝ) * εv by
    simpa [Nat.add_sub_of_le hLn.le] using h (n - L) (by omega)
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have hm_le : L + m ≤ n := by omega
    have hmem : L + m ∈ Finset.Ico L n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hadd : L + (m + 1) = (L + m) + 1 := by omega
    calc
      ‖(vlmForward layers x₀ (L + (m + 1))).fst - (vlmForward layers x₀ L).fst‖
          ≤ ‖(vlmForward layers x₀ (L + m + 1)).fst - (vlmForward layers x₀ (L + m)).fst‖ +
              ‖(vlmForward layers x₀ (L + m)).fst - (vlmForward layers x₀ L).fst‖ := by
            rw [hadd]
            exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ εv + (m : ℝ) * εv := add_le_add (h_vis (L + m) hmem) (ih hm_le)
      _ = ((m + 1 : ℕ) : ℝ) * εv := by push_cast; ring

private lemma earlyExit_text_norm_le {V T : Type*} [NormedAddCommGroup T]
    (layers : ℕ → VlmLayer V T) (x₀ : WithLp 2 (V × T)) {L n : ℕ} (hLn : L < n)
    {lam δv : ℝ} (hlam_nn : 0 ≤ lam)
    (h_lip : ∀ k ∈ Finset.Ico (L + 1) n, ∀ v t₁ t₂,
      ‖(layers k).text v t₁ - (layers k).text v t₂‖ ≤ lam * ‖t₁ - t₂‖)
    (h_dep : ∀ k ∈ Finset.Ico (L + 1) n, ∀ t,
      ‖(layers k).text (vlmForward layers x₀ k).fst t -
        (layers k).text (vlmForward layers x₀ L).fst t‖ ≤ δv) :
    ‖(vlmForward layers x₀ n).snd -
        vlmEarlyExitText layers (vlmForward layers x₀ L).fst
          (vlmForward layers x₀ L).snd L n‖ ≤
      δv * ∑ k ∈ Finset.range (n - L - 1), lam ^ k := by
  let vL := (vlmForward layers x₀ L).fst
  let tL := (vlmForward layers x₀ L).snd
  suffices h : ∀ m : ℕ, L + 1 + m ≤ n →
      ‖(vlmForward layers x₀ (L + 1 + m)).snd - vlmEarlyExitText layers vL tL L (L + 1 + m)‖ ≤
        δv * ∑ k ∈ Finset.range m, lam ^ k by
    have heq : L + 1 + (n - L - 1) = n := by omega
    simpa [heq] using h (n - L - 1) (by omega)
  intro m hm
  induction m with
  | zero => simp [vL, tL]
  | succ m ih =>
    have hm_le : L + 1 + m ≤ n := by omega
    set k := L + 1 + m
    have hk_mem : k ∈ Finset.Ico (L + 1) n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hk_ge : L ≤ k := by omega
    have hadd : L + 1 + (m + 1) = k + 1 := by omega
    have hdep_k := h_dep k hk_mem (vlmForward layers x₀ k).snd
    have hlip_k := h_lip k hk_mem vL (vlmForward layers x₀ k).snd
      (vlmEarlyExitText layers vL tL L k)
    have hih := ih hm_le
    calc
      ‖(vlmForward layers x₀ (L + 1 + (m + 1))).snd -
          vlmEarlyExitText layers vL tL L (L + 1 + (m + 1))‖
          = ‖(layers k).text (vlmForward layers x₀ k).fst (vlmForward layers x₀ k).snd -
              (layers k).text vL (vlmEarlyExitText layers vL tL L k)‖ := by
            rw [hadd, vlmForward_succ, VlmLayer.step_snd,
              vlmEarlyExitText_succ_of_le layers vL tL hk_ge]
      _ ≤ ‖(layers k).text (vlmForward layers x₀ k).fst (vlmForward layers x₀ k).snd -
            (layers k).text vL (vlmForward layers x₀ k).snd‖ +
          ‖(layers k).text vL (vlmForward layers x₀ k).snd -
            (layers k).text vL (vlmEarlyExitText layers vL tL L k)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ δv + lam * ‖(vlmForward layers x₀ k).snd - vlmEarlyExitText layers vL tL L k‖ :=
          add_le_add hdep_k hlip_k
      _ ≤ δv + lam * (δv * ∑ j ∈ Finset.range m, lam ^ j) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hih hlam_nn)
      _ = δv * ∑ j ∈ Finset.range (m + 1), lam ^ j := add_mul_geom_sum δv lam m

/-- Error bound for Early Exit layer skipping at layer `L` in terms of the truncated geometric
series `∑ k ∈ Finset.range (n - L - 1), lam ^ k`. -/
theorem earlyExit_error_le_sum {V T : Type*} [NormedAddCommGroup V] [NormedAddCommGroup T]
    (layers : ℕ → VlmLayer V T) (x₀ : WithLp 2 (V × T)) {L n : ℕ} (hLn : L < n)
    {lam εv δv : ℝ} (hlam_nn : 0 ≤ lam)
    (h_lip : ∀ k ∈ Finset.Ico (L + 1) n, ∀ v t₁ t₂,
      ‖(layers k).text v t₁ - (layers k).text v t₂‖ ≤ lam * ‖t₁ - t₂‖)
    (h_vis : ∀ k ∈ Finset.Ico L n,
      ‖(vlmForward layers x₀ (k + 1)).fst - (vlmForward layers x₀ k).fst‖ ≤ εv)
    (h_dep : ∀ k ∈ Finset.Ico (L + 1) n, ∀ t,
      ‖(layers k).text (vlmForward layers x₀ k).fst t -
        (layers k).text (vlmForward layers x₀ L).fst t‖ ≤ δv) :
    ‖vlmForward layers x₀ n - vlmEarlyExitOutput layers L n x₀‖ ≤
      ((n - L : ℕ) : ℝ) * εv + δv * ∑ k ∈ Finset.range (n - L - 1), lam ^ k := by
  have hvis : ‖(vlmForward layers x₀ n - vlmEarlyExitOutput layers L n x₀).fst‖ ≤
      ((n - L : ℕ) : ℝ) * εv := by
    simpa [WithLp.sub_fst] using
      earlyExit_vis_norm_le layers x₀ hLn h_vis
  have htext : ‖(vlmForward layers x₀ n - vlmEarlyExitOutput layers L n x₀).snd‖ ≤
      δv * ∑ k ∈ Finset.range (n - L - 1), lam ^ k := by
    simpa [WithLp.sub_snd] using
      earlyExit_text_norm_le layers x₀ hLn hlam_nn h_lip h_dep
  exact (norm_withLp_two_le _).trans (add_le_add hvis htext)

/-- Error bound for Early Exit layer skipping at layer `L` when the text update maps are
`1`-Lipschitz in the text argument (`lam = 1`). -/
theorem earlyExit_error_le_of_one {V T : Type*} [NormedAddCommGroup V] [NormedAddCommGroup T]
    (layers : ℕ → VlmLayer V T) (x₀ : WithLp 2 (V × T)) {L n : ℕ} (hLn : L < n)
    {εv δv : ℝ}
    (h_lip : ∀ k ∈ Finset.Ico (L + 1) n, ∀ v t₁ t₂,
      ‖(layers k).text v t₁ - (layers k).text v t₂‖ ≤ ‖t₁ - t₂‖)
    (h_vis : ∀ k ∈ Finset.Ico L n,
      ‖(vlmForward layers x₀ (k + 1)).fst - (vlmForward layers x₀ k).fst‖ ≤ εv)
    (h_dep : ∀ k ∈ Finset.Ico (L + 1) n, ∀ t,
      ‖(layers k).text (vlmForward layers x₀ k).fst t -
        (layers k).text (vlmForward layers x₀ L).fst t‖ ≤ δv) :
    ‖vlmForward layers x₀ n - vlmEarlyExitOutput layers L n x₀‖ ≤
      ((n - L : ℕ) : ℝ) * εv + δv * ((n - L - 1 : ℕ) : ℝ) := by
  have hsum := earlyExit_error_le_sum layers x₀ hLn zero_le_one
    (fun k hk v t₁ t₂ ↦ by simpa using h_lip k hk v t₁ t₂) h_vis h_dep
  simpa using hsum

/-- Closed-form error bound for Early Exit layer skipping at layer `L` when `lam ≠ 1`. -/
theorem earlyExit_error_le_of_ne_one {V T : Type*} [NormedAddCommGroup V] [NormedAddCommGroup T]
    (layers : ℕ → VlmLayer V T) (x₀ : WithLp 2 (V × T)) {L n : ℕ} (hLn : L < n)
    {lam εv δv : ℝ} (hlam_nn : 0 ≤ lam) (hlam_ne : lam ≠ 1)
    (h_lip : ∀ k ∈ Finset.Ico (L + 1) n, ∀ v t₁ t₂,
      ‖(layers k).text v t₁ - (layers k).text v t₂‖ ≤ lam * ‖t₁ - t₂‖)
    (h_vis : ∀ k ∈ Finset.Ico L n,
      ‖(vlmForward layers x₀ (k + 1)).fst - (vlmForward layers x₀ k).fst‖ ≤ εv)
    (h_dep : ∀ k ∈ Finset.Ico (L + 1) n, ∀ t,
      ‖(layers k).text (vlmForward layers x₀ k).fst t -
        (layers k).text (vlmForward layers x₀ L).fst t‖ ≤ δv) :
    ‖vlmForward layers x₀ n - vlmEarlyExitOutput layers L n x₀‖ ≤
      ((n - L : ℕ) : ℝ) * εv + δv * ((lam ^ (n - L - 1) - 1) / (lam - 1)) := by
  have hsum := earlyExit_error_le_sum layers x₀ hLn hlam_nn h_lip h_vis h_dep
  rwa [geom_sum_eq hlam_ne (n - L - 1)] at hsum

end EarlyExit

end Papers.arxiv_2509_25584
