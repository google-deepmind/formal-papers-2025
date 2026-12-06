module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Ye, Yisheng Song, "Positive Definiteness
   of $4$th Order $3$-Dimensional Symmetric Tensors with entries $-1$, $0$, $1$",
   arXiv:2503.03127 (v1), https://arxiv.org/abs/2503.03127v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_03127.Basic

/-!
# Positive Definiteness for `(0, 0, -1)`-Edge Signatures in `\widehat{\mathcal{E}}_{4,3}`

Formalization of Theorem `\label{th3.14}` from Li Ye and Yisheng Song (`arXiv:2503.03127`,
lines 1801--2308), characterizing positive definiteness of `T ∈ \widehat{\mathcal{E}}_{4,3}`
having two zero edges and one negative edge (`t_{jjjk} t_{jkkk} = -1`).

* `Papers.arxiv_2503_03127.th3_14`: `\label{th3.14}` (`main.tex`, lines 1801--2308).
* Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2503_03127

open CubicTensor

/-! ### Private symmetry, normalization, and evaluation helpers -/

private lemma offDiag_zero_iff_reindex {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (T ![i, i, j, k] = 0 ∧ T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] = 0) ↔
      (T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all only [Fin.zero_eta, Fin.isValue,
    Fin.reduceFinMk, Fin.mk_one, ne_eq, not_true_eq_false, Fin.reduceEq] <;> try tauto
  all_goals
    have s1 := symm_iijk hT; have s2 := symm_ijjk hT; have s3 := symm_ijkk hT
    have s4 := symm_ikjj hT
  · rw [s1 0 1 2, ← s4 0 2 1, s4 0 1 2]; tauto
  · rw [s2 0 1 2, ← s2 1 0 2, ← s3 1 0 2, s1 2 0 1, s3 0 1 2]; tauto
  · rw [s1 1 0 2, s2 0 1 2, ← s4 1 2 0, ← s3 1 0 2, s1 2 0 1, s3 0 1 2, ← s3 1 2 0]; tauto
  · rw [s3 0 1 2, ← s2 2 0 1, s1 0 1 2, ← s3 2 0 1, s1 1 0 2, s2 0 1 2]; tauto
  · rw [s1 2 0 1, s3 0 1 2, ← s4 2 1 0, ← s3 2 0 1, s1 1 0 2, s2 0 1 2, ← s3 2 1 0, s1 0 1 2]
    tauto
private lemma offDiag_zero_iff_and {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (P : Prop) :
    (T ![i, i, j, k] = 0 ∧ T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧ P) ↔ (T ![0, 0, 1, 2] =
      0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧ P) := by
  have := offDiag_zero_iff_reindex hT hij hjk hik; tauto
private lemma pairDiag_one_iff_reindex {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1 ∧ T ![i, i, k, k] = 1) ↔
      (T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) := by
  have s10 := symm_iijj hT 0 1; have s20 := symm_iijj hT 0 2; have s21 := symm_iijj hT 1 2
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> tauto
private lemma pairDiag_one_iff_and {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (P : Prop) :
    (T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1 ∧ T ![i, i, k, k] = 1 ∧ P) ↔ (T ![0, 0, 1, 1] =
      1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1 ∧ P) := by
  have := pairDiag_one_iff_reindex hT hij hjk hik; tauto
private lemma edge_neg_one {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T) {a b : Fin 3}
    (h : T ![a, a, a, b] * T ![a, b, b, b] = -1) : T ![a, a, a, b] ^ 2 = 1 ∧
      T ![a, b, b, b] ^ 2 = 1 ∧ T ![a, b, b, b] = -T ![a, a, a, b] := by
  rcases hT.entry_mem ![a, a, a, b] with ha | ha | ha <;> rcases hT.entry_mem ![a, b, b, b] with
    hb | hb | hb <;> rw [ha, hb] at h ⊢ <;> first | (exfalso; linarith) | norm_num
private lemma mul_eq_zero_mem {a b : ℝ} (ha : a = -1 ∨ a = 0 ∨ a = 1)
    (hb : b = -1 ∨ b = 0 ∨ b = 1) (hmul : a * b = 0) :
    (a = 0 ∧ b = 0) ∨ ((a = -1 ∨ a = 1) ∧ b = 0) ∨ (a = 0 ∧ (b = -1 ∨ b = 1)) := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> norm_num at hmul <;>
    norm_num
private lemma signVec_of_sq_eq_one (s₀ s₁ s₂ : ℝ) (h₀ : s₀ ^ 2 = 1) (h₁ : s₁ ^ 2 = 1)
    (h₂ : s₂ ^ 2 = 1) : IsSignVec ![s₀, s₁, s₂] :=
  isSignVec_vec3 (sq_eq_one_iff.mp h₀).symm (sq_eq_one_iff.mp h₁).symm (sq_eq_one_iff.mp h₂).symm
private lemma signFlip_inHat_pd {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U) (hpd : U.IsPosDef)
    {s₀ s₁ s₂ : ℝ} (h0 : s₀ ^ 2 = 1) (h1 : s₁ ^ 2 = 1) (h2 : s₂ ^ 2 = 1) :
    InHatSetE (U.signFlip ![s₀, s₁, s₂]) ∧ (U.signFlip ![s₀, s₁, s₂]).IsPosDef :=
  ⟨hU.signFlip (by decide) (signVec_of_sq_eq_one s₀ s₁ s₂ h0 h1 h2),
   (isPosDef_signFlip_iff_of_isSignVec U (signVec_of_sq_eq_one s₀ s₁ s₂ h0 h1 h2)).mpr hpd⟩
private lemma eq_zero_of_mul_sq {a b : ℝ} (hb : b ^ 2 = 1) (h : a * b = 0) : a = 0 := by
  linear_combination b * h - a * hb
private lemma eq_zero_of_mul2_sq {a b c : ℝ} (hb : b ^ 2 = 1) (hc : c ^ 2 = 1) (h : a * b * c = 0) :
    a = 0 := by linear_combination b * c * h - a * c ^ 2 * hb - a * hc
private lemma eq3_zero_or_one {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T) (hpd : T.IsPosDef)
    {i j : Fin 3} (hij : i ≠ j) : T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1 := by
  rcases eq3 hT hpd hij with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
private lemma eq3_one_of_ne_zero {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T) (hpd : T.IsPosDef)
    {i j : Fin 3} (hij : i ≠ j) (hne : T ![i, i, i, j] ≠ 0 ∨ T ![i, j, j, j] ≠ 0) :
    T ![i, i, j, j] = 1 := by
  rcases eq3 hT hpd hij with ⟨_, h1, h2⟩ | ⟨h, _⟩ <;> [rcases hne with _ | _ <;> contradiction;
    exact h]
private lemma hp_of_prod {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U) (hpd : U.IsPosDef)
    {i j : Fin 3} (hij : i ≠ j) {c : ℝ} (h : U ![i, i, i, j] * U ![i, j, j, j] = c) (hc : c ≠ 0) :
    U ![i, i, j, j] = 1 :=
  eq3_one_of_ne_zero hU hpd hij (Or.inl fun e ↦ hc (by simpa [e] using h.symm))
private lemma hp_of_sq0 {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U) (hpd : U.IsPosDef)
    {i j : Fin 3} (hij : i ≠ j) (h : U ![i, i, i, j] ^ 2 = 1) : U ![i, i, j, j] = 1 :=
  eq3_one_of_ne_zero hU hpd hij (Or.inl fun e ↦ by norm_num [e] at h)
private lemma hp_of_sq1 {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U) (hpd : U.IsPosDef)
    {i j : Fin 3} (hij : i ≠ j) (h : U ![i, j, j, j] ^ 2 = 1) : U ![i, i, j, j] = 1 :=
  eq3_one_of_ne_zero hU hpd hij (Or.inr fun e ↦ by norm_num [e] at h)
private lemma homogForm_inHatSetE_eval {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T) (x₀ x₁ x₂ : ℝ) :
    T.homogForm ![x₀, x₁, x₂] = x₀ ^ 4 + x₁ ^ 4 + x₂ ^ 4 + 4 * T ![0, 0, 0, 1] * x₀ ^ 3 * x₁ +
      4 * T ![0, 0, 0, 2] * x₀ ^ 3 * x₂ + 4 * T ![0, 1, 1, 1] * x₀ * x₁ ^ 3 +
      4 * T ![1, 1, 1, 2] * x₁ ^ 3 * x₂ + 4 * T ![0, 2, 2, 2] * x₀ * x₂ ^ 3 +
      4 * T ![1, 2, 2, 2] * x₁ * x₂ ^ 3 + 6 * T ![0, 0, 1, 1] * x₀ ^ 2 * x₁ ^ 2 +
      6 * T ![0, 0, 2, 2] * x₀ ^ 2 * x₂ ^ 2 + 6 * T ![1, 1, 2, 2] * x₁ ^ 2 * x₂ ^ 2 +
      12 * T ![0, 0, 1, 2] * x₀ ^ 2 * x₁ * x₂ + 12 * T ![0, 1, 1, 2] * x₀ * x₁ ^ 2 * x₂ +
      12 * T ![0, 1, 2, 2] * x₀ * x₁ * x₂ ^ 2 := by
  rw [homogForm_three_eval hT.isSymmetric, diag_eq_apply_const T 0, diag_eq_apply_const T 1,
    diag_eq_apply_const T 2, hT.diag_eq_one 0, hT.diag_eq_one 1, hT.diag_eq_one 2]; ring
private lemma signFlip_entries {U : CubicTensor 4 3 ℝ} {s₀ s₁ s₂ : ℝ} (h0 : s₀ ^ 2 = 1)
    (h1 : s₁ ^ 2 = 1) (h2 : s₂ ^ 2 = 1) : let W := U.signFlip ![s₀, s₁, s₂]
    (W ![0, 0, 0, 1] = U ![0, 0, 0, 1] * s₀ * s₁ ∧ W ![0, 1, 1, 1] = U ![0, 1, 1, 1] * s₀ * s₁) ∧
    (W ![0, 0, 0, 2] = U ![0, 0, 0, 2] * s₀ * s₂ ∧ W ![0, 2, 2, 2] = U ![0, 2, 2, 2] * s₀ * s₂) ∧
    (W ![1, 1, 1, 2] = U ![1, 1, 1, 2] * s₁ * s₂ ∧ W ![1, 2, 2, 2] = U ![1, 2, 2, 2] * s₁ * s₂) ∧
    (W ![0, 0, 1, 1] = U ![0, 0, 1, 1] ∧ W ![1, 1, 2, 2] = U ![1, 1, 2, 2] ∧
      W ![0, 0, 2, 2] = U ![0, 0, 2, 2]) ∧ (W ![0, 0, 1, 2] = U ![0, 0, 1, 2] * s₁ * s₂ ∧
      W ![0, 1, 1, 2] = U ![0, 1, 1, 2] * s₀ * s₂ ∧
      W ![0, 1, 2, 2] = U ![0, 1, 2, 2] * s₀ * s₁) := by
  simp only [signFlip_four_apply]
  rcases sq_eq_one_iff.mp h0 with rfl | rfl <;> rcases sq_eq_one_iff.mp h1 with rfl | rfl <;>
    rcases sq_eq_one_iff.mp h2 with rfl | rfl <;> simp
private lemma zero_of_add4 {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : a + b + c + d = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 :=
  ⟨by linarith, by linarith, by linarith, by linarith⟩
private lemma sq_sum5_zero {a b c d e : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  have := sq_nonneg a; have := sq_nonneg b; have := sq_nonneg c; have := sq_nonneg d
  have := sq_nonneg e
  exact ⟨sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp
    (by linarith), sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith)⟩
private lemma sq_sub_sq_and_mul_zero {s₁ s₂ a b : ℝ} (hs1 : s₁ ^ 2 = 1) (hs2 : s₂ = -s₁)
    (hsum : (s₁ * a ^ 2 + s₂ * b ^ 2 + 2 * a * b) ^ 2 = 0) (hmul : a ^ 2 * b ^ 2 = 0) :
    a = 0 ∧ b = 0 := by
  have hab : a * b = 0 := sq_eq_zero_iff.mp (by linear_combination hmul)
  have hsq : a ^ 2 - b ^ 2 = 0 := by linear_combination s₁ * (sq_eq_zero_iff.mp hsum - 2 * hab -
    b ^ 2 * hs2) - (a ^ 2 - b ^ 2) * hs1
  rcases mul_eq_zero.mp hab with rfl | rfl <;>
    [exact ⟨rfl, sq_eq_zero_iff.mp (by linarith)⟩; exact ⟨sq_eq_zero_iff.mp (by linarith), rfl⟩]
private lemma vec3_eq_zero_of_coords {x : Fin 3 → ℝ} (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    x = 0 := funext fun k ↦ by fin_cases k <;> assumption
private lemma vec3_eq_zero_of_x0 {x : Fin 3 → ℝ} (hx0 : x 0 = 0) (hmul : x 1 * x 2 = 0)
    (hsq : x 1 ^ 2 = x 2 ^ 2) : x = 0 := by
  rcases mul_eq_zero.mp hmul with h | h <;> [exact vec3_eq_zero_of_coords hx0 h
    (sq_eq_zero_iff.mp (by rw [h] at hsq; linarith)); exact vec3_eq_zero_of_coords hx0
    (sq_eq_zero_iff.mp (by rw [h] at hsq; linarith)) h]
private lemma isPosDef_of_block12 {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U)
    (h12 : U ![1, 1, 1, 2] * U ![1, 2, 2, 2] = -1) (A B : (Fin 3 → ℝ) → ℝ)
    (hA : ∀ x, 0 ≤ A x) (hB : ∀ x, 0 ≤ B x) (hAx0 : ∀ x, x 1 = 0 → x 2 = 0 → A x = 0 → x 0 = 0)
    (hform : ∀ x, U.homogForm x = A x + (U ![1, 1, 1, 2] * x 1 ^ 2 + U ![1, 2, 2, 2] * x 2 ^ 2 +
      2 * x 1 * x 2) ^ 2 + 4 * x 1 ^ 2 * x 2 ^ 2 + B x) : U.IsPosDef := by
  obtain ⟨hs1, _, hs2⟩ := edge_neg_one hU h12; intro x hx; rw [hform x]
  have hpos : 0 ≤ 4 * x 1 ^ 2 * x 2 ^ 2 := by positivity
  refine lt_of_le_of_ne (by linarith [hA x, hB x, hpos, sq_nonneg (U ![1, 1, 1, 2] * x 1 ^ 2 +
    U ![1, 2, 2, 2] * x 2 ^ 2 + 2 * x 1 * x 2)]) fun heq ↦ hx ?_
  obtain ⟨hA0, hsqz, h12z, _⟩ := zero_of_add4 (hA x) (sq_nonneg _) hpos (hB x) heq.symm
  obtain ⟨hx1, hx2⟩ := sq_sub_sq_and_mul_zero hs1 hs2 hsqz (by linarith)
  exact vec3_eq_zero_of_coords (hAx0 x hx1 hx2 hA0) hx1 hx2

/-! ### Normalized sufficiency (`←`) lemmas at `(0, 1, 2)` -/

private lemma suff_sos {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U) {s₀ s₁ s₂ c : ℝ}
    (h0 : s₀ ^ 2 = 1) (h1 : s₁ ^ 2 = 1) (h2 : s₂ ^ 2 = 1) (hc : 0 < c)
    (e01 e10 e12 e21 e02 e20 m0 m1 m2 : ℝ) (f01 : U ![0, 0, 0, 1] * s₀ * s₁ = e01)
    (f10 : U ![0, 1, 1, 1] * s₀ * s₁ = e10) (f12 : U ![1, 1, 1, 2] * s₁ * s₂ = e12)
    (f21 : U ![1, 2, 2, 2] * s₁ * s₂ = e21) (f02 : U ![0, 0, 0, 2] * s₀ * s₂ = e02)
    (f20 : U ![0, 2, 2, 2] * s₀ * s₂ = e20) (fm0 : U ![0, 0, 1, 2] * s₁ * s₂ = m0)
    (fm1 : U ![0, 1, 1, 2] * s₀ * s₂ = m1) (fm2 : U ![0, 1, 2, 2] * s₀ * s₁ = m2)
    (fp0 : U ![0, 0, 1, 1] = 1) (fp1 : U ![1, 1, 2, 2] = 1) (fp2 : U ![0, 0, 2, 2] = 1)
    (S : ℝ → ℝ → ℝ → ℝ) (hS : ∀ x₀ x₁ x₂, 0 ≤ S x₀ x₁ x₂)
    (hid : ∀ x₀ x₁ x₂, x₀ ^ 4 + x₁ ^ 4 + x₂ ^ 4 + 4 * e01 * x₀ ^ 3 * x₁ + 4 * e02 * x₀ ^ 3 * x₂ +
      4 * e10 * x₀ * x₁ ^ 3 + 4 * e12 * x₁ ^ 3 * x₂ + 4 * e20 * x₀ * x₂ ^ 3 + 4 * e21 * x₁ *
      x₂ ^ 3 + 6 * x₀ ^ 2 * x₁ ^ 2 + 6 * x₀ ^ 2 * x₂ ^ 2 + 6 * x₁ ^ 2 * x₂ ^ 2 + 12 * m0 *
      x₀ ^ 2 * x₁ * x₂ + 12 * m1 * x₀ * x₁ ^ 2 * x₂ + 12 * m2 * x₀ * x₁ * x₂ ^ 2 =
      c * (x₀ ^ 4 + x₁ ^ 4 + x₂ ^ 4) + S x₀ x₁ x₂) : U.IsPosDef :=
  (isPosDef_signFlip_iff_of_isSignVec U (signVec_of_sq_eq_one s₀ s₁ s₂ h0 h1 h2)).mp
    (isPosDef_of_pow4_le_homogForm hc fun x ↦ by
      obtain ⟨⟨w01, w10⟩, ⟨w02, w20⟩, ⟨w12, w21⟩, ⟨wp0, wp1, wp2⟩, ⟨wm0, wm1, wm2⟩⟩ :=
        signFlip_entries (U := U) h0 h1 h2
      rw [homogForm_three_eq, homogForm_inHatSetE_eval (hU.signFlip (by decide)
        (signVec_of_sq_eq_one s₀ s₁ s₂ h0 h1 h2)), w01, w10, w02, w20, w12, w21, wp0, wp1, wp2,
        wm0, wm1, wm2, f01, f10, f12, f21, f02, f20, fm0, fm1, fm2, fp0, fp1, fp2]
      simp only [mul_one]; rw [Fin.sum_univ_three, hid]; linarith [hS (x 0) (x 1) (x 2)])

private lemma suff_b2 {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U)
    (h12 : U ![1, 1, 1, 2] * U ![1, 2, 2, 2] = -1)
    (h01 : U ![0, 0, 0, 1] = -1 ∨ U ![0, 0, 0, 1] = 1) (h10 : U ![0, 1, 1, 1] = 0)
    (h20 : U ![0, 2, 2, 2] = 0) (h02 : U ![0, 0, 0, 2] = 0) (hm2 : U ![0, 1, 2, 2] = 0)
    (hm0p : U ![0, 0, 1, 2] * U ![1, 2, 2, 2] = 1) (hm1p : U ![0, 1, 1, 2] * U ![0, 0, 0, 1] *
      U ![1, 2, 2, 2] = 1) (hp0 : U ![0, 0, 1, 1] = 1) (hp1 : U ![1, 1, 2, 2] = 1)
    (hp2 : U ![0, 0, 2, 2] = 1) : U.IsPosDef := by
  obtain ⟨_, hs2_sq, _⟩ := edge_neg_one hU h12
  have ha1 : U ![0, 0, 0, 1] ^ 2 = 1 := by rcases h01 with h | h <;> norm_num [h]
  exact suff_sos hU ha1 (one_pow 2) hs2_sq (by norm_num : (0 : ℝ) < 1 / 32) 1 0 (-1) 1 0 0 1 1 0
    (by linear_combination ha1) (by rw [h10]; ring) (by simpa using h12)
    (by linear_combination hs2_sq) (by rw [h02]; ring) (by rw [h20]; ring) (by simpa using hm0p)
    (by simpa using hm1p) (by rw [hm2]; ring) hp0 hp1 hp2
    (fun x₀ x₁ x₂ ↦ 31 / 32 * (x₀ ^ 2 - 16 / 31 * x₁ ^ 2 + 96 / 217 * x₂ ^ 2 + 64 / 31 * x₀ * x₁ +
      224 / 93 * x₁ * x₂) ^ 2 + 705 / 992 * (x₁ ^ 2 - 2432 / 4935 * x₂ ^ 2 + 1024 / 705 * x₀ *
      x₁ + 1612 / 705 * x₀ * x₂ - 2368 / 2115 * x₁ * x₂) ^ 2 + 670511 / 1105440 * (x₂ ^ 2 +
      827876 / 670511 * x₀ * x₁ + 885248 / 670511 * x₀ * x₂ + 1908928 / 2011533 * x₁ * x₂) ^ 2 +
      599377 / 1341022 * (x₀ * x₁ + 1277834 / 1798131 * x₀ * x₂ + 15149 / 2397508 * x₁ * x₂) ^
      2 + 10894507 / 75521502 * (x₀ * x₂ - 20416221 / 43578028 * x₁ * x₂) ^ 2 +
      32925257 / 610092392 * (x₁ * x₂) ^ 2) (fun _ _ _ ↦ by positivity) (fun _ _ _ ↦ by ring1)
private lemma suff_c1 {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U)
    (h12 : U ![1, 1, 1, 2] * U ![1, 2, 2, 2] = -1)
    (h10 : U ![0, 1, 1, 1] = -1 ∨ U ![0, 1, 1, 1] = 1) (h01 : U ![0, 0, 0, 1] = 0)
    (h20 : U ![0, 2, 2, 2] = 0) (h02 : U ![0, 0, 0, 2] = 0) (hp0 : U ![0, 0, 1, 1] = 1)
    (hp1 : U ![1, 1, 2, 2] = 1) (hp2 : U ![0, 0, 2, 2] = 1) (hm0 : U ![0, 0, 1, 2] = 0)
    (hm2 : U ![0, 1, 2, 2] = 0) (hm1p : U ![0, 1, 1, 1] * U ![1, 1, 1, 2] * U ![0, 1, 1, 2] = 1) :
    U.IsPosDef := by
  obtain ⟨hs1, _, hs2⟩ := edge_neg_one hU h12
  have hb01sq : U ![0, 1, 1, 1] ^ 2 = 1 := by rcases h10 with h | h <;> norm_num [h]
  have hm1_eq : U ![0, 1, 1, 2] = U ![0, 1, 1, 1] * U ![1, 1, 1, 2] := by
    linear_combination U ![0, 1, 1, 1] * U ![1, 1, 1, 2] * hm1p -
      U ![0, 1, 1, 2] * (U ![1, 1, 1, 2] ^ 2 * hb01sq + hs1)
  intro x hx; rw [show U.homogForm x = x 0 ^ 4 + (U ![1, 1, 1, 2] * x 1 ^ 2 + U ![1, 2, 2, 2] *
      x 2 ^ 2 + 2 * x 1 * x 2 + 2 * U ![0, 1, 1, 1] * U ![1, 1, 1, 2] * x 0 * x 1) ^ 2 + x 1 ^ 2 *
      x 2 ^ 2 + ((2 * x 0 * x 2 + U ![0, 1, 1, 1] * x 1 * x 2) ^ 2 + 2 * (x 0 * x 1 +
      U ![0, 1, 1, 2] * x 1 * x 2) ^ 2 + 2 * x 0 ^ 2 * x 2 ^ 2) by
    rw [homogForm_three_eq, homogForm_inHatSetE_eval hU, h01, h20, h02, hp0, hp1, hp2, hm0, hm2,
      hs2, hm1_eq]; rcases sq_eq_one_iff.mp hs1 with h | h <;> rcases h10 with b | b <;>
      simp only [h, b] <;> ring1]
  refine lt_of_le_of_ne (by positivity) fun heq ↦ hx ?_
  obtain ⟨h04, hsq, h12z, _⟩ := zero_of_add4 (by positivity) (sq_nonneg _) (by positivity)
    (by positivity) heq.symm
  have hx0 : x 0 = 0 := (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp h04
  obtain ⟨hx1, hx2⟩ := sq_sub_sq_and_mul_zero hs1 hs2 (by simpa [hx0] using hsq) h12z
  exact vec3_eq_zero_of_coords hx0 hx1 hx2
private lemma suff_c2 {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U)
    (h12 : U ![1, 1, 1, 2] * U ![1, 2, 2, 2] = -1)
    (h10 : U ![0, 1, 1, 1] = -1 ∨ U ![0, 1, 1, 1] = 1) (h01 : U ![0, 0, 0, 1] = 0)
    (h20 : U ![0, 2, 2, 2] = 0) (h02 : U ![0, 0, 0, 2] = 0) (hp0 : U ![0, 0, 1, 1] = 1)
    (hp1 : U ![1, 1, 2, 2] = 1) (hp2 : U ![0, 0, 2, 2] = 1) (hm1 : U ![0, 1, 1, 2] = 0)
    (hm2 : U ![0, 1, 2, 2] = 0) (hm0p : U ![0, 0, 1, 2] * U ![1, 2, 2, 2] = 1) : U.IsPosDef := by
  obtain ⟨_, hs2_sq, _⟩ := edge_neg_one hU h12
  have hb1 : U ![0, 1, 1, 1] ^ 2 = 1 := by rcases h10 with h | h <;> norm_num [h]
  exact suff_sos hU hb1 (one_pow 2) hs2_sq (by norm_num : (0 : ℝ) < 1 / 128) 0 1 (-1) 1 0 0 1 0 0
    (by rw [h01]; ring) (by linear_combination hb1) (by simpa using h12)
    (by linear_combination hs2_sq) (by rw [h02]; ring) (by rw [h20]; ring) (by simpa using hm0p)
    (by rw [hm1]; ring) (by rw [hm2]; ring) hp0 hp1 hp2
    (fun x₀ x₁ x₂ ↦ 127 / 128 * (x₀ ^ 2 - 128 / 635 * x₁ ^ 2 - 128 / 635 * x₂ ^ 2 + 256 / 381 *
      x₁ * x₂) ^ 2 + 386841 / 406400 * (x₁ ^ 2 - 219584 / 386841 * x₂ ^ 2 + 812800 / 386841 * x₀ *
      x₁ + 4064000 / 2707887 * x₀ * x₂ - 2274560 / 1160523 * x₁ * x₂) ^ 2 + 31946087 / 49515648 *
      (x₂ ^ 2 + 49139840 / 31946087 * x₀ * x₁ + 281067520 / 223622609 * x₀ * x₂ + 159746816 /
      95838261 * x₁ * x₂) ^ 2 + 750499488 / 1118113045 * (x₀ * x₁ + 1591363315 / 985030578 * x₀ *
      x₂ + 1404008275 / 1125749232 * x₁ * x₂) ^ 2 + 537534318056 / 361998737415 * (x₀ * x₂ +
      10801465115 / 67191789757 * x₁ * x₂) ^ 2 + 33249919769 / 1612602954168 * (x₁ * x₂) ^ 2)
    (fun _ _ _ ↦ by positivity) (fun _ _ _ ↦ by ring1)
private lemma suff_e1 {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U) (h01 : U ![0, 0, 0, 1] = 0)
    (h02 : U ![0, 0, 0, 2] = 0) (h12 : U ![1, 1, 1, 2] = 1) (h21 : U ![1, 2, 2, 2] = -1)
    (hp0 : U ![0, 0, 1, 1] = 1) (hp1 : U ![1, 1, 2, 2] = 1) (hp2 : U ![0, 0, 2, 2] = 1)
    (hb : U ![0, 1, 1, 1] * U ![0, 2, 2, 2] = 1) (hm0 : -U ![0, 0, 1, 2] = 1)
    (hm2 : -(U ![0, 1, 2, 2] * U ![0, 1, 1, 1]) = 1) (hm1 : U ![0, 1, 1, 2] = 0) : U.IsPosDef := by
  have hb1_2 : U ![0, 1, 1, 1] ^ 2 = 1 := hU.inSetE.sq_eq_one_of_ne_zero fun e ↦ by simp [e] at hb
  have hb2_eq : U ![0, 2, 2, 2] = U ![0, 1, 1, 1] := by
    linear_combination U ![0, 1, 1, 1] * hb - U ![0, 2, 2, 2] * hb1_2
  have hb2_2 : U ![0, 2, 2, 2] ^ 2 = 1 := hb2_eq ▸ hb1_2
  have hm2_eq : U ![0, 1, 2, 2] = -U ![0, 1, 1, 1] := by
    linear_combination -U ![0, 1, 1, 1] * hm2 - U ![0, 1, 2, 2] * hb1_2
  intro x hx; rw [show U.homogForm x = (x 0 ^ 2 - x 1 * x 2) ^ 2 + (x 1 ^ 2 - x 2 ^ 2 + 2 * x 1 *
      x 2 + 2 * U ![0, 1, 1, 1] * x 0 * x 1 - 2 * U ![0, 2, 2, 2] * x 0 * x 2) ^ 2 + (x 0 * x 2 +
      U ![0, 2, 2, 2] * x 1 * x 2 - x 0 * x 1) ^ 2 + (x 1 * x 2 - U ![0, 2, 2, 2] * x 0 * x 1) ^ 2 +
      (x 0 * x 2 - U ![0, 2, 2, 2] * x 1 * x 2) ^ 2 by
    rw [homogForm_three_eq, homogForm_inHatSetE_eval hU, h01, h02, h12, h21, hp0, hp1, hp2,
      (by linarith : U ![0, 0, 1, 2] = -1), hm1, hm2_eq, hb2_eq]
    rcases sq_eq_one_iff.mp hb1_2 with b | b <;> simp only [b] <;> ring1]
  refine lt_of_le_of_ne (by positivity) fun heq ↦ hx ?_
  obtain ⟨s1, s2, s3, s4, s5⟩ := sq_sum5_zero heq.symm
  have hx01 : x 0 * x 1 = 0 := by
    linear_combination s3 - s5 - 2 * U ![0, 2, 2, 2] * s4 - 2 * x 0 * x 1 * hb2_2
  have hx12 : x 1 * x 2 = 0 := by linear_combination s4 + U ![0, 2, 2, 2] * hx01
  have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by linear_combination s1 + hx12)
  exact vec3_eq_zero_of_x0 hx0 hx12 (by linear_combination s2 - 2 * hx12 -
    (2 * U ![0, 1, 1, 1] * x 1 - 2 * U ![0, 2, 2, 2] * x 2) * hx0)
private lemma suff_f1 {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U)
    (h12 : U ![1, 1, 1, 2] * U ![1, 2, 2, 2] = -1) (h10 : U ![0, 1, 1, 1] = 0)
    (h02 : U ![0, 0, 0, 2] = 0) (hm0 : U ![0, 0, 1, 2] = 0) (hm1 : U ![0, 1, 1, 2] = 0)
    (hf : U ![0, 2, 2, 2] * U ![1, 2, 2, 2] * U ![0, 1, 2, 2] = 1) (hp0 : U ![0, 0, 1, 1] = 1)
    (hp1 : U ![1, 1, 2, 2] = 1) (hp2 : U ![0, 0, 2, 2] = 1) : U.IsPosDef := by
  obtain ⟨hs1, hs2_sq, hs2⟩ := edge_neg_one hU h12
  have hb02 : U ![0, 2, 2, 2] ^ 2 = 1 := hU.inSetE.sq_eq_one_of_ne_zero fun e ↦ by simp [e] at hf
  have hm2 : U ![0, 1, 2, 2] ^ 2 = 1 := hU.inSetE.sq_eq_one_of_ne_zero fun e ↦ by simp [e] at hf
  have hm2_eq : U ![0, 1, 2, 2] = U ![0, 2, 2, 2] * U ![1, 2, 2, 2] := by
    linear_combination U ![0, 2, 2, 2] * U ![1, 2, 2, 2] * hf -
      U ![0, 1, 2, 2] * (U ![1, 2, 2, 2] ^ 2 * hb02 + hs2_sq)
  have hc0 : 0 ≤ 1 - U ![0, 0, 0, 1] ^ 2 := by
    rcases hU.entry_mem ![0, 0, 0, 1] with a | a | a <;> norm_num [a]
  intro x hx; rw [show U.homogForm x = (x 0 ^ 2 + 2 * U ![0, 0, 0, 1] * x 0 * x 1) ^ 2 + 4 *
      (1 - U ![0, 0, 0, 1] ^ 2) * x 0 ^ 2 * x 1 ^ 2 + (U ![1, 1, 1, 2] * x 1 ^ 2 +
      U ![1, 2, 2, 2] * x 2 ^ 2 + 2 * x 1 * x 2 + 2 * U ![1, 2, 2, 2] * U ![0, 2, 2, 2] * x 0 *
      x 2) ^ 2 + (2 * (x 0 * x 2 + U ![0, 1, 2, 2] * x 1 * x 2) ^ 2 + 2 * (x 0 * x 1 +
      U ![0, 2, 2, 2] * x 1 * x 2) ^ 2) by
    rw [homogForm_three_eq, homogForm_inHatSetE_eval hU, h10, h02, hm0, hm1, hp0, hp1, hp2, hm2_eq,
      hs2]; rcases sq_eq_one_iff.mp hs1 with h | h <;> rcases sq_eq_one_iff.mp hb02 with g | g <;>
      simp only [h, g] <;> ring1]
  refine lt_of_le_of_ne (by positivity) fun heq ↦ hx ?_
  obtain ⟨z1, _, z3, z4⟩ := zero_of_add4 (sq_nonneg _) (by positivity) (sq_nonneg _) (by positivity)
    heq.symm
  have s1 := sq_eq_zero_iff.mp z1; have s2 := sq_eq_zero_iff.mp z3
  have hsq3 := sq_nonneg (x 0 * x 2 + U ![0, 1, 2, 2] * x 1 * x 2)
  have hsq4 := sq_nonneg (x 0 * x 1 + U ![0, 2, 2, 2] * x 1 * x 2)
  have s3 : x 0 * x 2 + U ![0, 1, 2, 2] * x 1 * x 2 = 0 := sq_eq_zero_iff.mp (by linarith)
  have s4 : x 0 * x 1 + U ![0, 2, 2, 2] * x 1 * x 2 = 0 := sq_eq_zero_iff.mp (by linarith)
  by_cases hx0 : x 0 = 0
  · obtain ⟨hx1, hx2⟩ := sq_sub_sq_and_mul_zero (a := x 1) (b := x 2) hs1 hs2
      (sq_eq_zero_iff.mpr (by
        linear_combination s2 - 2 * U ![1, 2, 2, 2] * U ![0, 2, 2, 2] * x 2 * hx0))
      (by
        linear_combination x 1 * x 2 * (U ![0, 2, 2, 2] * (s4 - x 1 * hx0) - x 1 * x 2 * hb02))
    exact vec3_eq_zero_of_coords hx0 hx1 hx2
  · exfalso; have ha01 : U ![0, 0, 0, 1] ^ 2 = 1 := hU.inSetE.sq_eq_one_of_ne_zero fun e ↦
      hx0 (sq_eq_zero_iff.mp (by rw [e] at s1; simpa using s1))
    have h01' := (mul_eq_zero.mp (by linear_combination s1 :
      x 0 * (x 0 + 2 * U ![0, 0, 0, 1] * x 1) = 0)).resolve_left hx0
    have hx1 : x 1 ≠ 0 := fun e ↦ hx0 (by linear_combination h01' - 2 * U ![0, 0, 0, 1] * e)
    have h02' := (mul_eq_zero.mp (by linear_combination s4 :
      x 1 * (x 0 + U ![0, 2, 2, 2] * x 2) = 0)).resolve_left hx1
    have hm' := (mul_eq_zero.mp (by linear_combination s3 : x 2 * (x 0 + U ![0, 1, 2, 2] * x 1) =
      0)).resolve_left fun e ↦ hx0 (by linear_combination h02' - U ![0, 2, 2, 2] * e)
    have h3 : (3 : ℝ) * x 1 = 0 := by
      linear_combination (2 * U ![0, 0, 0, 1] + U ![0, 1, 2, 2]) * (h01' - hm') -
        4 * x 1 * ha01 + x 1 * hm2
    exact hx1 (by linarith)
private lemma suff_f2 {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U)
    (h12 : U ![1, 1, 1, 2] * U ![1, 2, 2, 2] = -1) (h10 : U ![0, 1, 1, 1] = 0)
    (h02 : U ![0, 0, 0, 2] = 0) (hm0 : U ![0, 0, 1, 2] = 0) (hp0 : U ![0, 0, 1, 1] = 1)
    (hp1 : U ![1, 1, 2, 2] = 1) (hp2 : U ![0, 0, 2, 2] = 1) (hf1 : U ![0, 2, 2, 2] *
      U ![1, 2, 2, 2] * U ![0, 1, 2, 2] = 1) (hf2 : U ![0, 0, 0, 1] * U ![0, 2, 2, 2] *
      U ![1, 1, 1, 2] = 1) (hm1p : -(U ![0, 1, 1, 2] * U ![0, 2, 2, 2]) = 1)
    (hm2p : -(U ![0, 1, 2, 2] * U ![0, 0, 0, 1]) = 1) : U.IsPosDef := by
  obtain ⟨hs1, _, hs2⟩ := edge_neg_one hU h12
  have ha1 : U ![0, 0, 0, 1] ^ 2 = 1 := hU.inSetE.sq_eq_one_of_ne_zero fun e ↦ by simp [e] at hf2
  have hb02_2 : U ![0, 2, 2, 2] ^ 2 = 1 := hU.inSetE.sq_eq_one_of_ne_zero fun e ↦ by simp [e] at hf1
  have hm1' : U ![0, 1, 1, 2] * U ![0, 0, 0, 1] * U ![1, 1, 1, 2] = -1 := by
    linear_combination U ![0, 1, 1, 2] * U ![0, 2, 2, 2] * hf2 - hm1p -
      U ![0, 1, 1, 2] * U ![0, 0, 0, 1] * U ![1, 1, 1, 2] * hb02_2
  exact suff_sos hU ha1 (one_pow 2) hs1 (by norm_num : (0 : ℝ) < 1 / 32) 1 0 1 (-1) 0 1 0 (-1) (-1)
    (by linear_combination ha1) (by rw [h10]; ring) (by linear_combination hs1)
    (by rw [hs2]; linear_combination -hs1) (by rw [h02]; ring) (by linear_combination hf2)
    (by rw [hm0]; ring) hm1' (by linear_combination -hm2p) hp0 hp1 hp2
    (fun x₀ x₁ x₂ ↦ 31 / 32 * (x₀ ^ 2 + 64 / 31 * x₀ * x₁ - 112 / 93 * x₁ * x₂) ^ 2 + 31 / 32 *
      (x₁ ^ 2 - 80 / 93 * x₂ ^ 2 - 208 / 93 * x₀ * x₂ + 64 / 31 * x₁ * x₂) ^ 2 + 2249 / 8928 *
      (x₂ ^ 2 + 1216 / 2249 * x₀ * x₂ - 192 / 173 * x₁ * x₂) ^ 2 + 58 / 31 * (x₀ * x₁ + 217 / 348 *
      x₀ * x₂ - 265 / 348 * x₁ * x₂) ^ 2 + 1657609 / 4695912 * (x₀ * x₂ - 2288377 / 1657609 *
      x₁ * x₂) ^ 2 + 964759 / 14918481 * (x₁ * x₂) ^ 2)
    (fun _ _ _ ↦ by positivity) (fun _ _ _ ↦ by ring1)

private def Cond314At (T : CubicTensor 4 3 ℝ) (i j k : Fin 3) : Prop :=
  (T ![i, i, i, j] = 0 ∧ T ![i, j, j, j] = 0 ∧ T ![i, i, i, k] = 0 ∧ T ![i, k, k, k] = 0 ∧
    ((T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧ T ![j, j, k, k] = 1 ∧
      (T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1) ∧ (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1))
    ∨ ((T ![i, i, j, k] = -1 ∨ T ![i, i, j, k] = 1) ∧ T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
      T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1))) ∨
  ((T ![i, i, i, j] = -1 ∨ T ![i, i, i, j] = 1) ∧ T ![i, j, j, j] = 0 ∧ T ![i, k, k, k] = 0 ∧
    T ![i, i, i, k] = 0 ∧ ((T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
      T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1 ∧ (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1))
    ∨ (T ![i, j, k, k] = 0 ∧ T ![i, i, j, k] * T ![j, k, k, k] = 1 ∧ T ![i, j, j, k] *
      T ![i, i, i, j] * T ![j, k, k, k] = 1 ∧ T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧
      T ![0, 0, 2, 2] = 1))) ∨
  ((T ![i, j, j, j] = -1 ∨ T ![i, j, j, j] = 1) ∧ T ![i, i, i, j] = 0 ∧ T ![i, k, k, k] = 0 ∧
    T ![i, i, i, k] = 0 ∧ T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1 ∧
    ((T ![i, i, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧ T ![i, j, j, j] * T ![j, j, j, k] *
      T ![i, j, j, k] = 1) ∨ (T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
      T ![i, i, j, k] * T ![j, k, k, k] = 1))) ∨
  (T ![i, j, j, j] = 0 ∧ T ![i, k, k, k] = 0 ∧ T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
    T ![i, i, j, k] * T ![i, i, i, j] * T ![i, i, i, k] = 1 ∧ T ![0, 0, 1, 1] = 1 ∧
    T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨
  (T ![i, i, i, j] = 0 ∧ T ![i, i, i, k] = 0 ∧ T ![j, j, j, k] = 1 ∧ T ![0, 0, 1, 1] = 1 ∧
    T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1 ∧ ((T ![i, j, j, j] * T ![i, k, k, k] = 1 ∧
      -T ![i, i, j, k] = 1 ∧ -(T ![i, j, k, k] * T ![i, j, j, j]) = 1 ∧ T ![i, j, j, k] = 0) ∨
     (T ![i, j, j, j] * T ![i, k, k, k] = -1 ∧ -T ![i, i, j, k] = -1 ∧ -(T ![i, j, j, k] *
      T ![i, j, j, j]) = -1 ∧ T ![i, j, k, k] = 0))) ∨
  (T ![i, j, j, j] = 0 ∧ T ![i, i, i, k] = 0 ∧ T ![i, i, j, k] = 0 ∧ T ![i, k, k, k] *
    T ![j, k, k, k] * T ![i, j, k, k] = 1 ∧ T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧
    T ![0, 0, 2, 2] = 1 ∧ (T ![i, j, j, k] = 0 ∨ (T ![i, i, i, j] * T ![i, k, k, k] *
      T ![j, j, j, k] = 1 ∧ -(T ![i, j, j, k] * T ![i, k, k, k]) = 1 ∧ -(T ![i, j, k, k] *
      T ![i, i, i, j]) = 1)))

private lemma cond314_iff {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    Cond314At (T.reindex (permFin3 i j k hij hjk hik)) 0 1 2 ↔ Cond314At T i j k := by
  have r4 := reindex_four_apply T (permFin3 i j k hij hjk hik)
  dsimp only [Cond314At]; simp only [r4, permFin3_zero, permFin3_one, permFin3_two]
  refine or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ ?_)))) <;>
    (iterate 3 refine and_congr_right fun _ ↦ ?_) <;>
    first
    | exact and_congr_right fun _ ↦ or_congr (offDiag_zero_iff_and hT hij hjk hik _)
        (and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
          pairDiag_one_iff_reindex hT hij hjk hik)
    | exact and_congr_right fun _ ↦ pairDiag_one_iff_and hT hij hjk hik _
    | exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
        pairDiag_one_iff_reindex hT hij hjk hik
    | exact pairDiag_one_iff_and hT hij hjk hik _

private lemma suff_norm {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U)
    (h12 : U ![1, 1, 1, 2] * U ![1, 2, 2, 2] = -1) (hc : Cond314At U 0 1 2) : U.IsPosDef := by
  obtain ⟨hs1, _, hs2⟩ := edge_neg_one hU h12
  rcases hc with ⟨h01, h10, h02, h20, ⟨hm0, hm1, hm2, hp1, hp0, hp2⟩ | ⟨hm0, hm1, hm2, hp0, hp1,
      hp2⟩⟩ | ⟨h01, h10, h20, h02, ⟨hm0, hm1, hm2, hp0, hp1, hp2⟩ | ⟨hm2, hm0p, hm1p, hp0, hp1,
      hp2⟩⟩ | ⟨h10, h01, h20, h02, hp0, hp1, hp2, ⟨hm0, hm2, hm1p⟩ | ⟨hm1, hm2, hm0p⟩⟩ |
    ⟨h10, h20, hm1, hm2, hm0p, hp0, hp1, hp2⟩ | ⟨h01, h02, hs1', hp0, hp1, hp2,
    ⟨hb, hm0, hm2, hm1⟩ | ⟨hb, hm0, hm1, hm2⟩⟩ | ⟨h10, h02, hm0, hf1, hp0, hp1, hp2,
    hm1 | ⟨hf2, hm1p, hm2p⟩⟩
  · have : 0 ≤ U ![0, 0, 1, 1] := by rcases hp0 with h | h <;> linarith
    have : 0 ≤ U ![0, 0, 2, 2] := by rcases hp2 with h | h <;> linarith
    exact isPosDef_of_block12 hU h12 (fun x ↦ x 0 ^ 4) (fun x ↦ 6 * U ![0, 0, 1, 1] * x 0 ^ 2 *
      x 1 ^ 2 + 6 * U ![0, 0, 2, 2] * x 0 ^ 2 * x 2 ^ 2) (fun _ ↦ by positivity) (fun _ ↦ by
      positivity) (fun _ _ _ h ↦ (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp h) fun x ↦ by
      rw [homogForm_three_eq, homogForm_inHatSetE_eval hU, h01, h10, h02, h20, hm0, hm1, hm2, hp1,
        hs2]; linear_combination -(x 1 ^ 2 - x 2 ^ 2) ^ 2 * hs1
  · have hm0_2 : U ![0, 0, 1, 2] ^ 2 = 1 := by rcases hm0 with m | m <;> norm_num [m]
    exact isPosDef_of_block12 hU h12 (fun x ↦ x 0 ^ 4) (fun x ↦ 6 * (x 0 * x 1 + U ![0, 0, 1, 2] *
      x 0 * x 2) ^ 2) (fun _ ↦ by positivity) (fun _ ↦ by positivity) (fun _ _ _ h ↦
      (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp h) fun x ↦ by
      rw [homogForm_three_eq, homogForm_inHatSetE_eval hU, h01, h10, h02, h20, hm1, hm2, hp0, hp1,
        hp2, hs2]; linear_combination -6 * x 0 ^ 2 * x 2 ^ 2 * hm0_2 - (x 1 ^ 2 - x 2 ^ 2) ^ 2 * hs1
  · have : 0 ≤ U ![0, 0, 2, 2] := by rcases hp2 with h | h <;> linarith
    have ha1_2 : U ![0, 0, 0, 1] ^ 2 = 1 := by rcases h01 with a | a <;> norm_num [a]
    exact isPosDef_of_block12 hU h12 (fun x ↦ (x 0 ^ 2 + 2 * U ![0, 0, 0, 1] * x 0 * x 1) ^ 2)
      (fun x ↦ 2 * x 0 ^ 2 * x 1 ^ 2 + 6 * U ![0, 0, 2, 2] * x 0 ^ 2 * x 2 ^ 2) (fun _ ↦
      sq_nonneg _) (fun _ ↦ by positivity) (fun x hx1 _ h ↦ by
        simp only [hx1, mul_zero, add_zero] at h; exact sq_eq_zero_iff.mp (sq_eq_zero_iff.mp h))
      fun x ↦ by rw [homogForm_three_eq, homogForm_inHatSetE_eval hU, h10, h20, h02, hm0, hm1, hm2,
        hp0, hp1, hs2]; linear_combination -4 * x 0 ^ 2 * x 1 ^ 2 * ha1_2 -
        (x 1 ^ 2 - x 2 ^ 2) ^ 2 * hs1
  · exact suff_b2 hU h12 h01 h10 h20 h02 hm2 hm0p hm1p hp0 hp1 hp2
  · exact suff_c1 hU h12 h10 h01 h20 h02 hp0 hp1 hp2 hm0 hm2 hm1p
  · exact suff_c2 hU h12 h10 h01 h20 h02 hp0 hp1 hp2 hm1 hm2 hm0p
  · have ha1 : U ![0, 0, 0, 1] ^ 2 = 1 := hU.inSetE.sq_eq_one_of_ne_zero fun e ↦ by simp [e] at hm0p
    have ha2 : U ![0, 0, 0, 2] ^ 2 = 1 := hU.inSetE.sq_eq_one_of_ne_zero fun e ↦ by simp [e] at hm0p
    have hm0 : U ![0, 0, 1, 2] = U ![0, 0, 0, 1] * U ![0, 0, 0, 2] := by
      linear_combination U ![0, 0, 0, 1] * U ![0, 0, 0, 2] * hm0p -
        U ![0, 0, 1, 2] * (U ![0, 0, 0, 2] ^ 2 * ha1 + ha2)
    exact isPosDef_of_block12 hU h12 (fun x ↦ (x 0 ^ 2 + 2 * U ![0, 0, 0, 1] * x 0 * x 1 +
      2 * U ![0, 0, 0, 2] * x 0 * x 2) ^ 2) (fun x ↦ 2 * (x 0 * x 1 + U ![0, 0, 1, 2] * x 0 *
      x 2) ^ 2) (fun _ ↦ sq_nonneg _) (fun _ ↦ by positivity) (fun x hx1 hx2 h ↦ by
      simp only [hx1, hx2, mul_zero, add_zero] at h; exact sq_eq_zero_iff.mp (sq_eq_zero_iff.mp h))
      fun x ↦ by rw [homogForm_three_eq, homogForm_inHatSetE_eval hU, h10, h20, hm1, hm2, hp0, hp1,
        hp2, hm0, hs2]; linear_combination (-4 * x 0 ^ 2 * x 1 ^ 2 - 2 * U ![0, 0, 0, 2] ^ 2 *
        x 0 ^ 2 * x 2 ^ 2) * ha1 - 6 * x 0 ^ 2 * x 2 ^ 2 * ha2 - (x 1 ^ 2 - x 2 ^ 2) ^ 2 * hs1
  · exact suff_e1 hU h01 h02 hs1' (by simpa [hs1'] using h12) hp0 hp1 hp2 hb hm0 hm2 hm1
  · have hb1_2 : U ![0, 1, 1, 1] ^ 2 = 1 := hU.inSetE.sq_eq_one_of_ne_zero fun e ↦ by simp [e] at hb
    have h21 : U ![1, 2, 2, 2] = -1 := by simpa [hs1'] using h12
    have hsv := isSignVec_vec3 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
    let σ := Equiv.swap (1 : Fin 3) 2; let s : Fin 3 → ℝ := ![1, 1, -1]
    have rW (a b c d : Fin 3) : ((U.reindex σ).signFlip s) ![a, b, c, d] = U ![σ a, σ b, σ c,
      σ d] * (s a * s b * s c * s d) := by rw [signFlip_four_apply, reindex_four_apply]
    have σ0 : σ 0 = 0 := rfl; have σ1 : σ 1 = 2 := rfl; have σ2 : σ 2 = 1 := rfl
    have s0 : s 0 = 1 := rfl; have s1 : s 1 = 1 := rfl; have s2 : s 2 = -1 := rfl
    refine isPosDef_of_signFlip_reindex σ hsv (suff_e1 (hU.reindex_signFlip σ hsv)
      (by rw [rW, σ0, σ1, s0, s1]; norm_num [h02]) (by rw [rW, σ0, σ2, s0, s2]; norm_num [h01])
      (by rw [rW, σ1, σ2, s1, s2, ← symm_ijjj hU.isSymmetric 1 2]; norm_num [h21])
      (by rw [rW, σ1, σ2, s1, s2, symm_ijjj hU.isSymmetric 2 1]; norm_num [hs1'])
      (by rw [rW, σ0, σ1, s0, s1]; norm_num [hp2])
      (by rw [rW, σ1, σ2, s1, s2, symm_iijj hU.isSymmetric 1 2]; norm_num [hp1])
      (by rw [rW, σ0, σ2, s0, s2]; norm_num [hp0])
      (by rw [rW, rW, σ0, σ1, σ2, s0, s1, s2]; norm_num; linarith)
      (by rw [rW, σ0, σ1, σ2, s0, s1, s2, symm_iijk hU.isSymmetric 0 1 2]; norm_num; linarith)
      (by rw [rW, rW, σ0, σ1, σ2, s0, s1, s2, symm_ikjj hU.isSymmetric 0 1 2]; norm_num;
          linear_combination (U ![0, 1, 1, 1] * U ![0, 2, 2, 2]) * hm1 - hb + U ![0, 1, 1, 2] *
            U ![0, 2, 2, 2] * hb1_2)
      (by rw [rW, σ0, σ1, σ2, s0, s1, s2, ← symm_ikjj hU.isSymmetric 0 2 1]; norm_num [hm2]))
  · exact suff_f1 hU h12 h10 h02 hm0 hm1 hf1 hp0 hp1 hp2
  · exact suff_f2 hU h12 h10 h02 hm0 hp0 hp1 hp2 hf1 hf2 hm1p hm2p

private def form12Z (t01 t10 t12 t21 t02 t20 p0 p1 p2 p q r x₀ x₁ x₂ : ℤ) : ℤ :=
  x₀ ^ 4 + x₁ ^ 4 + x₂ ^ 4 + 4 * t01 * x₀ ^ 3 * x₁ + 4 * t02 * x₀ ^ 3 * x₂ + 4 * t10 * x₀ *
    x₁ ^ 3 + 4 * t12 * x₁ ^ 3 * x₂ + 4 * t20 * x₀ * x₂ ^ 3 + 4 * t21 * x₁ * x₂ ^ 3 + 6 * p0 *
    x₀ ^ 2 * x₁ ^ 2 + 6 * p2 * x₀ ^ 2 * x₂ ^ 2 + 6 * p1 * x₁ ^ 2 * x₂ ^ 2 + 12 * p * x₀ ^ 2 *
    x₁ * x₂ + 12 * q * x₀ * x₁ ^ 2 * x₂ + 12 * r * x₀ * x₁ * x₂ ^ 2
private def checkExceptZ (t01 t10 t12 t21 t02 t20 : ℤ) (p0s p2s : List ℤ)
    (ok : ℤ → ℤ → ℤ → ℤ → ℤ → Bool) (xs : List (ℤ × ℤ × ℤ)) : Bool :=
  p0s.all fun p0 ↦ p2s.all fun p2 ↦ ([-1, 0, 1] : List ℤ).all fun p ↦
    ([-1, 0, 1] : List ℤ).all fun q ↦ ([-1, 0, 1] : List ℤ).all fun r ↦ ok p0 p2 p q r ||
      xs.any fun y ↦ decide (form12Z t01 t10 t12 t21 t02 t20 p0 1 p2 p q r y.1 y.2.1 y.2.2 < 0)
private lemma mem_signList {x : ℝ} (hx : x = -1 ∨ x = 0 ∨ x = 1) :
    ∃ z ∈ ([-1, 0, 1] : List ℤ), x = z := by
  rcases hx with rfl | rfl | rfl <;> [exact ⟨-1, by simp⟩; exact ⟨0, by simp⟩; exact ⟨1, by simp⟩]
private lemma mem_zeroOneList {x : ℝ} (hx : x = 0 ∨ x = 1) : ∃ z ∈ ([0, 1] : List ℤ), x = z := by
  rcases hx with rfl | rfl <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩]
private lemma ok_of_signFlip_Z {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U) (hpd : U.IsPosDef)
    {s₀ s₁ s₂ : ℝ} (hs0 : s₀ ^ 2 = 1) (hs1 : s₁ ^ 2 = 1) (hs2 : s₂ ^ 2 = 1)
    (t01 t10 t12 t21 t02 t20 : ℤ) (p0s p2s : List ℤ) (ok : ℤ → ℤ → ℤ → ℤ → ℤ → Bool)
    (xs : List (ℤ × ℤ × ℤ)) (h01 : U ![0, 0, 0, 1] * s₀ * s₁ = t01)
    (h10 : U ![0, 1, 1, 1] * s₀ * s₁ = t10) (h12 : U ![1, 1, 1, 2] * s₁ * s₂ = t12)
    (h21 : U ![1, 2, 2, 2] * s₁ * s₂ = t21) (h02 : U ![0, 0, 0, 2] * s₀ * s₂ = t02)
    (h20 : U ![0, 2, 2, 2] * s₀ * s₂ = t20) (hp0 : ∃ p0 ∈ p0s, U ![0, 0, 1, 1] = p0)
    (hp1 : U ![1, 1, 2, 2] = 1) (hp2 : ∃ p2 ∈ p2s, U ![0, 0, 2, 2] = p2)
    (hchk : checkExceptZ t01 t10 t12 t21 t02 t20 p0s p2s ok xs = true) : ∃ p0 ∈ p0s, ∃ p2 ∈ p2s,
    ∃ p q r : ℤ, U ![0, 0, 1, 1] = p0 ∧ U ![0, 0, 2, 2] = p2 ∧ U ![0, 0, 1, 2] * s₁ * s₂ = p ∧
      U ![0, 1, 1, 2] * s₀ * s₂ = q ∧ U ![0, 1, 2, 2] * s₀ * s₁ = r ∧ ok p0 p2 p q r = true := by
  obtain ⟨hW, hWpd⟩ := signFlip_inHat_pd hU hpd hs0 hs1 hs2
  obtain ⟨⟨w01, w10⟩, ⟨w02, w20⟩, ⟨w12, w21⟩, ⟨wp0, wp1, wp2⟩, ⟨wm0, wm1, wm2⟩⟩ :=
    signFlip_entries (U := U) hs0 hs1 hs2
  obtain ⟨p0, hp0m, e0⟩ := hp0; obtain ⟨p2, hp2m, e2⟩ := hp2
  obtain ⟨p, hpm, ep⟩ := mem_signList (hW.entry_mem ![0, 0, 1, 2])
  obtain ⟨q, hqm, eq⟩ := mem_signList (hW.entry_mem ![0, 1, 1, 2])
  obtain ⟨r, hrm, er⟩ := mem_signList (hW.entry_mem ![0, 1, 2, 2])
  rcases Bool.or_eq_true _ _ |>.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp hchk p0 hp0m) p2 hp2m) p hpm) q hqm) r hrm) with
    hok | hany
  · exact ⟨p0, hp0m, p2, hp2m, p, q, r, e0, e2, wm0 ▸ ep, wm1 ▸ eq, wm2 ▸ er, hok⟩
  · obtain ⟨y, _, hy⟩ := List.any_eq_true.mp hany
    exfalso; refine not_isPosDef_of_homogForm_neg (x := ![y.1, y.2.1, y.2.2]) ?_ hWpd
    rw [homogForm_inHatSetE_eval hW, w01.trans h01, w10.trans h10, w12.trans h12, w21.trans h21,
      w02.trans h02, w20.trans h20, wp0.trans e0, wp1.trans hp1, wp2.trans e2, ep, eq, er]
    exact lt_of_eq_of_lt (by dsimp only [form12Z]; push_cast; ring)
      (Int.cast_lt_zero.mpr (of_decide_eq_true hy))
private lemma ok_unit_Z {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U) (hpd : U.IsPosDef)
    {s₀ s₁ s₂ : ℝ} (hs0 : s₀ ^ 2 = 1) (hs1 : s₁ ^ 2 = 1) (hs2 : s₂ ^ 2 = 1)
    (t01 t10 t12 t21 t02 t20 : ℤ) (ok : ℤ → ℤ → ℤ → Bool) (xs : List (ℤ × ℤ × ℤ))
    (h01 : U ![0, 0, 0, 1] * s₀ * s₁ = t01) (h10 : U ![0, 1, 1, 1] * s₀ * s₁ = t10)
    (h12 : U ![1, 1, 1, 2] * s₁ * s₂ = t12) (h21 : U ![1, 2, 2, 2] * s₁ * s₂ = t21)
    (h02 : U ![0, 0, 0, 2] * s₀ * s₂ = t02) (h20 : U ![0, 2, 2, 2] * s₀ * s₂ = t20)
    (hp0 : U ![0, 0, 1, 1] = 1) (hp1 : U ![1, 1, 2, 2] = 1) (hp2 : U ![0, 0, 2, 2] = 1)
    (hchk : checkExceptZ t01 t10 t12 t21 t02 t20 [1] [1] (fun _ _ ↦ ok) xs = true) :
    ∃ p q r : ℤ, U ![0, 0, 1, 2] * s₁ * s₂ = p ∧ U ![0, 1, 1, 2] * s₀ * s₂ = q ∧
      U ![0, 1, 2, 2] * s₀ * s₁ = r ∧ ok p q r = true := by
  obtain ⟨_, _, _, _, p, q, r, _, _, ep, eq, er, hok⟩ := ok_of_signFlip_Z hU hpd hs0 hs1 hs2 t01
    t10 t12 t21 t02 t20 [1] [1] (fun _ _ ↦ ok) xs h01 h10 h12 h21 h02 h20 ⟨1, by simp, by simp
      [hp0]⟩ hp1 ⟨1, by simp, by simp [hp2]⟩ hchk; exact ⟨p, q, r, ep, eq, er, hok⟩

/-! ### Necessity analysis (`nec_a`--`nec_f`, `nec_norm`) and main theorem `th3_14` -/

private lemma nec_a {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U) (hpd : U.IsPosDef)
    (h01 : U ![0, 0, 0, 1] = 0) (h10 : U ![0, 1, 1, 1] = 0) (h02 : U ![0, 0, 0, 2] = 0)
    (h20 : U ![0, 2, 2, 2] = 0) (h12 : U ![1, 1, 1, 2] * U ![1, 2, 2, 2] = -1) :
    Cond314At U 0 1 2 := by
  obtain ⟨hs1, _, hs2⟩ := edge_neg_one hU h12
  have hp1 := hp_of_prod hU hpd (by decide) h12 (by norm_num)
  obtain ⟨p0, hp0m, p2, hp2m, p, q, r, e0, e2, ep, eq, er, hok⟩ := ok_of_signFlip_Z hU hpd
    (one_pow 2) hs1 (one_pow 2) 0 0 1 (-1) 0 0 [0, 1] [0, 1] (fun p0 p2 p q r ↦ (p == 0 &&
      q == 0 && r == 0) || (p0 == 1 && p2 == 1 && (p == -1 || p == 1) && q == 0 && r == 0))
    [(1, 1, 3), (-1, 1, 3), (1, -1, 1), (1, 1, -1), (2, -2, 1), (4, -2, 3), (-3, 2, 1),
      (-3, 1, 2), (1, 3, -1), (-1, 1, 1), (1, -3, 1), (1, 1, 1)] (by simp [h01]) (by simp [h10])
    (by linear_combination hs1) (by rw [hs2]; linear_combination -hs1) (by simp [h02])
    (by simp [h20]) (mem_zeroOneList (eq3_zero_or_one hU hpd (by decide : (0 : Fin 3) ≠ 1))) hp1
    (mem_zeroOneList (eq3_zero_or_one hU hpd (by decide : (0 : Fin 3) ≠ 2))) rfl
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨⟨⟨⟨rfl, rfl⟩, hpm⟩, rfl⟩, rfl⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp0m hp2m
    exact Or.inl ⟨h01, h10, h02, h20, Or.inl ⟨eq_zero_of_mul_sq hs1 (by simpa using ep),
      by simpa using eq, eq_zero_of_mul_sq hs1 (by simpa using er), hp1,
      by rcases hp0m with rfl | rfl <;> [left; right] <;> simpa using e0,
      by rcases hp2m with rfl | rfl <;> [left; right] <;> simpa using e2⟩⟩
  · exact Or.inl ⟨h01, h10, h02, h20, Or.inr ⟨hU.inSetE.eq_neg_one_or_one_of_ne_zero fun ez ↦ by
      rw [ez, zero_mul, zero_mul] at ep; rcases hpm with rfl | rfl <;> norm_num at ep, by simpa
      using eq, eq_zero_of_mul_sq hs1 (by simpa using er), by simpa using e0, hp1, by simpa using
      e2⟩⟩
private lemma nec_b {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U) (hpd : U.IsPosDef)
    (h01 : U ![0, 0, 0, 1] = -1 ∨ U ![0, 0, 0, 1] = 1) (h10 : U ![0, 1, 1, 1] = 0)
    (h20 : U ![0, 2, 2, 2] = 0) (h02 : U ![0, 0, 0, 2] = 0)
    (h12 : U ![1, 1, 1, 2] * U ![1, 2, 2, 2] = -1) : Cond314At U 0 1 2 := by
  obtain ⟨hs1, _, hs2⟩ := edge_neg_one hU h12
  have ha1 : U ![0, 0, 0, 1] ^ 2 = 1 := by rcases h01 with h | h <;> norm_num [h]
  have hp0 := hp_of_sq0 hU hpd (by decide) ha1
  have hp1 := hp_of_prod hU hpd (by decide) h12 (by norm_num)
  obtain ⟨_, _, p2, hp2m, p, q, r, _, e2, ep, eq, er, hok⟩ := ok_of_signFlip_Z hU hpd ha1
    (one_pow 2) hs1 1 0 1 (-1) 0 0 [1] [0, 1] (fun _ p2 p q r ↦ (p == 0 && q == 0 && r == 0) ||
      (p2 == 1 && p == -1 && q == -1 && r == 0)) [(-1, 1, 3), (1, -1, 1), (1, 1, 3), (1, 2, -1),
      (5, -2, 1), (-7, 3, 1), (-3, 1, 1), (3, 9, -4), (1, -3, 1), (6, -3, 1)]
    (by linear_combination ha1) (by simp [h10]) (by linear_combination hs1)
    (by rw [hs2]; linear_combination -hs1) (by simp [h02]) (by simp [h20])
    ⟨1, by simp, by simp [hp0]⟩ hp1 (mem_zeroOneList (eq3_zero_or_one hU hpd
      (by decide : (0 : Fin 3) ≠ 2))) rfl
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp2m
    exact Or.inr (Or.inl ⟨h01, h10, h20, h02, Or.inl ⟨eq_zero_of_mul_sq hs1 (by simpa using ep),
      eq_zero_of_mul2_sq ha1 hs1 (by simpa using eq), eq_zero_of_mul_sq ha1 (by simpa using er),
      hp0, hp1, by rcases hp2m with rfl | rfl <;> [left; right] <;> simpa using e2⟩⟩)
  · exact Or.inr (Or.inl ⟨h01, h10, h20, h02, Or.inr ⟨eq_zero_of_mul_sq ha1 (by simpa using er),
      by rw [hs2]; linear_combination -ep, by rw [hs2]; linear_combination -eq, hp0, hp1,
      by simpa using e2⟩⟩)
private lemma nec_c {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U) (hpd : U.IsPosDef)
    (h10 : U ![0, 1, 1, 1] = -1 ∨ U ![0, 1, 1, 1] = 1) (h01 : U ![0, 0, 0, 1] = 0)
    (h20 : U ![0, 2, 2, 2] = 0) (h02 : U ![0, 0, 0, 2] = 0)
    (h12 : U ![1, 1, 1, 2] * U ![1, 2, 2, 2] = -1) : Cond314At U 0 1 2 := by
  obtain ⟨hs1, _, hs2⟩ := edge_neg_one hU h12
  have hb1 : U ![0, 1, 1, 1] ^ 2 = 1 := by rcases h10 with h | h <;> norm_num [h]
  have hp0 := hp_of_sq1 hU hpd (by decide) hb1
  have hp1 := hp_of_prod hU hpd (by decide) h12 (by norm_num)
  obtain ⟨_, _, _, _, p, q, r, _, e2, ep, eq, er, hok⟩ := ok_of_signFlip_Z hU hpd hb1 (one_pow 2)
    hs1 0 1 1 (-1) 0 0 [1] [0, 1] (fun _ p2 p q r ↦ p2 == 1 && r == 0 && ((p == 0 && q == 1) ||
      (p == -1 && q == 0))) [(2, -8, 1), (1, 1, 3), (-3, 1, 2), (-3, 1, 3), (-1, 1, 3),
      (-3, 2, 5), (4, 4, -3), (-1, 1, 1), (3, 5, -4)] (by simp [h01]) (by linear_combination hb1)
    (by linear_combination hs1) (by rw [hs2]; linear_combination -hs1) (by simp [h02])
    (by simp [h20]) ⟨1, by simp, by simp [hp0]⟩ hp1 (mem_zeroOneList (eq3_zero_or_one hU hpd
      (by decide : (0 : Fin 3) ≠ 2))) rfl
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact Or.inr (Or.inr (Or.inl ⟨h10, h01, h20, h02, hp0, hp1, by simpa using e2, Or.inl ⟨
      eq_zero_of_mul_sq hs1 (by simpa using ep), eq_zero_of_mul_sq hb1 (by simpa using er),
      by linear_combination eq⟩⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨h10, h01, h20, h02, hp0, hp1, by simpa using e2, Or.inr ⟨
      eq_zero_of_mul2_sq hb1 hs1 (by simpa using eq), eq_zero_of_mul_sq hb1 (by simpa using er),
      by rw [hs2]; linear_combination -ep⟩⟩))
private lemma nec_d {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U) (hpd : U.IsPosDef)
    (h01 : U ![0, 0, 0, 1] = -1 ∨ U ![0, 0, 0, 1] = 1) (h10 : U ![0, 1, 1, 1] = 0)
    (h02 : U ![0, 0, 0, 2] = -1 ∨ U ![0, 0, 0, 2] = 1) (h20 : U ![0, 2, 2, 2] = 0)
    (h12 : U ![1, 1, 1, 2] * U ![1, 2, 2, 2] = -1) : Cond314At U 0 1 2 := by
  obtain ⟨hs1, _, hs2⟩ := edge_neg_one hU h12
  have ha1 : U ![0, 0, 0, 1] ^ 2 = 1 := by rcases h01 with h | h <;> norm_num [h]
  have ha2 : U ![0, 0, 0, 2] ^ 2 = 1 := by rcases h02 with h | h <;> norm_num [h]
  have hp0 := hp_of_sq0 hU hpd (by decide) ha1; have hp2 := hp_of_sq0 hU hpd (by decide) ha2
  have hp1 := hp_of_prod hU hpd (by decide) h12 (by norm_num)
  have step (t12 t21 : ℤ) (xs : List (ℤ × ℤ × ℤ))
      (hp : U ![1, 1, 1, 2] * U ![0, 0, 0, 1] * U ![0, 0, 0, 2] = t12) (ht : (t21 : ℝ) = -t12)
      (hc : checkExceptZ 1 0 t12 t21 1 0 [1] [1] (fun _ _ p q r ↦ p == 1 && q == 0 && r == 0)
        xs = true) : Cond314At U 0 1 2 := by
    obtain ⟨_, q, _, ep, eq, er, hok⟩ := ok_unit_Z hU hpd (one_pow 2) ha1 ha2 1 0 t12 t21 1 0
      (fun p q r ↦ p == 1 && q == 0 && r == 0) xs (by linear_combination ha1) (by simp [h10])
      (by linear_combination hp) (by rw [ht, hs2]; linear_combination -hp)
      (by linear_combination ha2) (by simp [h20]) hp0 hp1 hp2 hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hok; rcases hok with ⟨⟨rfl, rfl⟩, rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h10, h20, eq_zero_of_mul_sq ha2 (by simpa using eq),
      eq_zero_of_mul_sq ha1 (by simpa using er), by simpa using ep, hp0, hp1, hp2⟩)))
  rcases (by rcases sq_eq_one_iff.mp hs1 with a | a <;> rcases h01 with b | b <;> rcases h02 with
      c | c <;> norm_num [a, b, c] : U ![1, 1, 1, 2] * U ![0, 0, 0, 1] * U ![0, 0, 0, 2] = 1 ∨
      U ![1, 1, 1, 2] * U ![0, 0, 0, 1] * U ![0, 0, 0, 2] = -1) with hp | hp
  · exact step 1 (-1) [(-6, 1, 2), (-4, 1, 1), (1, 1, 3), (1, -1, 1), (1, 1, -1), (-1, 1, 3),
      (1, 2, 4)] (by simpa using hp) (by norm_num) rfl
  · exact step (-1) 1 [(-6, 2, 1), (-4, 1, 1), (1, 3, 1), (1, 1, -1), (1, -1, 1), (-1, 3, 1),
      (1, 4, 2)] (by simpa using hp) (by norm_num) rfl
private lemma nec_e {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U) (hpd : U.IsPosDef)
    (h01 : U ![0, 0, 0, 1] = 0) (h02 : U ![0, 0, 0, 2] = 0) (hs1 : U ![1, 1, 1, 2] = 1)
    (hs2 : U ![1, 2, 2, 2] = -1) (h10 : U ![0, 1, 1, 1] = -1 ∨ U ![0, 1, 1, 1] = 1)
    (h20 : U ![0, 2, 2, 2] = -1 ∨ U ![0, 2, 2, 2] = 1) : Cond314At U 0 1 2 := by
  have hb1 : U ![0, 1, 1, 1] ^ 2 = 1 := by rcases h10 with h | h <;> norm_num [h]
  have hb2 : U ![0, 2, 2, 2] ^ 2 = 1 := by rcases h20 with h | h <;> norm_num [h]
  have hp0 := hp_of_sq1 hU hpd (by decide) hb1; have hp2 := hp_of_sq1 hU hpd (by decide) hb2
  have hp1 := eq3_one_of_ne_zero hU hpd (by decide : (1 : Fin 3) ≠ 2) (Or.inl (by simp [hs1]))
  have step (t20 : ℤ) (ok : ℤ → ℤ → ℤ → Bool) (xs : List (ℤ × ℤ × ℤ))
      (h20e : U ![0, 2, 2, 2] * U ![0, 1, 1, 1] * 1 = t20)
      (hc : checkExceptZ 0 1 1 (-1) 0 t20 [1] [1] (fun _ _ ↦ ok) xs = true) :=
    ok_unit_Z hU hpd hb1 (one_pow 2) (one_pow 2) 0 1 1 (-1) 0 t20 ok xs (by simp [h01])
      (by linear_combination hb1) (by simp [hs1]) (by simp [hs2]) (by simp [h02]) h20e hp0 hp1
      hp2 hc
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h01, h02, hs1, hp0, hp1, hp2, ?_⟩))))
  rcases (by rcases h10 with a | a <;> rcases h20 with b | b <;> norm_num [a, b] :
      U ![0, 1, 1, 1] * U ![0, 2, 2, 2] = 1 ∨ U ![0, 1, 1, 1] * U ![0, 2, 2, 2] = -1) with hb | hb
  · obtain ⟨_, _, _, ep, eq, er, hok⟩ := step 1 (fun p q r ↦ p == -1 && q == 0 && r == -1)
      [(3, -10, 2), (-1, 1, 2), (-1, 1, 3), (1, 1, -1), (-2, 2, 1)] (by push_cast; linarith) rfl
    simp only [Bool.and_eq_true, beq_iff_eq] at hok; rcases hok with ⟨⟨rfl, rfl⟩, rfl⟩
    norm_num at ep er; exact Or.inl ⟨hb, by linarith, by linarith,
      eq_zero_of_mul_sq hb1 (by simpa using eq)⟩
  · obtain ⟨_, _, _, ep, eq, er, hok⟩ := step (-1) (fun p q r ↦ p == 1 && q == 1 && r == 0)
      [(3, 2, 10), (-1, 2, -1), (-1, 3, -1), (1, -1, -1), (-2, 1, -2)] (by push_cast; linarith) rfl
    simp only [Bool.and_eq_true, beq_iff_eq] at hok; rcases hok with ⟨⟨rfl, rfl⟩, rfl⟩
    norm_num at ep eq; exact Or.inr ⟨hb, by linarith, by linarith,
      eq_zero_of_mul_sq hb1 (by simpa using er)⟩
private lemma nec_f {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U) (hpd : U.IsPosDef)
    (h01 : U ![0, 0, 0, 1] = -1 ∨ U ![0, 0, 0, 1] = 1) (h10 : U ![0, 1, 1, 1] = 0)
    (h02 : U ![0, 0, 0, 2] = 0) (h20 : U ![0, 2, 2, 2] = -1 ∨ U ![0, 2, 2, 2] = 1)
    (h12 : U ![1, 1, 1, 2] * U ![1, 2, 2, 2] = -1) : Cond314At U 0 1 2 := by
  obtain ⟨hs1, _, hs2⟩ := edge_neg_one hU h12
  have ha1 : U ![0, 0, 0, 1] ^ 2 = 1 := by rcases h01 with h | h <;> norm_num [h]
  have hb2 : U ![0, 2, 2, 2] ^ 2 = 1 := by rcases h20 with h | h <;> norm_num [h]
  have hp0 := hp_of_sq0 hU hpd (by decide) ha1; have hp2 := hp_of_sq1 hU hpd (by decide) hb2
  have hp1 := hp_of_prod hU hpd (by decide) h12 (by norm_num)
  have hsab2 : (U ![0, 0, 0, 1] * U ![0, 2, 2, 2]) ^ 2 = 1 := by rw [mul_pow, ha1, hb2, mul_one]
  have h20e : U ![0, 2, 2, 2] * U ![0, 0, 0, 1] * (U ![0, 0, 0, 1] * U ![0, 2, 2, 2]) =
      ((1 : ℤ) : ℝ) := by push_cast; linear_combination U ![0, 2, 2, 2] ^ 2 * ha1 + hb2
  have mk_hf1 (t : ℝ) (hp : U ![0, 0, 0, 1] * U ![0, 2, 2, 2] * U ![1, 1, 1, 2] = t)
      (ht : t ^ 2 = 1) (hm : U ![0, 1, 2, 2] * U ![0, 0, 0, 1] = -t) :
      U ![0, 2, 2, 2] * U ![1, 2, 2, 2] * U ![0, 1, 2, 2] = 1 := by
    rw [hs2]; linear_combination -(U ![0, 1, 2, 2] * U ![0, 0, 0, 1]) * hp - t * hm +
      U ![0, 2, 2, 2] * U ![1, 1, 1, 2] * U ![0, 1, 2, 2] * ha1 + ht
  have step (t12 t21 : ℤ) (ok : ℤ → ℤ → ℤ → Bool) (xs : List (ℤ × ℤ × ℤ))
      (hp : U ![0, 0, 0, 1] * U ![0, 2, 2, 2] * U ![1, 1, 1, 2] = t12) (ht : (t21 : ℝ) = -t12)
      (hc : checkExceptZ 1 0 t12 t21 0 1 [1] [1] (fun _ _ ↦ ok) xs = true) :=
    ok_unit_Z hU hpd ha1 (one_pow 2) hsab2 1 0 t12 t21 0 1 ok xs (by linear_combination ha1)
      (by simp [h10]) (by linear_combination hp) (by rw [ht, hs2]; linear_combination -hp)
      (by simp [h02]) h20e hp0 hp1 hp2 hc
  rcases (by rcases h01 with a | a <;> rcases h20 with b | b <;> rcases sq_eq_one_iff.mp hs1 with
      c | c <;> norm_num [a, b, c] : U ![0, 0, 0, 1] * U ![0, 2, 2, 2] * U ![1, 1, 1, 2] = 1 ∨
      U ![0, 0, 0, 1] * U ![0, 2, 2, 2] * U ![1, 1, 1, 2] = -1) with hprod | hprod
  · obtain ⟨_, _, _, ep, eq, er, hok⟩ := step 1 (-1) (fun p q r ↦ p == 0 && r == -1 && (q == 0 ||
      q == -1)) [(-1, 1, 4), (1, -3, 1), (6, -4, 1), (1, 1, -1), (-6, 3, 1), (1, 1, 1)]
      (by simpa using hprod) (by norm_num) rfl
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨⟨rfl, rfl⟩, hqr⟩
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h10, h02, eq_zero_of_mul_sq hsab2
      (by simpa using ep), mk_hf1 1 hprod (one_pow 2) (by norm_num at er; linarith), hp0, hp1,
      hp2, ?_⟩))))
    rcases hqr with rfl | rfl
    · exact Or.inl (eq_zero_of_mul2_sq ha1 hsab2 (by simpa using eq))
    · exact Or.inr ⟨hprod,
        by norm_num at eq; linear_combination -eq + U ![0, 1, 1, 2] * U ![0, 2, 2, 2] * ha1,
        by norm_num at er; linarith⟩
  · obtain ⟨_, _, _, ep, eq, er, hok⟩ := step (-1) 1 (fun p q r ↦ p == 0 && q == 0 && r == 1)
      [(1, 1, -3), (7, 27, 10), (-6, 2, 1), (1, -1, 1), (-1, 3, 1)] (by simpa using hprod)
      (by norm_num) rfl
    simp only [Bool.and_eq_true, beq_iff_eq] at hok; rcases hok with ⟨⟨rfl, rfl⟩, rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h10, h02, eq_zero_of_mul_sq hsab2
      (by simpa using ep), mk_hf1 (-1) hprod (by norm_num) (by norm_num at er; linarith),
      hp0, hp1, hp2, Or.inl (eq_zero_of_mul2_sq ha1 hsab2 (by simpa using eq))⟩))))
private lemma nec_norm {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U) (hpd : U.IsPosDef)
    (he01 : U ![0, 0, 0, 1] * U ![0, 1, 1, 1] = 0)
    (he02 : U ![0, 0, 0, 2] * U ![0, 2, 2, 2] = 0)
    (he12 : U ![1, 1, 1, 2] * U ![1, 2, 2, 2] = -1) :
    Cond314At U 0 1 2 ∨ Cond314At (U.reindex (Equiv.swap 1 2)) 0 1 2 := by
  set σ := Equiv.swap (1 : Fin 3) 2; set V := U.reindex σ; have rV := reindex_four_apply U σ
  have hUr : InHatSetE V := hU.reindex σ
  have hUrpd : V.IsPosDef := (isPosDef_reindex_iff U σ).mpr hpd
  obtain ⟨w01, w10, w02, w20⟩ : V ![0, 0, 0, 1] = U ![0, 0, 0, 2] ∧
      V ![0, 1, 1, 1] = U ![0, 2, 2, 2] ∧ V ![0, 0, 0, 2] = U ![0, 0, 0, 1] ∧
      V ![0, 2, 2, 2] = U ![0, 1, 1, 1] := by simp only [V, rV]; exact ⟨rfl, rfl, rfl, rfl⟩
  have w12 : V ![1, 1, 1, 2] = U ![1, 2, 2, 2] :=
    (rV 1 1 1 2).trans (symm_ijjj hU.isSymmetric 1 2).symm
  have w21 : V ![1, 2, 2, 2] = U ![1, 1, 1, 2] := (rV 1 2 2 2).trans (symm_ijjj hU.isSymmetric 2 1)
  have h12' : V ![1, 1, 1, 2] * V ![1, 2, 2, 2] = -1 := by rw [w12, w21, mul_comm]; exact he12
  rcases mul_eq_zero_mem (hU.entry_mem ![0, 0, 0, 1]) (hU.entry_mem ![0, 1, 1, 1]) he01 with
    ⟨h01, h10⟩ | ⟨h01, h10⟩ | ⟨h01, h10⟩ <;> rcases mul_eq_zero_mem (hU.entry_mem ![0, 0, 0, 2])
    (hU.entry_mem ![0, 2, 2, 2]) he02 with ⟨h02, h20⟩ | ⟨h02, h20⟩ | ⟨h02, h20⟩
  · exact Or.inl (nec_a hU hpd h01 h10 h02 h20 he12)
  · exact Or.inr (nec_b hUr hUrpd (w01 ▸ h02) (w10 ▸ h20) (w20 ▸ h10) (w02 ▸ h01) h12')
  · exact Or.inr (nec_c hUr hUrpd (w10 ▸ h20) (w01 ▸ h02) (w20 ▸ h10) (w02 ▸ h01) h12')
  · exact Or.inl (nec_b hU hpd h01 h10 h20 h02 he12)
  · exact Or.inl (nec_d hU hpd h01 h10 h02 h20 he12)
  · exact Or.inl (nec_f hU hpd h01 h10 h02 h20 he12)
  · exact Or.inl (nec_c hU hpd h10 h01 h20 h02 he12)
  · exact Or.inr (nec_f hUr hUrpd (w01 ▸ h02) (w10 ▸ h20) (w02 ▸ h01) (w20 ▸ h10) h12')
  · obtain ⟨hs1sq, _, hs2eq⟩ := edge_neg_one hU he12
    rcases sq_eq_one_iff.mp hs1sq with hs1 | hs1
    · exact Or.inl (nec_e hU hpd h01 h02 hs1 (by rw [hs2eq, hs1]) h10 h20)
    · exact Or.inr (nec_e hUr hUrpd (w01 ▸ h02) (w02 ▸ h01) (by rw [w12, hs2eq, hs1]; norm_num)
        (w21 ▸ hs1) (w10 ▸ h20) (w20 ▸ h10))

/-- Theorem `\label{th3.14}`: positive definiteness characterization for
`T ∈ \widehat{\mathcal{E}}_{4,3}` having two zero edges
`T ![i, i, i, j] * T ![i, j, j, j] = T ![i, i, i, k] * T ![i, k, k, k] = 0` and one negative
edge `T ![j, j, j, k] * T ![j, k, k, k] = -1`. -/
theorem th3_14 {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T) (hedge : ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧
    i ≠ k ∧ T ![i, i, i, j] * T ![i, j, j, j] = 0 ∧ T ![i, i, i, k] * T ![i, k, k, k] = 0 ∧
    T ![j, j, j, k] * T ![j, k, k, k] = -1) : T.IsPosDef ↔ ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧
    i ≠ k ∧ T ![i, i, i, j] * T ![i, j, j, j] = 0 ∧ T ![i, i, i, k] * T ![i, k, k, k] = 0 ∧
    T ![j, j, j, k] * T ![j, k, k, k] = -1 ∧
    ((T ![i, i, i, j] = 0 ∧ T ![i, j, j, j] = 0 ∧ T ![i, i, i, k] = 0 ∧ T ![i, k, k, k] = 0 ∧
      ((T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧ T ![j, j, k, k] = 1 ∧
        (T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1) ∧ (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1)) ∨
       ((T ![i, i, j, k] = -1 ∨ T ![i, i, j, k] = 1) ∧ T ![i, j, j, k] = 0 ∧
        T ![i, j, k, k] = 0 ∧ T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1))) ∨
     ((T ![i, i, i, j] = -1 ∨ T ![i, i, i, j] = 1) ∧ T ![i, j, j, j] = 0 ∧ T ![i, k, k, k] = 0 ∧
      T ![i, i, i, k] = 0 ∧ ((T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0 ∧
        T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1 ∧ (T ![i, i, k, k] = 0 ∨ T ![i, i, k, k] = 1)) ∨
       (T ![i, j, k, k] = 0 ∧ T ![i, i, j, k] * T ![j, k, k, k] = 1 ∧
        T ![i, j, j, k] * T ![i, i, i, j] * T ![j, k, k, k] = 1 ∧
        T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1))) ∨
     ((T ![i, j, j, j] = -1 ∨ T ![i, j, j, j] = 1) ∧ T ![i, i, i, j] = 0 ∧ T ![i, k, k, k] = 0 ∧
      T ![i, i, i, k] = 0 ∧ T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1 ∧
      ((T ![i, i, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
        T ![i, j, j, j] * T ![j, j, j, k] * T ![i, j, j, k] = 1) ∨
       (T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧ T ![i, i, j, k] * T ![j, k, k, k] = 1))) ∨
     (T ![i, j, j, j] = 0 ∧ T ![i, k, k, k] = 0 ∧ T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] = 0 ∧
      T ![i, i, j, k] * T ![i, i, i, j] * T ![i, i, i, k] = 1 ∧
      T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨
     (T ![i, i, i, j] = 0 ∧ T ![i, i, i, k] = 0 ∧ T ![j, j, j, k] = 1 ∧
      T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1 ∧
      ((T ![i, j, j, j] * T ![i, k, k, k] = 1 ∧ -T ![i, i, j, k] = 1 ∧
        -(T ![i, j, k, k] * T ![i, j, j, j]) = 1 ∧ T ![i, j, j, k] = 0) ∨
       (T ![i, j, j, j] * T ![i, k, k, k] = -1 ∧ -T ![i, i, j, k] = -1 ∧
        -(T ![i, j, j, k] * T ![i, j, j, j]) = -1 ∧ T ![i, j, k, k] = 0))) ∨
     (T ![i, j, j, j] = 0 ∧ T ![i, i, i, k] = 0 ∧ T ![i, i, j, k] = 0 ∧
      T ![i, k, k, k] * T ![j, k, k, k] * T ![i, j, k, k] = 1 ∧
      T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1 ∧
      (T ![i, j, j, k] = 0 ∨ (T ![i, i, i, j] * T ![i, k, k, k] * T ![j, j, j, k] = 1 ∧
        -(T ![i, j, j, k] * T ![i, k, k, k]) = 1 ∧
        -(T ![i, j, k, k] * T ![i, i, i, j]) = 1)))) := by
  constructor
  · intro hpd; rcases hedge with ⟨i, j, k, hij, hjk, hik, he01, he02, he12⟩
    let σ := permFin3 i j k hij hjk hik; have r4 := reindex_four_apply T σ
    rcases nec_norm (hT.reindex σ) ((isPosDef_reindex_iff T σ).mpr hpd)
      (by simpa only [r4, σ, permFin3_zero, permFin3_one] using he01)
      (by simpa only [r4, σ, permFin3_zero, permFin3_two] using he02)
      (by simpa only [r4, σ, permFin3_one, permFin3_two] using he12) with hc | hc
    · exact ⟨i, j, k, hij, hjk, hik, he01, he02, he12,
        (cond314_iff hT.isSymmetric hij hjk hik).mp hc⟩
    · have hswap : (T.reindex σ).reindex (Equiv.swap 1 2) =
          T.reindex (permFin3 i k j hik hjk.symm hij) := by
        ext idx; simp only [CubicTensor.reindex_apply]; congr 1; funext a
        change σ (Equiv.swap (1 : Fin 3) 2 (idx a)) = permFin3 i k j hik hjk.symm hij (idx a)
        generalize idx a = y; fin_cases y <;> rfl
      rw [hswap] at hc; refine ⟨i, k, j, hik, hjk.symm, hij, he02, he01, ?_,
        (cond314_iff hT.isSymmetric hik hjk.symm hij).mp hc⟩
      rw [symm_ijjj hT.isSymmetric, ← symm_ijjj hT.isSymmetric j k, mul_comm]; exact he12
  · rintro ⟨i, j, k, hij, hjk, hik, _, _, he12, hc⟩
    let σ := permFin3 i j k hij hjk hik; have r4 := reindex_four_apply T σ
    exact (isPosDef_reindex_iff T σ).mp (suff_norm (hT.reindex σ) (by simpa only [r4, σ,
      permFin3_one, permFin3_two] using he12) ((cond314_iff hT.isSymmetric hij hjk hik).mpr hc))

end Papers.arxiv_2503_03127
