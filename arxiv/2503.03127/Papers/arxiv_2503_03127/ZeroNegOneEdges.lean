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
# Zero, Negative, and Positive Edge Signatures in `\widehat{\mathcal{E}}_{4,3}`

Formalization of Theorem `\label{th3.15}` and Remark `\label{r1}` from Li Ye and Yisheng Song
(`arXiv:2503.03127`, lines 2309–2543).

* `th3_15` characterizes positive semidefiniteness for `T ∈ \widehat{\mathcal{E}}_{4,3}` having
  one zero edge `t_{iiij} t_{ijjj} = 0`, one negative edge `-(t_{jjjk} t_{jkkk}) = 1`, and one
  positive edge `t_{iiik} t_{ikkk} = 1`. Sufficiency proceeds by normalizing to the canonical
  form `(x₀ + x₁ + x₂)^4 - 4 x₀ x₁^3 - 8 x₁^3 x₂ - 12 x₀ x₁^2 x₂` and certifying positivity
  of the depressed quartic in `t = x₀ + x₁ + x₂` via `Polynomial.quarticDisc_depressed` and
  `Polynomial.isPosRealPoly_depressedQuartic_iff`. Necessity analyzes all five normalized edge
  cases `(i)`–`(v)`.
* `r1_exists_neg` and `r1` prove that no tensor in `\widehat{\mathcal{E}}_{4,3}` with edge
  signatures `(1, 1, -1)`, `(-1, -1, -1)`, or `(1, 1, 0)` is positive semidefinite, exhibiting
  a strictly negative form value in every case.

## Main declarations

* `Papers.arxiv_2503_03127.th3_15`: positive semidefiniteness iff criterion for `(0, -1, 1)`
  edge signatures.
* `Papers.arxiv_2503_03127.r1_exists_neg`: existence of `x` with `T.homogForm x < 0` under
  `(1, 1, -1)`, `(-1, -1, -1)`, or `(1, 1, 0)` edge signatures.
* `Papers.arxiv_2503_03127.r1`: non-positive-semidefiniteness under `(1, 1, -1)`, `(-1, -1, -1)`,
  or `(1, 1, 0)` edge signatures.

## Source correspondence

* `main.tex` (`arXiv:2503.03127`, lines 2309–2543):
  - `\label{th3.15}` -> `th3_15`
  - `\label{r1}` -> `r1_exists_neg`, `r1`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_03127

open CubicTensor

/-! ### Private edge, symmetry, normalization, and subtensor helpers -/

private lemma edge_pos_one {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T) {a b : Fin 3}
    (h : T ![a, a, a, b] * T ![a, b, b, b] = 1) :
    T ![a, a, a, b] ^ 2 = 1 ∧ T ![a, b, b, b] ^ 2 = 1 ∧ T ![a, b, b, b] = T ![a, a, a, b] := by
  rcases hT.entry_mem ![a, a, a, b] with ha | ha | ha <;>
    rcases hT.entry_mem ![a, b, b, b] with hb | hb | hb <;>
    (rw [ha, hb] at h ⊢; first | (norm_num at h; done) | norm_num)

private lemma edge_neg_one {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T) {a b : Fin 3}
    (h : -(T ![a, a, a, b] * T ![a, b, b, b]) = 1) :
    T ![a, a, a, b] ^ 2 = 1 ∧ T ![a, b, b, b] ^ 2 = 1 ∧ T ![a, b, b, b] = -T ![a, a, a, b] := by
  rcases hT.entry_mem ![a, a, a, b] with ha | ha | ha <;>
    rcases hT.entry_mem ![a, b, b, b] with hb | hb | hb <;>
    (rw [ha, hb] at h ⊢; first | (norm_num at h; done) | norm_num)

private lemma edge_zero_cases {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T) {a b : Fin 3}
    (h : T ![a, a, a, b] * T ![a, b, b, b] = 0) :
    (T ![a, a, a, b] = 0 ∧ T ![a, b, b, b] = 0) ∨
      ((T ![a, a, a, b] = -1 ∨ T ![a, a, a, b] = 1) ∧ T ![a, b, b, b] = 0) ∨
      (T ![a, a, a, b] = 0 ∧ (T ![a, b, b, b] = -1 ∨ T ![a, b, b, b] = 1)) := by
  rcases hT.entry_mem ![a, a, a, b] with ha | ha | ha <;>
    rcases hT.entry_mem ![a, b, b, b] with hb | hb | hb <;>
    (rw [ha, hb] at h ⊢; first | (norm_num at h; done) | norm_num)

private lemma sq_eq_one_of_mul_three_eq_one {a b c : ℝ}
    (ha : a = -1 ∨ a = 0 ∨ a = 1) (hb : b = -1 ∨ b = 0 ∨ b = 1)
    (hc : c = -1 ∨ c = 0 ∨ c = 1) (habc : a * b * c = 1) :
    a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ c ^ 2 = 1 := by
  have hsq (x : ℝ) (hx : x = -1 ∨ x = 0 ∨ x = 1) (hne : x ≠ 0) : x ^ 2 = 1 := by
    rcases hx with rfl | rfl | rfl <;> simp_all
  exact ⟨hsq _ ha fun e ↦ by simp [e] at habc,
    hsq _ hb fun e ↦ by simp [e] at habc, hsq _ hc fun e ↦ by simp [e] at habc⟩

private lemma pair_diag_eq_one_iff_of_distinct {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1 ∧ T ![i, i, k, k] = 1) ↔
      (T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) := by
  have h01 := symm_iijj hT 0 1; have h02 := symm_iijj hT 0 2; have h12 := symm_iijj hT 1 2
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> tauto

private lemma signVec_of_sq_eq_one (s₀ s₁ s₂ : ℝ) (h₀ : s₀ ^ 2 = 1) (h₁ : s₁ ^ 2 = 1)
    (h₂ : s₂ ^ 2 = 1) : IsSignVec ![s₀, s₁, s₂] :=
  isSignVec_vec3 (sq_eq_one_iff.mp h₀).symm (sq_eq_one_iff.mp h₁).symm (sq_eq_one_iff.mp h₂).symm

private lemma eq2_one_of_ne_zero {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T) (hpsd : T.IsPosSemidef)
    (i j : Fin 3) (hne : T ![i, i, i, j] ≠ 0 ∨ T ![i, j, j, j] ≠ 0) :
    T ![i, i, j, j] = 1 := by
  rcases eq2 hT hpsd with ⟨_, h1, h2⟩ | h
  · rcases hne with hne1 | hne2 <;> contradiction
  · exact h

private lemma eq2_zero_or_one {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T) (hpsd : T.IsPosSemidef)
    (i j : Fin 3) : T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1 := by
  rcases eq2 hT hpsd with ⟨h, _, _⟩ | h <;> [exact Or.inl h; exact Or.inr h]

private lemma homogForm_inHatSetE_eval {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T) (x₀ x₁ x₂ : ℝ) :
    T.homogForm ![x₀, x₁, x₂] = x₀ ^ 4 + x₁ ^ 4 + x₂ ^ 4 +
      4 * T ![0, 0, 0, 1] * x₀ ^ 3 * x₁ + 4 * T ![0, 0, 0, 2] * x₀ ^ 3 * x₂ +
      4 * T ![0, 1, 1, 1] * x₀ * x₁ ^ 3 + 4 * T ![1, 1, 1, 2] * x₁ ^ 3 * x₂ +
      4 * T ![0, 2, 2, 2] * x₀ * x₂ ^ 3 + 4 * T ![1, 2, 2, 2] * x₁ * x₂ ^ 3 +
      6 * T ![0, 0, 1, 1] * x₀ ^ 2 * x₁ ^ 2 + 6 * T ![0, 0, 2, 2] * x₀ ^ 2 * x₂ ^ 2 +
      6 * T ![1, 1, 2, 2] * x₁ ^ 2 * x₂ ^ 2 + 12 * T ![0, 0, 1, 2] * x₀ ^ 2 * x₁ * x₂ +
      12 * T ![0, 1, 1, 2] * x₀ * x₁ ^ 2 * x₂ + 12 * T ![0, 1, 2, 2] * x₀ * x₁ * x₂ ^ 2 := by
  rw [homogForm_three_eval hT.isSymmetric, diag_eq_apply_const T 0, diag_eq_apply_const T 1,
    diag_eq_apply_const T 2, hT.diag_eq_one 0, hT.diag_eq_one 1, hT.diag_eq_one 2]
  ring

private def form12Z (t01 t10 t12 t21 t02 t20 p0 p1 p2 p q r x₀ x₁ x₂ : ℤ) : ℤ :=
  x₀ ^ 4 + x₁ ^ 4 + x₂ ^ 4 +
    4 * t01 * x₀ ^ 3 * x₁ + 4 * t02 * x₀ ^ 3 * x₂ +
    4 * t10 * x₀ * x₁ ^ 3 + 4 * t12 * x₁ ^ 3 * x₂ +
    4 * t20 * x₀ * x₂ ^ 3 + 4 * t21 * x₁ * x₂ ^ 3 +
    6 * p0 * x₀ ^ 2 * x₁ ^ 2 + 6 * p2 * x₀ ^ 2 * x₂ ^ 2 + 6 * p1 * x₁ ^ 2 * x₂ ^ 2 +
    12 * p * x₀ ^ 2 * x₁ * x₂ + 12 * q * x₀ * x₁ ^ 2 * x₂ + 12 * r * x₀ * x₁ * x₂ ^ 2

private def checkWitnessesZ (t01 t10 t12 t21 t02 t20 p0 p1 p2 : ℤ)
    (x₁ x₂ x₃ x₄ x₅ : ℤ × ℤ × ℤ) : Bool :=
  ([-1, 0, 1] : List ℤ).all fun p ↦
    ([-1, 0, 1] : List ℤ).all fun q ↦
      ([-1, 0, 1] : List ℤ).all fun r ↦
        decide (form12Z t01 t10 t12 t21 t02 t20 p0 p1 p2 p q r x₁.1 x₁.2.1 x₁.2.2 < 0) ||
        decide (form12Z t01 t10 t12 t21 t02 t20 p0 p1 p2 p q r x₂.1 x₂.2.1 x₂.2.2 < 0) ||
        decide (form12Z t01 t10 t12 t21 t02 t20 p0 p1 p2 p q r x₃.1 x₃.2.1 x₃.2.2 < 0) ||
        decide (form12Z t01 t10 t12 t21 t02 t20 p0 p1 p2 p q r x₄.1 x₄.2.1 x₄.2.2 < 0) ||
        decide (form12Z t01 t10 t12 t21 t02 t20 p0 p1 p2 p q r x₅.1 x₅.2.1 x₅.2.2 < 0)

private lemma mem_signList_of_mem {x : ℝ} (hx : x = -1 ∨ x = 0 ∨ x = 1) :
    ∃ z : ℤ, z ∈ ([-1, 0, 1] : List ℤ) ∧ (z : ℝ) = x := by
  rcases hx with rfl | rfl | rfl
  · exact ⟨-1, by simp, by norm_num⟩
  · exact ⟨0, by simp, by norm_num⟩
  · exact ⟨1, by simp, by norm_num⟩

private lemma form12Z_cast_eq {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U)
    {t01 t10 t12 t21 t02 t20 p0 p1 p2 p q r : ℤ}
    (h01 : U ![0, 0, 0, 1] = t01) (h10 : U ![0, 1, 1, 1] = t10)
    (h12 : U ![1, 1, 1, 2] = t12) (h21 : U ![1, 2, 2, 2] = t21)
    (h02 : U ![0, 0, 0, 2] = t02) (h20 : U ![0, 2, 2, 2] = t20)
    (hp0 : U ![0, 0, 1, 1] = p0) (hp1 : U ![1, 1, 2, 2] = p1) (hp2 : U ![0, 0, 2, 2] = p2)
    (hm0 : U ![0, 0, 1, 2] = p) (hm1 : U ![0, 1, 1, 2] = q) (hm2 : U ![0, 1, 2, 2] = r)
    (y : ℤ × ℤ × ℤ) :
    U.homogForm ![y.1, y.2.1, y.2.2] =
      ((form12Z t01 t10 t12 t21 t02 t20 p0 p1 p2 p q r y.1 y.2.1 y.2.2 : ℤ) : ℝ) := by
  rw [homogForm_inHatSetE_eval hU, h01, h10, h12, h21, h02, h20, hp0, hp1, hp2, hm0, hm1, hm2]
  dsimp only [form12Z]
  push_cast
  ring

private lemma refute5_exists_neg_Z {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U)
    (t01 t10 t12 t21 t02 t20 p0 p1 p2 : ℤ)
    (h01 : U ![0, 0, 0, 1] = t01) (h10 : U ![0, 1, 1, 1] = t10)
    (h12 : U ![1, 1, 1, 2] = t12) (h21 : U ![1, 2, 2, 2] = t21)
    (h02 : U ![0, 0, 0, 2] = t02) (h20 : U ![0, 2, 2, 2] = t20)
    (hp0 : U ![0, 0, 1, 1] = p0) (hp1 : U ![1, 1, 2, 2] = p1) (hp2 : U ![0, 0, 2, 2] = p2)
    (x₁ x₂ x₃ x₄ x₅ : ℤ × ℤ × ℤ)
    (hchk : checkWitnessesZ t01 t10 t12 t21 t02 t20 p0 p1 p2 x₁ x₂ x₃ x₄ x₅ = true) :
    ∃ x : Fin 3 → ℝ, U.homogForm x < 0 := by
  obtain ⟨p, hp, hpe⟩ := mem_signList_of_mem (hU.entry_mem ![0, 0, 1, 2])
  obtain ⟨q, hq, hqe⟩ := mem_signList_of_mem (hU.entry_mem ![0, 1, 1, 2])
  obtain ⟨r, hr, hre⟩ := mem_signList_of_mem (hU.entry_mem ![0, 1, 2, 2])
  have h3 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hchk p hp) q hq) r hr
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h3
  have lift (y : ℤ × ℤ × ℤ)
      (hy : form12Z t01 t10 t12 t21 t02 t20 p0 p1 p2 p q r y.1 y.2.1 y.2.2 < 0) :
      ∃ x : Fin 3 → ℝ, U.homogForm x < 0 :=
    ⟨![y.1, y.2.1, y.2.2], by
      rw [form12Z_cast_eq hU h01 h10 h12 h21 h02 h20 hp0 hp1 hp2 hpe.symm hqe.symm hre.symm]
      exact Int.cast_lt_zero.mpr hy⟩
  rcases h3 with (((h | h) | h) | h) | h <;> exact lift _ h

private lemma signFlip_reindex_spec {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {s₀ s₁ s₂ : ℝ}
    (hs₀ : s₀ ^ 2 = 1) (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) :
    let U := (T.reindex (permFin3 i j k hij hjk hik)).signFlip ![s₀, s₁, s₂]
    InHatSetE U ∧
    U ![0, 0, 0, 1] = T ![i, i, i, j] * s₀ * s₁ ∧
    U ![0, 1, 1, 1] = T ![i, j, j, j] * s₀ * s₁ ∧
    U ![1, 1, 1, 2] = T ![j, j, j, k] * s₁ * s₂ ∧
    U ![1, 2, 2, 2] = T ![j, k, k, k] * s₁ * s₂ ∧
    U ![0, 0, 0, 2] = T ![i, i, i, k] * s₀ * s₂ ∧
    U ![0, 2, 2, 2] = T ![i, k, k, k] * s₀ * s₂ ∧
    U ![0, 0, 1, 1] = T ![i, i, j, j] ∧
    U ![1, 1, 2, 2] = T ![j, j, k, k] ∧
    U ![0, 0, 2, 2] = T ![i, i, k, k] ∧
    U ![0, 0, 1, 2] = T ![i, i, j, k] * s₁ * s₂ ∧
    U ![0, 1, 1, 2] = T ![i, j, j, k] * s₀ * s₂ ∧
    U ![0, 1, 2, 2] = T ![i, j, k, k] * s₀ * s₁ := by
  let σ := permFin3 i j k hij hjk hik
  have hsv := signVec_of_sq_eq_one s₀ s₁ s₂ hs₀ hs₁ hs₂
  refine ⟨hT.reindex_signFlip σ hsv, ?_⟩
  have c0 : (![s₀, s₁, s₂] : Fin 3 → ℝ) 0 = s₀ := rfl
  have c1 : (![s₀, s₁, s₂] : Fin 3 → ℝ) 1 = s₁ := rfl
  have c2 : (![s₀, s₁, s₂] : Fin 3 → ℝ) 2 = s₂ := rfl
  simp only [signFlip_four_apply, reindex_four_apply,
    permFin3_zero, permFin3_one, permFin3_two, c0, c1, c2]
  exact ⟨by linear_combination (T ![i, i, i, j] * s₀ * s₁) * hs₀,
    by linear_combination (T ![i, j, j, j] * s₀ * s₁) * hs₁,
    by linear_combination (T ![j, j, j, k] * s₁ * s₂) * hs₁,
    by linear_combination (T ![j, k, k, k] * s₁ * s₂) * hs₂,
    by linear_combination (T ![i, i, i, k] * s₀ * s₂) * hs₀,
    by linear_combination (T ![i, k, k, k] * s₀ * s₂) * hs₂,
    by linear_combination (T ![i, i, j, j] * s₁ ^ 2) * hs₀ + T ![i, i, j, j] * hs₁,
    by linear_combination (T ![j, j, k, k] * s₂ ^ 2) * hs₁ + T ![j, j, k, k] * hs₂,
    by linear_combination (T ![i, i, k, k] * s₂ ^ 2) * hs₀ + T ![i, i, k, k] * hs₂,
    by linear_combination (T ![i, i, j, k] * s₁ * s₂) * hs₀,
    by linear_combination (T ![i, j, j, k] * s₀ * s₂) * hs₁,
    by linear_combination (T ![i, j, k, k] * s₀ * s₁) * hs₂⟩

private lemma exists_homogForm_neg_of_signFlip_reindex {T : CubicTensor 4 3 ℝ}
    (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ)
    (hx : ∃ x : Fin 3 → ℝ, ((T.reindex σ).signFlip s).homogForm x < 0) :
    ∃ y : Fin 3 → ℝ, T.homogForm y < 0 := by
  rcases hx with ⟨x, hx⟩
  rw [homogForm_signFlip, homogForm_reindex] at hx
  exact ⟨_, hx⟩

private lemma exists_homogForm_neg_subtensor2 {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T)
    {a b : Fin 3} (hab : a ≠ b)
    (hfail : ¬ ((T ![a, a, b, b] = 0 ∧ T ![a, a, a, b] = 0 ∧ T ![a, b, b, b] = 0) ∨
      T ![a, a, b, b] = 1)) :
    ∃ x : Fin 3 → ℝ, T.homogForm x < 0 := by
  have h01 : (T.subtensor₂ a b) ![0, 0, 1, 1] = T ![a, a, b, b] :=
    congrArg T (funext fun k ↦ by fin_cases k <;> rfl)
  have h001 : (T.subtensor₂ a b) ![0, 0, 0, 1] = T ![a, a, a, b] :=
    congrArg T (funext fun k ↦ by fin_cases k <;> rfl)
  have h111 : (T.subtensor₂ a b) ![0, 1, 1, 1] = T ![a, b, b, b] :=
    congrArg T (funext fun k ↦ by fin_cases k <;> rfl)
  have hnot_psd : ¬ (T.subtensor₂ a b).IsPosSemidef := by
    rw [lem2_3_psd (hT.subtensor₂ a b), h01, h001, h111]
    exact hfail
  simp only [CubicTensor.isPosSemidef_iff, not_forall, not_le] at hnot_psd
  rcases hnot_psd with ⟨y, hy⟩
  have hinj : Function.Injective ![a, b] := fun u v h ↦ by
    fin_cases u <;> fin_cases v <;> simp_all
  refine ⟨Function.extend ![a, b] y 0, ?_⟩
  rw [← CubicTensor.homogForm_subtensor T hinj y]
  exact hy

private lemma pair_diag_eq_one_or_exists_neg {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T)
    {a b : Fin 3} (hab : a ≠ b) (hne : T ![a, a, a, b] ≠ 0 ∨ T ![a, b, b, b] ≠ 0) :
    T ![a, a, b, b] = 1 ∨ ∃ x : Fin 3 → ℝ, T.homogForm x < 0 := by
  by_cases h : T ![a, a, b, b] = 1
  · exact Or.inl h
  · refine Or.inr (exists_homogForm_neg_subtensor2 hT hab fun hok ↦ ?_)
    rcases hok with ⟨_, h1, h2⟩ | h1
    · rcases hne with ha | hb <;> [exact ha h1; exact hb h2]
    · exact h h1

/-! ### Sufficiency certificate for `th3_15` via depressed quartic discriminant -/

private lemma norm_th3_15_isPosSemidef {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U)
    (h01 : U ![0, 0, 0, 1] = 1) (h10 : U ![0, 1, 1, 1] = 0)
    (h12 : U ![1, 1, 1, 2] = -1) (h21 : U ![1, 2, 2, 2] = 1)
    (h02 : U ![0, 0, 0, 2] = 1) (h20 : U ![0, 2, 2, 2] = 1)
    (hp0 : U ![0, 0, 1, 1] = 1) (hp1 : U ![1, 1, 2, 2] = 1) (hp2 : U ![0, 0, 2, 2] = 1)
    (hm0 : U ![0, 0, 1, 2] = 1) (hm1 : U ![0, 1, 1, 2] = 0) (hm2 : U ![0, 1, 2, 2] = 1) :
    U.IsPosSemidef := by
  intro x
  have hform : U.homogForm x =
      (x 0 + x 1 + x 2) ^ 4 - 4 * x 0 * x 1 ^ 3 - 8 * x 1 ^ 3 * x 2 -
        12 * x 0 * x 1 ^ 2 * x 2 := by
    rw [homogForm_three_eq, homogForm_inHatSetE_eval hU, h01, h10, h12, h21, h02, h20,
      hp0, hp1, hp2, hm0, hm1, hm2]
    ring
  rw [hform]
  by_cases hx1 : x 1 = 0
  · rw [hx1]
    have hsq : (x 0 + 0 + x 2) ^ 4 - 4 * x 0 * 0 ^ 3 - 8 * 0 ^ 3 * x 2 -
        12 * x 0 * 0 ^ 2 * x 2 = (x 0 + x 2) ^ 4 := by ring
    rw [hsq]
    positivity
  · set t : ℝ := x 0 + x 1 + x 2
    set q : ℝ := -4 * x 1 ^ 2 * (x 1 + 3 * x 2)
    set r : ℝ := 4 * x 1 ^ 2 * (x 1 ^ 2 + 2 * x 1 * x 2 + 3 * x 2 ^ 2)
    set v : ℝ := x 1 + x 2
    have hpoly_eq : (x 0 + x 1 + x 2) ^ 4 - 4 * x 0 * x 1 ^ 3 - 8 * x 1 ^ 3 * x 2 -
        12 * x 0 * x 1 ^ 2 * x 2 = t ^ 4 + q * t + r := by
      simp only [t, q, r]; ring1
    have hdisc_id : Polynomial.quarticDisc 1 0 0 q r =
        256 * x 1 ^ 6 * ((6 * v ^ 3 - 27 / 2 * v ^ 2 * x 2 - 6 * v * x 2 ^ 2) ^ 2 +
          v ^ 6 + 3 / 4 * v ^ 4 * x 2 ^ 2 + 30 * v ^ 2 * x 2 ^ 2 * (v + 9 / 10 * x 2) ^ 2 +
          13557 / 10 * v ^ 2 * x 2 ^ 4 + 80 * x 2 ^ 6) := by
      rw [Polynomial.quarticDisc_depressed]
      simp only [q, r, v]; ring1
    have hv_nz : 0 < v ^ 6 + 80 * x 2 ^ 6 := by
      by_cases hx2 : x 2 = 0
      · have hv0 : v ≠ 0 := by simpa [v, hx2] using hx1
        have h1 : 0 < v ^ 6 := by positivity
        linarith [show (0 : ℝ) ≤ 80 * x 2 ^ 6 by positivity]
      · have h2 : 0 < 80 * x 2 ^ 6 := by positivity
        linarith [show (0 : ℝ) ≤ v ^ 6 by positivity]
    have hbig_pos : 0 < (6 * v ^ 3 - 27 / 2 * v ^ 2 * x 2 - 6 * v * x 2 ^ 2) ^ 2 +
        v ^ 6 + 3 / 4 * v ^ 4 * x 2 ^ 2 + 30 * v ^ 2 * x 2 ^ 2 * (v + 9 / 10 * x 2) ^ 2 +
        13557 / 10 * v ^ 2 * x 2 ^ 4 + 80 * x 2 ^ 6 := by
      linarith [sq_nonneg (6 * v ^ 3 - 27 / 2 * v ^ 2 * x 2 - 6 * v * x 2 ^ 2),
        show (0 : ℝ) ≤ 3 / 4 * v ^ 4 * x 2 ^ 2 by positivity,
        show (0 : ℝ) ≤ 30 * v ^ 2 * x 2 ^ 2 * (v + 9 / 10 * x 2) ^ 2 by positivity,
        show (0 : ℝ) ≤ 13557 / 10 * v ^ 2 * x 2 ^ 4 by positivity]
    have hdisc_pos : 0 < Polynomial.quarticDisc 1 0 0 q r := by
      rw [hdisc_id]
      exact mul_pos (by positivity) hbig_pos
    have hpos_poly := (Polynomial.isPosRealPoly_depressedQuartic_iff 0 q r).mpr
      (Or.inl ⟨hdisc_pos, Or.inl le_rfl⟩) t
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, zero_mul, add_zero] at hpos_poly
    rw [hpoly_eq]
    exact hpos_poly.le

/-! ### Necessity analysis for `th3_15` across normalized cases `(i)`–`(v)` -/

private lemma nec_i {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U) (hpsd : U.IsPosSemidef)
    (h01 : U ![0, 0, 0, 1] = 0) (h10 : U ![0, 1, 1, 1] = 0)
    (h12 : U ![1, 1, 1, 2] = -1) (h21 : U ![1, 2, 2, 2] = 1)
    (h02 : U ![0, 0, 0, 2] = 1) (h20 : U ![0, 2, 2, 2] = 1) : False := by
  have hp1 := eq2_one_of_ne_zero hU hpsd 1 2 (Or.inl (by simp [h12]))
  have hp2 := eq2_one_of_ne_zero hU hpsd 0 2 (Or.inl (by simp [h02]))
  have hp0 := eq2_zero_or_one hU hpsd 0 1
  have hev := homogForm_inHatSetE_eval hU
  have w1 := hpsd ![1, 1, -4]; have w2 := hpsd ![-5, 1, 4]
  have w3 := hpsd ![-3, 1, 4]; have w4 := hpsd ![5, 1, -2]; have w5 := hpsd ![1, -1, 1]
  rw [hev, h01, h10, h12, h21, h02, h20, hp1, hp2] at w1 w2 w3 w4 w5
  norm_num at w1 w2 w3 w4 w5
  rcases hp0 with hc | hc <;>
    rcases hU.entry_mem ![0, 0, 1, 2] with hp | hp | hp <;>
    rcases hU.entry_mem ![0, 1, 1, 2] with hq | hq | hq <;>
    rcases hU.entry_mem ![0, 1, 2, 2] with hr | hr | hr <;>
    simp only [hc, hp, hq, hr] at w1 w2 w3 w4 w5 <;> linarith

private lemma nec_ii {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U) (hpsd : U.IsPosSemidef)
    (h01 : U ![0, 0, 0, 1] = 1) (h10 : U ![0, 1, 1, 1] = 0)
    (h12 : U ![1, 1, 1, 2] = -1) (h21 : U ![1, 2, 2, 2] = 1)
    (h02 : U ![0, 0, 0, 2] = 1) (h20 : U ![0, 2, 2, 2] = 1) :
    U ![0, 0, 1, 2] = 1 ∧ U ![0, 1, 1, 2] = 0 ∧ U ![0, 1, 2, 2] = 1 ∧
      U ![0, 0, 1, 1] = 1 ∧ U ![1, 1, 2, 2] = 1 ∧ U ![0, 0, 2, 2] = 1 := by
  have hp0 := eq2_one_of_ne_zero hU hpsd 0 1 (Or.inl (by simp [h01]))
  have hp1 := eq2_one_of_ne_zero hU hpsd 1 2 (Or.inl (by simp [h12]))
  have hp2 := eq2_one_of_ne_zero hU hpsd 0 2 (Or.inl (by simp [h02]))
  have hev := homogForm_inHatSetE_eval hU
  have w1 := hpsd ![-5, 2, 1]; have w2 := hpsd ![3, 1, -6]
  have w3 := hpsd ![-1, 1, 1]; have w4 := hpsd ![1, -1, 1]
  rw [hev, h01, h10, h12, h21, h02, h20, hp0, hp1, hp2] at w1 w2 w3 w4
  norm_num at w1 w2 w3 w4
  rcases hU.entry_mem ![0, 0, 1, 2] with hp | hp | hp <;>
    rcases hU.entry_mem ![0, 1, 1, 2] with hq | hq | hq <;>
    rcases hU.entry_mem ![0, 1, 2, 2] with hr | hr | hr
  all_goals (try exact ⟨hp, hq, hr, hp0, hp1, hp2⟩)
  all_goals (simp only [hp, hq, hr] at w1 w2 w3 w4; linarith)

private lemma nec_iii {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U) (hpsd : U.IsPosSemidef)
    (h01 : U ![0, 0, 0, 1] = 1) (h10 : U ![0, 1, 1, 1] = 0)
    (h12 : U ![1, 1, 1, 2] = 1) (h21 : U ![1, 2, 2, 2] = -1)
    (h02 : U ![0, 0, 0, 2] = 1) (h20 : U ![0, 2, 2, 2] = 1) : False := by
  have hp0 := eq2_one_of_ne_zero hU hpsd 0 1 (Or.inl (by simp [h01]))
  have hp1 := eq2_one_of_ne_zero hU hpsd 1 2 (Or.inl (by simp [h12]))
  have hp2 := eq2_one_of_ne_zero hU hpsd 0 2 (Or.inl (by simp [h02]))
  obtain ⟨_, hx⟩ := refute5_exists_neg_Z hU 1 0 1 (-1) 1 1 1 1 1
    (by simpa using h01) (by simpa using h10) (by simpa using h12) (by simpa using h21)
    (by simpa using h02) (by simpa using h20) (by simpa using hp0) (by simpa using hp1)
    (by simpa using hp2) (-5, 1, 12) (2, -5, 2) (5, 1, -6) (-10, 5, 1) (1, 1, 1) rfl
  exact not_isPosSemidef_of_homogForm_neg hx hpsd

private lemma nec_iv {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U) (hpsd : U.IsPosSemidef)
    (h01 : U ![0, 0, 0, 1] = 0) (h10 : U ![0, 1, 1, 1] = 1)
    (h12 : U ![1, 1, 1, 2] = 1) (h21 : U ![1, 2, 2, 2] = -1)
    (h02 : U ![0, 0, 0, 2] = 1) (h20 : U ![0, 2, 2, 2] = 1) : False := by
  have hp0 := eq2_one_of_ne_zero hU hpsd 0 1 (Or.inr (by simp [h10]))
  have hp1 := eq2_one_of_ne_zero hU hpsd 1 2 (Or.inl (by simp [h12]))
  have hp2 := eq2_one_of_ne_zero hU hpsd 0 2 (Or.inl (by simp [h02]))
  obtain ⟨_, hx⟩ := refute5_exists_neg_Z hU 0 1 1 (-1) 1 1 1 1 1
    (by simpa using h01) (by simpa using h10) (by simpa using h12) (by simpa using h21)
    (by simpa using h02) (by simpa using h20) (by simpa using hp0) (by simpa using hp1)
    (by simpa using hp2) (2, -5, 1) (6, 1, -3) (-3, 1, 1) (-1, 1, 1) (1, 1, -1) rfl
  exact not_isPosSemidef_of_homogForm_neg hx hpsd

private lemma nec_v {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U) (hpsd : U.IsPosSemidef)
    (h01 : U ![0, 0, 0, 1] = 0) (h10 : U ![0, 1, 1, 1] = 1)
    (h12 : U ![1, 1, 1, 2] = -1) (h21 : U ![1, 2, 2, 2] = 1)
    (h02 : U ![0, 0, 0, 2] = 1) (h20 : U ![0, 2, 2, 2] = 1) : False := by
  have hp0 := eq2_one_of_ne_zero hU hpsd 0 1 (Or.inr (by simp [h10]))
  have hp1 := eq2_one_of_ne_zero hU hpsd 1 2 (Or.inl (by simp [h12]))
  have hp2 := eq2_one_of_ne_zero hU hpsd 0 2 (Or.inl (by simp [h02]))
  obtain ⟨_, hx⟩ := refute5_exists_neg_Z hU 0 1 (-1) 1 1 1 1 1 1
    (by simpa using h01) (by simpa using h10) (by simpa using h12) (by simpa using h21)
    (by simpa using h02) (by simpa using h20) (by simpa using hp0) (by simpa using hp1)
    (by simpa using hp2) (4, 1, -6) (-1, 1, 1) (-5, 1, 2) (5, 1, -2) (3, -5, 3) rfl
  exact not_isPosSemidef_of_homogForm_neg hx hpsd

private lemma th3_15_mp {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T)
    (hedge : ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
      T ![i, i, i, j] * T ![i, j, j, j] = 0 ∧
      -(T ![j, j, j, k] * T ![j, k, k, k]) = 1 ∧
      T ![i, i, i, k] * T ![i, k, k, k] = 1)
    (hpsd : T.IsPosSemidef) :
    ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
      T ![i, i, i, j] * T ![i, j, j, j] = 0 ∧
      -(T ![j, j, j, k] * T ![j, k, k, k]) = 1 ∧
      T ![i, i, i, k] * T ![i, k, k, k] = 1 ∧
      T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1 ∧
      T ![i, i, j, k] * T ![i, i, i, j] * T ![i, i, i, k] = 1 ∧
      T ![i, j, k, k] * T ![i, k, k, k] * T ![j, k, k, k] = 1 ∧
      T ![i, i, i, j] * T ![i, i, i, k] * T ![j, k, k, k] = 1 ∧
      T ![i, j, j, k] = 0 ∧ T ![i, j, j, j] = 0 := by
  rcases hedge with ⟨i, j, k, hij, hjk, hik, he01, he12, he02⟩
  obtain ⟨hjk2, hk2, hjk_eq⟩ := edge_neg_one hT he12
  obtain ⟨hik2, _, hik_eq⟩ := edge_pos_one hT he02
  have hjjjk : T ![j, j, j, k] = -T ![j, k, k, k] := by linarith
  let σ := permFin3 i j k hij hjk hik
  have hU_psd (s₀ s₁ s₂ : ℝ) (hs₀ : s₀ ^ 2 = 1) (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) :
      ((T.reindex σ).signFlip ![s₀, s₁, s₂]).IsPosSemidef :=
    (isPosSemidef_signFlip_iff_of_isSignVec _ (signVec_of_sq_eq_one s₀ s₁ s₂ hs₀ hs₁ hs₂)).mpr
      ((CubicTensor.isPosSemidef_reindex_iff T σ).mpr hpsd)
  rcases edge_zero_cases hT he01 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨hU, u01, u10, u12, u21, u02, u20, _⟩ :=
      signFlip_reindex_spec hT hij hjk hik hik2 hk2 (one_pow 2)
    exact absurd (nec_i hU (hU_psd _ _ _ hik2 hk2 (one_pow 2))
      (by rw [u01, h1, zero_mul, zero_mul]) (by rw [u10, h2, zero_mul, zero_mul])
      (by rw [u12, hjjjk]; linear_combination -hk2)
      (by rw [u21]; linear_combination hk2)
      (by rw [u02]; linear_combination hik2)
      (by rw [u20, hik_eq]; linear_combination hik2)) False.elim
  · have hP : T ![i, i, i, j] * T ![i, i, i, k] * T ![j, k, k, k] = -1 ∨
        T ![i, i, i, j] * T ![i, i, i, k] * T ![j, k, k, k] = 1 := by
      rcases h1 with ha | ha <;> rcases sq_eq_one_iff.mp hik2 with hb | hb <;>
        rcases sq_eq_one_iff.mp hk2 with hc | hc <;> norm_num [ha, hb, hc]
    rcases hP with hP_neg | hP_pos
    · have hk2' : (-T ![j, k, k, k]) ^ 2 = 1 := by linear_combination hk2
      obtain ⟨hU, u01, u10, u12, u21, u02, u20, _⟩ :=
        signFlip_reindex_spec hT hij hjk hik hik2 hk2' (one_pow 2)
      exact absurd (nec_iii hU (hU_psd _ _ _ hik2 hk2' (one_pow 2))
        (by rw [u01]; linear_combination -hP_neg) (by rw [u10, h2, zero_mul, zero_mul])
        (by rw [u12, hjjjk]; linear_combination hk2)
        (by rw [u21]; linear_combination -hk2)
        (by rw [u02]; linear_combination hik2)
        (by rw [u20, hik_eq]; linear_combination hik2)) False.elim
    · obtain ⟨hU, u01, u10, u12, u21, u02, u20, up0, up1, up2, um0, um1, um2⟩ :=
        signFlip_reindex_spec hT hij hjk hik hik2 hk2 (one_pow 2)
      obtain ⟨hm0', hm1', hm2', hp_ij, hp_jk, hp_ik⟩ :=
        nec_ii hU (hU_psd _ _ _ hik2 hk2 (one_pow 2))
          (by rw [u01]; linear_combination hP_pos) (by rw [u10, h2, zero_mul, zero_mul])
          (by rw [u12, hjjjk]; linear_combination -hk2)
          (by rw [u21]; linear_combination hk2)
          (by rw [u02]; linear_combination hik2)
          (by rw [u20, hik_eq]; linear_combination hik2)
      rw [um0] at hm0'; rw [um1] at hm1'; rw [um2] at hm2'
      rw [up0] at hp_ij; rw [up1] at hp_jk; rw [up2] at hp_ik
      obtain ⟨hp01, hp12, hp02⟩ :=
        (pair_diag_eq_one_iff_of_distinct hT.isSymmetric hij hjk hik).mp ⟨hp_ij, hp_jk, hp_ik⟩
      have hm_ijk : T ![i, i, j, k] * T ![i, i, i, j] * T ![i, i, i, k] = 1 := by
        calc T ![i, i, j, k] * T ![i, i, i, j] * T ![i, i, i, k]
            = (T ![i, i, j, k] * T ![j, k, k, k] * 1) *
                (T ![i, i, i, j] * T ![i, i, i, k] * T ![j, k, k, k]) := by
              linear_combination -(T ![i, i, j, k] * T ![i, i, i, j] * T ![i, i, i, k]) * hk2
          _ = 1 := by rw [hm0', hP_pos, one_mul]
      have hm_ijjk : T ![i, j, j, k] = 0 := by
        have hik_nz : T ![i, i, i, k] ≠ 0 := fun e ↦ by norm_num [e] at hik2
        exact (mul_eq_zero.mp (by simpa [mul_one] using hm1')).resolve_right hik_nz
      have hm_ijkk : T ![i, j, k, k] * T ![i, k, k, k] * T ![j, k, k, k] = 1 := by
        rw [hik_eq]; exact hm2'
      exact ⟨i, j, k, hij, hjk, hik, he01, he12, he02, hp01, hp12, hp02,
        hm_ijk, hm_ijkk, hP_pos, hm_ijjk, h2⟩
  · have hQ : T ![i, j, j, j] * T ![i, i, i, k] * T ![j, j, j, k] = -1 ∨
        T ![i, j, j, j] * T ![i, i, i, k] * T ![j, j, j, k] = 1 := by
      rcases h2 with ha | ha <;> rcases sq_eq_one_iff.mp hik2 with hb | hb <;>
        rcases sq_eq_one_iff.mp hjk2 with hc | hc <;> norm_num [ha, hb, hc]
    rcases hQ with hQ_neg | hQ_pos
    · have hjk2' : (-T ![j, j, j, k]) ^ 2 = 1 := by linear_combination hjk2
      obtain ⟨hU, u01, u10, u12, u21, u02, u20, _⟩ :=
        signFlip_reindex_spec hT hij hjk hik hik2 hjk2' (one_pow 2)
      exact absurd (nec_v hU (hU_psd _ _ _ hik2 hjk2' (one_pow 2))
        (by rw [u01, h1, zero_mul, zero_mul]) (by rw [u10]; linear_combination -hQ_neg)
        (by rw [u12]; linear_combination -hjk2)
        (by rw [u21, hjk_eq]; linear_combination hjk2)
        (by rw [u02]; linear_combination hik2)
        (by rw [u20, hik_eq]; linear_combination hik2)) False.elim
    · obtain ⟨hU, u01, u10, u12, u21, u02, u20, _⟩ :=
        signFlip_reindex_spec hT hij hjk hik hik2 hjk2 (one_pow 2)
      exact absurd (nec_iv hU (hU_psd _ _ _ hik2 hjk2 (one_pow 2))
        (by rw [u01, h1, zero_mul, zero_mul]) (by rw [u10]; linear_combination hQ_pos)
        (by rw [u12]; linear_combination hjk2)
        (by rw [u21, hjk_eq]; linear_combination -hjk2)
        (by rw [u02]; linear_combination hik2)
        (by rw [u20, hik_eq]; linear_combination hik2)) False.elim

/-! ### Main theorem `\label{th3.15}` -/

/-- Theorem `\label{th3.15}`: positive-semidefiniteness characterization for
`T ∈ \widehat{\mathcal{E}}_{4,3}` having one zero edge `T ![i, i, i, j] * T ![i, j, j, j] = 0`,
one negative edge `-(T ![j, j, j, k] * T ![j, k, k, k]) = 1`, and one positive edge
`T ![i, i, i, k] * T ![i, k, k, k] = 1`. -/
theorem th3_15 {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T)
    (hedge : ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
      T ![i, i, i, j] * T ![i, j, j, j] = 0 ∧
      -(T ![j, j, j, k] * T ![j, k, k, k]) = 1 ∧
      T ![i, i, i, k] * T ![i, k, k, k] = 1) :
    T.IsPosSemidef ↔
      ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
        T ![i, i, i, j] * T ![i, j, j, j] = 0 ∧
        -(T ![j, j, j, k] * T ![j, k, k, k]) = 1 ∧
        T ![i, i, i, k] * T ![i, k, k, k] = 1 ∧
        T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1 ∧
        T ![i, i, j, k] * T ![i, i, i, j] * T ![i, i, i, k] = 1 ∧
        T ![i, j, k, k] * T ![i, k, k, k] * T ![j, k, k, k] = 1 ∧
        T ![i, i, i, j] * T ![i, i, i, k] * T ![j, k, k, k] = 1 ∧
        T ![i, j, j, k] = 0 ∧ T ![i, j, j, j] = 0 := by
  refine ⟨th3_15_mp hT hedge, ?_⟩
  rintro ⟨i, j, k, hij, hjk, hik, _, he12, he02, hp01, hp12, hp02, hm0, hm2, hed, hm1, hj0⟩
  obtain ⟨_, hk2, _⟩ := edge_neg_one hT he12
  obtain ⟨hik2, _, hik_eq⟩ := edge_pos_one hT he02
  have hjjjk : T ![j, j, j, k] = -T ![j, k, k, k] := by linarith
  obtain ⟨hij2, _, _⟩ :=
    sq_eq_one_of_mul_three_eq_one (hT.entry_mem _) (hT.entry_mem _) (hT.entry_mem _) hed
  obtain ⟨hp_ij, hp_jk, hp_ik⟩ :=
    (pair_diag_eq_one_iff_of_distinct hT.isSymmetric hij hjk hik).mpr ⟨hp01, hp12, hp02⟩
  let σ := permFin3 i j k hij hjk hik
  have hsv := signVec_of_sq_eq_one (T ![i, i, i, k]) (T ![j, k, k, k]) 1 hik2 hk2 (one_pow 2)
  obtain ⟨hU, u01, u10, u12, u21, u02, u20, up0, up1, up2, um0, um1, um2⟩ :=
    signFlip_reindex_spec hT hij hjk hik hik2 hk2 (one_pow 2)
  have um0_eq : ((T.reindex σ).signFlip ![T ![i, i, i, k], T ![j, k, k, k], 1]) ![0, 0, 1, 2] =
      1 := by
    rw [um0]
    calc T ![i, i, j, k] * T ![j, k, k, k] * 1
        = (T ![i, i, j, k] * T ![i, i, i, j] * T ![i, i, i, k]) *
            (T ![i, i, i, j] * T ![i, i, i, k] * T ![j, k, k, k]) := by
          linear_combination -(T ![i, i, j, k] * T ![j, k, k, k] * T ![i, i, i, k] ^ 2) * hij2 -
            (T ![i, i, j, k] * T ![j, k, k, k]) * hik2
      _ = 1 := by rw [hm0, hed, one_mul]
  refine isPosSemidef_of_signFlip_reindex σ hsv (norm_th3_15_isPosSemidef hU
    (by rw [u01]; linear_combination hed) (by rw [u10, hj0, zero_mul, zero_mul])
    (by rw [u12, hjjjk]; linear_combination -hk2) (by rw [u21]; linear_combination hk2)
    (by rw [u02]; linear_combination hik2) (by rw [u20, hik_eq]; linear_combination hik2)
    (by rw [up0, hp_ij]) (by rw [up1, hp_jk]) (by rw [up2, hp_ik])
    um0_eq (by rw [um1, hm1, zero_mul, zero_mul]) (by rw [um2, ← hik_eq]; linear_combination hm2))

/-! ### Remark `\label{r1}`: `(1, 1, -1)`, `(-1, -1, -1)`, and `(1, 1, 0)` edge signatures -/

private lemma r1_case1_norm {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U)
    (h01 : U ![0, 0, 0, 1] = 1) (h10 : U ![0, 1, 1, 1] = 1)
    (h12 : U ![1, 1, 1, 2] = 1) (h21 : U ![1, 2, 2, 2] = 1)
    (h02 : U ![0, 0, 0, 2] = 1) (h20 : U ![0, 2, 2, 2] = -1)
    (hp0 : U ![0, 0, 1, 1] = 1) (hp1 : U ![1, 1, 2, 2] = 1) (hp2 : U ![0, 0, 2, 2] = 1) :
    ∃ x : Fin 3 → ℝ, U.homogForm x < 0 :=
  refute5_exists_neg_Z hU 1 1 1 1 1 (-1) 1 1 1
    (by simpa using h01) (by simpa using h10) (by simpa using h12) (by simpa using h21)
    (by simpa using h02) (by simpa using h20) (by simpa using hp0) (by simpa using hp1)
    (by simpa using hp2) (-1, 3, -1) (-3, 1, 1) (-1, -1, 1) (-1, 3, -1) (-1, 3, -1) rfl

private lemma r1_case1_ordered {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (he01 : T ![i, i, i, j] * T ![i, j, j, j] = 1)
    (he12 : T ![j, j, j, k] * T ![j, k, k, k] = 1)
    (he02 : -(T ![i, i, i, k] * T ![i, k, k, k]) = 1)
    (hprod : T ![i, i, i, k] * T ![i, i, i, j] * T ![j, j, j, k] = 1) :
    ∃ x : Fin 3 → ℝ, T.homogForm x < 0 := by
  rcases pair_diag_eq_one_or_exists_neg hT hij (Or.inl fun e ↦ by simp [e] at he01) with
    hp_ij | hneg
  · rcases pair_diag_eq_one_or_exists_neg hT hjk (Or.inl fun e ↦ by simp [e] at he12) with
      hp_jk | hneg
    · rcases pair_diag_eq_one_or_exists_neg hT hik (Or.inl fun e ↦ by simp [e] at he02) with
        hp_ik | hneg
      · obtain ⟨hij2, _, hij_eq⟩ := edge_pos_one hT he01
        obtain ⟨hjk2, _, hjk_eq⟩ := edge_pos_one hT he12
        obtain ⟨_, _, hik_eq⟩ := edge_neg_one hT he02
        have s2_sq : (T ![i, i, i, j] * T ![j, j, j, k]) ^ 2 = 1 := by
          rw [mul_pow, hij2, hjk2, mul_one]
        let σ := permFin3 i j k hij hjk hik
        obtain ⟨hU, u01, u10, u12, u21, u02, u20, up0, up1, up2, _⟩ :=
          signFlip_reindex_spec hT hij hjk hik (one_pow 2) hij2 s2_sq
        refine exists_homogForm_neg_of_signFlip_reindex σ
          ![1, T ![i, i, i, j], T ![i, i, i, j] * T ![j, j, j, k]]
          (r1_case1_norm hU (by rw [u01]; linear_combination hij2)
            (by rw [u10, hij_eq]; linear_combination hij2)
            (by rw [u12]; linear_combination T ![j, j, j, k] ^ 2 * hij2 + hjk2)
            (by rw [u21, hjk_eq]; linear_combination T ![j, j, j, k] ^ 2 * hij2 + hjk2)
            (by rw [u02]; linear_combination hprod)
            (by rw [u20, hik_eq]; linear_combination -hprod)
            (by rw [up0, hp_ij]) (by rw [up1, hp_jk]) (by rw [up2, hp_ik]))
      · exact hneg
    · exact hneg
  · exact hneg

private lemma r1_case2_norm {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U)
    (h01 : U ![0, 0, 0, 1] = 1) (h10 : U ![0, 1, 1, 1] = -1)
    (h12 : U ![1, 1, 1, 2] = 1) (h21 : U ![1, 2, 2, 2] = -1)
    (h02 : U ![0, 0, 0, 2] = 1) (h20 : U ![0, 2, 2, 2] = -1)
    (hp0 : U ![0, 0, 1, 1] = 1) (hp1 : U ![1, 1, 2, 2] = 1) (hp2 : U ![0, 0, 2, 2] = 1) :
    ∃ x : Fin 3 → ℝ, U.homogForm x < 0 :=
  refute5_exists_neg_Z hU 1 (-1) 1 (-1) 1 (-1) 1 1 1
    (by simpa using h01) (by simpa using h10) (by simpa using h12) (by simpa using h21)
    (by simpa using h02) (by simpa using h20) (by simpa using hp0) (by simpa using hp1)
    (by simpa using hp2) (-4, 1, 1) (-1, -4, 1) (-1, -1, -3) (-1, 1, -1) (-4, 1, 1) rfl

private lemma r1_case2_ordered {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (he01 : -(T ![i, i, i, j] * T ![i, j, j, j]) = 1)
    (he12 : -(T ![j, j, j, k] * T ![j, k, k, k]) = 1)
    (he02 : -(T ![i, i, i, k] * T ![i, k, k, k]) = 1)
    (hprod : T ![j, j, j, k] * T ![i, i, i, j] * T ![i, i, i, k] = 1) :
    ∃ x : Fin 3 → ℝ, T.homogForm x < 0 := by
  rcases pair_diag_eq_one_or_exists_neg hT hij (Or.inl fun e ↦ by simp [e] at he01) with
    hp_ij | hneg
  · rcases pair_diag_eq_one_or_exists_neg hT hjk (Or.inl fun e ↦ by simp [e] at he12) with
      hp_jk | hneg
    · rcases pair_diag_eq_one_or_exists_neg hT hik (Or.inl fun e ↦ by simp [e] at he02) with
        hp_ik | hneg
      · obtain ⟨hij2, _, hij_eq⟩ := edge_neg_one hT he01
        obtain ⟨_, _, hjk_eq⟩ := edge_neg_one hT he12
        obtain ⟨hik2, _, hik_eq⟩ := edge_neg_one hT he02
        let σ := permFin3 i j k hij hjk hik
        obtain ⟨hU, u01, u10, u12, u21, u02, u20, up0, up1, up2, _⟩ :=
          signFlip_reindex_spec hT hij hjk hik (one_pow 2) hij2 hik2
        refine exists_homogForm_neg_of_signFlip_reindex σ
          ![1, T ![i, i, i, j], T ![i, i, i, k]]
          (r1_case2_norm hU (by rw [u01]; linear_combination hij2)
            (by rw [u10, hij_eq]; linear_combination -hij2)
            (by rw [u12]; linear_combination hprod)
            (by rw [u21, hjk_eq]; linear_combination -hprod)
            (by rw [u02]; linear_combination hik2)
            (by rw [u20, hik_eq]; linear_combination -hik2)
            (by rw [up0, hp_ij]) (by rw [up1, hp_jk]) (by rw [up2, hp_ik]))
      · exact hneg
    · exact hneg
  · exact hneg

private lemma r1_case3_norm {U : CubicTensor 4 3 ℝ} (hU : InHatSetE U)
    (h01 : U ![0, 0, 0, 1] = 1) (h10 : U ![0, 1, 1, 1] = 1)
    (h12 : U ![1, 1, 1, 2] = 1) (h21 : U ![1, 2, 2, 2] = 1)
    (hp0 : U ![0, 0, 1, 1] = 1) (hp1 : U ![1, 1, 2, 2] = 1)
    (hcase : (U ![0, 0, 0, 2] = 0 ∧ U ![0, 2, 2, 2] = 0 ∧ U ![0, 0, 2, 2] = 0) ∨
      (U ![0, 0, 0, 2] = 0 ∧ U ![0, 2, 2, 2] = 0 ∧ U ![0, 0, 2, 2] = 1) ∨
      (U ![0, 0, 0, 2] = 1 ∧ U ![0, 2, 2, 2] = 0 ∧ U ![0, 0, 2, 2] = 1) ∨
      (U ![0, 0, 0, 2] = -1 ∧ U ![0, 2, 2, 2] = 0 ∧ U ![0, 0, 2, 2] = 1)) :
    ∃ x : Fin 3 → ℝ, U.homogForm x < 0 := by
  rcases hcase with ⟨h02, h20, hp2⟩ | ⟨h02, h20, hp2⟩ | ⟨h02, h20, hp2⟩ | ⟨h02, h20, hp2⟩
  · exact refute5_exists_neg_Z hU 1 1 1 1 0 0 1 1 0
      (by simpa using h01) (by simpa using h10) (by simpa using h12) (by simpa using h21)
      (by simpa using h02) (by simpa using h20) (by simpa using hp0) (by simpa using hp1)
      (by simpa using hp2) (-1, 3, -1) (-3, 2, 1) (-1, -1, 1) (-1, 3, -1) (-1, 3, -1) rfl
  · exact refute5_exists_neg_Z hU 1 1 1 1 0 0 1 1 1
      (by simpa using h01) (by simpa using h10) (by simpa using h12) (by simpa using h21)
      (by simpa using h02) (by simpa using h20) (by simpa using hp0) (by simpa using hp1)
      (by simpa using hp2) (-1, 3, -1) (-4, 3, 1) (-1, -1, 1) (-1, 3, -1) (-1, 3, -1) rfl
  · exact refute5_exists_neg_Z hU 1 1 1 1 1 0 1 1 1
      (by simpa using h01) (by simpa using h10) (by simpa using h12) (by simpa using h21)
      (by simpa using h02) (by simpa using h20) (by simpa using hp0) (by simpa using hp1)
      (by simpa using hp2) (-1, 3, -1) (-3, 1, 1) (-1, -1, 1) (-1, 3, -1) (-1, 3, -1) rfl
  · exact refute5_exists_neg_Z hU 1 1 1 1 (-1) 0 1 1 1
      (by simpa using h01) (by simpa using h10) (by simpa using h12) (by simpa using h21)
      (by simpa using h02) (by simpa using h20) (by simpa using hp0) (by simpa using hp1)
      (by simpa using hp2) (-3, 1, -1) (-4, 3, 1) (-1, 2, -1) (-1, -2, 3) (-3, 1, -1) rfl

private lemma r1_case3_ordered {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (he01 : T ![i, i, i, j] * T ![i, j, j, j] = 1)
    (he12 : T ![j, j, j, k] * T ![j, k, k, k] = 1)
    (hk0 : T ![i, k, k, k] = 0) :
    ∃ x : Fin 3 → ℝ, T.homogForm x < 0 := by
  rcases pair_diag_eq_one_or_exists_neg hT hij (Or.inl fun e ↦ by simp [e] at he01) with
    hp_ij | hneg
  · rcases pair_diag_eq_one_or_exists_neg hT hjk (Or.inl fun e ↦ by simp [e] at he12) with
      hp_jk | hneg
    · by_cases hok : (T ![i, i, k, k] = 0 ∧ T ![i, i, i, k] = 0 ∧ T ![i, k, k, k] = 0) ∨
          T ![i, i, k, k] = 1
      · obtain ⟨hij2, _, hij_eq⟩ := edge_pos_one hT he01
        obtain ⟨hjk2, _, hjk_eq⟩ := edge_pos_one hT he12
        have s2_sq : (T ![i, i, i, j] * T ![j, j, j, k]) ^ 2 = 1 := by
          rw [mul_pow, hij2, hjk2, mul_one]
        let σ := permFin3 i j k hij hjk hik
        set U := (T.reindex σ).signFlip ![1, T ![i, i, i, j], T ![i, i, i, j] * T ![j, j, j, k]]
        obtain ⟨hU, u01, u10, u12, u21, u02, u20, up0, up1, up2, _⟩ :=
          signFlip_reindex_spec hT hij hjk hik (one_pow 2) hij2 s2_sq
        have u20_0 : U ![0, 2, 2, 2] = 0 := by
          dsimp only [U]; rw [u20, hk0, zero_mul, zero_mul]
        have u_case : (U ![0, 0, 0, 2] = 0 ∧ U ![0, 2, 2, 2] = 0 ∧ U ![0, 0, 2, 2] = 0) ∨
            (U ![0, 0, 0, 2] = 0 ∧ U ![0, 2, 2, 2] = 0 ∧ U ![0, 0, 2, 2] = 1) ∨
            (U ![0, 0, 0, 2] = 1 ∧ U ![0, 2, 2, 2] = 0 ∧ U ![0, 0, 2, 2] = 1) ∨
            (U ![0, 0, 0, 2] = -1 ∧ U ![0, 2, 2, 2] = 0 ∧ U ![0, 0, 2, 2] = 1) := by
          rcases hok with ⟨hc0, ha0, _⟩ | hc1
          · exact Or.inl ⟨by dsimp only [U]; rw [u02, ha0, zero_mul, zero_mul], u20_0,
              by dsimp only [U]; rw [up2, hc0]⟩
          · rcases hU.entry_mem ![0, 0, 0, 2] with ha | ha | ha
            · exact Or.inr (Or.inr (Or.inr ⟨ha, u20_0, by dsimp only [U]; rw [up2, hc1]⟩))
            · exact Or.inr (Or.inl ⟨ha, u20_0, by dsimp only [U]; rw [up2, hc1]⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨ha, u20_0, by dsimp only [U]; rw [up2, hc1]⟩))
        refine exists_homogForm_neg_of_signFlip_reindex σ
          ![1, T ![i, i, i, j], T ![i, i, i, j] * T ![j, j, j, k]]
          (r1_case3_norm hU (by rw [u01]; linear_combination hij2)
            (by rw [u10, hij_eq]; linear_combination hij2)
            (by rw [u12]; linear_combination T ![j, j, j, k] ^ 2 * hij2 + hjk2)
            (by rw [u21, hjk_eq]; linear_combination T ![j, j, j, k] ^ 2 * hij2 + hjk2)
            (by rw [up0, hp_ij]) (by rw [up1, hp_jk]) u_case)
      · exact exists_homogForm_neg_subtensor2 hT hik hok
    · exact hneg
  · exact hneg

private lemma mul_three_sq_one {a b c : ℝ} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hc : c ^ 2 = 1) :
    a * b * c = -1 ∨ a * b * c = 1 := by
  rcases sq_eq_one_iff.mp ha with rfl | rfl <;> rcases sq_eq_one_iff.mp hb with rfl | rfl <;>
    rcases sq_eq_one_iff.mp hc with rfl | rfl <;> norm_num

/-- Remark `\label{r1}` (witness version): any `T ∈ \widehat{\mathcal{E}}_{4,3}` whose edge
products take one of the three excluded signatures `(1, 1, -1)`, `(-1, -1, -1)`, or `(1, 1, 0)`
attains a strictly negative homogeneous form value `T.homogForm x < 0`. -/
theorem r1_exists_neg {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T)
    (hedge : ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
      ((T ![i, i, i, j] * T ![i, j, j, j] = 1 ∧
        T ![j, j, j, k] * T ![j, k, k, k] = 1 ∧
        -(T ![i, i, i, k] * T ![i, k, k, k]) = 1) ∨
       (T ![i, i, i, j] * T ![i, j, j, j] = -1 ∧
        T ![j, j, j, k] * T ![j, k, k, k] = -1 ∧
        T ![i, i, i, k] * T ![i, k, k, k] = -1) ∨
       (T ![i, i, i, j] * T ![i, j, j, j] = 1 ∧
        T ![j, j, j, k] * T ![j, k, k, k] = 1 ∧
        T ![i, i, i, k] * T ![i, k, k, k] = 0))) :
    ∃ x : Fin 3 → ℝ, T.homogForm x < 0 := by
  rcases hedge with ⟨i, j, k, hij, hjk, hik, hcase⟩
  have hsym := hT.isSymmetric
  rcases hcase with ⟨he01, he12, he02⟩ | ⟨he01, he12, he02⟩ | ⟨he01, he12, he02⟩
  · obtain ⟨hij2, _, hij_eq⟩ := edge_pos_one hT he01
    obtain ⟨hjk2, _, hjk_eq⟩ := edge_pos_one hT he12
    obtain ⟨hik2, _, hik_eq⟩ := edge_neg_one hT he02
    rcases mul_three_sq_one hik2 hij2 hjk2 with hp_neg | hp_pos
    · exact r1_case1_ordered hT hjk.symm hij.symm hik.symm
        (by rw [← symm_ijjj hsym j k, symm_ijjj hsym k j, mul_comm]; exact he12)
        (by rw [← symm_ijjj hsym i j, symm_ijjj hsym j i, mul_comm]; exact he01)
        (by rw [← symm_ijjj hsym i k, symm_ijjj hsym k i, mul_comm]; exact he02)
        (by rw [← symm_ijjj hsym i k, ← symm_ijjj hsym j k, ← symm_ijjj hsym i j,
              hik_eq, hjk_eq, hij_eq]; linear_combination -hp_neg)
    · exact r1_case1_ordered hT hij hjk hik he01 he12 he02 hp_pos
  · have he01' : -(T ![i, i, i, j] * T ![i, j, j, j]) = 1 := by linarith
    have he12' : -(T ![j, j, j, k] * T ![j, k, k, k]) = 1 := by linarith
    have he02' : -(T ![i, i, i, k] * T ![i, k, k, k]) = 1 := by linarith
    obtain ⟨hij2, _, hij_eq⟩ := edge_neg_one hT he01'
    obtain ⟨hjk2, _, _⟩ := edge_neg_one hT he12'
    obtain ⟨hik2, _, _⟩ := edge_neg_one hT he02'
    rcases mul_three_sq_one hjk2 hij2 hik2 with hp_neg | hp_pos
    · exact r1_case2_ordered hT hij.symm hik hjk
        (by rw [← symm_ijjj hsym i j, symm_ijjj hsym j i, mul_comm]; exact he01') he02' he12'
        (by rw [← symm_ijjj hsym i j, hij_eq]; linear_combination -hp_neg)
    · exact r1_case2_ordered hT hij hjk hik he01' he12' he02' hp_pos
  · rcases edge_zero_cases hT he02 with ⟨_, hk0⟩ | ⟨_, hk0⟩ | ⟨hi0, _⟩
    · exact r1_case3_ordered hT hij hjk hik he01 he12 hk0
    · exact r1_case3_ordered hT hij hjk hik he01 he12 hk0
    · exact r1_case3_ordered hT hjk.symm hij.symm hik.symm
        (by rw [← symm_ijjj hsym j k, symm_ijjj hsym k j, mul_comm]; exact he12)
        (by rw [← symm_ijjj hsym i j, symm_ijjj hsym j i, mul_comm]; exact he01)
        (by rw [symm_ijjj hsym k i]; exact hi0)

/-- Remark `\label{r1}`: any `T ∈ \widehat{\mathcal{E}}_{4,3}` whose edge products take one of
the three excluded signatures `(1, 1, -1)`, `(-1, -1, -1)`, or `(1, 1, 0)` is not positive
semidefinite. -/
theorem r1 {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T)
    (hedge : ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
      ((T ![i, i, i, j] * T ![i, j, j, j] = 1 ∧
        T ![j, j, j, k] * T ![j, k, k, k] = 1 ∧
        -(T ![i, i, i, k] * T ![i, k, k, k]) = 1) ∨
       (T ![i, i, i, j] * T ![i, j, j, j] = -1 ∧
        T ![j, j, j, k] * T ![j, k, k, k] = -1 ∧
        T ![i, i, i, k] * T ![i, k, k, k] = -1) ∨
       (T ![i, i, i, j] * T ![i, j, j, j] = 1 ∧
        T ![j, j, j, k] * T ![j, k, k, k] = 1 ∧
        T ![i, i, i, k] * T ![i, k, k, k] = 0))) :
    ¬ T.IsPosSemidef :=
  let ⟨_, hx⟩ := r1_exists_neg hT hedge
  not_isPosSemidef_of_homogForm_neg hx

end Papers.arxiv_2503_03127
