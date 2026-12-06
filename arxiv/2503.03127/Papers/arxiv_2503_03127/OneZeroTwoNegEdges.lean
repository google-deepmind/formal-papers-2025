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
# One Zero Edge and Two Negative Edges in `\widehat{\mathcal{E}}_{4,3}`

Formalization of the positive-semidefiniteness and positive-definiteness characterizations for
tensors `T ∈ \widehat{\mathcal{E}}_{4,3}` having one zero edge `t_{iiij} t_{ijjj} = 0` and two
negative edges `t_{jjjk} t_{jkkk} = t_{iiik} t_{ikkk} = -1`, together with a concrete counterexample
showing that the factor `t_{iijk} t_{iiij} t_{iiik} = 1` in clause `(b)` must distribute over both
disjuncts.

## Main declarations

* `th3_12`: positive-semidefiniteness iff criterion under one zero edge and two negative edges.
* `cor3`: positive-definiteness iff criterion under one zero edge and two negative edges.
* `erratum1Counterexample`, `erratum1Counterexample_inHatSetE`,
  `erratum1Counterexample_homogForm_neg`, `erratum1Counterexample_not_isPosSemidef`,
  `erratum1Counterexample_not_isPosDef`: explicit symmetric tensor in `\widehat{\mathcal{E}}_{4,3}`
  whose quartic form evaluates to `-1487` at `![6, 4, -3]`.
* `th3_12_unscoped_counterexample`, `cor3_unscoped_counterexample`, `th3_12_unscoped_not_iff`,
  `cor3_unscoped_not_iff`: formal refutations of the unparenthesized reading of clause `(b)`.

## Source correspondence

* `main.tex` (`arXiv:2503.03127`, lines 1211--1454):
  - `\label{th3.12}` -> `th3_12`
  - `\label{cor3}` -> `cor3`

## Formalization Notes

In `\label{th3.12}`(b) and `\label{cor3}`(b) (`main.tex`, lines
1215 and 1451), the unparenthesized phrasing `t_{iijk}t_{iiij}t_{iiik}=1, t_{ijjk}=t_{ijkk}=0 or
t_{iijk}t_{ijjk}t_{ijkk}=1 with t_{iiij}t_{ijkk}=1` becomes false if `t_{iijk}t_{iiij}t_{iiik}=1`
is scoped only to the first disjunct `t_{ijjk}=t_{ijkk}=0`, as witnessed by
`erratum1Counterexample`. Factoring `t_{iijk}t_{iiij}t_{iiik}=1` across both disjuncts restores
equivalence in `th3_12` and `cor3`.
-/

@[expose] public section

namespace Papers.arxiv_2503_03127

open CubicTensor

/-! ### Private algebraic, symmetry, and normalization helpers -/

private lemma edge_neg_one {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T) {a b : Fin 3}
    (h : T ![a, a, a, b] * T ![a, b, b, b] = -1) :
    T ![a, a, a, b] ^ 2 = 1 ∧ T ![a, b, b, b] ^ 2 = 1 ∧ T ![a, b, b, b] = -T ![a, a, a, b] := by
  rcases hT.entry_mem ![a, a, a, b] with ha | ha | ha <;>
    rcases hT.entry_mem ![a, b, b, b] with hb | hb | hb <;>
    (rw [ha, hb] at h ⊢; norm_num at h) <;> norm_num

private lemma sq_eq_one_of_mul_three_eq_one {a b c : ℝ}
    (ha : a = -1 ∨ a = 0 ∨ a = 1) (hb : b = -1 ∨ b = 0 ∨ b = 1)
    (hc : c = -1 ∨ c = 0 ∨ c = 1) (habc : a * b * c = 1) :
    a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ c ^ 2 = 1 := by
  have hsq (x : ℝ) (hx : x = -1 ∨ x = 0 ∨ x = 1) (hne : x ≠ 0) : x ^ 2 = 1 := by
    rcases hx with rfl | rfl | rfl <;> simp_all
  exact ⟨hsq _ ha fun e ↦ by simp [e] at habc,
    hsq _ hb fun e ↦ by simp [e] at habc, hsq _ hc fun e ↦ by simp [e] at habc⟩

private lemma mul_three_eq_one_iff_eq_mul {a b c : ℝ} (hb : b ^ 2 = 1) (hc : c ^ 2 = 1) :
    a * b * c = 1 ↔ a = b * c := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; linear_combination c ^ 2 * hb + hc⟩
  calc a = a * (b ^ 2 * c ^ 2) := by rw [hb, hc, mul_one, mul_one]
    _ = (a * b * c) * (b * c) := by ring
    _ = b * c := by rw [h, one_mul]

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
    (i j : Fin 3) (hne : T ![i, i, i, j] ≠ 0) : T ![i, i, j, j] = 1 :=
  (eq2 hT hpsd).elim (fun ⟨_, h0, _⟩ ↦ absurd h0 hne) id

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

private lemma signFlip_vec3_entries (T : CubicTensor 4 3 ℝ) {s₀ s₁ s₂ : ℝ}
    (h₀ : s₀ ^ 2 = 1) (h₁ : s₁ ^ 2 = 1) (h₂ : s₂ ^ 2 = 1) :
    (T.signFlip ![s₀, s₁, s₂]) ![0, 0, 0, 1] = T ![0, 0, 0, 1] * s₀ * s₁ ∧
    (T.signFlip ![s₀, s₁, s₂]) ![0, 1, 1, 1] = T ![0, 1, 1, 1] * s₀ * s₁ ∧
    (T.signFlip ![s₀, s₁, s₂]) ![1, 1, 1, 2] = T ![1, 1, 1, 2] * s₁ * s₂ ∧
    (T.signFlip ![s₀, s₁, s₂]) ![1, 2, 2, 2] = T ![1, 2, 2, 2] * s₁ * s₂ ∧
    (T.signFlip ![s₀, s₁, s₂]) ![0, 0, 0, 2] = T ![0, 0, 0, 2] * s₀ * s₂ ∧
    (T.signFlip ![s₀, s₁, s₂]) ![0, 2, 2, 2] = T ![0, 2, 2, 2] * s₀ * s₂ ∧
    (T.signFlip ![s₀, s₁, s₂]) ![0, 0, 1, 1] = T ![0, 0, 1, 1] ∧
    (T.signFlip ![s₀, s₁, s₂]) ![1, 1, 2, 2] = T ![1, 1, 2, 2] ∧
    (T.signFlip ![s₀, s₁, s₂]) ![0, 0, 2, 2] = T ![0, 0, 2, 2] ∧
    (T.signFlip ![s₀, s₁, s₂]) ![0, 0, 1, 2] = T ![0, 0, 1, 2] * s₁ * s₂ ∧
    (T.signFlip ![s₀, s₁, s₂]) ![0, 1, 1, 2] = T ![0, 1, 1, 2] * s₀ * s₂ ∧
    (T.signFlip ![s₀, s₁, s₂]) ![0, 1, 2, 2] = T ![0, 1, 2, 2] * s₀ * s₁ := by
  have c0 : (![s₀, s₁, s₂] : Fin 3 → ℝ) 0 = s₀ := rfl
  have c1 : (![s₀, s₁, s₂] : Fin 3 → ℝ) 1 = s₁ := rfl
  have c2 : (![s₀, s₁, s₂] : Fin 3 → ℝ) 2 = s₂ := rfl
  simp only [signFlip_four_apply, c0, c1, c2]
  exact ⟨by linear_combination (T ![0, 0, 0, 1] * s₀ * s₁) * h₀,
    by linear_combination (T ![0, 1, 1, 1] * s₀ * s₁) * h₁,
    by linear_combination (T ![1, 1, 1, 2] * s₁ * s₂) * h₁,
    by linear_combination (T ![1, 2, 2, 2] * s₁ * s₂) * h₂,
    by linear_combination (T ![0, 0, 0, 2] * s₀ * s₂) * h₀,
    by linear_combination (T ![0, 2, 2, 2] * s₀ * s₂) * h₂,
    by linear_combination (T ![0, 0, 1, 1] * s₁ ^ 2) * h₀ + T ![0, 0, 1, 1] * h₁,
    by linear_combination (T ![1, 1, 2, 2] * s₂ ^ 2) * h₁ + T ![1, 1, 2, 2] * h₂,
    by linear_combination (T ![0, 0, 2, 2] * s₂ ^ 2) * h₀ + T ![0, 0, 2, 2] * h₂,
    by linear_combination (T ![0, 0, 1, 2] * s₁ * s₂) * h₀,
    by linear_combination (T ![0, 1, 1, 2] * s₀ * s₂) * h₁,
    by linear_combination (T ![0, 1, 2, 2] * s₀ * s₁) * h₂⟩

private lemma reindex_perm_entries (T : CubicTensor 4 3 ℝ) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    let U := T.reindex (permFin3 i j k hij hjk hik)
    U ![0, 0, 0, 1] = T ![i, i, i, j] ∧ U ![0, 1, 1, 1] = T ![i, j, j, j] ∧
    U ![1, 1, 1, 2] = T ![j, j, j, k] ∧ U ![1, 2, 2, 2] = T ![j, k, k, k] ∧
    U ![0, 0, 0, 2] = T ![i, i, i, k] ∧ U ![0, 2, 2, 2] = T ![i, k, k, k] ∧
    U ![0, 0, 1, 1] = T ![i, i, j, j] ∧ U ![1, 1, 2, 2] = T ![j, j, k, k] ∧
    U ![0, 0, 2, 2] = T ![i, i, k, k] ∧ U ![0, 0, 1, 2] = T ![i, i, j, k] ∧
    U ![0, 1, 1, 2] = T ![i, j, j, k] ∧ U ![0, 1, 2, 2] = T ![i, j, k, k] := by
  simp only [reindex_four_apply, permFin3_zero, permFin3_one, permFin3_two, and_self]

/-! ### Sufficiency certificates at normalized indices `(0, 1, 2)` -/

private lemma caseA_one_isPosDef {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T)
    (h12n : T ![1, 1, 1, 2] * T ![1, 2, 2, 2] = -1)
    (h02n : T ![0, 0, 0, 2] * T ![0, 2, 2, 2] = -1)
    (h01 : T ![0, 0, 0, 1] = 0) (h10 : T ![0, 1, 1, 1] = 0)
    (hm0 : T ![0, 0, 1, 2] = 0) (hm1 : T ![0, 1, 1, 2] = 0)
    (hm2 : T ![1, 1, 1, 2] * T ![0, 0, 0, 2] * T ![0, 1, 2, 2] = 1)
    (hp0 : T ![0, 0, 1, 1] = 1) (hp1 : T ![1, 1, 2, 2] = 1) (hp2 : T ![0, 0, 2, 2] = 1) :
    T.IsPosDef := by
  obtain ⟨ha2, _, ha_neg⟩ := edge_neg_one hT h02n
  obtain ⟨hb2, _, hb_neg⟩ := edge_neg_one hT h12n
  let a := T ![0, 0, 0, 2]; let b := T ![1, 1, 1, 2]; let c := T ![0, 1, 2, 2]
  have hc_eq : T ![0, 1, 2, 2] = T ![0, 0, 0, 2] * T ![1, 1, 1, 2] := by
    calc T ![0, 1, 2, 2] = T ![0, 1, 2, 2] * (a ^ 2 * b ^ 2) := by rw [ha2, hb2, mul_one, mul_one]
      _ = (b * a * T ![0, 1, 2, 2]) * (a * b) := by ring
      _ = a * b := by rw [hm2, one_mul]
  have hform (x : Fin 3 → ℝ) : T.homogForm x =
      (x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 + 2 * a * x 0 * x 2 + 2 * b * x 1 * x 2) ^ 2 +
        (2 * x 0 * x 1 - a * x 1 * x 2 - b * x 0 * x 2) ^ 2 +
        (x 0 * x 2 + c * x 1 * x 2) ^ 2 + 2 * (x 0 ^ 2 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 2) := by
    rw [homogForm_three_eq, homogForm_inHatSetE_eval hT, h01, h10, hm0, hm1, hp0, hp1, hp2,
      ha_neg, hb_neg]
    dsimp only [a, b, c]; rw [hc_eq]
    rcases sq_eq_one_iff.mp ha2 with ha1 | ha1 <;> rcases sq_eq_one_iff.mp hb2 with hb1 | hb1 <;>
      simp only [ha1, hb1] <;> ring1
  intro x hx; rw [hform x]
  have h1 := sq_nonneg (x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 + 2 * a * x 0 * x 2 + 2 * b * x 1 * x 2)
  have h2 := sq_nonneg (2 * x 0 * x 1 - a * x 1 * x 2 - b * x 0 * x 2)
  have h3 := sq_nonneg (x 0 * x 2 + c * x 1 * x 2)
  have h4 : 0 ≤ 2 * (x 0 ^ 2 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 2) := by positivity
  refine lt_of_le_of_ne (by linarith) fun heq ↦ hx ?_
  have hs1 : x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 + 2 * a * x 0 * x 2 + 2 * b * x 1 * x 2 = 0 :=
    sq_eq_zero_iff.mp (by linarith)
  have hx2 : x 2 = 0 := by
    by_contra hz2
    have h0 : x 0 = 0 := (mul_eq_zero.mp (sq_eq_zero_iff.mp
      (by linarith [sq_nonneg (x 0 * x 2), sq_nonneg (x 1 * x 2)]))).resolve_right hz2
    have h1 : x 1 = 0 := (mul_eq_zero.mp (sq_eq_zero_iff.mp
      (by linarith [sq_nonneg (x 0 * x 2), sq_nonneg (x 1 * x 2)]))).resolve_right hz2
    simp only [h0, h1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      zero_sub, mul_zero, zero_mul] at hs1
    exact hz2 (sq_eq_zero_iff.mp (neg_eq_zero.mp hs1))
  have hx01 : x 0 ^ 2 + x 1 ^ 2 = 0 := by simpa [hx2] using hs1
  have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (x 0), sq_nonneg (x 1)])
  have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (x 0), sq_nonneg (x 1)])
  funext k; fin_cases k <;> assumption

private lemma caseA_zero_isPosSemidef_and_not_isPosDef {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T)
    (h12n : T ![1, 1, 1, 2] * T ![1, 2, 2, 2] = -1)
    (h02n : T ![0, 0, 0, 2] * T ![0, 2, 2, 2] = -1)
    (h01 : T ![0, 0, 0, 1] = 0) (h10 : T ![0, 1, 1, 1] = 0)
    (hm0 : T ![0, 0, 1, 2] = 0) (hm1 : T ![0, 1, 1, 2] = 0)
    (hm2 : T ![1, 1, 1, 2] * T ![0, 0, 0, 2] * T ![0, 1, 2, 2] = 1)
    (hp0 : T ![0, 0, 1, 1] = 0) (hp1 : T ![1, 1, 2, 2] = 1) (hp2 : T ![0, 0, 2, 2] = 1) :
    T.IsPosSemidef ∧ ¬ T.IsPosDef := by
  obtain ⟨ha2, _, ha_neg⟩ := edge_neg_one hT h02n
  obtain ⟨hb2, _, hb_neg⟩ := edge_neg_one hT h12n
  have ha2' : (-T ![0, 0, 0, 2]) ^ 2 = 1 := by linear_combination ha2
  have hs := signVec_of_sq_eq_one (-T ![0, 0, 0, 2]) (T ![1, 1, 1, 2]) 1 ha2' hb2 (one_pow 2)
  let U := T.signFlip ![-T ![0, 0, 0, 2], T ![1, 1, 1, 2], 1]
  have hU : InHatSetE U := hT.signFlip (by decide : Even 4) hs
  obtain ⟨e01, e10, e12, e21, e02, e20, ep0, ep1, ep2, em0, em1, em2⟩ :=
    signFlip_vec3_entries T ha2' hb2 (one_pow 2)
  have hUform (x : Fin 3 → ℝ) : 3 * U.homogForm x =
      (x 0 ^ 2 + x 1 ^ 2 - 4 * x 0 * x 2 + 4 * x 1 * x 2 - x 2 ^ 2) ^ 2 +
        2 * (x 0 * x 1 - x 0 * x 2 + x 1 * x 2 - x 2 ^ 2) ^ 2 +
        2 * (x 0 ^ 2 - x 1 ^ 2 - x 0 * x 2 - x 1 * x 2) ^ 2 := by
    rw [homogForm_three_eq, homogForm_inHatSetE_eval hU]; dsimp only [U]
    rw [e01, e10, e12, e21, e02, e20, ep0, ep1, ep2, em0, em1, em2,
      h01, h10, hm0, hm1, hp0, hp1, hp2, ha_neg, hb_neg]
    linear_combination -12 * (x 0 ^ 3 * x 2 - x 0 * x 2 ^ 3) * ha2 +
      12 * (x 1 ^ 3 * x 2 - x 1 * x 2 ^ 3) * hb2 - 36 * (x 0 * x 1 * x 2 ^ 2) * hm2
  have hUpsd : U.IsPosSemidef := fun x ↦
    by linarith [show 0 ≤ 3 * U.homogForm x by rw [hUform x]; positivity]
  have hUpd : ¬ U.IsPosDef := not_isPosDef_of_homogForm_nonpos (x := ![2, 1, 1])
    (vec3_ne_zero (Or.inl (by norm_num)))
    (by linarith [show 3 * U.homogForm ![2, 1, 1] = 0 by rw [hUform ![2, 1, 1]]; norm_num])
  exact ⟨(isPosSemidef_signFlip_iff_of_isSignVec T hs).mp hUpsd,
    fun hpd ↦ hUpd ((isPosDef_signFlip_iff_of_isSignVec T hs).mpr hpd)⟩

private lemma caseB_isPosDef {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T)
    (h12n : T ![1, 1, 1, 2] * T ![1, 2, 2, 2] = -1)
    (h02n : T ![0, 0, 0, 2] * T ![0, 2, 2, 2] = -1) (h10 : T ![0, 1, 1, 1] = 0)
    (hb1 : T ![0, 0, 0, 1] * T ![1, 2, 2, 2] * T ![0, 2, 2, 2] = 1)
    (hb2 : T ![0, 0, 1, 2] * T ![0, 0, 0, 1] * T ![0, 0, 0, 2] = 1)
    (hdisj : (T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0) ∨
      (T ![0, 0, 1, 2] * T ![0, 1, 1, 2] * T ![0, 1, 2, 2] = 1 ∧
        T ![0, 0, 0, 1] * T ![0, 1, 2, 2] = 1))
    (hp0 : T ![0, 0, 1, 1] = 1) (hp1 : T ![1, 1, 2, 2] = 1) (hp2 : T ![0, 0, 2, 2] = 1) :
    T.IsPosDef := by
  obtain ⟨ha2, _, ha_neg⟩ := edge_neg_one hT h02n
  obtain ⟨hb2', _, hb_neg⟩ := edge_neg_one hT h12n
  obtain ⟨h01_2, _, _⟩ :=
    sq_eq_one_of_mul_three_eq_one (hT.entry_mem _) (hT.entry_mem _) (hT.entry_mem _) hb1
  have ha2' : (-T ![0, 0, 0, 2]) ^ 2 = 1 := by linear_combination ha2
  have hb2'' : (-T ![1, 1, 1, 2]) ^ 2 = 1 := by linear_combination hb2'
  have hs := signVec_of_sq_eq_one (-T ![0, 0, 0, 2]) (-T ![1, 1, 1, 2]) 1 ha2' hb2'' (one_pow 2)
  let U := T.signFlip ![-T ![0, 0, 0, 2], -T ![1, 1, 1, 2], 1]
  have hU : InHatSetE U := hT.signFlip (by decide : Even 4) hs
  obtain ⟨e01, e10, e12, e21, e02, e20, ep0, ep1, ep2, em0, em1, em2⟩ :=
    signFlip_vec3_entries T ha2' hb2'' (one_pow 2)
  have hmul : T ![0, 0, 0, 1] * T ![1, 1, 1, 2] * T ![0, 0, 0, 2] = 1 := by
    rw [hb_neg, ha_neg] at hb1; linear_combination hb1
  have hU01 : U ![0, 0, 0, 1] = 1 := by dsimp only [U]; rw [e01]; linear_combination hmul
  have hU10 : U ![0, 1, 1, 1] = 0 := by dsimp only [U]; rw [e10, h10]; ring
  have hU12 : U ![1, 1, 1, 2] = -1 := by dsimp only [U]; rw [e12]; linear_combination -hb2'
  have hU21 : U ![1, 2, 2, 2] = 1 := by dsimp only [U]; rw [e21, hb_neg]; linear_combination hb2'
  have hU02 : U ![0, 0, 0, 2] = -1 := by dsimp only [U]; rw [e02]; linear_combination -ha2
  have hU20 : U ![0, 2, 2, 2] = 1 := by dsimp only [U]; rw [e20, ha_neg]; linear_combination ha2
  have hUp0 : U ![0, 0, 1, 1] = 1 := by dsimp only [U]; rw [ep0, hp0]
  have hUp1 : U ![1, 1, 2, 2] = 1 := by dsimp only [U]; rw [ep1, hp1]
  have hUp2 : U ![0, 0, 2, 2] = 1 := by dsimp only [U]; rw [ep2, hp2]
  have hUm0 : U ![0, 0, 1, 2] = -1 := by
    dsimp only [U]; rw [em0]
    calc T ![0, 0, 1, 2] * -T ![1, 1, 1, 2] * 1
        = -(T ![0, 0, 1, 2] * T ![0, 0, 0, 1] * T ![0, 0, 0, 2]) *
            (T ![0, 0, 0, 1] * T ![1, 1, 1, 2] * T ![0, 0, 0, 2]) := by
          linear_combination (T ![0, 0, 1, 2] * T ![1, 1, 1, 2] * T ![0, 0, 0, 2] ^ 2) * h01_2 +
            (T ![0, 0, 1, 2] * T ![1, 1, 1, 2]) * ha2
      _ = -1 := by rw [hb2, hmul]; norm_num
  have hUpd : U.IsPosDef := by
    rcases hdisj with ⟨hm1, hm2⟩ | ⟨hm12, hm22⟩
    · have hUm1 : U ![0, 1, 1, 2] = 0 := by dsimp only [U]; rw [em1, hm1]; ring
      have hUm2 : U ![0, 1, 2, 2] = 0 := by dsimp only [U]; rw [em2, hm2]; ring
      refine isPosDef_of_pow4_le_homogForm (by norm_num : (0 : ℝ) < 1 / 32) fun x ↦ ?_
      let S : ℝ := 31 / 32 * (x 0 ^ 2 - 64 / 93 * x 2 ^ 2 + 64 / 31 * x 0 * x 1 -
          64 / 31 * x 0 * x 2 - 16 / 31 * x 1 * x 2) ^ 2 +
        31 / 32 * (x 1 ^ 2 - 16 / 31 * x 2 ^ 2 - 64 / 31 * x 1 * x 2) ^ 2 +
        2249 / 8928 * (x 2 ^ 2 + 384 / 2249 * x 0 * x 1 + 5568 / 2249 * x 0 * x 2 +
          5568 / 2249 * x 1 * x 2) ^ 2 +
        129930 / 69719 * (x 0 * x 1 - 68671 / 86620 * x 0 * x 2 + 32272 / 64965 * x 1 * x 2) ^ 2 +
        254129 / 519720 * (x 0 * x 2 - 264544 / 254129 * x 1 * x 2) ^ 2 +
        60317 / 762387 * (x 1 * x 2) ^ 2
      have hform : U.homogForm x = (1 : ℝ) / 32 * (x 0 ^ 4 + x 1 ^ 4 + x 2 ^ 4) + S := by
        rw [homogForm_three_eq, homogForm_inHatSetE_eval hU, hU01, hU10, hU12, hU21, hU02, hU20,
          hUm0, hUm1, hUm2, hUp0, hUp1, hUp2]; dsimp only [S]; ring1
      rw [Fin.sum_univ_three]; linarith [show 0 ≤ S by dsimp only [S]; positivity]
    · have hUm2 : U ![0, 1, 2, 2] = 1 := by
        dsimp only [U]; rw [em2]
        calc T ![0, 1, 2, 2] * -T ![0, 0, 0, 2] * -T ![1, 1, 1, 2]
            = (T ![0, 0, 0, 1] * T ![0, 1, 2, 2]) *
                (T ![0, 0, 0, 1] * T ![1, 1, 1, 2] * T ![0, 0, 0, 2]) := by
              linear_combination -(T ![0, 1, 2, 2] * T ![1, 1, 1, 2] * T ![0, 0, 0, 2]) * h01_2
          _ = 1 := by rw [hm22, hmul, one_mul]
      have hUm1 : U ![0, 1, 1, 2] = -1 := by
        have hp : U ![0, 0, 1, 2] * U ![0, 1, 1, 2] * U ![0, 1, 2, 2] = 1 := by
          dsimp only [U]; rw [em0, em1, em2]
          calc T ![0, 0, 1, 2] * -T ![1, 1, 1, 2] * 1 * (T ![0, 1, 1, 2] * -T ![0, 0, 0, 2] * 1) *
                (T ![0, 1, 2, 2] * -T ![0, 0, 0, 2] * -T ![1, 1, 1, 2])
              = (T ![0, 0, 1, 2] * T ![0, 1, 1, 2] * T ![0, 1, 2, 2]) * T ![0, 0, 0, 2] ^ 2 *
                  T ![1, 1, 1, 2] ^ 2 := by ring
            _ = 1 := by rw [hm12, ha2, hb2']; norm_num
        rw [hUm0, hUm2, mul_one] at hp; linarith
      refine isPosDef_of_pow4_le_homogForm (by norm_num : (0 : ℝ) < 1 / 64) fun x ↦ ?_
      let S : ℝ := 63 / 64 * (x 0 ^ 2 - 64 / 189 * x 2 ^ 2 + 128 / 63 * x 0 * x 1 -
          128 / 63 * x 0 * x 2 - 32 / 21 * x 1 * x 2) ^ 2 +
        63 / 64 * (x 1 ^ 2 - 16 / 21 * x 2 ^ 2 - 32 / 21 * x 0 * x 2 - 128 / 63 * x 1 * x 2) ^ 2 +
        10889 / 36288 * (x 2 ^ 2 + 6432 / 10889 * x 0 * x 1 + 6528 / 10889 * x 0 * x 2 -
          1152 / 10889 * x 1 * x 2) ^ 2 +
        139626 / 76223 * (x 0 * x 1 - 27581 / 93084 * x 0 * x 2 - 218551 / 279252 * x 1 * x 2) ^ 2 +
        9083 / 186168 * (x 0 * x 2 - 185 / 9083 * x 1 * x 2) ^ 2 + 1385 / 54498 * (x 1 * x 2) ^ 2
      have hform : U.homogForm x = (1 : ℝ) / 64 * (x 0 ^ 4 + x 1 ^ 4 + x 2 ^ 4) + S := by
        rw [homogForm_three_eq, homogForm_inHatSetE_eval hU, hU01, hU10, hU12, hU21, hU02, hU20,
          hUm0, hUm1, hUm2, hUp0, hUp1, hUp2]; dsimp only [S]; ring1
      rw [Fin.sum_univ_three]; linarith [show 0 ≤ S by dsimp only [S]; positivity]
  exact (isPosDef_signFlip_iff_of_isSignVec T hs).mp hUpd

/-! ### Necessity analysis at normalized indices `(0, 1, 2)` -/

private lemma negEdges_signFlip_eval {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T)
    (hpsd : T.IsPosSemidef) (h12n : T ![1, 1, 1, 2] * T ![1, 2, 2, 2] = -1)
    (h02n : T ![0, 0, 0, 2] * T ![0, 2, 2, 2] = -1) (h10 : T ![0, 1, 1, 1] = 0)
    (ε : ℝ) (hε : ε ^ 2 = 1) :
    let U := T.signFlip ![ε * T ![0, 0, 0, 2], T ![1, 1, 1, 2], 1]
    InHatSetE U ∧ T ![0, 0, 0, 2] ^ 2 = 1 ∧ T ![1, 1, 1, 2] ^ 2 = 1 ∧
      T ![0, 2, 2, 2] = -T ![0, 0, 0, 2] ∧ T ![1, 2, 2, 2] = -T ![1, 1, 1, 2] ∧
      T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1 ∧
      U ![0, 0, 0, 1] = T ![0, 0, 0, 1] * (ε * T ![0, 0, 0, 2]) * T ![1, 1, 1, 2] ∧
      U ![0, 0, 1, 1] = T ![0, 0, 1, 1] ∧
      U ![0, 0, 1, 2] = T ![0, 0, 1, 2] * T ![1, 1, 1, 2] * 1 ∧
      U ![0, 1, 1, 2] = T ![0, 1, 1, 2] * (ε * T ![0, 0, 0, 2]) * 1 ∧
      U ![0, 1, 2, 2] = T ![0, 1, 2, 2] * (ε * T ![0, 0, 0, 2]) * T ![1, 1, 1, 2] ∧
      (∀ x₀ x₁ x₂ : ℝ, 0 ≤ x₀ ^ 4 + x₁ ^ 4 + x₂ ^ 4 +
        4 * U ![0, 0, 0, 1] * x₀ ^ 3 * x₁ + 4 * ε * x₀ ^ 3 * x₂ + 4 * x₁ ^ 3 * x₂ -
        4 * ε * x₀ * x₂ ^ 3 - 4 * x₁ * x₂ ^ 3 +
        6 * U ![0, 0, 1, 1] * x₀ ^ 2 * x₁ ^ 2 + 6 * x₀ ^ 2 * x₂ ^ 2 + 6 * x₁ ^ 2 * x₂ ^ 2 +
        12 * U ![0, 0, 1, 2] * x₀ ^ 2 * x₁ * x₂ + 12 * U ![0, 1, 1, 2] * x₀ * x₁ ^ 2 * x₂ +
        12 * U ![0, 1, 2, 2] * x₀ * x₁ * x₂ ^ 2) := by
  obtain ⟨ha2, _, ha_neg⟩ := edge_neg_one hT h02n
  obtain ⟨hb2, _, hb_neg⟩ := edge_neg_one hT h12n
  have hp1 : T ![1, 1, 2, 2] = 1 :=
    eq2_one_of_ne_zero hT hpsd 1 2 (fun e ↦ by simp [e] at h12n)
  have hp2 : T ![0, 0, 2, 2] = 1 :=
    eq2_one_of_ne_zero hT hpsd 0 2 (fun e ↦ by simp [e] at h02n)
  have hs0 : (ε * T ![0, 0, 0, 2]) ^ 2 = 1 := by rw [mul_pow, hε, ha2, one_mul]
  have hs := signVec_of_sq_eq_one (ε * T ![0, 0, 0, 2]) (T ![1, 1, 1, 2]) 1 hs0 hb2 (one_pow 2)
  let U := T.signFlip ![ε * T ![0, 0, 0, 2], T ![1, 1, 1, 2], 1]
  have hU : InHatSetE U := hT.signFlip (by decide : Even 4) hs
  have hUpsd : U.IsPosSemidef := (isPosSemidef_signFlip_iff_of_isSignVec T hs).mpr hpsd
  obtain ⟨e01, e10, e12, e21, e02, e20, ep0, ep1, ep2, em0, em1, em2⟩ :=
    signFlip_vec3_entries T hs0 hb2 (one_pow 2)
  refine ⟨hU, ha2, hb2, ha_neg, hb_neg, hp1, hp2, e01, ep0, em0, em1, em2, fun x₀ x₁ x₂ ↦ ?_⟩
  have hnn := hUpsd ![x₀, x₁, x₂]
  rw [homogForm_inHatSetE_eval hU] at hnn
  dsimp only [U] at hnn
  rw [e10, e12, e21, e02, e20, ep1, ep2, h10, hp1, hp2, ha_neg, hb_neg] at hnn
  linear_combination hnn + 4 * ε * (x₀ ^ 3 * x₂ - x₀ * x₂ ^ 3) * ha2 +
    4 * (x₁ ^ 3 * x₂ - x₁ * x₂ ^ 3) * hb2

private lemma necessity_case_i {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T) (hpsd : T.IsPosSemidef)
    (h12n : T ![1, 1, 1, 2] * T ![1, 2, 2, 2] = -1)
    (h02n : T ![0, 0, 0, 2] * T ![0, 2, 2, 2] = -1)
    (h01 : T ![0, 0, 0, 1] = 0) (h10 : T ![0, 1, 1, 1] = 0) :
    T ![0, 0, 1, 2] = 0 ∧ T ![0, 1, 1, 2] = 0 ∧
      T ![1, 1, 1, 2] * T ![0, 0, 0, 2] * T ![0, 1, 2, 2] = 1 ∧
      (T ![0, 0, 1, 1] = 0 ∨ T ![0, 0, 1, 1] = 1) ∧
      T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1 := by
  obtain ⟨hU, ha2, hb2, _, _, hp1, hp2, e01, _, em0, em1, em2, hev⟩ :=
    negEdges_signFlip_eval hT hpsd h12n h02n h10 (-1) (by norm_num)
  set U := T.signFlip ![-1 * T ![0, 0, 0, 2], T ![1, 1, 1, 2], 1]
  have hU01 : U ![0, 0, 0, 1] = 0 := by rw [e01, h01]; ring
  have heval (x₀ x₁ x₂ : ℝ) := by have h := hev x₀ x₁ x₂; rwa [hU01] at h
  have hp_le : U ![0, 0, 1, 1] ≤ 1 := (le_abs_self _).trans (hU.inSetE.abs_le_one _)
  have h1 := heval 1 1 1; have h2 := heval 3 1 1; have h3 := heval (-1) 1 1
  have h4 := heval (-1) 1 4; have h5 := heval 3 (-1) 1; have h6 := heval 2 (-5) 2
  have h7 := heval 1 1 (-1); have h8 := heval 5 1 3
  norm_num at h1 h2 h3 h4 h5 h6 h7 h8
  have hsol : U ![0, 0, 1, 2] = 0 ∧ U ![0, 1, 1, 2] = 0 ∧ U ![0, 1, 2, 2] = -1 := by
    rcases hU.entry_mem ![0, 0, 1, 2] with ha | ha | ha <;>
      rcases hU.entry_mem ![0, 1, 1, 2] with hb | hb | hb <;>
      rcases hU.entry_mem ![0, 1, 2, 2] with hc | hc | hc <;>
      simp only [ha, hb, hc] at h1 h2 h3 h4 h5 h6 h7 h8
    all_goals first | exact ⟨ha, hb, hc⟩ | linarith
  obtain ⟨hUa, hUb, hUc⟩ := hsol
  rw [em0] at hUa; rw [em1] at hUb; rw [em2] at hUc
  have hb_nz : T ![1, 1, 1, 2] ≠ 0 := fun e ↦ by norm_num [e] at hb2
  have ha_nz : -1 * T ![0, 0, 0, 2] ≠ 0 := mul_ne_zero (by norm_num) fun e ↦ by norm_num [e] at ha2
  have hp0 : T ![0, 0, 1, 1] = 0 ∨ T ![0, 0, 1, 1] = 1 :=
    (eq2 hT hpsd (i := 0) (j := 1)).imp (fun h ↦ h.1) id
  exact ⟨(mul_eq_zero.mp ((mul_eq_zero.mp hUa).resolve_right (by norm_num))).resolve_right hb_nz,
    (mul_eq_zero.mp ((mul_eq_zero.mp hUb).resolve_right (by norm_num))).resolve_right ha_nz,
    by linear_combination -hUc, hp0, hp1, hp2⟩

private lemma necessity_case_ii {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T) (hpsd : T.IsPosSemidef)
    (h12n : T ![1, 1, 1, 2] * T ![1, 2, 2, 2] = -1)
    (h02n : T ![0, 0, 0, 2] * T ![0, 2, 2, 2] = -1) (h10 : T ![0, 1, 1, 1] = 0)
    (hb1 : T ![0, 0, 0, 1] * T ![1, 2, 2, 2] * T ![0, 2, 2, 2] = 1) :
    T ![0, 0, 1, 2] * T ![0, 0, 0, 1] * T ![0, 0, 0, 2] = 1 ∧
      ((T ![0, 1, 1, 2] = 0 ∧ T ![0, 1, 2, 2] = 0) ∨
        (T ![0, 0, 1, 2] * T ![0, 1, 1, 2] * T ![0, 1, 2, 2] = 1 ∧
          T ![0, 0, 0, 1] * T ![0, 1, 2, 2] = 1)) ∧
      T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1 := by
  obtain ⟨h01_2, _, _⟩ :=
    sq_eq_one_of_mul_three_eq_one (hT.entry_mem _) (hT.entry_mem _) (hT.entry_mem _) hb1
  have hp0 : T ![0, 0, 1, 1] = 1 :=
    eq2_one_of_ne_zero hT hpsd 0 1 (fun e ↦ by simp [e] at h01_2)
  obtain ⟨hU, ha2, hb2, ha_neg, hb_neg, hp1, hp2, e01, ep0, em0, em1, em2, hev⟩ :=
    negEdges_signFlip_eval hT hpsd h12n h02n h10 1 (one_pow 2)
  set U := T.signFlip ![1 * T ![0, 0, 0, 2], T ![1, 1, 1, 2], 1]
  have hmul : T ![0, 0, 0, 1] * T ![1, 1, 1, 2] * T ![0, 0, 0, 2] = 1 := by
    rw [hb_neg, ha_neg] at hb1; linear_combination hb1
  have hU01 : U ![0, 0, 0, 1] = 1 := by rw [e01]; linear_combination hmul
  have hUp0 : U ![0, 0, 1, 1] = 1 := by rw [ep0, hp0]
  have heval (x₀ x₁ x₂ : ℝ) := by have h := hev x₀ x₁ x₂; rwa [hU01, hUp0] at h
  have h1 := heval 1 1 4; have h2 := heval (-3) 1 1
  have h3 := heval 1 (-1) 1; have h4 := heval 3 3 (-2)
  norm_num at h1 h2 h3 h4
  have hsol : U ![0, 0, 1, 2] = 1 ∧
      ((U ![0, 1, 1, 2] = 0 ∧ U ![0, 1, 2, 2] = 0) ∨
        (U ![0, 1, 1, 2] = 1 ∧ U ![0, 1, 2, 2] = 1)) := by
    rcases hU.entry_mem ![0, 0, 1, 2] with ha | ha | ha <;>
      rcases hU.entry_mem ![0, 1, 1, 2] with hb | hb | hb <;>
      rcases hU.entry_mem ![0, 1, 2, 2] with hc | hc | hc <;>
      simp only [ha, hb, hc] at h1 h2 h3 h4
    all_goals first | exact ⟨ha, Or.inl ⟨hb, hc⟩⟩ | exact ⟨ha, Or.inr ⟨hb, hc⟩⟩ | linarith
  have hUa : T ![0, 0, 1, 2] * T ![1, 1, 1, 2] * 1 = 1 := by have := hsol.1; rwa [em0] at this
  have hm_f1 : T ![0, 0, 1, 2] * T ![0, 0, 0, 1] * T ![0, 0, 0, 2] = 1 := by
    calc T ![0, 0, 1, 2] * T ![0, 0, 0, 1] * T ![0, 0, 0, 2]
        = (T ![0, 0, 1, 2] * T ![1, 1, 1, 2] * 1) *
            (T ![0, 0, 0, 1] * T ![1, 1, 1, 2] * T ![0, 0, 0, 2]) := by
          linear_combination -(T ![0, 0, 1, 2] * T ![0, 0, 0, 1] * T ![0, 0, 0, 2]) * hb2
      _ = 1 := by rw [hUa, hmul, one_mul]
  refine ⟨hm_f1, ?_, hp0, hp1, hp2⟩
  rcases hsol.2 with ⟨hUb, hUc⟩ | ⟨hUb, hUc⟩
  · rw [em1] at hUb; rw [em2] at hUc
    have ha_nz : 1 * T ![0, 0, 0, 2] ≠ 0 := mul_ne_zero (by norm_num) fun e ↦ by norm_num [e] at ha2
    have hb_nz : T ![1, 1, 1, 2] ≠ 0 := fun e ↦ by norm_num [e] at hb2
    exact Or.inl
      ⟨(mul_eq_zero.mp ((mul_eq_zero.mp hUb).resolve_right (by norm_num))).resolve_right ha_nz,
       (mul_eq_zero.mp ((mul_eq_zero.mp hUc).resolve_right hb_nz)).resolve_right ha_nz⟩
  · rw [em1] at hUb; rw [em2] at hUc
    refine Or.inr ⟨?_, ?_⟩
    · calc T ![0, 0, 1, 2] * T ![0, 1, 1, 2] * T ![0, 1, 2, 2]
          = (T ![0, 0, 1, 2] * T ![1, 1, 1, 2] * 1) *
              (T ![0, 1, 1, 2] * (1 * T ![0, 0, 0, 2]) * 1) *
              (T ![0, 1, 2, 2] * (1 * T ![0, 0, 0, 2]) * T ![1, 1, 1, 2]) := by
            linear_combination
              -(T ![0, 0, 1, 2] * T ![0, 1, 1, 2] * T ![0, 1, 2, 2] * T ![1, 1, 1, 2] ^ 2) * ha2 -
              (T ![0, 0, 1, 2] * T ![0, 1, 1, 2] * T ![0, 1, 2, 2]) * hb2
        _ = 1 := by rw [hUa, hUb, hUc]; norm_num
    · calc T ![0, 0, 0, 1] * T ![0, 1, 2, 2]
          = (T ![0, 0, 0, 1] * T ![1, 1, 1, 2] * T ![0, 0, 0, 2]) *
              (T ![0, 1, 2, 2] * (1 * T ![0, 0, 0, 2]) * T ![1, 1, 1, 2]) := by
            linear_combination -(T ![0, 0, 0, 1] * T ![0, 1, 2, 2] * T ![1, 1, 1, 2] ^ 2) * ha2 -
              (T ![0, 0, 0, 1] * T ![0, 1, 2, 2]) * hb2
        _ = 1 := by rw [hmul, hUc, one_mul]

private lemma necessity_case_iii {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T)
    (hpsd : T.IsPosSemidef) (h12n : T ![1, 1, 1, 2] * T ![1, 2, 2, 2] = -1)
    (h02n : T ![0, 0, 0, 2] * T ![0, 2, 2, 2] = -1) (h10 : T ![0, 1, 1, 1] = 0)
    (hb1 : T ![0, 0, 0, 1] * T ![1, 2, 2, 2] * T ![0, 2, 2, 2] = -1) : False := by
  have hp0 : T ![0, 0, 1, 1] = 1 :=
    eq2_one_of_ne_zero hT hpsd 0 1 (fun e ↦ by simp [e] at hb1)
  obtain ⟨hU, _, _, ha_neg, hb_neg, _, _, e01, ep0, _, _, _, hev⟩ :=
    negEdges_signFlip_eval hT hpsd h12n h02n h10 (-1) (by norm_num)
  set U := T.signFlip ![-1 * T ![0, 0, 0, 2], T ![1, 1, 1, 2], 1]
  have hmul : T ![0, 0, 0, 1] * T ![1, 1, 1, 2] * T ![0, 0, 0, 2] = -1 := by
    rw [hb_neg, ha_neg] at hb1; linear_combination hb1
  have hU01 : U ![0, 0, 0, 1] = 1 := by rw [e01]; linear_combination -hmul
  have hUp0 : U ![0, 0, 1, 1] = 1 := by rw [ep0, hp0]
  have heval (x₀ x₁ x₂ : ℝ) := by have h := hev x₀ x₁ x₂; rwa [hU01, hUp0] at h
  have h1 := heval (-1) 1 5; have h2 := heval 7 (-2) 1; have h3 := heval 1 5 (-2)
  have h4 := heval 2 2 3; have h5 := heval 6 (-5) 1; have h6 := heval 4 4 (-5)
  norm_num at h1 h2 h3 h4 h5 h6
  rcases hU.entry_mem ![0, 0, 1, 2] with ha | ha | ha <;>
    rcases hU.entry_mem ![0, 1, 1, 2] with hb | hb | hb <;>
    rcases hU.entry_mem ![0, 1, 2, 2] with hc | hc | hc <;>
    simp only [ha, hb, hc] at h1 h2 h3 h4 h5 h6 <;> linarith

/-! ### Main theorems: `th3_12` and `cor3` -/

private lemma th3_12_mp {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T)
    (hedge : ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ T ![i, i, i, j] * T ![i, j, j, j] = 0 ∧
      T ![j, j, j, k] * T ![j, k, k, k] = -1 ∧ T ![i, i, i, k] * T ![i, k, k, k] = -1)
    (hpsd : T.IsPosSemidef) :
    ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ T ![i, i, i, j] * T ![i, j, j, j] = 0 ∧
      T ![j, j, j, k] * T ![j, k, k, k] = -1 ∧ T ![i, i, i, k] * T ![i, k, k, k] = -1 ∧
      ((T ![i, i, i, j] = 0 ∧ T ![i, j, j, j] = 0 ∧ T ![i, i, j, k] = 0 ∧ T ![i, j, j, k] = 0 ∧
        T ![j, j, j, k] * T ![i, i, i, k] * T ![i, j, k, k] = 1 ∧
        (T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1) ∧ T ![j, j, k, k] = 1 ∧ T ![i, i, k, k] = 1) ∨
       (T ![i, j, j, j] = 0 ∧ T ![i, i, i, j] * T ![j, k, k, k] * T ![i, k, k, k] = 1 ∧
        T ![i, i, j, k] * T ![i, i, i, j] * T ![i, i, i, k] = 1 ∧
        ((T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] = 0) ∨
          (T ![i, i, j, k] * T ![i, j, j, k] * T ![i, j, k, k] = 1 ∧
            T ![i, i, i, j] * T ![i, j, k, k] = 1)) ∧
        T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1)) := by
  rcases hedge with ⟨i₀, j₀, k₀, hij₀, hjk₀, hik₀, he0, he1, he2⟩
  by_cases h00 : T ![i₀, i₀, i₀, j₀] = 0 ∧ T ![i₀, j₀, j₀, j₀] = 0
  · let σ := permFin3 i₀ j₀ k₀ hij₀ hjk₀ hik₀
    obtain ⟨r01, r10, r12, r21, r02, r20, rp0, rp1, rp2, rm0, rm1, rm2⟩ :=
      reindex_perm_entries T hij₀ hjk₀ hik₀
    have hnec := necessity_case_i (hT.reindex σ)
      ((CubicTensor.isPosSemidef_reindex_iff T σ).mpr hpsd)
      (by rw [r12, r21]; exact he1) (by rw [r02, r20]; exact he2)
      (by rw [r01]; exact h00.1) (by rw [r10]; exact h00.2)
    rw [rm0, rm1, r12, r02, rm2, rp0, rp1, rp2] at hnec
    exact ⟨i₀, j₀, k₀, hij₀, hjk₀, hik₀, he0, he1, he2, Or.inl ⟨h00.1, h00.2, hnec⟩⟩
  · have hor : ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
        T ![i, i, i, j] * T ![i, j, j, j] = 0 ∧ T ![j, j, j, k] * T ![j, k, k, k] = -1 ∧
        T ![i, i, i, k] * T ![i, k, k, k] = -1 ∧ T ![i, j, j, j] = 0 ∧ T ![i, i, i, j] ≠ 0 := by
      rcases mul_eq_zero.mp he0 with hL | hR
      · refine ⟨j₀, i₀, k₀, hij₀.symm, hik₀, hjk₀, ?_, he2, he1, ?_, ?_⟩
        · rw [symm_ijjj hT.isSymmetric j₀ i₀, ← symm_ijjj hT.isSymmetric i₀ j₀, mul_comm]
          exact he0
        · rw [symm_ijjj hT.isSymmetric j₀ i₀]; exact hL
        · rw [← symm_ijjj hT.isSymmetric i₀ j₀]; exact fun e ↦ h00 ⟨hL, e⟩
      · exact ⟨i₀, j₀, k₀, hij₀, hjk₀, hik₀, he0, he1, he2, hR, fun e ↦ h00 ⟨e, hR⟩⟩
    rcases hor with ⟨i, j, k, hij, hjk, hik, he0', he1', he2', hj0, hine⟩
    let σ := permFin3 i j k hij hjk hik
    obtain ⟨r01, r10, r12, r21, r02, r20, rp0, rp1, rp2, rm0, rm1, rm2⟩ :=
      reindex_perm_entries T hij hjk hik
    have hprod_mem : T ![i, i, i, j] * T ![j, k, k, k] * T ![i, k, k, k] = -1 ∨
        T ![i, i, i, j] * T ![j, k, k, k] * T ![i, k, k, k] = 1 := by
      obtain ⟨_, hjk2, _⟩ := edge_neg_one hT he1'
      obtain ⟨_, hik2, _⟩ := edge_neg_one hT he2'
      rcases hT.inSetE.eq_neg_one_or_one_of_ne_zero hine with ha | ha <;>
        rcases sq_eq_one_iff.mp hjk2 with hb | hb <;>
        rcases sq_eq_one_iff.mp hik2 with hc | hc <;> norm_num [ha, hb, hc]
    rcases hprod_mem with hneg | hpos
    · exact absurd (necessity_case_iii (hT.reindex σ)
        ((CubicTensor.isPosSemidef_reindex_iff T σ).mpr hpsd)
        (by rw [r12, r21]; exact he1') (by rw [r02, r20]; exact he2')
        (by rw [r10]; exact hj0) (by rw [r01, r21, r20]; exact hneg)) id
    · have hnec := necessity_case_ii (hT.reindex σ)
        ((CubicTensor.isPosSemidef_reindex_iff T σ).mpr hpsd)
        (by rw [r12, r21]; exact he1') (by rw [r02, r20]; exact he2')
        (by rw [r10]; exact hj0) (by rw [r01, r21, r20]; exact hpos)
      rw [rm0, r01, r02, rm1, rm2, rp0, rp1, rp2] at hnec
      rcases hnec with ⟨hmf, hdisj, hp_ij, hp_jk, hp_ik⟩
      exact ⟨i, j, k, hij, hjk, hik, he0', he1', he2', Or.inr ⟨hj0, hpos, hmf, hdisj,
        (pair_diag_eq_one_iff_of_distinct hT.isSymmetric hij hjk hik).mp ⟨hp_ij, hp_jk, hp_ik⟩⟩⟩

/-- Positive-definiteness characterization for `T ∈ \widehat{\mathcal{E}}_{4,3}` having one zero
edge `t_{iiij} t_{ijjj} = 0` and two negative edges `t_{jjjk} t_{jkkk} = -1` and
`t_{iiik} t_{ikkk} = -1`. -/
theorem cor3 {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T)
    (hedge : ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ T ![i, i, i, j] * T ![i, j, j, j] = 0 ∧
      T ![j, j, j, k] * T ![j, k, k, k] = -1 ∧ T ![i, i, i, k] * T ![i, k, k, k] = -1) :
    T.IsPosDef ↔ ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
      T ![i, i, i, j] * T ![i, j, j, j] = 0 ∧ T ![j, j, j, k] * T ![j, k, k, k] = -1 ∧
      T ![i, i, i, k] * T ![i, k, k, k] = -1 ∧
      ((T ![i, i, i, j] = 0 ∧ T ![i, j, j, j] = 0 ∧ T ![i, i, j, k] = 0 ∧ T ![i, j, j, k] = 0 ∧
        T ![j, j, j, k] * T ![i, i, i, k] * T ![i, j, k, k] = 1 ∧
        T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1 ∧ T ![i, i, k, k] = 1) ∨
       (T ![i, j, j, j] = 0 ∧ T ![i, i, i, j] = T ![j, k, k, k] * T ![i, k, k, k] ∧
        T ![i, i, j, k] * T ![i, i, i, j] * T ![i, i, i, k] = 1 ∧
        ((T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] = 0) ∨
          (T ![i, i, j, k] * T ![i, j, j, k] * T ![i, j, k, k] = 1 ∧
            T ![i, i, i, j] * T ![i, j, k, k] = 1)) ∧
        T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1 ∧ T ![i, i, k, k] = 1)) := by
  constructor
  · intro hpd
    obtain ⟨i, j, k, hij, hjk, hik, he0, he1, he2, hcond⟩ :=
      th3_12_mp hT hedge (hpd.isPosSemidef (by decide : 0 < 4))
    refine ⟨i, j, k, hij, hjk, hik, he0, he1, he2, ?_⟩
    rcases hcond with ⟨h01, h10, hm0, hm1, hm2, hp0, hp1, hp2⟩ |
        ⟨h10, hb1, hb2, hdisj, hp01, hp12, hp02⟩
    · rcases hp0 with hp0 | hp0
      · let σ := permFin3 i j k hij hjk hik
        obtain ⟨r01, r10, r12, r21, r02, r20, rp0, rp1, rp2, rm0, rm1, rm2⟩ :=
          reindex_perm_entries T hij hjk hik
        exact absurd ((CubicTensor.isPosDef_reindex_iff T σ).mpr hpd)
          (caseA_zero_isPosSemidef_and_not_isPosDef (hT.reindex σ) (by rw [r12, r21]; exact he1)
            (by rw [r02, r20]; exact he2) (by rw [r01]; exact h01) (by rw [r10]; exact h10)
            (by rw [rm0]; exact hm0) (by rw [rm1]; exact hm1) (by rw [r12, r02, rm2]; exact hm2)
            (by rw [rp0]; exact hp0) (by rw [rp1]; exact hp1) (by rw [rp2]; exact hp2)).2
      · exact Or.inl ⟨h01, h10, hm0, hm1, hm2, hp0, hp1, hp2⟩
    · obtain ⟨_, hjk2, _⟩ := edge_neg_one hT he1; obtain ⟨_, hik2, _⟩ := edge_neg_one hT he2
      have hb1' := (mul_three_eq_one_iff_eq_mul hjk2 hik2).mp hb1
      obtain ⟨hp_ij, hp_jk, hp_ik⟩ :=
        (pair_diag_eq_one_iff_of_distinct hT.isSymmetric hij hjk hik).mpr ⟨hp01, hp12, hp02⟩
      exact Or.inr ⟨h10, hb1', hb2, hdisj, hp_ij, hp_jk, hp_ik⟩
  · rintro ⟨i, j, k, hij, hjk, hik, _, he1, he2, hcond⟩
    let σ := permFin3 i j k hij hjk hik
    obtain ⟨r01, r10, r12, r21, r02, r20, rp0, rp1, rp2, rm0, rm1, rm2⟩ :=
      reindex_perm_entries T hij hjk hik
    rw [← CubicTensor.isPosDef_reindex_iff T σ]
    rcases hcond with ⟨h01, h10, hm0, hm1, hm2, hp0, hp1, hp2⟩ |
        ⟨h10, hb1, hb2, hdisj, hp_ij, hp_jk, hp_ik⟩
    · exact caseA_one_isPosDef (hT.reindex σ) (by rw [r12, r21]; exact he1)
        (by rw [r02, r20]; exact he2) (by rw [r01]; exact h01) (by rw [r10]; exact h10)
        (by rw [rm0]; exact hm0) (by rw [rm1]; exact hm1) (by rw [r12, r02, rm2]; exact hm2)
        (by rw [rp0]; exact hp0) (by rw [rp1]; exact hp1) (by rw [rp2]; exact hp2)
    · obtain ⟨_, hjk2, _⟩ := edge_neg_one hT he1; obtain ⟨_, hik2, _⟩ := edge_neg_one hT he2
      have hb1' := (mul_three_eq_one_iff_eq_mul hjk2 hik2).mpr hb1
      exact caseB_isPosDef (hT.reindex σ) (by rw [r12, r21]; exact he1)
        (by rw [r02, r20]; exact he2) (by rw [r10]; exact h10) (by rw [r01, r21, r20]; exact hb1')
        (by rw [rm0, r01, r02]; exact hb2) (by rw [rm1, rm2, rm0, r01]; exact hdisj)
        (by rw [rp0]; exact hp_ij) (by rw [rp1]; exact hp_jk) (by rw [rp2]; exact hp_ik)

/-- Positive-semidefiniteness characterization for `T ∈ \widehat{\mathcal{E}}_{4,3}` having one
zero edge `t_{iiij} t_{ijjj} = 0` and two negative edges `t_{jjjk} t_{jkkk} = -1` and
`t_{iiik} t_{ikkk} = -1`. -/
theorem th3_12 {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T)
    (hedge : ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ T ![i, i, i, j] * T ![i, j, j, j] = 0 ∧
      T ![j, j, j, k] * T ![j, k, k, k] = -1 ∧ T ![i, i, i, k] * T ![i, k, k, k] = -1) :
    T.IsPosSemidef ↔ ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
      T ![i, i, i, j] * T ![i, j, j, j] = 0 ∧ T ![j, j, j, k] * T ![j, k, k, k] = -1 ∧
      T ![i, i, i, k] * T ![i, k, k, k] = -1 ∧
      ((T ![i, i, i, j] = 0 ∧ T ![i, j, j, j] = 0 ∧ T ![i, i, j, k] = 0 ∧ T ![i, j, j, k] = 0 ∧
        T ![j, j, j, k] * T ![i, i, i, k] * T ![i, j, k, k] = 1 ∧
        (T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1) ∧
        T ![j, j, k, k] = 1 ∧ T ![i, i, k, k] = 1) ∨
       (T ![i, j, j, j] = 0 ∧ T ![i, i, i, j] * T ![j, k, k, k] * T ![i, k, k, k] = 1 ∧
        T ![i, i, j, k] * T ![i, i, i, j] * T ![i, i, i, k] = 1 ∧
        ((T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] = 0) ∨
          (T ![i, i, j, k] * T ![i, j, j, k] * T ![i, j, k, k] = 1 ∧
            T ![i, i, i, j] * T ![i, j, k, k] = 1)) ∧
        T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1)) := by
  refine ⟨th3_12_mp hT hedge, ?_⟩
  rintro ⟨i, j, k, hij, hjk, hik, he0, he1, he2, hcond⟩
  rcases hcond with ⟨h01, h10, hm0, hm1, hm2, hp0 | hp0, hp1, hp2⟩ |
      ⟨h10, hb1, hb2, hdisj, hp01, hp12, hp02⟩
  · let σ := permFin3 i j k hij hjk hik
    obtain ⟨r01, r10, r12, r21, r02, r20, rp0, rp1, rp2, rm0, rm1, rm2⟩ :=
      reindex_perm_entries T hij hjk hik
    rw [← CubicTensor.isPosSemidef_reindex_iff T σ]
    exact (caseA_zero_isPosSemidef_and_not_isPosDef (hT.reindex σ) (by rw [r12, r21]; exact he1)
      (by rw [r02, r20]; exact he2) (by rw [r01]; exact h01) (by rw [r10]; exact h10)
      (by rw [rm0]; exact hm0) (by rw [rm1]; exact hm1) (by rw [r12, r02, rm2]; exact hm2)
      (by rw [rp0]; exact hp0) (by rw [rp1]; exact hp1) (by rw [rp2]; exact hp2)).1
  · exact ((cor3 hT hedge).mpr ⟨i, j, k, hij, hjk, hik, he0, he1, he2,
      Or.inl ⟨h01, h10, hm0, hm1, hm2, hp0, hp1, hp2⟩⟩).isPosSemidef (by decide : 0 < 4)
  · obtain ⟨_, hjk2, _⟩ := edge_neg_one hT he1; obtain ⟨_, hik2, _⟩ := edge_neg_one hT he2
    have hb1' := (mul_three_eq_one_iff_eq_mul hjk2 hik2).mp hb1
    obtain ⟨hp_ij, hp_jk, hp_ik⟩ :=
      (pair_diag_eq_one_iff_of_distinct hT.isSymmetric hij hjk hik).mpr ⟨hp01, hp12, hp02⟩
    exact ((cor3 hT hedge).mpr ⟨i, j, k, hij, hjk, hik, he0, he1, he2,
      Or.inr ⟨h10, hb1', hb2, hdisj, hp_ij, hp_jk, hp_ik⟩⟩).isPosSemidef (by decide : 0 < 4)

/-! ### Erratum 1 counterexample and refutations of the unparenthesized reading -/

/-- Symmetric 4th-order 3-dimensional tensor in `\widehat{\mathcal{E}}_{4,3}` with edge entries
`e_{01} = (-1, 0)`, `e_{12} = (-1, 1)`, `e_{02} = (1, -1)`, pair entries `p = (1, 1, 1)`, and
mixed entries `m = (1, -1, -1)`. It satisfies the unparenthesized reading of clause `(b)` at
`(0, 1, 2)` while failing both positive semidefiniteness and positive definiteness. -/
def erratum1Counterexample : CubicTensor 4 3 ℝ := fun idx ↦
  let c0 := countModeIdx idx 0; let c1 := countModeIdx idx 1; let c2 := countModeIdx idx 2
  if c0 = 4 ∨ c1 = 4 ∨ c2 = 4 then 1
  else if c0 = 3 ∧ c1 = 1 then -1 else if c0 = 1 ∧ c1 = 3 then 0
  else if c1 = 3 ∧ c2 = 1 then -1 else if c1 = 1 ∧ c2 = 3 then 1
  else if c0 = 3 ∧ c2 = 1 then 1 else if c0 = 1 ∧ c2 = 3 then -1
  else if (c0 = 2 ∧ c1 = 2) ∨ (c1 = 2 ∧ c2 = 2) ∨ (c0 = 2 ∧ c2 = 2) then 1
  else if c0 = 2 ∧ c1 = 1 then 1 else if c0 = 1 ∧ c1 = 2 then -1
  else if c0 = 1 ∧ c2 = 2 then -1 else 0

private lemma erratum1Counterexample_count (idx : Fin 4 → Fin 3) (a : Fin 3) :
    countModeIdx idx a = (if idx 0 = a then 1 else 0) + (if idx 1 = a then 1 else 0) +
      (if idx 2 = a then 1 else 0) + (if idx 3 = a then 1 else 0) := by
  rw [countModeIdx_def, Fin.sum_univ_four]

/-- `erratum1Counterexample` lies in `\widehat{\mathcal{E}}_{4,3}`. -/
theorem erratum1Counterexample_inHatSetE : InHatSetE erratum1Counterexample := by
  rw [inHatSetE_iff, inSetE_iff]
  refine ⟨⟨fun _ _ ↦ by simp only [erratum1Counterexample, countModeIdx_comp_perm],
    fun idx ↦ ?_⟩, fun i ↦ ?_⟩
  · simp only [erratum1Counterexample]; split_ifs <;> simp
  · fin_cases i <;> simp [erratum1Counterexample, countModeIdx_const]

/-- Evaluating the quartic form of `erratum1Counterexample` at `![6, 4, -3]` yields `-1487`. -/
theorem erratum1Counterexample_homogForm_neg :
    erratum1Counterexample.homogForm ![6, 4, -3] = -1487 := by
  rw [homogForm_inHatSetE_eval erratum1Counterexample_inHatSetE]
  simp only [erratum1Counterexample, erratum1Counterexample_count]; norm_num

/-- `erratum1Counterexample` is not positive semidefinite. -/
theorem erratum1Counterexample_not_isPosSemidef : ¬ erratum1Counterexample.IsPosSemidef :=
  not_isPosSemidef_of_homogForm_neg (by rw [erratum1Counterexample_homogForm_neg]; norm_num)

/-- `erratum1Counterexample` is not positive definite. -/
theorem erratum1Counterexample_not_isPosDef : ¬ erratum1Counterexample.IsPosDef :=
  not_isPosDef_of_homogForm_neg (by rw [erratum1Counterexample_homogForm_neg]; norm_num)

/-- At `(0, 1, 2)`, `erratum1Counterexample` lies in `\widehat{\mathcal{E}}_{4,3}`, satisfies
the edge hypotheses and the unparenthesized reading of the positive-semidefiniteness condition,
yet is not positive semidefinite. -/
theorem th3_12_unscoped_counterexample :
    InHatSetE erratum1Counterexample ∧
      ((0 : Fin 3) ≠ 1 ∧ (1 : Fin 3) ≠ 2 ∧ (0 : Fin 3) ≠ 2 ∧
        erratum1Counterexample ![0, 0, 0, 1] * erratum1Counterexample ![0, 1, 1, 1] = 0 ∧
        erratum1Counterexample ![1, 1, 1, 2] * erratum1Counterexample ![1, 2, 2, 2] = -1 ∧
        erratum1Counterexample ![0, 0, 0, 2] * erratum1Counterexample ![0, 2, 2, 2] = -1 ∧
        erratum1Counterexample ![0, 1, 1, 1] = 0 ∧
        erratum1Counterexample ![0, 0, 0, 1] * erratum1Counterexample ![1, 2, 2, 2] *
          erratum1Counterexample ![0, 2, 2, 2] = 1 ∧
        ((erratum1Counterexample ![0, 0, 1, 2] * erratum1Counterexample ![0, 0, 0, 1] *
            erratum1Counterexample ![0, 0, 0, 2] = 1 ∧
            erratum1Counterexample ![0, 1, 1, 2] = 0 ∧ erratum1Counterexample ![0, 1, 2, 2] = 0) ∨
          (erratum1Counterexample ![0, 0, 1, 2] * erratum1Counterexample ![0, 1, 1, 2] *
            erratum1Counterexample ![0, 1, 2, 2] = 1 ∧
            erratum1Counterexample ![0, 0, 0, 1] * erratum1Counterexample ![0, 1, 2, 2] = 1)) ∧
        erratum1Counterexample ![0, 0, 1, 1] = 1 ∧ erratum1Counterexample ![1, 1, 2, 2] = 1 ∧
        erratum1Counterexample ![0, 0, 2, 2] = 1) ∧
      ¬ erratum1Counterexample.IsPosSemidef := by
  refine ⟨erratum1Counterexample_inHatSetE, ?_, erratum1Counterexample_not_isPosSemidef⟩
  simp only [erratum1Counterexample, erratum1Counterexample_count]
  refine ⟨by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩

/-- At `(0, 1, 2)`, `erratum1Counterexample` lies in `\widehat{\mathcal{E}}_{4,3}`, satisfies
the edge hypotheses and the unparenthesized reading of the positive-definiteness condition, yet is
not positive definite. -/
theorem cor3_unscoped_counterexample :
    InHatSetE erratum1Counterexample ∧
      ((0 : Fin 3) ≠ 1 ∧ (1 : Fin 3) ≠ 2 ∧ (0 : Fin 3) ≠ 2 ∧
        erratum1Counterexample ![0, 0, 0, 1] * erratum1Counterexample ![0, 1, 1, 1] = 0 ∧
        erratum1Counterexample ![1, 1, 1, 2] * erratum1Counterexample ![1, 2, 2, 2] = -1 ∧
        erratum1Counterexample ![0, 0, 0, 2] * erratum1Counterexample ![0, 2, 2, 2] = -1 ∧
        erratum1Counterexample ![0, 1, 1, 1] = 0 ∧
        erratum1Counterexample ![0, 0, 0, 1] =
          erratum1Counterexample ![1, 2, 2, 2] * erratum1Counterexample ![0, 2, 2, 2] ∧
        ((erratum1Counterexample ![0, 0, 1, 2] * erratum1Counterexample ![0, 0, 0, 1] *
            erratum1Counterexample ![0, 0, 0, 2] = 1 ∧
            erratum1Counterexample ![0, 1, 1, 2] = 0 ∧ erratum1Counterexample ![0, 1, 2, 2] = 0) ∨
          (erratum1Counterexample ![0, 0, 1, 2] * erratum1Counterexample ![0, 1, 1, 2] *
            erratum1Counterexample ![0, 1, 2, 2] = 1 ∧
            erratum1Counterexample ![0, 0, 0, 1] * erratum1Counterexample ![0, 1, 2, 2] = 1)) ∧
        erratum1Counterexample ![0, 0, 1, 1] = 1 ∧ erratum1Counterexample ![1, 1, 2, 2] = 1 ∧
        erratum1Counterexample ![0, 0, 2, 2] = 1) ∧
      ¬ erratum1Counterexample.IsPosDef := by
  refine ⟨erratum1Counterexample_inHatSetE, ?_, erratum1Counterexample_not_isPosDef⟩
  simp only [erratum1Counterexample, erratum1Counterexample_count]
  refine ⟨by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩

/-- The unparenthesized reading of the positive-semidefiniteness characterization fails universally
over `\widehat{\mathcal{E}}_{4,3}`: `erratum1Counterexample` satisfies the unparenthesized
right-hand side at `(0, 1, 2)` without being positive semidefinite. -/
theorem th3_12_unscoped_not_iff :
    ¬ ∀ (T : CubicTensor 4 3 ℝ), InHatSetE T →
      (∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ T ![i, i, i, j] * T ![i, j, j, j] = 0 ∧
        T ![j, j, j, k] * T ![j, k, k, k] = -1 ∧ T ![i, i, i, k] * T ![i, k, k, k] = -1) →
      (T.IsPosSemidef ↔ ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
        T ![i, i, i, j] * T ![i, j, j, j] = 0 ∧ T ![j, j, j, k] * T ![j, k, k, k] = -1 ∧
        T ![i, i, i, k] * T ![i, k, k, k] = -1 ∧
        ((T ![i, i, i, j] = 0 ∧ T ![i, j, j, j] = 0 ∧ T ![i, i, j, k] = 0 ∧ T ![i, j, j, k] = 0 ∧
          T ![j, j, j, k] * T ![i, i, i, k] * T ![i, j, k, k] = 1 ∧
          (T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1) ∧ T ![j, j, k, k] = 1 ∧ T ![i, i, k, k] = 1) ∨
         (T ![i, j, j, j] = 0 ∧ T ![i, i, i, j] * T ![j, k, k, k] * T ![i, k, k, k] = 1 ∧
          ((T ![i, i, j, k] * T ![i, i, i, j] * T ![i, i, i, k] = 1 ∧
              T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] = 0) ∨
            (T ![i, i, j, k] * T ![i, j, j, k] * T ![i, j, k, k] = 1 ∧
              T ![i, i, i, j] * T ![i, j, k, k] = 1)) ∧
          T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1 ∧ T ![0, 0, 2, 2] = 1))) := by
  intro hall
  obtain ⟨hE, ⟨hij, hjk, hik, he0, he1, he2, hcond⟩, hnot⟩ := th3_12_unscoped_counterexample
  have hiff := hall erratum1Counterexample hE ⟨0, 1, 2, hij, hjk, hik, he0, he1, he2⟩
  exact hnot (hiff.mpr ⟨0, 1, 2, hij, hjk, hik, he0, he1, he2, Or.inr hcond⟩)

/-- The unparenthesized reading of the positive-definiteness characterization fails universally
over `\widehat{\mathcal{E}}_{4,3}`: `erratum1Counterexample` satisfies the unparenthesized
right-hand side at `(0, 1, 2)` without being positive definite. -/
theorem cor3_unscoped_not_iff :
    ¬ ∀ (T : CubicTensor 4 3 ℝ), InHatSetE T →
      (∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ T ![i, i, i, j] * T ![i, j, j, j] = 0 ∧
        T ![j, j, j, k] * T ![j, k, k, k] = -1 ∧ T ![i, i, i, k] * T ![i, k, k, k] = -1) →
      (T.IsPosDef ↔ ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
        T ![i, i, i, j] * T ![i, j, j, j] = 0 ∧ T ![j, j, j, k] * T ![j, k, k, k] = -1 ∧
        T ![i, i, i, k] * T ![i, k, k, k] = -1 ∧
        ((T ![i, i, i, j] = 0 ∧ T ![i, j, j, j] = 0 ∧ T ![i, i, j, k] = 0 ∧ T ![i, j, j, k] = 0 ∧
          T ![j, j, j, k] * T ![i, i, i, k] * T ![i, j, k, k] = 1 ∧
          T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1 ∧ T ![i, i, k, k] = 1) ∨
         (T ![i, j, j, j] = 0 ∧ T ![i, i, i, j] = T ![j, k, k, k] * T ![i, k, k, k] ∧
          ((T ![i, i, j, k] * T ![i, i, i, j] * T ![i, i, i, k] = 1 ∧
              T ![i, j, j, k] = 0 ∧ T ![i, j, k, k] = 0) ∨
            (T ![i, i, j, k] * T ![i, j, j, k] * T ![i, j, k, k] = 1 ∧
              T ![i, i, i, j] * T ![i, j, k, k] = 1)) ∧
          T ![i, i, j, j] = 1 ∧ T ![j, j, k, k] = 1 ∧ T ![i, i, k, k] = 1))) := by
  intro hall
  obtain ⟨hE, ⟨hij, hjk, hik, he0, he1, he2, hcond⟩, hnot⟩ := cor3_unscoped_counterexample
  have hiff := hall erratum1Counterexample hE ⟨0, 1, 2, hij, hjk, hik, he0, he1, he2⟩
  exact hnot (hiff.mpr ⟨0, 1, 2, hij, hjk, hik, he0, he1, he2, Or.inr hcond⟩)

end Papers.arxiv_2503_03127
