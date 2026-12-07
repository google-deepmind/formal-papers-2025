module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Klazar, "Cardinalities in
   proofreading", arXiv:2506.11358, https://arxiv.org/abs/2506.11358. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2506_11358.LargeDeviations

/-!
# Pólya's Proofreading Approximation Theorem and Corollaries

Formalizes Theorem 1.5, Corollary 1.6,
Corollary 1.7, and the deduction of Theorem 1.5 from Proposition 2.1 in
Martin Klazar, "Cardinalities in proofreading" (`arXiv:2506.11358`).

## Main declarations

- `Papers.arxiv_2506_11358.polyaConst`: the efficiency constant
  $c(p, q) = \frac{1}{2}(\frac{1}{p} + \frac{1}{q} + \frac{2}{pq})^{-1} \in (0, \frac{1}{8}]$.
- `Papers.arxiv_2506_11358.polyaApprox` and
  `Papers.arxiv_2506_11358.polyaApproxWithin`: Pólya's error-count estimator
  $\|P(\overline{s}, \overline{t})\| \cdot \|P(\overline{u}, \overline{t})\| /
  \|P(\overline{s}, P(\overline{u}, \overline{t}))\|$
  (defined as `⊤` / $+\infty$ when the denominator vanishes) and the accuracy event $|R - m| \le a$.
- `Papers.arxiv_2506_11358.polya_proofreading_bound`: **Theorem 1.5**.
- `Papers.arxiv_2506_11358.polya_proofreading_cor_sublinear` and
  `Papers.arxiv_2506_11358.polya_proofreading_cor_sublinear_tendsto`: **Corollary 1.6**.
- `Papers.arxiv_2506_11358.polya_proofreading_cor_linear` and
  `Papers.arxiv_2506_11358.polya_proofreading_cor_linear_tendsto`: **Corollary 1.7**.

## Source correspondence

- Theorem 1.5 (`proofread2.tex:279-305`, deduced at `397-461`):
  `polyaConst`, `polyaApprox`, `polyaApproxWithin`, `polya_proofreading_bound`.
- Corollary 1.6 (`proofread2.tex:317-334`):
  `polya_proofreading_cor_sublinear`, `polya_proofreading_cor_sublinear_tendsto`.
- Corollary 1.7 (`proofread2.tex:336-346`):
  `polya_proofreading_cor_linear`, `polya_proofreading_cor_linear_tendsto`.

## Formalization Notes

None in this section.
-/

public section

namespace Papers.arxiv_2506_11358

open Filter Topology Real

/-! ### Efficiency constant $c(p, q)$ and Pólya's estimator -/

/-- The efficiency constant $c(p, q) = \frac{1}{2}(\frac{1}{p} + \frac{1}{q} + \frac{2}{pq})^{-1}$
from Theorem 1.5. -/
@[expose] noncomputable def polyaConst (p q : ℚ) : ℝ :=
  (1 / 2 : ℝ) * (1 / (p : ℝ) + 1 / (q : ℝ) + 2 / ((p : ℝ) * (q : ℝ)))⁻¹

theorem polyaConst_def (p q : ℚ) :
    polyaConst p q =
      (1 / 2 : ℝ) * (1 / (p : ℝ) + 1 / (q : ℝ) + 2 / ((p : ℝ) * (q : ℝ)))⁻¹ := rfl

lemma polyaConst_pos {p q : ℚ} (hp0 : 0 < p) (hq0 : 0 < q) : 0 < polyaConst p q := by
  have hp : (0 : ℝ) < p := by exact_mod_cast hp0
  have hq : (0 : ℝ) < q := by exact_mod_cast hq0
  unfold polyaConst
  positivity

@[simp]
lemma polyaConst_one_one : polyaConst 1 1 = 1 / 8 := by
  unfold polyaConst
  norm_num

lemma polyaConst_le_one_eighth {p q : ℚ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) : polyaConst p q ≤ 1 / 8 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast hp0
  have hp' : (p : ℝ) ≤ 1 := by exact_mod_cast hp1
  have hq : (0 : ℝ) < q := by exact_mod_cast hq0
  have hq' : (q : ℝ) ≤ 1 := by exact_mod_cast hq1
  have h1p : (1 : ℝ) ≤ 1 / (p : ℝ) := (one_le_div hp).mpr hp'
  have h1q : (1 : ℝ) ≤ 1 / (q : ℝ) := (one_le_div hq).mpr hq'
  have hpq : (p : ℝ) * (q : ℝ) ≤ 1 := by
    calc (p : ℝ) * (q : ℝ)
      _ ≤ 1 * 1 := mul_le_mul hp' hq' hq.le zero_le_one
      _ = 1 := mul_one 1
  have h2pq : (2 : ℝ) ≤ 2 / ((p : ℝ) * (q : ℝ)) := by
    rw [le_div_iff₀ (mul_pos hp hq)]
    linarith
  have hsum : (4 : ℝ) ≤ 1 / (p : ℝ) + 1 / (q : ℝ) + 2 / ((p : ℝ) * (q : ℝ)) := by linarith
  have hinv : (1 / (p : ℝ) + 1 / (q : ℝ) + 2 / ((p : ℝ) * (q : ℝ)))⁻¹ ≤ 1 / 4 := by
    rw [inv_le_comm₀ (by positivity) (by positivity)]
    linarith
  unfold polyaConst
  linarith

lemma polyaConst_mul_le_half_mul {p q : ℚ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) {a m : ℝ} (ha0 : 0 ≤ a) (ham : a ≤ m) :
    polyaConst p q * a ≤ (p : ℝ) * (q : ℝ) * m / 2 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast hp0
  have hp' : (p : ℝ) ≤ 1 := by exact_mod_cast hp1
  have hq : (0 : ℝ) < q := by exact_mod_cast hq0
  have hq' : (q : ℝ) ≤ 1 := by exact_mod_cast hq1
  have hsum_ge : 2 / ((p : ℝ) * (q : ℝ)) ≤
      1 / (p : ℝ) + 1 / (q : ℝ) + 2 / ((p : ℝ) * (q : ℝ)) := by
    have : 0 < 1 / (p : ℝ) := div_pos zero_lt_one hp
    have : 0 < 1 / (q : ℝ) := div_pos zero_lt_one hq
    linarith
  have hinv_le : (1 / (p : ℝ) + 1 / (q : ℝ) + 2 / ((p : ℝ) * (q : ℝ)))⁻¹ ≤
      (p : ℝ) * (q : ℝ) / 2 := by
    have hpos1 : 0 < 1 / (p : ℝ) + 1 / (q : ℝ) + 2 / ((p : ℝ) * (q : ℝ)) := by positivity
    have hpos2 : 0 < 2 / ((p : ℝ) * (q : ℝ)) := by positivity
    calc (1 / (p : ℝ) + 1 / (q : ℝ) + 2 / ((p : ℝ) * (q : ℝ)))⁻¹
      _ ≤ (2 / ((p : ℝ) * (q : ℝ)))⁻¹ := (inv_le_inv₀ hpos1 hpos2).mpr hsum_ge
      _ = (p : ℝ) * (q : ℝ) / 2 := by field_simp
  have hc_le : polyaConst p q ≤ (p : ℝ) * (q : ℝ) / 4 := by
    unfold polyaConst
    linarith
  calc polyaConst p q * a
    _ ≤ ((p : ℝ) * (q : ℝ) / 4) * a := mul_le_mul_of_nonneg_right hc_le ha0
    _ ≤ ((p : ℝ) * (q : ℝ) / 4) * m := mul_le_mul_of_nonneg_left ham (by positivity)
    _ ≤ (p : ℝ) * (q : ℝ) * m / 2 := by
      have : 0 ≤ (p : ℝ) * (q : ℝ) * m := by
        have hm0 : 0 ≤ m := le_trans ha0 ham
        positivity
      linarith

/-- Pólya's error approximation
$\|P(\overline{s}, \overline{t})\| \cdot \|P(\overline{u}, \overline{t})\| /
\|P(\overline{s}, P(\overline{u}, \overline{t}))\|$
valued in `EReal`, returning `⊤` ($+\infty$) when the denominator vanishes. -/
@[expose] noncomputable def polyaApprox {n : ℕ} (s u t : Fin n → Fin 2) : EReal :=
  let d₃ := hammingWeight (coordProd s (coordProd u t))
  if d₃ = 0 then ⊤
  else (((hammingWeight (coordProd s t) : ℝ) * (hammingWeight (coordProd u t) : ℝ) /
    (d₃ : ℝ) : ℝ) : EReal)

theorem polyaApprox_def {n : ℕ} (s u t : Fin n → Fin 2) :
    polyaApprox s u t =
      let d₃ := hammingWeight (coordProd s (coordProd u t))
      if d₃ = 0 then ⊤
      else (((hammingWeight (coordProd s t) : ℝ) * (hammingWeight (coordProd u t) : ℝ) /
        (d₃ : ℝ) : ℝ) : EReal) := rfl

theorem polyaApprox_eq_top_iff {n : ℕ} (s u t : Fin n → Fin 2) :
    polyaApprox s u t = ⊤ ↔ hammingWeight (coordProd s (coordProd u t)) = 0 := by
  simp only [polyaApprox]
  split_ifs with h
  · simp [h]
  · simp [h, EReal.coe_ne_top]

/-- Accuracy predicate $|R - m| \le a$ for Pólya's approximation on a paired run $(\overline{s},
\overline{u})$ and text $\overline{t}$, which holds iff the joint detection count
$\|P(\overline{s}, P(\overline{u}, \overline{t}))\|$ is positive and the finite ratio lies within
$a$ of $m$. -/
@[expose] def polyaApproxWithin {n : ℕ} (s u t : Fin n → Fin 2) (m : ℕ) (a : ℝ) : Prop :=
  let d₃ := hammingWeight (coordProd s (coordProd u t))
  d₃ ≠ 0 ∧
    |(hammingWeight (coordProd s t) : ℝ) * (hammingWeight (coordProd u t) : ℝ) / (d₃ : ℝ) -
      (m : ℝ)| ≤ a

theorem polyaApproxWithin_iff_polyaApprox {n : ℕ} (s u t : Fin n → Fin 2)
    (m : ℕ) (a : ℝ) :
    polyaApproxWithin s u t m a ↔
      ∃ r : ℝ, polyaApprox s u t = (r : EReal) ∧ |r - (m : ℝ)| ≤ a := by
  simp only [polyaApproxWithin, polyaApprox]
  split_ifs with h
  · simp [h]
  · constructor
    · rintro ⟨_, hr⟩
      exact ⟨_, rfl, hr⟩
    · rintro ⟨r, hr_eq, hr⟩
      rw [EReal.coe_eq_coe_iff] at hr_eq
      exact ⟨h, hr_eq ▸ hr⟩

noncomputable instance instDecidablePolyaApproxWithin {n : ℕ} (s u t : Fin n → Fin 2)
    (m : ℕ) (a : ℝ) : Decidable (polyaApproxWithin s u t m a) :=
  inferInstanceAs (Decidable (_ ∧ _))

lemma polyaApproxWithin_of_concentrated {p q : ℚ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) {n : ℕ} (s u t : Fin n → Fin 2) {m : ℕ} (hm : 1 ≤ m)
    {a : ℝ} (ha0 : 0 ≤ a) (ham : a ≤ (m : ℝ))
    (h1 : |(hammingWeight (coordProd s t) : ℝ) - (p : ℝ) * (m : ℝ)| ≤ polyaConst p q * a)
    (h2 : |(hammingWeight (coordProd u t) : ℝ) - (q : ℝ) * (m : ℝ)| ≤ polyaConst p q * a)
    (h3 : |(hammingWeight (coordProd s (coordProd u t)) : ℝ) -
      (p : ℝ) * (q : ℝ) * (m : ℝ)| ≤ polyaConst p q * a) :
    polyaApproxWithin s u t m a := by
  have hp : (0 : ℝ) < p := by exact_mod_cast hp0
  have hp' : (p : ℝ) ≤ 1 := by exact_mod_cast hp1
  have hq : (0 : ℝ) < q := by exact_mod_cast hq0
  have hq' : (q : ℝ) ≤ 1 := by exact_mod_cast hq1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hpqm_pos : 0 < (p : ℝ) * (q : ℝ) * (m : ℝ) := mul_pos (mul_pos hp hq) hm_pos
  set b := polyaConst p q * a
  have hb0 : 0 ≤ b := mul_nonneg (polyaConst_pos hp0 hq0).le ha0
  have hb_half : b ≤ (p : ℝ) * (q : ℝ) * (m : ℝ) / 2 :=
    polyaConst_mul_le_half_mul hp0 hp1 hq0 hq1 ha0 ham
  set d₁ : ℝ := (hammingWeight (coordProd s t) : ℝ)
  set d₂ : ℝ := (hammingWeight (coordProd u t) : ℝ)
  set d₃ : ℝ := (hammingWeight (coordProd s (coordProd u t)) : ℝ)
  have hd₃_lower : (p : ℝ) * (q : ℝ) * (m : ℝ) / 2 ≤ d₃ := by
    have := (abs_le.mp h3).1
    linarith
  have hd₃_pos : 0 < d₃ := by linarith
  have hd₃_ne : hammingWeight (coordProd s (coordProd u t)) ≠ 0 := by
    intro hzero
    have : d₃ = 0 := by simp [d₃, hzero]
    linarith
  refine ⟨hd₃_ne, ?_⟩
  set δ₁ : ℝ := (d₁ - (p : ℝ) * (m : ℝ)) / ((p : ℝ) * (m : ℝ))
  set δ₂ : ℝ := (d₂ - (q : ℝ) * (m : ℝ)) / ((q : ℝ) * (m : ℝ))
  set δ₃ : ℝ := (d₃ - (p : ℝ) * (q : ℝ) * (m : ℝ)) / ((p : ℝ) * (q : ℝ) * (m : ℝ))
  have hd₁_eq : d₁ = (1 + δ₁) * ((p : ℝ) * (m : ℝ)) := by
    have hne : (p : ℝ) * (m : ℝ) ≠ 0 := (mul_pos hp hm_pos).ne'
    simp only [δ₁]
    field_simp [hne]
    ring
  have hd₂_eq : d₂ = (1 + δ₂) * ((q : ℝ) * (m : ℝ)) := by
    have hne : (q : ℝ) * (m : ℝ) ≠ 0 := (mul_pos hq hm_pos).ne'
    simp only [δ₂]
    field_simp [hne]
    ring
  have hd₃_eq : d₃ = (1 + δ₃) * ((p : ℝ) * (q : ℝ) * (m : ℝ)) := by
    simp only [δ₃]
    field_simp [hpqm_pos.ne']
    ring
  have hδ₁ : |δ₁| ≤ b / ((p : ℝ) * (m : ℝ)) := by
    rw [abs_div, abs_of_pos (mul_pos hp hm_pos)]
    exact div_le_div_of_nonneg_right h1 (mul_pos hp hm_pos).le
  have hδ₂ : |δ₂| ≤ b / ((q : ℝ) * (m : ℝ)) := by
    rw [abs_div, abs_of_pos (mul_pos hq hm_pos)]
    exact div_le_div_of_nonneg_right h2 (mul_pos hq hm_pos).le
  have hδ₃ : |δ₃| ≤ b / ((p : ℝ) * (q : ℝ) * (m : ℝ)) := by
    rw [abs_div, abs_of_pos hpqm_pos]
    exact div_le_div_of_nonneg_right h3 hpqm_pos.le
  have hδ₃_half : |δ₃| ≤ 1 / 2 := by
    refine hδ₃.trans ?_
    rw [div_le_iff₀ hpqm_pos]
    linarith
  have h1_plus_δ₃ : 1 / 2 ≤ 1 + δ₃ := by
    have := (abs_le.mp hδ₃_half).1
    linarith
  have hratio : d₁ * d₂ / d₃ - (m : ℝ) =
      (m : ℝ) * (δ₁ + δ₂ + δ₁ * δ₂ - δ₃) / (1 + δ₃) := by
    rw [hd₁_eq, hd₂_eq, hd₃_eq]
    have hp_ne : (p : ℝ) ≠ 0 := hp.ne'
    have hq_ne : (q : ℝ) ≠ 0 := hq.ne'
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have h13_ne : 1 + δ₃ ≠ 0 := by linarith
    field_simp [hp_ne, hq_ne, hm_ne, h13_ne]
    ring
  have hbm_le : b / (m : ℝ) ≤ 1 := by
    rw [div_le_one hm_pos]
    have hpq_le : (p : ℝ) * (q : ℝ) ≤ 1 := by
      calc (p : ℝ) * (q : ℝ)
        _ ≤ 1 * 1 := mul_le_mul hp' hq' hq.le zero_le_one
        _ = 1 := mul_one 1
    nlinarith
  have hprod_δ : |δ₁| * |δ₂| ≤ b / ((p : ℝ) * (q : ℝ) * (m : ℝ)) := by
    calc |δ₁| * |δ₂|
      _ ≤ (b / ((p : ℝ) * (m : ℝ))) * (b / ((q : ℝ) * (m : ℝ))) :=
        mul_le_mul hδ₁ hδ₂ (abs_nonneg _) (div_nonneg hb0 (mul_pos hp hm_pos).le)
      _ = (b / ((p : ℝ) * (q : ℝ) * (m : ℝ))) * (b / (m : ℝ)) := by
        have hp_ne : (p : ℝ) ≠ 0 := hp.ne'
        have hq_ne : (q : ℝ) ≠ 0 := hq.ne'
        have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
        field_simp [hp_ne, hq_ne, hm_ne]
      _ ≤ (b / ((p : ℝ) * (q : ℝ) * (m : ℝ))) * 1 :=
        mul_le_mul_of_nonneg_left hbm_le (div_nonneg hb0 hpqm_pos.le)
      _ = b / ((p : ℝ) * (q : ℝ) * (m : ℝ)) := mul_one _
  have hnum_bound : |δ₁ + δ₂ + δ₁ * δ₂ - δ₃| ≤
      b * (1 / (p : ℝ) + 1 / (q : ℝ) + 2 / ((p : ℝ) * (q : ℝ))) / (m : ℝ) := by
    calc |δ₁ + δ₂ + δ₁ * δ₂ - δ₃|
      _ = |(δ₁ + δ₂ + δ₁ * δ₂) + (-δ₃)| := by ring_nf
      _ ≤ |δ₁ + δ₂ + δ₁ * δ₂| + |-δ₃| := abs_add_le _ _
      _ ≤ |δ₁ + δ₂| + |δ₁ * δ₂| + |δ₃| := by
        rw [abs_neg]
        linarith [abs_add_le (δ₁ + δ₂) (δ₁ * δ₂)]
      _ ≤ |δ₁| + |δ₂| + |δ₁| * |δ₂| + |δ₃| := by
        rw [abs_mul]
        linarith [abs_add_le δ₁ δ₂]
      _ ≤ b / ((p : ℝ) * (m : ℝ)) + b / ((q : ℝ) * (m : ℝ)) +
          b / ((p : ℝ) * (q : ℝ) * (m : ℝ)) + b / ((p : ℝ) * (q : ℝ) * (m : ℝ)) := by linarith
      _ = b * (1 / (p : ℝ) + 1 / (q : ℝ) + 2 / ((p : ℝ) * (q : ℝ))) / (m : ℝ) := by
        have hp_ne : (p : ℝ) ≠ 0 := hp.ne'
        have hq_ne : (q : ℝ) ≠ 0 := hq.ne'
        have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
        field_simp [hp_ne, hq_ne, hm_ne]
        ring
  have hcancel : 2 * (b * (1 / (p : ℝ) + 1 / (q : ℝ) + 2 / ((p : ℝ) * (q : ℝ)))) = a := by
    have hpos_sum : 0 < 1 / (p : ℝ) + 1 / (q : ℝ) + 2 / ((p : ℝ) * (q : ℝ)) := by positivity
    simp only [b, polyaConst]
    field_simp [hpos_sum.ne']
  have h13_pos : 0 < 1 + δ₃ := by linarith
  calc |d₁ * d₂ / d₃ - (m : ℝ)|
    _ = |(m : ℝ) * (δ₁ + δ₂ + δ₁ * δ₂ - δ₃) / (1 + δ₃)| := by rw [hratio]
    _ = (m : ℝ) * |δ₁ + δ₂ + δ₁ * δ₂ - δ₃| / (1 + δ₃) := by
      rw [abs_div, abs_mul, abs_of_pos hm_pos, abs_of_pos h13_pos]
    _ ≤ (m : ℝ) * |δ₁ + δ₂ + δ₁ * δ₂ - δ₃| / (1 / 2) :=
      div_le_div_of_nonneg_left (mul_nonneg hm_pos.le (abs_nonneg _)) (by positivity) h1_plus_δ₃
    _ = 2 * (m : ℝ) * |δ₁ + δ₂ + δ₁ * δ₂ - δ₃| := by ring
    _ ≤ 2 * (m : ℝ) *
        (b * (1 / (p : ℝ) + 1 / (q : ℝ) + 2 / ((p : ℝ) * (q : ℝ))) / (m : ℝ)) :=
      mul_le_mul_of_nonneg_left hnum_bound (by positivity)
    _ = 2 * (b * (1 / (p : ℝ) + 1 / (q : ℝ) + 2 / ((p : ℝ) * (q : ℝ)))) := by
      field_simp [hm_pos.ne']
    _ = a := hcancel

/-! ### Main Theorem 1.5 and Corollaries 1.6 & 1.7 -/

/-- **Theorem 1.5**: for two $(p, q, n)$-proofreaders $\mathcal{R} =
(P, \overline{S})$, every text $\overline{t} \in B_n$ with $\|\overline{t}\| = m \ge 1$ errors,
and every $a \in [0, m]$, Pólya's estimator approximates $m$ within $a$ on at least a
$1 - 6 \exp(-2 c(p, q)^2 a^2 / m)$ fraction of the $MN$ paired runs. -/
theorem polya_proofreading_bound {p q : ℚ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (n : ℕ) (t : Fin n → Fin 2)
    (hm : 1 ≤ hammingWeight t) {a : ℝ} (ha0 : 0 ≤ a) (ham : a ≤ (hammingWeight t : ℝ)) :
    (((p.den ^ n * q.den ^ n : ℕ) : ℝ))⁻¹ *
      ((Finset.univ.filter (fun j : Fin (p.den ^ n * q.den ^ n) ↦
        polyaApproxWithin ((canonicalTwoProofreaders p q n).runs j).1
          ((canonicalTwoProofreaders p q n).runs j).2 t (hammingWeight t) a)).card : ℝ) ≥
      1 - 6 * Real.exp (-2 * polyaConst p q ^ 2 * a ^ 2 / (hammingWeight t : ℝ)) := by
  rcases eq_or_lt_of_le ha0 with rfl | ha_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_div, exp_zero, mul_one]
    have hnonneg : 0 ≤ (((p.den ^ n * q.den ^ n : ℕ) : ℝ))⁻¹ *
        ((Finset.univ.filter (fun j : Fin (p.den ^ n * q.den ^ n) ↦
          polyaApproxWithin ((canonicalTwoProofreaders p q n).runs j).1
            ((canonicalTwoProofreaders p q n).runs j).2 t (hammingWeight t) 0)).card : ℝ) := by
      positivity
    linarith
  · set M := p.den ^ n
    set N := q.den ^ n
    set m := hammingWeight t
    set b := polyaConst p q * a
    have hb_pos : 0 < b := mul_pos (polyaConst_pos hp0 hq0) ha_pos
    let A : Finset (Fin (M * N)) := Finset.univ.filter (fun j ↦
      |(hammingWeight (coordProd ((canonicalTwoProofreaders p q n).runs j).1 t) : ℝ) -
        (p : ℝ) * (m : ℝ)| ≤ b)
    let B : Finset (Fin (M * N)) := Finset.univ.filter (fun j ↦
      |(hammingWeight (coordProd ((canonicalTwoProofreaders p q n).runs j).2 t) : ℝ) -
        (q : ℝ) * (m : ℝ)| ≤ b)
    let C : Finset (Fin (M * N)) := Finset.univ.filter (fun j ↦
      |(hammingWeight (coordProd ((canonicalTwoProofreaders p q n).runs j).1
        (coordProd ((canonicalTwoProofreaders p q n).runs j).2 t)) : ℝ) -
        (p : ℝ) * (q : ℝ) * (m : ℝ)| ≤ b)
    let D : Finset (Fin (M * N)) := Finset.univ.filter (fun j ↦
      polyaApproxWithin ((canonicalTwoProofreaders p q n).runs j).1
        ((canonicalTwoProofreaders p q n).runs j).2 t m a)
    have hsub : A ∩ (B ∩ C) ⊆ D := by
      intro j hj
      obtain ⟨hjA, hjBC⟩ := Finset.mem_inter.mp hj
      obtain ⟨hjB, hjC⟩ := Finset.mem_inter.mp hjBC
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
      exact polyaApproxWithin_of_concentrated hp0 hp1 hq0 hq1 _ _ t hm ha0 ham
        (Finset.mem_filter.mp hjA).2 (Finset.mem_filter.mp hjB).2 (Finset.mem_filter.mp hjC).2
    have hcompl_card : (Finset.univ \ (A ∩ (B ∩ C))).card ≤
        (Finset.univ \ A).card + (Finset.univ \ B).card + (Finset.univ \ C).card := by
      have hunion : Finset.univ \ (A ∩ (B ∩ C)) =
          (Finset.univ \ A) ∪ ((Finset.univ \ B) ∪ (Finset.univ \ C)) := by
        ext j
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_inter, Finset.mem_union]
        tauto
      rw [hunion]
      calc ((Finset.univ \ A) ∪ ((Finset.univ \ B) ∪ (Finset.univ \ C))).card
        _ ≤ (Finset.univ \ A).card + ((Finset.univ \ B) ∪ (Finset.univ \ C)).card :=
          Finset.card_union_le _ _
        _ ≤ (Finset.univ \ A).card + ((Finset.univ \ B).card + (Finset.univ \ C).card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ = (Finset.univ \ A).card + (Finset.univ \ B).card + (Finset.univ \ C).card := by ring
    have hMN_pos : (0 : ℝ) < ((M * N : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (Nat.pow_pos p.pos) (Nat.pow_pos q.pos))
    have hA_bound : (((M * N : ℕ) : ℝ))⁻¹ * ((Finset.univ \ A).card : ℝ) ≤
        2 * Real.exp (-2 * b ^ 2 / (m : ℝ)) := by
      have hA := concentration_first_proofreader (q := q) hp0 hp1 n t hm hb_pos
      have hsdiff : ((Finset.univ \ A).card : ℝ) = ((M * N : ℕ) : ℝ) - (A.card : ℝ) := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin,
          Nat.cast_sub (by simpa using Finset.card_le_univ A)]
      rw [hsdiff, mul_sub, inv_mul_cancel₀ hMN_pos.ne']
      linarith
    have hB_bound : (((M * N : ℕ) : ℝ))⁻¹ * ((Finset.univ \ B).card : ℝ) ≤
        2 * Real.exp (-2 * b ^ 2 / (m : ℝ)) := by
      have hB := concentration_second_proofreader (p := p) hq0 hq1 n t hm hb_pos
      have hsdiff : ((Finset.univ \ B).card : ℝ) = ((M * N : ℕ) : ℝ) - (B.card : ℝ) := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin,
          Nat.cast_sub (by simpa using Finset.card_le_univ B)]
      rw [hsdiff, mul_sub, inv_mul_cancel₀ hMN_pos.ne']
      linarith
    have hC_bound : (((M * N : ℕ) : ℝ))⁻¹ * ((Finset.univ \ C).card : ℝ) ≤
        2 * Real.exp (-2 * b ^ 2 / (m : ℝ)) := by
      have hC := concentration_joint_proofreaders hp0 hp1 hq0 hq1 n t hm hb_pos
      have hsdiff : ((Finset.univ \ C).card : ℝ) = ((M * N : ℕ) : ℝ) - (C.card : ℝ) := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, Fintype.card_fin,
          Nat.cast_sub (by simpa using Finset.card_le_univ C)]
      rw [hsdiff, mul_sub, inv_mul_cancel₀ hMN_pos.ne']
      linarith
    have hD_ge : (((M * N : ℕ) : ℝ))⁻¹ * (D.card : ℝ) ≥
        1 - (((M * N : ℕ) : ℝ))⁻¹ * ((Finset.univ \ (A ∩ (B ∩ C))).card : ℝ) := by
      have hcard_le : (A ∩ (B ∩ C)).card ≤ D.card := Finset.card_le_card hsub
      have hsdiff : ((Finset.univ \ (A ∩ (B ∩ C))).card : ℝ) =
          ((M * N : ℕ) : ℝ) - ((A ∩ (B ∩ C)).card : ℝ) := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Nat.cast_sub (by simpa using Finset.card_le_univ (A ∩ (B ∩ C)))]
      rw [hsdiff, mul_sub, inv_mul_cancel₀ hMN_pos.ne']
      have hcast_le : (((A ∩ (B ∩ C)).card : ℝ)) ≤ (D.card : ℝ) := Nat.cast_le.mpr hcard_le
      have hinv_nonneg : 0 ≤ (((M * N : ℕ) : ℝ))⁻¹ := inv_nonneg.mpr hMN_pos.le
      nlinarith
    have hsum_compl : (((M * N : ℕ) : ℝ))⁻¹ * ((Finset.univ \ (A ∩ (B ∩ C))).card : ℝ) ≤
        6 * Real.exp (-2 * b ^ 2 / (m : ℝ)) := by
      have hcast : ((Finset.univ \ (A ∩ (B ∩ C))).card : ℝ) ≤
          ((Finset.univ \ A).card : ℝ) + ((Finset.univ \ B).card : ℝ) +
          ((Finset.univ \ C).card : ℝ) := by exact_mod_cast hcompl_card
      have hinv_nonneg : 0 ≤ (((M * N : ℕ) : ℝ))⁻¹ := inv_nonneg.mpr hMN_pos.le
      calc (((M * N : ℕ) : ℝ))⁻¹ * ((Finset.univ \ (A ∩ (B ∩ C))).card : ℝ)
        _ ≤ (((M * N : ℕ) : ℝ))⁻¹ * (((Finset.univ \ A).card : ℝ) +
            ((Finset.univ \ B).card : ℝ) + ((Finset.univ \ C).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hcast hinv_nonneg
        _ = (((M * N : ℕ) : ℝ))⁻¹ * ((Finset.univ \ A).card : ℝ) +
            (((M * N : ℕ) : ℝ))⁻¹ * ((Finset.univ \ B).card : ℝ) +
            (((M * N : ℕ) : ℝ))⁻¹ * ((Finset.univ \ C).card : ℝ) := by ring
        _ ≤ 2 * Real.exp (-2 * b ^ 2 / (m : ℝ)) + 2 * Real.exp (-2 * b ^ 2 / (m : ℝ)) +
            2 * Real.exp (-2 * b ^ 2 / (m : ℝ)) := by linarith
        _ = 6 * Real.exp (-2 * b ^ 2 / (m : ℝ)) := by ring
    have hexp_eq : -2 * b ^ 2 / (m : ℝ) = -2 * polyaConst p q ^ 2 * a ^ 2 / (m : ℝ) := by
      simp only [b]
      ring
    rw [hexp_eq] at hsum_compl
    change (((M * N : ℕ) : ℝ))⁻¹ * (D.card : ℝ) ≥
      1 - 6 * Real.exp (-2 * polyaConst p q ^ 2 * a ^ 2 / (m : ℝ))
    linarith

/-- **Corollary 1.6 (finite-sample bound)**: for $\omega : \mathbb{N} \to
\mathbb{N}$ satisfying $\omega(m) \le \sqrt{m}$ and any text $\overline{t} \in B_n$ with
$\|\overline{t}\| = m \ge 1$ errors, Pólya's estimator approximates $m$ within
$\omega(m)\sqrt{m}$ on at least a $1 - 6\exp(-2c(p, q)^2 \omega(m)^2)$ fraction of runs. -/
theorem polya_proofreading_cor_sublinear {p q : ℚ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (n : ℕ) (t : Fin n → Fin 2)
    (hm : 1 ≤ hammingWeight t) (ω : ℕ → ℕ)
    (hω : (ω (hammingWeight t) : ℝ) ≤ Real.sqrt (hammingWeight t : ℝ)) :
    (((p.den ^ n * q.den ^ n : ℕ) : ℝ))⁻¹ *
      ((Finset.univ.filter (fun j : Fin (p.den ^ n * q.den ^ n) ↦
        polyaApproxWithin ((canonicalTwoProofreaders p q n).runs j).1
          ((canonicalTwoProofreaders p q n).runs j).2 t (hammingWeight t)
          ((ω (hammingWeight t) : ℝ) * Real.sqrt (hammingWeight t : ℝ)))).card : ℝ) ≥
      1 - 6 * Real.exp (-2 * polyaConst p q ^ 2 * (ω (hammingWeight t) : ℝ) ^ 2) := by
  set m := hammingWeight t
  set a : ℝ := (ω m : ℝ) * Real.sqrt (m : ℝ)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have ha0 : 0 ≤ a := by positivity
  have ham : a ≤ (m : ℝ) := by
    calc (ω m : ℝ) * Real.sqrt (m : ℝ)
      _ ≤ Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
        mul_le_mul_of_nonneg_right hω (Real.sqrt_nonneg _)
      _ = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
  have hmain := polya_proofreading_bound hp0 hp1 hq0 hq1 n t hm ha0 ham
  have hexp : -2 * polyaConst p q ^ 2 * a ^ 2 / (m : ℝ) =
      -2 * polyaConst p q ^ 2 * (ω m : ℝ) ^ 2 := by
    have ha_sq : a ^ 2 = (ω m : ℝ) ^ 2 * (m : ℝ) := by
      simp only [a, mul_pow, Real.sq_sqrt hm_pos.le]
    rw [ha_sq]
    field_simp [hm_pos.ne']
  rwa [hexp] at hmain

/-- **Corollary 1.6 (asymptotic limit)**: as $\omega(m) \to \infty$, the
lower bound $1 - 6\exp(-2c(p, q)^2 \omega(m)^2)$ converges to $1$. -/
theorem polya_proofreading_cor_sublinear_tendsto {p q : ℚ} (hp0 : 0 < p) (hq0 : 0 < q)
    (ω : ℕ → ℕ) (hω_lim : Tendsto ω atTop atTop) :
    Tendsto (fun m : ℕ ↦ 1 - 6 * Real.exp (-2 * polyaConst p q ^ 2 * (ω m : ℝ) ^ 2))
      atTop (𝓝 1) := by
  have hc_pos : 0 < 2 * polyaConst p q ^ 2 := by
    have := polyaConst_pos hp0 hq0
    positivity
  have hω_real : Tendsto (fun m : ℕ ↦ (ω m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hω_lim
  have hω_sq : Tendsto (fun m : ℕ ↦ (ω m : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hω_real
  have hneg : Tendsto (fun m : ℕ ↦ -(2 * polyaConst p q ^ 2 * (ω m : ℝ) ^ 2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hc_pos hω_sq)
  have hexp : Tendsto (fun m : ℕ ↦ Real.exp (-2 * polyaConst p q ^ 2 * (ω m : ℝ) ^ 2))
      atTop (𝓝 0) := by
    have hcomp : (fun m : ℕ ↦ Real.exp (-2 * polyaConst p q ^ 2 * (ω m : ℝ) ^ 2)) =
        Real.exp ∘ (fun m : ℕ ↦ -(2 * polyaConst p q ^ 2 * (ω m : ℝ) ^ 2)) := by
      ext m
      simp only [Function.comp_apply]
      congr 1
      ring
    rw [hcomp]
    exact Real.tendsto_exp_atBot.comp hneg
  simpa using tendsto_const_nhds.sub (hexp.const_mul 6)

/-- **Corollary 1.7 (finite-sample bound)**: for $\varepsilon \in (0, 1)$
and any text $\overline{t} \in B_n$ with $\|\overline{t}\| = m \ge 1$ errors, Pólya's estimator
approximates $m$ within $\varepsilon m$ on at least a
$1 - 6\exp(-2 \varepsilon^2 c(p, q)^2 m)$ fraction of runs. -/
theorem polya_proofreading_cor_linear {p q : ℚ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (n : ℕ) (t : Fin n → Fin 2)
    (hm : 1 ≤ hammingWeight t) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (((p.den ^ n * q.den ^ n : ℕ) : ℝ))⁻¹ *
      ((Finset.univ.filter (fun j : Fin (p.den ^ n * q.den ^ n) ↦
        polyaApproxWithin ((canonicalTwoProofreaders p q n).runs j).1
          ((canonicalTwoProofreaders p q n).runs j).2 t (hammingWeight t)
          (ε * (hammingWeight t : ℝ)))).card : ℝ) ≥
      1 - 6 * Real.exp (-2 * ε ^ 2 * polyaConst p q ^ 2 * (hammingWeight t : ℝ)) := by
  set m := hammingWeight t
  set a : ℝ := ε * (m : ℝ)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have ha0 : 0 ≤ a := by positivity
  have ham : a ≤ (m : ℝ) := by nlinarith
  have hmain := polya_proofreading_bound hp0 hp1 hq0 hq1 n t hm ha0 ham
  have hexp : -2 * polyaConst p q ^ 2 * a ^ 2 / (m : ℝ) =
      -2 * ε ^ 2 * polyaConst p q ^ 2 * (m : ℝ) := by
    simp only [a]
    field_simp [hm_pos.ne']
  rwa [hexp] at hmain

/-- **Corollary 1.7 (asymptotic limit)**: for fixed $\varepsilon \in (0, 1)$,
the lower bound $1 - 6\exp(-2\varepsilon^2 c(p, q)^2 m)$ converges to $1$ as $m \to \infty$. -/
theorem polya_proofreading_cor_linear_tendsto {p q : ℚ} (hp0 : 0 < p) (hq0 : 0 < q)
    {ε : ℝ} (hε0 : 0 < ε) :
    Tendsto (fun m : ℕ ↦ 1 - 6 * Real.exp (-2 * ε ^ 2 * polyaConst p q ^ 2 * (m : ℝ)))
      atTop (𝓝 1) := by
  have hc_pos : 0 < 2 * ε ^ 2 * polyaConst p q ^ 2 := by
    have := polyaConst_pos hp0 hq0
    positivity
  have hneg : Tendsto (fun m : ℕ ↦ -(2 * ε ^ 2 * polyaConst p q ^ 2 * (m : ℝ))) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hc_pos tendsto_natCast_atTop_atTop)
  have hexp : Tendsto (fun m : ℕ ↦ Real.exp (-2 * ε ^ 2 * polyaConst p q ^ 2 * (m : ℝ)))
      atTop (𝓝 0) := by
    have hcomp : (fun m : ℕ ↦ Real.exp (-2 * ε ^ 2 * polyaConst p q ^ 2 * (m : ℝ))) =
        Real.exp ∘ (fun m : ℕ ↦ -(2 * ε ^ 2 * polyaConst p q ^ 2 * (m : ℝ))) := by
      ext m
      simp only [Function.comp_apply]
      congr 1
      ring
    rw [hcomp]
    exact Real.tendsto_exp_atBot.comp hneg
  simpa using tendsto_const_nhds.sub (hexp.const_mul 6)

end Papers.arxiv_2506_11358
