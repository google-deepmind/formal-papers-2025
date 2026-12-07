module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifeng Xiong, Junsheng Mu, Shuangyang Li,
   Marco Lops, Jianhua Zhang, "Masked Modulation: High-Throughput Half-Duplex ISAC Transmission
   Waveform Design", arXiv:2502.08996 (v2), https://arxiv.org/abs/2502.08996. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DifferenceSet.SingerHyperplane
public import Papers.arxiv_2502_08996.Defs
public import Papers.arxiv_2502_08996.Expectation
public import Papers.arxiv_2502_08996.RangeGlint

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Singer Projective Difference-Set Masks and Joint Non-Vacuity

This module formalizes the Singer projective difference-set optimality results (`prop:singer_ideal`,
`tab:singer_examples`) of Xiong, Mu, Li, Lops, and Zhang (`arXiv:2502.08996v2`, Section IV.B)
under standard Lean axioms, together with an explicit joint non-vacuity witness combining QPSK
constellation symbols and the `PG(2, 2)` Singer mask.

## Main declarations

- **Singer projective difference sets (`prop:singer_ideal`, `tab:singer_examples`)**:
  `singerMask`, `dutyCycle_singerMask`, `pesl_singerMask_eq`,
  `singer_isMainlobeFluctuationIdeal_and_isPESLIdeal`, `singer_pg_two_two_ideal`,
  `singer_pg_two_three_ideal`, `singer_pg_three_two_ideal`, `singer_pg_three_three_ideal`.
- **Joint QPSK and Singer-mask witness**:
  `qpsk_pg_two_two_joint_witness`.

## Source correspondence

- `main.tex` (`arXiv:2502.08996v2`):
  - Table II (`tab:singer_examples`, `main.tex:525-537`):
    `singer_pg_two_two_ideal`, `singer_pg_two_three_ideal`, `singer_pg_three_two_ideal`,
    `singer_pg_three_three_ideal`.
  - Proposition 7 (`\label{prop:singer_ideal}`, `main.tex:569-581`, `1020-1082`):
    `dutyCycle_singerMask`, `singer_isMainlobeFluctuationIdeal_and_isPESLIdeal`.
-/

public section

namespace Papers.arxiv_2502_08996

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

section SingerMASM

/-- Binary indicator transmission mask associated with a difference set `D : Finset (ZMod v)`. -/
def singerMask {v : ℕ} (D : Finset (ZMod v)) (n : ZMod v) : ℝ :=
  if n ∈ D then 1 else 0

lemma singerMask_def {v : ℕ} (D : Finset (ZMod v)) :
    singerMask D = fun n : ZMod v ↦ if n ∈ D then 1 else 0 := by rfl

@[simp]
lemma singerMask_apply {v : ℕ} (D : Finset (ZMod v)) (n : ZMod v) :
    singerMask D n = if n ∈ D then 1 else 0 := by rfl

lemma isBinaryMask_singerMask {v : ℕ} (D : Finset (ZMod v)) :
    IsBinaryMask (singerMask D) :=
  isBinaryMask_iff.mpr fun n ↦ by by_cases hn : n ∈ D <;> simp [hn]

private lemma nat_sub_one_dvd_pow_sub_one {q n : ℕ} : q - 1 ∣ q ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq
      have hpow : 1 ≤ q ^ n := Nat.one_le_pow _ _ hq1
      have hsplit : q ^ (n + 1) - 1 = q * (q ^ n - 1) + (q - 1) := by
        rw [pow_succ', Nat.mul_sub_left_distrib, mul_one]
        have hle : q ≤ q * q ^ n := Nat.le_mul_of_pos_right q hpow
        omega
      rw [hsplit]
      exact dvd_add (dvd_mul_of_dvd_right ih q) dvd_rfl

private lemma orbit_ray_card {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    [Module.Finite F V] {q n v k₀ l : ℕ} [NeZero v] {H : ZMod v → Submodule F V}
    {π : ZMod v → V} {D : Finset (ZMod v)} (hHF : Finset.IsHyperplaneFamily q n H)
    (hπ_ne : ∀ j : ZMod v, π j ≠ 0)
    (hD_ds : D.IsDifferenceSet v k₀ l) (hk₀ : 2 ≤ k₀) (hk₀_lt : k₀ < v)
    (hmem_iff : ∀ i j : ZMod v, π j ∈ H i ↔ j - i ∈ D) (W : Submodule F V) :
    (q - 1) * Nat.card {j : ZMod v // π j ∈ W} = Nat.card W - 1 := by
  classical
  let _ : Finite V := Module.finite_of_finite F
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Finite W := Module.finite_of_finite F
  let _ : Fintype W := Fintype.ofFinite W
  let φ : Fˣ × ZMod v → {x : V // x ≠ 0} :=
    fun p ↦ ⟨(p.1 : F) • π p.2, smul_ne_zero p.1.ne_zero (hπ_ne p.2)⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨c₁, j₁⟩ ⟨c₂, j₂⟩ heq
    have hvec : (c₁ : F) • π j₁ = (c₂ : F) • π j₂ := congrArg Subtype.val heq
    have himg : D.image (· + (-j₁)) = D.image (· + (-j₂)) := by
      ext y
      simp only [Finset.mem_image]
      have hiff : y + j₁ ∈ D ↔ y + j₂ ∈ D := by
        have hsub₁ : j₁ - (-y) = y + j₁ := by ring
        have hsub₂ : j₂ - (-y) = y + j₂ := by ring
        rw [← hsub₁, ← hsub₂, ← hmem_iff (-y) j₁, ← hmem_iff (-y) j₂,
          ← Submodule.smul_mem_iff (H (-y)) c₁.ne_zero, hvec,
          Submodule.smul_mem_iff (H (-y)) c₂.ne_zero]
      constructor
      · rintro ⟨d, hd, rfl⟩
        refine ⟨d + (-j₁) + j₂, ?_, by ring⟩
        have h1 : d + (-j₁) + j₁ = d := by ring
        exact hiff.mp (by rw [h1]; exact hd)
      · rintro ⟨d, hd, rfl⟩
        refine ⟨d + (-j₂) + j₁, ?_, by ring⟩
        have h2 : d + (-j₂) + j₂ = d := by ring
        exact hiff.mpr (by rw [h2]; exact hd)
    have hj_neg : -j₁ = -j₂ := hD_ds.injective_image_add_right hk₀ hk₀_lt himg
    have hj : j₁ = j₂ := neg_injective hj_neg
    subst hj
    have hc : (c₁ : F) = (c₂ : F) := smul_left_injective F (hπ_ne j₁) hvec
    exact Prod.ext (Units.ext hc) rfl
  have hcard_V_ne : Fintype.card {x : V // x ≠ 0} = Fintype.card V - 1 := by
    have h : (Finset.univ.erase (0 : V)).card = Fintype.card V - 1 :=
      Finset.card_erase_of_mem (Finset.mem_univ (0 : V))
    rw [Fintype.card_subtype, ← h]
    congr 1; ext x; simp
  have hcard_eq : Fintype.card (Fˣ × ZMod v) = Fintype.card {x : V // x ≠ 0} := by
    rw [Fintype.card_prod, Fintype.card_units, hHF.card_field, ZMod.card,
      hcard_V_ne, hHF.card_space, mul_comm]
    have hidx := hHF.card_index_mul
    rwa [ZMod.card] at hidx
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard_eq⟩
  let e : {p : Fˣ × ZMod v // π p.2 ∈ W} ≃ {w : W // w ≠ 0} :=
    { toFun := fun p ↦
        ⟨⟨(p.1.1 : F) • π p.1.2, W.smul_mem (p.1.1 : F) p.2⟩,
          fun h0 ↦ smul_ne_zero p.1.1.ne_zero (hπ_ne p.1.2) (congrArg Subtype.val h0)⟩
      invFun := fun w ↦
        let y : {x : V // x ≠ 0} := ⟨w.1.1, fun h0 ↦ w.2 (Subtype.ext h0)⟩
        let p := Function.surjInv hφ_bij.2 y
        ⟨p, by
          have hp_eq : (p.1 : F) • π p.2 = w.1.1 :=
            congrArg Subtype.val (Function.surjInv_eq hφ_bij.2 y)
          have hmemW : (p.1 : F) • π p.2 ∈ W := hp_eq ▸ w.1.2
          exact (Submodule.smul_mem_iff W p.1.ne_zero).mp hmemW⟩
      left_inv := fun p ↦ by
        ext1
        apply hφ_inj
        ext1
        let y : {x : V // x ≠ 0} :=
          ⟨(p.1.1 : F) • π p.1.2, smul_ne_zero p.1.1.ne_zero (hπ_ne p.1.2)⟩
        exact congrArg Subtype.val (Function.surjInv_eq hφ_bij.2 y)
      right_inv := fun w ↦ by
        ext1; ext1
        let y : {x : V // x ≠ 0} := ⟨w.1.1, fun h0 ↦ w.2 (Subtype.ext h0)⟩
        exact congrArg (fun z : {x : V // x ≠ 0} ↦ z.1) (Function.surjInv_eq hφ_bij.2 y) }
  have hcard_W_ne : Fintype.card {w : W // w ≠ 0} = Fintype.card W - 1 := by
    have h : (Finset.univ.erase (0 : W)).card = Fintype.card W - 1 :=
      Finset.card_erase_of_mem (Finset.mem_univ (0 : W))
    rw [Fintype.card_subtype, ← h]
    congr 1; ext w; simp
  have hcard_e := Fintype.card_congr e
  rw [hcard_W_ne] at hcard_e
  have hcard_dom : Fintype.card {p : Fˣ × ZMod v // π p.2 ∈ W} =
      (q - 1) * Nat.card {j : ZMod v // π j ∈ W} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype]
    have hprod : (Finset.univ.filter fun p : Fˣ × ZMod v ↦ π p.2 ∈ W) =
        (Finset.univ : Finset Fˣ) ×ˢ (Finset.univ.filter fun j : ZMod v ↦ π j ∈ W) := by
      ext ⟨c, j⟩; simp
    rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_units, hHF.card_field]
  have hcard_W_nat : Nat.card W = Fintype.card W := Nat.card_eq_fintype_card
  omega

private lemma singer_sidelobeMatrix_eq_or {F V : Type*} [Field F] [Fintype F] [AddCommGroup V]
    [Module F V] [Module.Finite F V] {q n v k₀ l : ℕ} [NeZero v] (hn : 2 ≤ n)
    {H : ZMod v → Submodule F V} {π : ZMod v → V} {D : Finset (ZMod v)}
    (hHF : Finset.IsHyperplaneFamily q n H)
    (hπ_ne : ∀ j : ZMod v, π j ≠ 0) (hD_ds : D.IsDifferenceSet v k₀ l)
    (hk₀ : 2 ≤ k₀) (hk₀_lt : k₀ < v) (hmem_iff : ∀ i j : ZMod v, π j ∈ H i ↔ j - i ∈ D)
    {a b : ZMod v} (hab : a ≠ b) :
    sidelobeMatrix (singerMask D) a b = 0 ∨
      sidelobeMatrix (singerMask D) a b = ((q ^ (n - 2) : ℕ) : ℝ) := by
  classical
  have hq1 : 1 < q := hHF.one_lt_q
  have hq_sub_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq1
  let S₂ : Finset (ZMod v) := Finset.univ.filter fun j : ZMod v ↦
    π j ∈ (H a ⊓ H b : Submodule F V)
  let S₃ : Finset (ZMod v) := Finset.univ.filter fun j : ZMod v ↦
    π j ∈ (H a ⊓ H b ⊓ H 0 : Submodule F V)
  have hsub : S₃ ⊆ S₂ := by
    intro j hj
    simp only [S₂, S₃, Finset.mem_filter, Finset.mem_univ, true_and, Submodule.mem_inf] at hj ⊢
    exact ⟨hj.1.1, hj.1.2⟩
  have hsum_eq : sidelobeMatrix (singerMask D) a b = ((S₂ \ S₃).card : ℝ) := by
    rw [sidelobeMatrix_apply, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one,
      ← Finset.univ_inter (S₂ \ S₃), ← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [singerMask_apply, S₂, S₃, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
      true_and, Submodule.mem_inf, hmem_iff, sub_zero]
    by_cases hj0 : j ∈ D <;> by_cases hja : j - a ∈ D <;> by_cases hjb : j - b ∈ D <;>
      simp [hj0, hja, hjb]
  have hS₂_card : Nat.card {j : ZMod v // π j ∈ (H a ⊓ H b : Submodule F V)} = S₂.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hS₃_card : Nat.card {j : ZMod v // π j ∈ (H a ⊓ H b ⊓ H 0 : Submodule F V)} = S₃.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have horb₂ := orbit_ray_card hHF hπ_ne hD_ds hk₀ hk₀_lt hmem_iff (H a ⊓ H b)
  rw [hS₂_card, hHF.card_inf_eq hab] at horb₂
  have horb₃ := orbit_ray_card hHF hπ_ne hD_ds hk₀ hk₀_lt hmem_iff (H a ⊓ H b ⊓ H 0)
  rw [hS₃_card] at horb₃
  rcases hHF.card_inf_inf_eq_or hn hab 0 with hcard₃ | hcard₃
  · rw [hcard₃] at horb₃
    have hcard_eq : S₃.card = S₂.card :=
      Nat.eq_of_mul_eq_mul_left hq_sub_pos (horb₃.trans horb₂.symm)
    left
    rw [hsum_eq, Finset.card_sdiff_of_subset hsub, hcard_eq, Nat.sub_self, Nat.cast_zero]
  · rw [hcard₃] at horb₃
    have hpow_le : q ^ (n - 2) ≤ q ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h1_le : 1 ≤ q ^ (n - 2) := Nat.one_le_pow _ _ (by omega)
    have hdiff_pow : q ^ (n - 1) - q ^ (n - 2) = (q - 1) * q ^ (n - 2) := by
      have hexp : n - 1 = (n - 2) + 1 := by omega
      rw [hexp, pow_succ', Nat.mul_sub_right_distrib, one_mul]
    have hmul : (q - 1) * (S₂.card - S₃.card) = (q - 1) * q ^ (n - 2) := by
      rw [Nat.mul_sub_left_distrib, horb₂, horb₃]
      omega
    have hcard_diff : S₂.card - S₃.card = q ^ (n - 2) := Nat.eq_of_mul_eq_mul_left hq_sub_pos hmul
    right
    rw [hsum_eq, Finset.card_sdiff_of_subset hsub, hcard_diff]

private lemma nat_pow_sub_two_eq_ceil {q n : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) :
    let v := (q ^ (n + 1) - 1) / (q - 1)
    let ρ : ℝ := (((q ^ n - 1) / (q - 1) : ℕ) : ℝ) / (v : ℝ)
    ((q ^ (n - 2) : ℕ) : ℝ) =
      ((⌈(ρ * (1 - ρ) * (v : ℝ) ^ 2 * (ρ * (v : ℝ) - 1)) /
        (((v : ℝ) - 1) * ((v : ℝ) - 2))⌉ : ℤ) : ℝ) := by
  intro v ρ
  have hq1_nat : 0 < q - 1 := by omega
  have hdvd_v : q - 1 ∣ q ^ (n + 1) - 1 := nat_sub_one_dvd_pow_sub_one
  have hdvd_k : q - 1 ∣ q ^ n - 1 := nat_sub_one_dvd_pow_sub_one
  have hv_mul : v * (q - 1) = q ^ (n + 1) - 1 := Nat.div_mul_cancel hdvd_v
  have hk_mul : ((q ^ n - 1) / (q - 1)) * (q - 1) = q ^ n - 1 := Nat.div_mul_cancel hdvd_k
  have h1_le_qn1 : 1 ≤ q ^ (n + 1) := Nat.one_le_pow _ _ (by omega)
  have h1_le_qn : 1 ≤ q ^ n := Nat.one_le_pow _ _ (by omega)
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqm1_ne : (q : ℝ) - 1 ≠ 0 := by linarith
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hv_cast : (v : ℝ) = ((q : ℝ) ^ (n + 1) - 1) / ((q : ℝ) - 1) := by
    have h := congrArg (fun x : ℕ ↦ (x : ℝ)) hv_mul
    push_cast [h1_le_qn1, (show 1 ≤ q by omega)] at h
    exact eq_div_of_mul_eq hqm1_ne h
  have hk_cast : (((q ^ n - 1) / (q - 1) : ℕ) : ℝ) = ((q : ℝ) ^ n - 1) / ((q : ℝ) - 1) := by
    have h := congrArg (fun x : ℕ ↦ (x : ℝ)) hk_mul
    push_cast [h1_le_qn, (show 1 ≤ q by omega)] at h
    exact eq_div_of_mul_eq hqm1_ne h
  have hden_q_pos : (0 : ℝ) < (q : ℝ) ^ (n + 1) - 2 * (q : ℝ) + 1 := by
    have h2q_le : 2 * (q : ℝ) ≤ (q : ℝ) ^ (n + 1) := by
      calc 2 * (q : ℝ) ≤ (q : ℝ) * (q : ℝ) := by nlinarith
        _ = (q : ℝ) ^ 2 := (sq _).symm
        _ ≤ (q : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    linarith
  have hpow_2n1 : (q : ℝ) ^ (2 * n - 1) = (q : ℝ) ^ (n - 2) * (q : ℝ) ^ (n + 1) := by
    rw [← pow_add]; congr 1; omega
  have hpow_n : (q : ℝ) ^ n = (q : ℝ) ^ (n - 2) * (q : ℝ) ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have hpow_np1 : (q : ℝ) ^ (n + 1) = (q : ℝ) ^ (n - 2) * (q : ℝ) ^ 3 := by
    rw [← pow_add]; congr 1; omega
  have hfrac_eq :
      (ρ * (1 - ρ) * (v : ℝ) ^ 2 * (ρ * (v : ℝ) - 1)) / (((v : ℝ) - 1) * ((v : ℝ) - 2)) =
        ((q : ℝ) ^ (2 * n - 1) - (q : ℝ) ^ n) / ((q : ℝ) ^ (n + 1) - 2 * (q : ℝ) + 1) := by
    have hnum_ne : (q : ℝ) ^ (n + 1) - 1 ≠ 0 := by
      have : (8 : ℝ) ≤ (q : ℝ) ^ (n + 1) := by
        calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
          _ ≤ (q : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hq_real 3
          _ ≤ (q : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by linarith) (by omega)
      linarith
    have hv_ne : (v : ℝ) ≠ 0 := by
      rw [hv_cast]; exact div_ne_zero hnum_ne hqm1_ne
    have hqn_ne : (q : ℝ) ^ n - 1 ≠ 0 := by
      have : (4 : ℝ) ≤ (q : ℝ) ^ n := by
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (q : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hq_real 2
          _ ≤ (q : ℝ) ^ n := pow_le_pow_right₀ (by linarith) hn
      linarith
    have hq_ne : (q : ℝ) ≠ 0 := by linarith
    have hden_ne : (q : ℝ) ^ (n + 1) - 2 * (q : ℝ) + 1 ≠ 0 := ne_of_gt hden_q_pos
    have hρv : ρ * (v : ℝ) = ((q : ℝ) ^ n - 1) / ((q : ℝ) - 1) := by
      dsimp only [ρ]; rw [div_mul_cancel₀ _ hv_ne, hk_cast]
    have h1ρv : (1 - ρ) * (v : ℝ) = (q : ℝ) ^ n := by
      calc (1 - ρ) * (v : ℝ) = (v : ℝ) - ρ * (v : ℝ) := by ring
        _ = ((q : ℝ) ^ (n + 1) - 1) / ((q : ℝ) - 1) - ((q : ℝ) ^ n - 1) / ((q : ℝ) - 1) := by
          rw [hρv, hv_cast]
        _ = ((q : ℝ) ^ (n + 1) - (q : ℝ) ^ n) / ((q : ℝ) - 1) := by ring
        _ = (q : ℝ) ^ n * ((q : ℝ) - 1) / ((q : ℝ) - 1) := by rw [pow_succ]; ring
        _ = (q : ℝ) ^ n := mul_div_cancel_right₀ _ hqm1_ne
    have hρv1 : ρ * (v : ℝ) - 1 = (q : ℝ) * ((q : ℝ) ^ (n - 1) - 1) / ((q : ℝ) - 1) := by
      rw [hρv]
      have hqn_split : (q : ℝ) ^ n = (q : ℝ) ^ (n - 1) * (q : ℝ) := by
        rw [← pow_succ]; congr 1; omega
      rw [hqn_split]; field_simp [hqm1_ne]; ring
    have hv1 : (v : ℝ) - 1 = (q : ℝ) * ((q : ℝ) ^ n - 1) / ((q : ℝ) - 1) := by
      rw [hv_cast, pow_succ]; field_simp [hqm1_ne]; ring
    have hv2 : (v : ℝ) - 2 = ((q : ℝ) ^ (n + 1) - 2 * (q : ℝ) + 1) / ((q : ℝ) - 1) := by
      rw [hv_cast]; field_simp [hqm1_ne]; ring
    have hnum_rew :
        ρ * (1 - ρ) * (v : ℝ) ^ 2 * (ρ * (v : ℝ) - 1) =
          (ρ * (v : ℝ)) * ((1 - ρ) * (v : ℝ)) * (ρ * (v : ℝ) - 1) := by ring
    rw [hnum_rew, hρv1, hρv, h1ρv, hv1, hv2]
    have h2n1_split : (q : ℝ) ^ (2 * n - 1) = (q : ℝ) ^ n * (q : ℝ) ^ (n - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [h2n1_split]
    field_simp [hqm1_ne, hqn_ne, hq_ne, hden_ne]
  have hceil_eq :
      ⌈(ρ * (1 - ρ) * (v : ℝ) ^ 2 * (ρ * (v : ℝ) - 1)) / (((v : ℝ) - 1) * ((v : ℝ) - 2))⌉ =
        ((q ^ (n - 2) : ℕ) : ℤ) := by
    rw [hfrac_eq, Int.ceil_eq_iff, Int.cast_natCast, Nat.cast_pow,
      div_le_iff₀ hden_q_pos, lt_div_iff₀ hden_q_pos]
    constructor
    · rw [hpow_2n1, hpow_n]
      have hsq_pos : (0 : ℝ) < (q : ℝ) ^ (n - 2) * ((q : ℝ) - 1) :=
        mul_pos (pow_pos (by linarith) _) hqm1_pos
      have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ (n - 2) := one_le_pow₀ (by linarith)
      nlinarith
    · rw [hpow_2n1, hpow_n]
      have hnonneg : (0 : ℝ) ≤ (q : ℝ) ^ (n - 2) * ((q : ℝ) - 1) ^ 2 :=
        mul_nonneg (pow_nonneg (by linarith) _) (sq_nonneg _)
      nlinarith
  rw [hceil_eq, Int.cast_natCast]

/-- Duty cycle of the Singer difference-set mask (`\eqref{duty_cycle_singer}`, `main.tex:576`). -/
theorem dutyCycle_singerMask {q n : ℕ} (hq : IsPrimePow q) (hn : 0 < n) :
    let _ : NeZero ((q ^ (n + 1) - 1) / (q - 1)) := Finset.neZero_singerDim hq
    let v := (q ^ (n + 1) - 1) / (q - 1)
    dutyCycle (singerMask (Finset.singerDimDifferenceSet q n)) =
      (((q ^ n - 1) / (q - 1) : ℕ) : ℝ) / (v : ℝ) := by
  let _ : NeZero ((q ^ (n + 1) - 1) / (q - 1)) := Finset.neZero_singerDim hq
  have hD_ds := Finset.isDifferenceSet_singerDimDifferenceSet hq hn
  dsimp only
  rw [singerMask_def, dutyCycle_indicator, hD_ds.card]

/-- Standard unit-power QPSK constellation symbols `{1, i, -1, -i}` indexed by `Fin 4`. -/
abbrev qpskPoint (c : Fin 4) : ℂ :=
  Complex.qpskPoint c

lemma qpskPoint_zero : qpskPoint 0 = 1 := Complex.qpskPoint_zero
lemma qpskPoint_one : qpskPoint 1 = Complex.I := Complex.qpskPoint_one
lemma qpskPoint_two : qpskPoint 2 = -1 := Complex.qpskPoint_two
lemma qpskPoint_three : qpskPoint 3 = -Complex.I := Complex.qpskPoint_three

lemma isValidConstellation_qpsk {ι : Type*} [Fintype ι] :
    let μ₀ : Measure (Fin 4) := ((4 : ℝ≥0∞)⁻¹) • Measure.count
    IsValidConstellation (Measure.pi fun _ : ι ↦ μ₀)
      (fun (i : ι) (ω : ι → Fin 4) ↦ qpskPoint (ω i)) 1 :=
  Complex.isRotSymUnitConstellation_qpsk_pi

private lemma sum_range_eq_zmod {v : ℕ} [NeZero v] (f : ZMod v → ℝ) :
    (∑ a ∈ Finset.range v, f (a : ZMod v)) = ∑ a : ZMod v, f a := by
  refine Finset.sum_bij (fun (a : ℕ) _ ↦ (a : ZMod v)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro a₁ ha₁ a₂ ha₂ heq
    have hval := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha₁),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp ha₂)] at hval
  · intro b _
    exact ⟨b.val, Finset.mem_range.mpr (ZMod.val_lt b), ZMod.natCast_zmod_val b⟩
  · intro _ _
    rfl

/-- **Proposition 7 (`prop:singer_ideal`, `main.tex:569-581`)**: for every prime power `q` and
projective dimension `n ≥ 2`, there exists a Singer `(v, k₀, l)`-difference set `D` of `PG(n, q)`
with `v = (q^{n+1} - 1) / (q - 1)`, `k₀ = (q^n - 1) / (q - 1)`, and `l = (q^{n-1} - 1) / (q - 1)`
whose indicator transmission mask `m = singerMask D` achieves `PESL = q^{n - 2}` and is
simultaneously mainlobe-fluctuation-ideal and PESL-ideal. -/
theorem singer_isMainlobeFluctuationIdeal_and_isPESLIdeal {q n : ℕ} (hq : IsPrimePow q)
    (hn : 2 ≤ n) :
    let _ : NeZero ((q ^ (n + 1) - 1) / (q - 1)) := Finset.neZero_singerDim hq
    let v := (q ^ (n + 1) - 1) / (q - 1)
    ∃ D : Finset (ZMod v),
      D.IsDifferenceSet v ((q ^ n - 1) / (q - 1)) ((q ^ (n - 1) - 1) / (q - 1)) ∧
      let m := singerMask D
      pesl v (fun k l ↦ sidelobeMatrix m (k : ZMod v) (l : ZMod v)) =
          ((q ^ (n - 2) : ℕ) : ℝ) ∧
        IsMainlobeFluctuationIdeal m ∧ IsPESLIdeal m := by
  let _ : NeZero ((q ^ (n + 1) - 1) / (q - 1)) := Finset.neZero_singerDim hq
  let v := (q ^ (n + 1) - 1) / (q - 1)
  rcases hq with ⟨p, k, hp, hk, rfl⟩
  let q₀ := p ^ k
  rcases Finset.exists_isDifferenceSet_singer_dim_prime_pow p k n hp.nat_prime hk (by omega) with
    ⟨hv₀, F, L, hField, hFin, hAdd, hMod, hFinMod, H, π, D₀, hHF, _, hπ_ne, hD₀_ds, hmem_iff⟩
  refine ⟨D₀, hD₀_ds, ?_⟩
  let m := singerMask D₀
  have hm : IsBinaryMask m := isBinaryMask_singerMask _
  have hideal_ml : IsMainlobeFluctuationIdeal m :=
    isMainlobeFluctuationIdeal_of_isDifferenceSet hD₀_ds
  have hρ : dutyCycle m = (((q₀ ^ n - 1) / (q₀ - 1) : ℕ) : ℝ) / (v : ℝ) := by
    dsimp only [m]
    rw [singerMask_def, dutyCycle_indicator, hD₀_ds.card]
  have hq_ge : 2 ≤ q₀ := hHF.one_lt_q
  have hq_sub_pos : 1 ≤ q₀ - 1 := Nat.sub_pos_of_lt hq_ge
  have hq2 : 4 ≤ q₀ ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ q₀ ^ 2 := Nat.pow_le_pow_left hq_ge 2
      _ ≤ q₀ ^ n := Nat.pow_le_pow_right (by omega) hn
  have hq3 : 8 ≤ q₀ ^ (n + 1) := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ q₀ ^ 3 := Nat.pow_le_pow_left hq_ge 3
      _ ≤ q₀ ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2q_le_qn : 2 * q₀ ≤ q₀ ^ n := by
    calc 2 * q₀ ≤ q₀ * q₀ := Nat.mul_le_mul_right q₀ hq_ge
      _ = q₀ ^ 2 := (sq q₀).symm
      _ ≤ q₀ ^ n := Nat.pow_le_pow_right (by omega) hn
  have h4q_le_qn1 : 4 * q₀ ≤ q₀ ^ (n + 1) := by
    calc 4 * q₀ ≤ q₀ ^ 2 * q₀ := Nat.mul_le_mul_right q₀ (Nat.pow_le_pow_left hq_ge 2)
      _ = q₀ ^ 3 := (pow_succ q₀ 2).symm
      _ ≤ q₀ ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hv_gt_two : 2 < v := by
    have hdvd : q₀ - 1 ∣ q₀ ^ (n + 1) - 1 := nat_sub_one_dvd_pow_sub_one
    have hmul : v * (q₀ - 1) = q₀ ^ (n + 1) - 1 := Nat.div_mul_cancel hdvd
    have hmul' : 2 * (q₀ - 1) < v * (q₀ - 1) := by
      rw [hmul]
      have : 2 * (q₀ - 1) ≤ 2 * q₀ := by omega
      omega
    exact Nat.lt_of_mul_lt_mul_right hmul'
  have hρ_pos : 0 < dutyCycle m := by
    rw [hρ]
    refine div_pos ?_ (Nat.cast_pos.mpr (by omega))
    have hdvd : q₀ - 1 ∣ q₀ ^ n - 1 := nat_sub_one_dvd_pow_sub_one
    have hmul : ((q₀ ^ n - 1) / (q₀ - 1)) * (q₀ - 1) = q₀ ^ n - 1 := Nat.div_mul_cancel hdvd
    have hmul' : 0 * (q₀ - 1) < ((q₀ ^ n - 1) / (q₀ - 1)) * (q₀ - 1) := by rw [hmul]; omega
    exact Nat.cast_pos.mpr (Nat.lt_of_mul_lt_mul_right hmul')
  have hρ_lt_one : dutyCycle m < 1 := by
    rw [hρ, div_lt_one (Nat.cast_pos.mpr (by omega))]
    have hdvd_v : q₀ - 1 ∣ q₀ ^ (n + 1) - 1 := nat_sub_one_dvd_pow_sub_one
    have hdvd_k : q₀ - 1 ∣ q₀ ^ n - 1 := nat_sub_one_dvd_pow_sub_one
    have hmul_v : v * (q₀ - 1) = q₀ ^ (n + 1) - 1 := Nat.div_mul_cancel hdvd_v
    have hmul_k : ((q₀ ^ n - 1) / (q₀ - 1)) * (q₀ - 1) = q₀ ^ n - 1 := Nat.div_mul_cancel hdvd_k
    have hqn_lt : q₀ ^ n < q₀ ^ (n + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    have hmul' : ((q₀ ^ n - 1) / (q₀ - 1)) * (q₀ - 1) < v * (q₀ - 1) := by
      rw [hmul_k, hmul_v]; omega
    exact Nat.cast_lt.mpr (Nat.lt_of_mul_lt_mul_right hmul')
  have hρv_gt_one : 1 < dutyCycle m * (v : ℝ) := by
    rw [hρ, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
    have hdvd : q₀ - 1 ∣ q₀ ^ n - 1 := nat_sub_one_dvd_pow_sub_one
    have hmul : ((q₀ ^ n - 1) / (q₀ - 1)) * (q₀ - 1) = q₀ ^ n - 1 := Nat.div_mul_cancel hdvd
    have hmul' : 1 * (q₀ - 1) < ((q₀ ^ n - 1) / (q₀ - 1)) * (q₀ - 1) := by
      rw [hmul]
      have : 1 * (q₀ - 1) ≤ q₀ := by omega
      omega
    exact Nat.one_lt_cast.mpr (Nat.lt_of_mul_lt_mul_right hmul')
  have hk₀_ge : 2 ≤ (q₀ ^ n - 1) / (q₀ - 1) := by
    have hdvd : q₀ - 1 ∣ q₀ ^ n - 1 := nat_sub_one_dvd_pow_sub_one
    have hmul : ((q₀ ^ n - 1) / (q₀ - 1)) * (q₀ - 1) = q₀ ^ n - 1 := Nat.div_mul_cancel hdvd
    have hmul' : 2 * (q₀ - 1) ≤ ((q₀ ^ n - 1) / (q₀ - 1)) * (q₀ - 1) := by
      rw [hmul]
      have : 2 * (q₀ - 1) ≤ 2 * q₀ := by omega
      omega
    exact Nat.le_of_mul_le_mul_right hmul' hq_sub_pos
  have hk₀_lt : (q₀ ^ n - 1) / (q₀ - 1) < v := by
    have : (((q₀ ^ n - 1) / (q₀ - 1) : ℕ) : ℝ) < (v : ℝ) := by
      have := hρ_lt_one
      rw [hρ, div_lt_one (Nat.cast_pos.mpr (by omega))] at this
      exact this
    exact Nat.cast_lt.mp this
  have hside_or : ∀ a b : ZMod v, a ≠ b →
      sidelobeMatrix m a b = 0 ∨ sidelobeMatrix m a b = ((q₀ ^ (n - 2) : ℕ) : ℝ) :=
    fun a b hab ↦
      singer_sidelobeMatrix_eq_or hn hHF hπ_ne hD₀_ds hk₀_ge hk₀_lt hmem_iff hab
  let esl : ℕ → ℕ → ℝ := fun a b ↦ sidelobeMatrix m (a : ZMod v) (b : ZMod v)
  let S : Finset ℝ := (Finset.Ico 1 v).biUnion fun a ↦
    ((Finset.Ico 1 v).erase a).image fun b ↦ esl a b
  have hS_ne : S.Nonempty := by
    have h1 : 1 ∈ Finset.Ico 1 v := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have h2 : 2 ∈ (Finset.Ico 1 v).erase 1 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_Ico.mpr ⟨by omega, hv_gt_two⟩⟩
    exact ⟨esl 1 2, Finset.mem_biUnion.mpr ⟨1, h1, Finset.mem_image.mpr ⟨2, h2, rfl⟩⟩⟩
  have hpesl_le : pesl v esl ≤ ((q₀ ^ (n - 2) : ℕ) : ℝ) := by
    rw [pesl_def]
    refine csSup_le hS_ne ?_
    intro x hx
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hx) with ⟨a, ha, hxb⟩
    rcases Finset.mem_image.mp hxb with ⟨b, hb, rfl⟩
    rw [Finset.mem_Ico] at ha
    rw [Finset.mem_erase, Finset.mem_Ico] at hb
    have hab_zmod : (a : ZMod v) ≠ (b : ZMod v) := by
      intro heq
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt ha.2, ZMod.val_natCast_of_lt hb.2.2] at hval
      exact hb.1 hval.symm
    dsimp only [esl]
    rcases hside_or (a : ZMod v) (b : ZMod v) hab_zmod with h0 | hq2
    · rw [h0]; exact Nat.cast_nonneg _
    · rw [hq2]
  have hpesl_pos : 0 < pesl v esl := by
    have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (show 0 < v by omega)
    have hsum_pos :
        0 < ∑ a ∈ Finset.Ico 1 v, ∑ b ∈ (Finset.Ico 1 v).erase a, esl a b := by
      have hsum_eq :
          (∑ a ∈ Finset.Ico 1 v, ∑ b ∈ (Finset.Ico 1 v).erase a, esl a b) =
            dutyCycle m * (1 - dutyCycle m) * (v : ℝ) ^ 2 * (dutyCycle m * (v : ℝ) - 1) := by
        have h1 : ∀ a ∈ Finset.Ico 1 v,
            (∑ b ∈ (Finset.Ico 1 v).erase a, esl a b) =
              (∑ b ∈ Finset.Ico 1 v, esl a b) - esl a a := fun a ha ↦
          Finset.sum_erase_eq_sub ha
        rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
        have hrow : ∀ a ∈ Finset.Ico 1 v,
            (∑ b ∈ Finset.Ico 1 v, esl a b) =
              maskCrossCorr m (a : ZMod v) * (dutyCycle m * (v : ℝ)) := by
          intro a _
          simp only [esl, sidelobeMatrix_apply, maskCrossCorr_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hinner :
              (∑ b ∈ Finset.Ico 1 v, (1 - m j) * m (j - (a : ZMod v)) * m (j - (b : ZMod v))) =
                (1 - m j) * m (j - (a : ZMod v)) * ∑ b ∈ Finset.Ico 1 v, m (j - (b : ZMod v)) := by
            rw [Finset.mul_sum]
          rw [hinner]
          by_cases hmj : m j = 0
          · have htot : ∑ b : ZMod v, m (j - b) = dutyCycle m * (v : ℝ) := by
              have heq : ∑ b : ZMod v, m (j - b) = ∑ u : ZMod v, m u :=
                Fintype.sum_bijective (fun b : ZMod v ↦ j - b)
                  (sub_right_injective.bijective_of_finite) _ _ fun _ ↦ rfl
              rw [heq, dutyCycle_def, div_mul_cancel₀ _ (ne_of_gt hv_pos)]
            have hico : ∑ b ∈ Finset.Ico 1 v, m (j - (b : ZMod v)) = dutyCycle m * (v : ℝ) := by
              rw [Finset.sum_Ico_eq_sub _ (by omega), Finset.sum_range_one, Nat.cast_zero,
                sub_zero, hmj, sum_range_eq_zmod (fun b : ZMod v ↦ m (j - b)), htot, sub_zero]
            rw [hico]
          · have hmj1 : m j = 1 := by
              rcases (isBinaryMask_iff.mp hm) j with h0 | h1
              · exact absurd h0 hmj
              · exact h1
            simp [hmj1]
        have hdiag : ∀ a ∈ Finset.Ico 1 v, esl a a = maskCrossCorr m (a : ZMod v) := by
          intro a _
          simp only [esl, sidelobeMatrix_apply, maskCrossCorr_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rcases (isBinaryMask_iff.mp hm) (j - (a : ZMod v)) with h | h <;> simp [h]
        rw [Finset.sum_congr rfl hrow, Finset.sum_congr rfl hdiag, ← Finset.sum_mul]
        have hsum_a : ∑ a ∈ Finset.Ico 1 v, maskCrossCorr m (a : ZMod v) =
            dutyCycle m * (1 - dutyCycle m) * (v : ℝ) ^ 2 := by
          have h0 : maskCrossCorr m 0 = 0 := by
            rw [maskCrossCorr_apply]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            rcases (isBinaryMask_iff.mp hm) j with h | h <;> simp [h]
          rw [Finset.sum_Ico_eq_sub _ (by omega), Finset.sum_range_one, Nat.cast_zero, h0,
            sub_zero, sum_range_eq_zmod (maskCrossCorr m)]
          simp only [maskCrossCorr_apply]
          rw [Finset.sum_comm]
          have hinner_z : ∀ j : ZMod v,
              (∑ a : ZMod v, (1 - m j) * m (j - a)) = (1 - m j) * (dutyCycle m * (v : ℝ)) := by
            intro j
            rw [← Finset.mul_sum]
            have heq : ∑ a : ZMod v, m (j - a) = ∑ u : ZMod v, m u :=
              Fintype.sum_bijective (fun a : ZMod v ↦ j - a)
                (sub_right_injective.bijective_of_finite) _ _ fun _ ↦ rfl
            rw [heq, dutyCycle_def, div_mul_cancel₀ _ (ne_of_gt hv_pos)]
          rw [Finset.sum_congr rfl fun j _ ↦ hinner_z j, ← Finset.sum_mul, Finset.sum_sub_distrib,
            Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
          have hsum_m : ∑ j : ZMod v, m j = dutyCycle m * (v : ℝ) := by
            rw [dutyCycle_def, div_mul_cancel₀ _ (ne_of_gt hv_pos)]
          rw [hsum_m]
          ring
        rw [hsum_a]
        ring
      rw [hsum_eq]
      exact mul_pos (mul_pos (mul_pos hρ_pos (by linarith)) (sq_pos_of_pos hv_pos))
        (by linarith)
    have haesl_pos : 0 < aesl v esl := by
      rw [aesl_def]
      have hden_pos : 0 < ((v : ℝ) - 1) * ((v : ℝ) - 2) := by
        have hv2 : (2 : ℝ) < (v : ℝ) := by exact_mod_cast hv_gt_two
        nlinarith
      exact div_pos hsum_pos hden_pos
    have haesl_le : aesl v esl ≤ pesl v esl := by
      rw [aesl_def]
      have hden_pos : 0 < ((v : ℝ) - 1) * ((v : ℝ) - 2) := by
        have hv2 : (2 : ℝ) < (v : ℝ) := by exact_mod_cast hv_gt_two
        nlinarith
      rw [div_le_iff₀ hden_pos]
      have hsum_le :
          (∑ a ∈ Finset.Ico 1 v, ∑ b ∈ (Finset.Ico 1 v).erase a, esl a b) ≤
          ∑ a ∈ Finset.Ico 1 v, ∑ _ ∈ (Finset.Ico 1 v).erase a, pesl v esl :=
        Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦ by
          rw [pesl_def]
          exact _root_.le_csSup S.finite_toSet.bddAbove
            (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩))
      have hcard_a : ((Finset.Ico 1 v).card : ℝ) = (v : ℝ) - 1 := by
        rw [Nat.card_Ico, Nat.cast_sub (by omega), Nat.cast_one]
      have hcard_b : ∀ a ∈ Finset.Ico 1 v, (((Finset.Ico 1 v).erase a).card : ℝ) = (v : ℝ) - 2 := by
        intro a ha
        rw [Finset.card_erase_of_mem ha, Nat.card_Ico, Nat.cast_sub (by omega),
          Nat.cast_sub (by omega), Nat.cast_one]; ring
      have hconst :
          (∑ a ∈ Finset.Ico 1 v, ∑ _ ∈ (Finset.Ico 1 v).erase a, pesl v esl) =
          pesl v esl * (((v : ℝ) - 1) * ((v : ℝ) - 2)) := by
        rw [Finset.sum_congr rfl fun a ha ↦ by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_b a ha]]
        have : ∀ a ∈ Finset.Ico 1 v, ((v : ℝ) - 2) * pesl v esl = pesl v esl * ((v : ℝ) - 2) :=
          fun _ _ ↦ mul_comm _ _
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, hcard_a]
        ring
      linarith
    linarith
  have hpesl_eq : pesl v esl = ((q₀ ^ (n - 2) : ℕ) : ℝ) := by
    have hmem_S : pesl v esl ∈ S := by
      rw [pesl_def]
      exact Finset.mem_coe.mp (Finset.Nonempty.csSup_mem hS_ne)
    rcases Finset.mem_biUnion.mp hmem_S with ⟨a, ha, hxb⟩
    rcases Finset.mem_image.mp hxb with ⟨b, hb, hab_eq⟩
    rw [Finset.mem_Ico] at ha
    rw [Finset.mem_erase, Finset.mem_Ico] at hb
    have hab_zmod : (a : ZMod v) ≠ (b : ZMod v) := by
      intro heq
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt ha.2, ZMod.val_natCast_of_lt hb.2.2] at hval
      exact hb.1 hval.symm
    rcases hside_or (a : ZMod v) (b : ZMod v) hab_zmod with h0 | hq2
    · exfalso; linarith [show pesl v esl = 0 by rw [← hab_eq]; exact h0]
    · rw [← hab_eq]; exact hq2
  have hpesl_ideal : IsPESLIdeal m := by
    rw [isPESLIdeal_def]
    dsimp only
    rw [hpesl_eq, hρ]
    exact nat_pow_sub_two_eq_ceil hq_ge hn
  exact ⟨hpesl_eq, hideal_ml, hpesl_ideal⟩

private lemma sidelobeMatrix_singerMask_eq_natCast {v : ℕ} [NeZero v]
    (D : Finset (ZMod v)) (a b : ZMod v) :
    sidelobeMatrix (singerMask D) a b =
      (((((D.image (· + a)) ∩ (D.image (· + b))) \ D).card : ℕ) : ℝ) := by
  rw [sidelobeMatrix_apply, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one,
    ← Finset.univ_inter (((D.image (· + a)) ∩ (D.image (· + b))) \ D), ← Finset.sum_ite_mem]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have ha : j ∈ D.image (· + a) ↔ j - a ∈ D := by
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨d, hd, rfl⟩; simpa using hd
    · intro hja; exact ⟨j - a, hja, sub_add_cancel j a⟩
  have hb : j ∈ D.image (· + b) ↔ j - b ∈ D := by
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨d, hd, rfl⟩; simpa using hd
    · intro hjb; exact ⟨j - b, hjb, sub_add_cancel j b⟩
  simp only [singerMask_apply, Finset.mem_sdiff, Finset.mem_inter, ha, hb]
  by_cases hj0 : j ∈ D <;> by_cases hja : j - a ∈ D <;> by_cases hjb : j - b ∈ D <;>
    simp [hj0, hja, hjb]

private lemma pesl_singerMask_eq_of_values {v : ℕ} [NeZero v] (D : Finset (ZMod v)) (c : ℕ)
    (hall : ∀ k ∈ Finset.Ico 1 v, ∀ l ∈ (Finset.Ico 1 v).erase k,
      (((D.image (· + (k : ZMod v))) ∩ (D.image (· + (l : ZMod v)))) \ D).card = 0 ∨
        (((D.image (· + (k : ZMod v))) ∩ (D.image (· + (l : ZMod v)))) \ D).card = c)
    (hex0 : ∃ k ∈ Finset.Ico 1 v, ∃ l ∈ (Finset.Ico 1 v).erase k,
      (((D.image (· + (k : ZMod v))) ∩ (D.image (· + (l : ZMod v)))) \ D).card = 0)
    (hexc : ∃ k ∈ Finset.Ico 1 v, ∃ l ∈ (Finset.Ico 1 v).erase k,
      (((D.image (· + (k : ZMod v))) ∩ (D.image (· + (l : ZMod v)))) \ D).card = c) :
    pesl v (fun k l ↦ sidelobeMatrix (singerMask D) (k : ZMod v) (l : ZMod v)) = (c : ℝ) := by
  rw [pesl_def]
  have hset : (((Finset.Ico 1 v).biUnion fun k ↦
      ((Finset.Ico 1 v).erase k).image fun l : ℕ ↦
        sidelobeMatrix (singerMask D) (k : ZMod v) (l : ZMod v) : Finset ℝ) : Set ℝ) =
      {0, (c : ℝ)} := by
    ext x
    simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image,
      Set.mem_insert_iff, Set.mem_singleton_iff, sidelobeMatrix_singerMask_eq_natCast]
    constructor
    · rintro ⟨k, hk, l, hl, rfl⟩
      rcases hall k hk l hl with h0 | hc
      · left; exact_mod_cast h0
      · right; exact_mod_cast hc
    · rintro (rfl | rfl)
      · rcases hex0 with ⟨k, hk, l, hl, hval⟩
        refine ⟨k, hk, l, hl, ?_⟩
        exact_mod_cast hval
      · rcases hexc with ⟨k, hk, l, hl, hval⟩
        refine ⟨k, hk, l, hl, ?_⟩
        exact_mod_cast hval
  rw [hset, csSup_pair, sup_eq_right.mpr (Nat.cast_nonneg c)]

private def natShiftPairCount (v : ℕ) (L : List ℕ) (d : ℕ) : ℕ :=
  (List.range v).countP fun j ↦ decide (j ∈ L ∧ (j + v - d) % v ∈ L)

private def natTripleCount (v : ℕ) (L : List ℕ) (k l : ℕ) : ℕ :=
  (List.range v).countP fun j ↦
    decide (j ∉ L ∧ (j + v - k) % v ∈ L ∧ (j + v - l) % v ∈ L)

private lemma zmod_sub_val {v : ℕ} {j k : ℕ} (_ : j < v) (_ : k < v) :
    ((j : ZMod v) - (k : ZMod v)).val = (j + v - k) % v := by
  have heq : ((j + v - k : ℕ) : ZMod v) = (j : ZMod v) - (k : ZMod v) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]
  rw [← heq, ZMod.val_natCast]

private lemma card_filter_range_eq_countP (b : ℕ → Bool) (v : ℕ) :
    ((Finset.range v).filter (fun j ↦ b j = true)).card = (List.range v).countP b := by
  induction v with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert, List.range_succ, List.countP_append,
      List.countP_singleton]
    by_cases hb : b n = true
    · simp [hb, Finset.card_insert_of_notMem, ih]
    · simp [hb, ih]

private lemma card_filter_zmod_eq_countP {v : ℕ} [NeZero v] (p : ZMod v → Prop)
    [DecidablePred p] (b : ℕ → Bool) (hb : ∀ j < v, p (j : ZMod v) ↔ b j = true) :
    (Finset.univ.filter p).card = (List.range v).countP b := by
  have h1 : (Finset.univ.filter p).card =
      ((Finset.range v).filter (fun j ↦ b j = true)).card := by
    refine Finset.card_bij (fun (x : ZMod v) _ ↦ x.val) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨ZMod.val_lt x, (hb x.val (ZMod.val_lt x)).mp ?_⟩
      simpa [ZMod.natCast_zmod_val] using hx.2
    · intro x₁ _ x₂ _ hval
      exact ZMod.val_injective v hval
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      refine ⟨(j : ZMod v), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hb j hj.1).mpr hj.2⟩, ZMod.val_natCast_of_lt hj.1⟩
  rw [h1, card_filter_range_eq_countP]

private lemma mem_drop_one_range {v k : ℕ} (hk1 : 1 ≤ k) (hkv : k < v) :
    k ∈ (List.range v).drop 1 := by
  rw [List.mem_iff_getElem]
  refine ⟨k - 1, ?_, ?_⟩
  · simp; omega
  · simp; omega

private lemma isDifferenceSet_of_natList {v k₀ l : ℕ} [NeZero v] (D : Finset (ZMod v))
    (L : List ℕ) (hcard : D.card = k₀) (hmem : ∀ x : ZMod v, x ∈ D ↔ x.val ∈ L)
    (hcheck : (((List.range v).drop 1).all fun d ↦ natShiftPairCount v L d == l) = true) :
    D.IsDifferenceSet v k₀ l := by
  rw [Finset.isDifferenceSet_iff]
  refine ⟨ZMod.card v, hcard, fun d hd ↦ ?_⟩
  have hd_lt : d.val < v := ZMod.val_lt d
  have hd_pos : 0 < d.val :=
    Nat.pos_of_ne_zero fun h0 ↦ hd (ZMod.val_injective v (by simpa using h0))
  have hcnt : natShiftPairCount v L d.val = l :=
    beq_iff_eq.mp (List.all_eq_true.mp hcheck d.val (mem_drop_one_range hd_pos hd_lt))
  have hbij : ({p ∈ D ×ˢ D | p.1 - p.2 = d}).card = ((D.image (· + d)) ∩ D).card := by
    refine Finset.card_bij (fun (p : ZMod v × ZMod v) _ ↦ p.1) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      rw [Finset.mem_inter, Finset.mem_image]
      refine ⟨⟨p.2, hp.1.2, ?_⟩, hp.1.1⟩
      rw [add_comm, ← hp.2, sub_add_cancel]
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_filter] at hp₁ hp₂
      ext
      · exact heq
      · have h1 : p₁.2 = p₁.1 - d := by rw [← hp₁.2, sub_sub_self]
        have h2 : p₂.2 = p₂.1 - d := by rw [← hp₂.2, sub_sub_self]
        rw [h1, h2, heq]
    · intro x hx
      rw [Finset.mem_inter, Finset.mem_image] at hx
      rcases hx with ⟨⟨y, hy, rfl⟩, hx⟩
      exact ⟨(y + d, y), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hx, hy⟩, add_sub_cancel_left y d⟩, rfl⟩
  have hinter : (D.image (· + d)) ∩ D =
      Finset.univ.filter (fun x : ZMod v ↦ x.val ∈ L ∧ (x - d).val ∈ L) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      hmem]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩
      exact ⟨hx, by simpa using hy⟩
    · rintro ⟨hx, hy⟩
      exact ⟨⟨x - d, hy, sub_add_cancel x d⟩, hx⟩
  rw [hbij, hinter, ← hcnt, natShiftPairCount]
  refine card_filter_zmod_eq_countP _ _ fun j hj ↦ ?_
  have hd_cast : ((d.val : ℕ) : ZMod v) = d := ZMod.natCast_zmod_val d
  rw [ZMod.val_natCast_of_lt hj, ← hd_cast, zmod_sub_val hj hd_lt,
    ZMod.val_natCast_of_lt hd_lt, decide_eq_true_iff]

private lemma card_sdiff_image_eq_natTripleCount {v : ℕ} [NeZero v] (D : Finset (ZMod v))
    (L : List ℕ) (hmem : ∀ x : ZMod v, x ∈ D ↔ x.val ∈ L) {k l : ℕ} (hk : k < v) (hl : l < v) :
    (((D.image (· + (k : ZMod v))) ∩ (D.image (· + (l : ZMod v)))) \ D).card =
      natTripleCount v L k l := by
  have hset : (((D.image (· + (k : ZMod v))) ∩ (D.image (· + (l : ZMod v)))) \ D) =
      Finset.univ.filter (fun x : ZMod v ↦
        x.val ∉ L ∧ (x - (k : ZMod v)).val ∈ L ∧ (x - (l : ZMod v)).val ∈ L) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, hmem]
    constructor
    · rintro ⟨⟨⟨y, hy, rfl⟩, ⟨z, hz, hzx⟩⟩, hx⟩
      refine ⟨hx, by simpa using hy, ?_⟩
      have hzeq : z = y + (k : ZMod v) - (l : ZMod v) := eq_sub_of_add_eq hzx
      rwa [hzeq] at hz
    · rintro ⟨hx, hy, hz⟩
      exact ⟨⟨⟨x - (k : ZMod v), hy, sub_add_cancel x _⟩,
        ⟨x - (l : ZMod v), hz, sub_add_cancel x _⟩⟩, hx⟩
  rw [hset, natTripleCount]
  refine card_filter_zmod_eq_countP _ _ fun j hj ↦ ?_
  rw [ZMod.val_natCast_of_lt hj, zmod_sub_val hj hk, zmod_sub_val hj hl, decide_eq_true_iff]

/-- **Table II (`tab:singer_examples`, row 1)**: `PG(2, 2)` Singer difference set
`{0, 1, 3} ⊆ ZMod 7` (`N = 7, ρ = 3/7`) is mainlobe-fluctuation-ideal and PESL-ideal. -/
theorem singer_pg_two_two_ideal :
    let m := singerMask ({0, 1, 3} : Finset (ZMod 7))
    dutyCycle m = 3 / 7 ∧
      pesl 7 (fun k l ↦ sidelobeMatrix m (k : ZMod 7) (l : ZMod 7)) = 1 ∧
      IsMainlobeFluctuationIdeal m ∧ IsPESLIdeal m := by
  have hds : ({0, 1, 3} : Finset (ZMod 7)).IsDifferenceSet 7 3 1 := by
    rw [Finset.isDifferenceSet_iff, ZMod.card 7]; decide
  have hρ : dutyCycle (singerMask ({0, 1, 3} : Finset (ZMod 7))) = 3 / 7 := by
    rw [singerMask_def, dutyCycle_indicator, hds.card]; norm_num
  have hpesl :
      pesl 7 (fun k l ↦ sidelobeMatrix (singerMask ({0, 1, 3} : Finset (ZMod 7)))
        (k : ZMod 7) (l : ZMod 7)) = 1 := by
    simpa using pesl_singerMask_eq_of_values ({0, 1, 3} : Finset (ZMod 7)) 1
      (by decide) (by decide) (by decide)
  refine ⟨hρ, hpesl, isMainlobeFluctuationIdeal_of_isDifferenceSet hds, ?_⟩
  rw [isPESLIdeal_def]
  dsimp only
  rw [hpesl, hρ]
  norm_num

/-- **Table II (`tab:singer_examples`, row 2)**: `PG(2, 3)` Singer difference set
`{0, 1, 4, 6} ⊆ ZMod 13` (`N = 13, ρ = 4/13`) is mainlobe-fluctuation-ideal and PESL-ideal. -/
theorem singer_pg_two_three_ideal :
    let m := singerMask ({0, 1, 4, 6} : Finset (ZMod 13))
    dutyCycle m = 4 / 13 ∧
      pesl 13 (fun k l ↦ sidelobeMatrix m (k : ZMod 13) (l : ZMod 13)) = 1 ∧
      IsMainlobeFluctuationIdeal m ∧ IsPESLIdeal m := by
  have hds : ({0, 1, 4, 6} : Finset (ZMod 13)).IsDifferenceSet 13 4 1 := by
    rw [Finset.isDifferenceSet_iff, ZMod.card 13]; decide
  have hρ : dutyCycle (singerMask ({0, 1, 4, 6} : Finset (ZMod 13))) = 4 / 13 := by
    rw [singerMask_def, dutyCycle_indicator, hds.card]; norm_num
  have hpesl :
      pesl 13 (fun k l ↦ sidelobeMatrix (singerMask ({0, 1, 4, 6} : Finset (ZMod 13)))
        (k : ZMod 13) (l : ZMod 13)) = 1 := by
    simpa using pesl_singerMask_eq_of_values ({0, 1, 4, 6} : Finset (ZMod 13)) 1
      (by decide) (by decide) (by decide)
  refine ⟨hρ, hpesl, isMainlobeFluctuationIdeal_of_isDifferenceSet hds, ?_⟩
  rw [isPESLIdeal_def]
  dsimp only
  rw [hpesl, hρ]
  norm_num

/-- **Table II (`tab:singer_examples`, row 3)**: `PG(3, 2)` Singer difference set
`{0, 1, 2, 7, 9, 12, 13} ⊆ ZMod 15` (`N = 15, ρ = 7/15`) is mainlobe-fluctuation-ideal and
PESL-ideal with `PESL = 2`. -/
theorem singer_pg_three_two_ideal :
    let m := singerMask ({0, 1, 2, 7, 9, 12, 13} : Finset (ZMod 15))
    dutyCycle m = 7 / 15 ∧
      pesl 15 (fun k l ↦ sidelobeMatrix m (k : ZMod 15) (l : ZMod 15)) = 2 ∧
      IsMainlobeFluctuationIdeal m ∧ IsPESLIdeal m := by
  have hds := Finset.isDifferenceSet_pg_three_two
  have hρ : dutyCycle (singerMask ({0, 1, 2, 7, 9, 12, 13} : Finset (ZMod 15))) = 7 / 15 := by
    rw [singerMask_def, dutyCycle_indicator, hds.card]; norm_num
  have hpesl :
      pesl 15 (fun k l ↦ sidelobeMatrix (singerMask ({0, 1, 2, 7, 9, 12, 13} : Finset (ZMod 15)))
        (k : ZMod 15) (l : ZMod 15)) = 2 := by
    simpa using pesl_singerMask_eq_of_values ({0, 1, 2, 7, 9, 12, 13} : Finset (ZMod 15)) 2
      (by decide) (by decide) (by decide)
  refine ⟨hρ, hpesl, isMainlobeFluctuationIdeal_of_isDifferenceSet hds, ?_⟩
  rw [isPESLIdeal_def]
  dsimp only
  rw [hpesl, hρ]
  norm_num

/-- **Table II (`tab:singer_examples`, row 4)**: `PG(3, 3)` Singer difference set
`{0, 1, 2, 4, 5, 8, 13, 14, 17, 19, 24, 26, 34} ⊆ ZMod 40` (`N = 40, ρ = 13/40`) is
mainlobe-fluctuation-ideal and PESL-ideal with `PESL = 3`. -/
theorem singer_pg_three_three_ideal :
    let m := singerMask ({0, 1, 2, 4, 5, 8, 13, 14, 17, 19, 24, 26, 34} : Finset (ZMod 40))
    dutyCycle m = 13 / 40 ∧
      pesl 40 (fun k l ↦ sidelobeMatrix m (k : ZMod 40) (l : ZMod 40)) = 3 ∧
      IsMainlobeFluctuationIdeal m ∧ IsPESLIdeal m := by
  let D : Finset (ZMod 40) := {0, 1, 2, 4, 5, 8, 13, 14, 17, 19, 24, 26, 34}
  let L : List ℕ := [0, 1, 2, 4, 5, 8, 13, 14, 17, 19, 24, 26, 34]
  have hmem : ∀ x : ZMod 40, x ∈ D ↔ x.val ∈ L := by decide
  have hds : D.IsDifferenceSet 40 13 4 :=
    isDifferenceSet_of_natList D L (by decide) hmem (by decide)
  have hρ : dutyCycle (singerMask D) = 13 / 40 := by
    rw [singerMask_def, dutyCycle_indicator, hds.card]; norm_num
  have hall_nat : (((List.range 40).drop 1).all fun k ↦
      (((List.range 40).drop 1).erase k).all fun l ↦
        natTripleCount 40 L k l == 0 || natTripleCount 40 L k l == 3) = true := by decide
  have hpesl :
      pesl 40 (fun k l ↦ sidelobeMatrix (singerMask D) (k : ZMod 40) (l : ZMod 40)) = 3 := by
    refine pesl_singerMask_eq_of_values D 3 ?_ ?_ ?_
    · intro k hk l hl
      rw [Finset.mem_Ico] at hk
      rw [Finset.mem_erase, Finset.mem_Ico] at hl
      rw [card_sdiff_image_eq_natTripleCount D L hmem hk.2 hl.2.2]
      have hk_mem : k ∈ (List.range 40).drop 1 := mem_drop_one_range hk.1 hk.2
      have hl_mem : l ∈ ((List.range 40).drop 1).erase k :=
        List.mem_erase_of_ne hl.1 |>.mpr (mem_drop_one_range hl.2.1 hl.2.2)
      have hb := List.all_eq_true.mp (List.all_eq_true.mp hall_nat k hk_mem) l hl_mem
      rcases Bool.or_eq_true_iff.mp hb with h0 | h3
      · exact Or.inl (beq_iff_eq.mp h0)
      · exact Or.inr (beq_iff_eq.mp h3)
    · refine ⟨1, by decide, 37, by decide, ?_⟩
      rw [card_sdiff_image_eq_natTripleCount D L hmem (by decide) (by decide)]
      decide
    · refine ⟨1, by decide, 2, by decide, ?_⟩
      rw [card_sdiff_image_eq_natTripleCount D L hmem (by decide) (by decide)]
      decide
  refine ⟨hρ, hpesl, isMainlobeFluctuationIdeal_of_isDifferenceSet hds, ?_⟩
  rw [isPESLIdeal_def]
  dsimp only
  rw [hpesl, hρ]
  norm_num

end SingerMASM

section JointNonVacuity

/-- **Joint QPSK and `PG(2, 2)` non-vacuity witness**: QPSK constellation symbols (`μ₄ = 1`) paired
with the `PG(2, 2)` Singer difference-set mask (`N = 7`, `D = {0, 1, 3}`) jointly satisfy all
standing constellation and mask hypotheses, achieving zero expected ARGI, `PESL = 1`, energy
accumulation efficiency `12/49`, and communication throughput `(6/7) bits/channel use`. -/
theorem qpsk_pg_two_two_joint_witness :
    let m := singerMask ({0, 1, 3} : Finset (ZMod 7))
    let μ₀ : Measure (Fin 4) := ((4 : ℝ≥0∞)⁻¹) • Measure.count
    let P : Measure (ZMod 7 → Fin 4) := Measure.pi fun _ : ZMod 7 ↦ μ₀
    let x : ZMod 7 → (ZMod 7 → Fin 4) → ℂ := fun i ω ↦ qpskPoint (ω i)
    IsBinaryMask m ∧ IsValidConstellation P x 1 ∧
      IsMainlobeFluctuationIdeal m ∧ IsPESLIdeal m ∧
      (∫ ω, argi 7 (fun k ↦ cyclicMainlobe m (fun z ↦ x z ω) (k : ZMod 7)) ∂P = 0) ∧
      energyAccumulationEfficiency 7
        (fun k ↦ ∫ ω, cyclicMainlobe m (fun z ↦ x z ω) (k : ZMod 7) ∂P) = 12 / 49 ∧
      commThroughput m 4 = 6 / 7 := by
  have : IsProbabilityMeasure (((4 : ℝ≥0∞)⁻¹) • Measure.count : Measure (Fin 4)) :=
    ⟨by simp [Measure.count_univ, ENNReal.inv_mul_cancel]⟩
  have hm : IsBinaryMask (singerMask ({0, 1, 3} : Finset (ZMod 7))) := isBinaryMask_singerMask _
  have hValid :
      IsValidConstellation (Measure.pi fun _ : ZMod 7 ↦ (((4 : ℝ≥0∞)⁻¹) • Measure.count))
        (fun (i : ZMod 7) (ω : ZMod 7 → Fin 4) ↦ qpskPoint (ω i)) 1 :=
    isValidConstellation_qpsk
  rcases singer_pg_two_two_ideal with ⟨hρ, _, hml, hpesl⟩
  have heargi :
      ∫ ω, argi 7
        (fun k ↦ cyclicMainlobe (singerMask ({0, 1, 3} : Finset (ZMod 7)))
          (fun z ↦ qpskPoint (ω z)) (k : ZMod 7))
        ∂(Measure.pi fun _ : ZMod 7 ↦ (((4 : ℝ≥0∞)⁻¹) • Measure.count)) = 0 := by
    rw [expected_argi_eq_of_ideal (by norm_num : 1 < 7) hm hml hValid]
    ring
  have heff :
      energyAccumulationEfficiency 7
        (fun k ↦ ∫ ω, cyclicMainlobe (singerMask ({0, 1, 3} : Finset (ZMod 7)))
          (fun z ↦ qpskPoint (ω z)) (k : ZMod 7)
          ∂(Measure.pi fun _ : ZMod 7 ↦ (((4 : ℝ≥0∞)⁻¹) • Measure.count))) = 12 / 49 := by
    have hmean :
        (fun k : ℕ ↦ ∫ ω, cyclicMainlobe (singerMask ({0, 1, 3} : Finset (ZMod 7)))
          (fun z ↦ qpskPoint (ω z)) (k : ZMod 7)
          ∂(Measure.pi fun _ : ZMod 7 ↦ (((4 : ℝ≥0∞)⁻¹) • Measure.count))) =
        fun k : ℕ ↦ maskCrossCorr (singerMask ({0, 1, 3} : Finset (ZMod 7))) (k : ZMod 7) := by
      ext k; exact integral_cyclicMainlobe _ hValid (k : ZMod 7)
    rw [hmean, energyAccumulationEfficiency_eq, hρ]
    norm_num
  have htp : commThroughput (singerMask ({0, 1, 3} : Finset (ZMod 7))) 4 = 6 / 7 := by
    rw [commThroughput_eq_dutyCycle_mul_logb, hρ]
    have h4 : ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, Real.logb_rpow (by norm_num) (by norm_num)]
    ring
  exact ⟨hm, hValid, hml, hpesl, heargi, heff, htp⟩

end JointNonVacuity

end Papers.arxiv_2502_08996
