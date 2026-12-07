module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runfeng Liu, Qi Wang, "On the
   cross-correlation properties of large-size families of Costas arrays", arXiv:2506.12559,
   https://arxiv.org/abs/2506.12559. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Runfeng Liu and Qi Wang,
"On the cross-correlation properties of large-size families of Costas arrays",
arXiv:2506.12559 (v2), https://arxiv.org/abs/2506.12559.
Original paper copyright (c) 2025 Runfeng Liu and Qi Wang, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2506_12559.CharacterBounds

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Nat.Log

/-!
# The Combined Welch Costas Family $\mathcal{W}_p^{el}$ and Its Cross-Correlation

This module formalizes Section 3 (`\label{sec-wp}`) of Runfeng Liu and Qi Wang, *On the
cross-correlation properties of large-size families of Costas arrays* (`arXiv:2506.12559v2`,
`fca-rev.tex`):
* Construction 6 (`\label{const-wpel}`, `combinedWelchFamily`,
  `disjoint_expWelchFamily_logWelchFamily`, `card_combinedWelchFamily`,
  `isCostas_of_mem_combinedWelchFamily`): the combined family
  $\mathcal{W}_p^{el} = \mathcal{W}_p \cup \mathcal{W}_p^l$ of exponential and logarithmic Welch
  Costas arrays of order $p - 1$ for prime $p > 5$, disjointness of $\mathcal{W}_p$ and
  $\mathcal{W}_p^l$, and cardinality $2\phi(p - 1)$.
* Equations (1)–(5) & Lemma 4 (`\label{lemma-Wpel}`,
  `crossCorr_expWelchPerm_logWelchPerm_step_le_kelley_owen`,
  `crossCorr_expWelchPerm_logWelchPerm_step_le_degree`,
  `crossCorr_expWelchPerm_logWelchPerm_le`): Gong–Shparlinski reduction of the transcendental
  system for the cross-correlation between $W_1^{\exp}(p, \alpha, 0)$ and
  $W_1^{\log}(p, \beta, 0)$ to the trinomial equation $\beta^{-k} t^{\alpha^a} \equiv t +
  \beta^{1 - v} a \pmod p$, parametric step-size bounds, and the logarithmic upper bound
  $\Psi_{f, g}(u, v) \le 4 p \log_p \alpha + 1$.
* Theorem 1 (`\label{thm_Wpel}`) & Remark 1 (`maxPrimitiveVal`,
  `maxCrossCorr_combinedWelchFamily_le_of_isSafePrime`,
  `maxCrossCorr_combinedWelchFamily_le_of_not_isSafePrime`,
  `boundedCombinedWelchFamily`,
  `maxCrossCorr_boundedCombinedWelchFamily_le_of_isSafePrime`,
  `maxCrossCorr_boundedCombinedWelchFamily_le_of_not_isSafePrime`): upper bounds on the maximal
  cross-correlation $\mathcal{C}(\mathcal{W}_p^{el})$ for safe primes and non-safe primes $p \ge 7$,
  together with the bounded-generator subfamilies of Remark 1.

## Main declarations

* `Papers.«arxiv-2506.12559».expWelchPerm_zero_ne_logWelchPerm_zero`
* `Papers.«arxiv-2506.12559».disjoint_expWelchFamily_logWelchFamily`
* `Papers.«arxiv-2506.12559».combinedWelchFamily`
* `Papers.«arxiv-2506.12559».card_combinedWelchFamily`
* `Papers.«arxiv-2506.12559».isCostas_of_mem_combinedWelchFamily`
* `Papers.«arxiv-2506.12559».maxCrossCorr_logWelchFamily_eq`
* `Papers.«arxiv-2506.12559».crossCorr_expWelchPerm_logWelchPerm_step_le_kelley_owen`
* `Papers.«arxiv-2506.12559».crossCorr_expWelchPerm_logWelchPerm_step_le_degree`
* `Papers.«arxiv-2506.12559».crossCorr_expWelchPerm_logWelchPerm_le`
* `Papers.«arxiv-2506.12559».maxPrimitiveVal`
* `Papers.«arxiv-2506.12559».maxCrossCorr_combinedWelchFamily_le_of_isSafePrime`
* `Papers.«arxiv-2506.12559».maxCrossCorr_combinedWelchFamily_le_of_not_isSafePrime`
* `Papers.«arxiv-2506.12559».boundedCombinedWelchFamily`
* `Papers.«arxiv-2506.12559».maxCrossCorr_boundedCombinedWelchFamily_le_of_isSafePrime`
* `Papers.«arxiv-2506.12559».maxCrossCorr_boundedCombinedWelchFamily_le_of_not_isSafePrime`

## Source correspondence

Section `\label{sec-wp}` of `fca-rev.tex` (`arXiv:2506.12559v2`):
* Construction 6 (`\label{const-wpel}`, lines 281–291): `expWelchPerm_zero_ne_logWelchPerm_zero`,
  `disjoint_expWelchFamily_logWelchFamily`, `combinedWelchFamily`, `card_combinedWelchFamily`,
  `isCostas_of_mem_combinedWelchFamily`.
* Equations (1)–(5) & Lemma 4 (`\label{lemma-Wpel}`, lines 335–475):
  `crossCorr_expWelchPerm_logWelchPerm_step_le_kelley_owen`,
  `crossCorr_expWelchPerm_logWelchPerm_step_le_degree`,
  `crossCorr_expWelchPerm_logWelchPerm_le`.
* Theorem 1 (`\label{thm_Wpel}`, lines 477–490) & Remark 1 (lines 492–494):
  `maxPrimitiveVal`, `maxCrossCorr_combinedWelchFamily_le_of_isSafePrime`,
  `maxCrossCorr_combinedWelchFamily_le_of_not_isSafePrime`, `boundedCombinedWelchFamily`,
  `maxCrossCorr_boundedCombinedWelchFamily_le_of_isSafePrime`,
  `maxCrossCorr_boundedCombinedWelchFamily_le_of_not_isSafePrime`.
-/

@[expose] public section

namespace Papers.arxiv_2506_12559

open Finset Polynomial

attribute [local instance 10] Classical.decEq Classical.propDecidable

/-! ### 1. Disjointness of $\mathcal{W}_p$ and $\mathcal{W}_p^l$ for $p > 5$ and Construction 6 -/

section Construction6

/-- For any odd prime `p > 2` and primitive element `α : ZMod p`, `α ^ ((p - 1) / 2) = -1`. -/
theorem IsPrimitiveElement.pow_half_pred_eq_neg_one {p : ℕ} [Fact p.Prime] {α : ZMod p}
    (hα : IsPrimitiveElement α) (hp : 2 < p) :
    α ^ ((p - 1) / 2) = -1 := by
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have h2 : ((p - 1) / 2) * 2 = p - 1 := by
    rcases hodd with ⟨k, rfl⟩; omega
  have hsq : (α ^ ((p - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, h2]
    simpa [ZMod.card] using FiniteField.pow_card_sub_one_eq_one α hα.ne_zero
  rcases sq_eq_one_iff.mp hsq with h1 | hneg1
  · exfalso
    have hdvd : orderOf α ∣ (p - 1) / 2 := orderOf_dvd_of_pow_eq_one h1
    rw [hα] at hdvd
    have hle : p - 1 ≤ (p - 1) / 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  · exact hneg1

private lemma eq_two_of_expWelchPerm_zero_eq_logWelchPerm_zero {p : ℕ} [Fact p.Prime]
    (hp : 5 ≤ p) {α β : ZMod p} (hα : IsPrimitiveElement α) (hβ : IsPrimitiveElement β)
    (heq : expWelchPerm hα 0 = logWelchPerm hβ 0) :
    β = 2 := by
  let j₀ : Fin (p - 1) := ⟨(p - 1) / 2, by omega⟩
  let i₀ : Fin (p - 1) := ⟨p - 2, by omega⟩
  have hneg1 : (((p - 1 : ℕ) : ZMod p)) = -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self, zero_sub, Nat.cast_one]
  have hexp : expWelchPerm hα 0 j₀ = i₀ := by
    rw [expWelchPerm_eq_iff, add_zero, zpow_natCast]
    dsimp [i₀, j₀]
    rw [show p - 2 + 1 = p - 1 by omega, hneg1]
    exact (hα.pow_half_pred_eq_neg_one (by omega)).symm
  have hlog : logWelchPerm hβ 0 j₀ = i₀ := heq ▸ hexp
  have hβ_pow : β ^ (p - 2) = (((p - 1) / 2 + 1 : ℕ) : ZMod p) := by
    have h := (logWelchPerm_eq_iff hβ 0 j₀ i₀).mp hlog
    simpa [i₀, j₀] using h
  have hβ_p1 : β ^ (p - 1) = 1 := by
    simpa [ZMod.card] using FiniteField.pow_card_sub_one_eq_one β hβ.ne_zero
  have hmul_lhs : (2 : ZMod p) * β * β ^ (p - 2) = 2 := by
    calc
      (2 : ZMod p) * β * β ^ (p - 2) = (2 : ZMod p) * (β ^ 1 * β ^ (p - 2)) := by
        rw [pow_one, mul_assoc]
      _ = (2 : ZMod p) * β ^ (p - 1) := by
        rw [← pow_add, show 1 + (p - 2) = p - 1 by omega]
      _ = 2 := by rw [hβ_p1, mul_one]
  have h2_half : (2 : ZMod p) * (((p - 1) / 2 + 1 : ℕ) : ZMod p) = 1 := by
    have hnat : 2 * ((p - 1) / 2 + 1) = p + 1 := by
      have := two_mul_half_pred hp; omega
    calc
      (2 : ZMod p) * (((p - 1) / 2 + 1 : ℕ) : ZMod p)
        = (((2 * ((p - 1) / 2 + 1) : ℕ) : ZMod p)) := by push_cast; ring
      _ = (((p + 1 : ℕ) : ZMod p)) := by rw [hnat]
      _ = 1 := by rw [Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  calc
    β = β * ((2 : ZMod p) * (((p - 1) / 2 + 1 : ℕ) : ZMod p)) := by rw [h2_half, mul_one]
    _ = (2 : ZMod p) * β * (((p - 1) / 2 + 1 : ℕ) : ZMod p) := by ring
    _ = (2 : ZMod p) * β * β ^ (p - 2) := by rw [← hβ_pow]
    _ = 2 := hmul_lhs

/-- For any prime `p > 5` and primitive elements `α, β : ZMod p`, the exponential Welch Costas
permutation `expWelchPerm hα 0` and the logarithmic Welch Costas permutation `logWelchPerm hβ 0`
are distinct (`DG2009Symmetry`). -/
theorem expWelchPerm_zero_ne_logWelchPerm_zero {p : ℕ} [Fact p.Prime] (hp : 5 < p)
    {α β : ZMod p} (hα : IsPrimitiveElement α) (hβ : IsPrimitiveElement β) :
    expWelchPerm hα 0 ≠ logWelchPerm hβ 0 := by
  intro heq
  have hβ2 : β = 2 := eq_two_of_expWelchPerm_zero_eq_logWelchPerm_zero (by omega) hα hβ heq
  have heq_symm : expWelchPerm hβ 0 = logWelchPerm hα 0 := by
    have hinv : (expWelchPerm hα 0)⁻¹ = (logWelchPerm hβ 0)⁻¹ :=
      congrArg (fun f : Equiv.Perm (Fin (p - 1)) ↦ f⁻¹) heq
    rw [inv_expWelchPerm, inv_logWelchPerm, neg_zero] at hinv
    exact hinv.symm
  have hα2 : α = 2 := eq_two_of_expWelchPerm_zero_eq_logWelchPerm_zero (by omega) hβ hα heq_symm
  let j₂ : Fin (p - 1) := ⟨2, by omega⟩
  let i₃ : Fin (p - 1) := ⟨3, by omega⟩
  have hexp2 : expWelchPerm hα 0 j₂ = i₃ := by
    rw [expWelchPerm_eq_iff, hα2]
    dsimp [j₂, i₃]
    norm_num
  have hlog2 : logWelchPerm hβ 0 j₂ = i₃ := heq ▸ hexp2
  have hβ_cube : β ^ 3 = (3 : ZMod p) := by
    have h := (logWelchPerm_eq_iff hβ 0 j₂ i₃).mp hlog2
    simpa [j₂, i₃, show (2 : ZMod p) + 1 = 3 by ring] using h
  rw [hβ2] at hβ_cube
  have h5 : ((5 : ℕ) : ZMod p) = 0 := by
    change (5 : ZMod p) = 0
    linear_combination hβ_cube
  have hdvd : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp h5
  have hle : p ≤ 5 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- For any prime `p > 5`, the exponential Welch family $\mathcal{W}_p$ and the logarithmic Welch
family $\mathcal{W}_p^l$ are disjoint ($\mathcal{W}_p \cap \mathcal{W}_p^l = \emptyset$). -/
theorem disjoint_expWelchFamily_logWelchFamily {p : ℕ} [Fact p.Prime] (hp : 5 < p) :
    Disjoint (expWelchFamily p) (logWelchFamily p) := by
  rw [Finset.disjoint_left]
  intro f hf hg
  rcases mem_expWelchFamily_iff.mp hf with ⟨α, hα, rfl⟩
  rcases mem_logWelchFamily_iff.mp hg with ⟨β, hβ, heq⟩
  exact expWelchPerm_zero_ne_logWelchPerm_zero hp hα hβ heq.symm

/-- **Construction 6 (`\label{const-wpel}`)**: the combined family
$\mathcal{W}_p^{el} = \mathcal{W}_p \cup \mathcal{W}_p^l$ of exponential and logarithmic Welch
Costas arrays of order $p - 1$. -/
noncomputable def combinedWelchFamily (p : ℕ) [Fact p.Prime] :
    Finset (Equiv.Perm (Fin (p - 1))) :=
  expWelchFamily p ∪ logWelchFamily p

/-- Definitional equality unfolding `combinedWelchFamily`. -/
theorem combinedWelchFamily_def (p : ℕ) [Fact p.Prime] :
    combinedWelchFamily p = expWelchFamily p ∪ logWelchFamily p :=
  rfl

/-- For any prime `p > 5`, the combined Welch family $\mathcal{W}_p^{el}$ has cardinality
`2 * Nat.totient (p - 1)`. -/
theorem card_combinedWelchFamily (p : ℕ) [Fact p.Prime] (hp : 5 < p) :
    (combinedWelchFamily p).card = 2 * Nat.totient (p - 1) := by
  rw [combinedWelchFamily_def,
    Finset.card_union_of_disjoint (disjoint_expWelchFamily_logWelchFamily hp),
    card_expWelchFamily p (by omega), card_logWelchFamily p (by omega), two_mul]

/-- Every member of $\mathcal{W}_p^{el}$ is a Costas array. -/
theorem isCostas_of_mem_combinedWelchFamily {p : ℕ} [Fact p.Prime]
    {f : Equiv.Perm (Fin (p - 1))} (hf : f ∈ combinedWelchFamily p) :
    IsCostas f := by
  rw [combinedWelchFamily_def, Finset.mem_union] at hf
  rcases hf with hfE | hfL
  · rcases mem_expWelchFamily_iff.mp hfE with ⟨α, hα, rfl⟩
    exact isCostas_expWelchPerm hα 0
  · rcases mem_logWelchFamily_iff.mp hfL with ⟨β, hβ, rfl⟩
    exact isCostas_logWelchPerm hβ 0

/-- The logarithmic Welch family $\mathcal{W}_p^l$ has the same maximal cross-correlation as the
exponential Welch family $\mathcal{W}_p$. -/
theorem maxCrossCorr_logWelchFamily_eq (p : ℕ) [Fact p.Prime] :
    maxCrossCorr (logWelchFamily p) = maxCrossCorr (expWelchFamily p) := by
  apply le_antisymm
  · rw [maxCrossCorr_le_iff]
    intro f hf g hg hfg u v
    rw [logWelchFamily_eq_image_inv, Finset.mem_image] at hf hg
    rcases hf with ⟨f', hf', rfl⟩
    rcases hg with ⟨g', hg', rfl⟩
    have hfg' : f' ≠ g' := fun h ↦ hfg (by rw [h])
    rw [crossCorr_inv_inv]
    exact crossCorr_le_maxCrossCorr hf' hg' hfg' v u
  · rw [maxCrossCorr_le_iff]
    intro f hf g hg hfg u v
    have hfL : f⁻¹ ∈ logWelchFamily p := by
      rw [logWelchFamily_eq_image_inv]; exact Finset.mem_image_of_mem _ hf
    have hgL : g⁻¹ ∈ logWelchFamily p := by
      rw [logWelchFamily_eq_image_inv]; exact Finset.mem_image_of_mem _ hg
    have hfgL : f⁻¹ ≠ g⁻¹ := fun h ↦ hfg (inv_injective h)
    rw [← crossCorr_inv_inv]
    exact crossCorr_le_maxCrossCorr hfL hgL hfgL v u

end Construction6

/-! ### 2. Polynomial Reduction (Equations 1–5) and Proof of Lemma 4 (`\label{lemma-Wpel}`) -/

section Lemma4

/-- For any set `S ⊆ Finset.range (p - 1)` and positive integer step threshold `z ≥ 1`, the subset
of elements `x ∈ S` having no successor `x + a ∈ S` with `1 ≤ a < z` has cardinality at most
`p / z + 1`. -/
private lemma card_filter_no_near_succ_le {p z : ℕ} (hz : 0 < z)
    (S : Finset ℕ) (hS : S ⊆ Finset.range (p - 1)) :
    (S.filter fun x ↦ ∀ a ∈ Finset.Ico 1 z, x + a ∉ S).card ≤ p / z + 1 := by
  let S₀ := S.filter fun x ↦ ∀ a ∈ Finset.Ico 1 z, x + a ∉ S
  have hmaps : Set.MapsTo (fun x ↦ x / z) (S₀ : Set ℕ)
      (Finset.range (p / z + 1) : Set ℕ) := by
    intro x hx
    have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
    have hlt : x < p - 1 := Finset.mem_range.mp (hS hxS)
    have hle : x ≤ p := by omega
    rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.div_le_div_right hle
  have hinj : (S₀ : Set ℕ).InjOn (fun x ↦ x / z) := by
    intro x₁ hx₁ x₂ hx₂ hdiv
    dsimp only at hdiv
    rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
    · exfalso
      have hx₁_prop := (Finset.mem_filter.mp hx₁).2
      have hx₂_S : x₂ ∈ S := (Finset.mem_filter.mp hx₂).1
      have ha_lt : x₂ - x₁ < z := by
        have h1 := Nat.div_add_mod x₁ z
        have h2 := Nat.div_add_mod x₂ z
        rw [hdiv] at h1
        have hm1 : x₁ % z < z := Nat.mod_lt x₁ hz
        have hm2 : x₂ % z < z := Nat.mod_lt x₂ hz
        omega
      have ha_mem : x₂ - x₁ ∈ Finset.Ico 1 z :=
        Finset.mem_Ico.mpr ⟨by omega, ha_lt⟩
      exact hx₁_prop (x₂ - x₁) ha_mem (by rw [Nat.add_sub_of_le hlt.le]; exact hx₂_S)
    · rfl
    · exfalso
      have hx₂_prop := (Finset.mem_filter.mp hx₂).2
      have hx₁_S : x₁ ∈ S := (Finset.mem_filter.mp hx₁).1
      have ha_lt : x₁ - x₂ < z := by
        have h1 := Nat.div_add_mod x₁ z
        have h2 := Nat.div_add_mod x₂ z
        rw [hdiv] at h1
        have hm1 : x₁ % z < z := Nat.mod_lt x₁ hz
        have hm2 : x₂ % z < z := Nat.mod_lt x₂ hz
        omega
      have ha_mem : x₁ - x₂ ∈ Finset.Ico 1 z :=
        Finset.mem_Ico.mpr ⟨by omega, ha_lt⟩
      exact hx₂_prop (x₁ - x₂) ha_mem (by rw [Nat.add_sub_of_le hgt.le]; exact hx₁_S)
  exact (Finset.card_le_card_of_injOn (fun x ↦ x / z) hmaps hinj).trans
    (by rw [Finset.card_range])

/-- **Equations (3)–(5) (`\label{eq_beta}`, `\label{eq-lemma}`, `\label{equationWelch}`)**:
if `x` and `x + a` both correspond to coincidences between `expWelchPerm hα 0` and
`logWelchPerm hβ 0` at shift `(u, v)`, then `t = β ^ ((α ^ x).val)` satisfies the trinomial
equation `t ^ (α.val ^ a) + (-β ^ k) * t ^ 1 + (-β ^ k * β ^ (1 - v) * a) = 0` in `ZMod p` for
`k = (α.val ^ a * (α ^ x).val) / p < α.val ^ a`. -/
private lemma exists_trinomial_root_of_mem_pair {p : ℕ} [Fact p.Prime]
    {α β : ZMod p} (hα : IsPrimitiveElement α)
    (u v : ℤ) {x a : ℕ}
    (hx_eq : β ^ ((α ^ x).val) = β ^ (1 - v) * ((x : ZMod p) + 1 + (u : ZMod p)))
    (hxa_eq : β ^ ((α ^ (x + a)).val) =
      β ^ (1 - v) * (((x + a : ℕ) : ZMod p) + 1 + (u : ZMod p))) :
    ∃ k ∈ Finset.range (α.val ^ a),
      (β ^ ((α ^ x).val)) ^ (α.val ^ a) + (-β ^ k) * (β ^ ((α ^ x).val)) ^ 1 +
        (-β ^ k * β ^ (1 - v) * (a : ZMod p)) = 0 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  let r : ℕ := (α ^ x).val
  let ra : ℕ := (α ^ (x + a)).val
  let k : ℕ := (α.val ^ a * r) / p
  have hr_lt : r < p := ZMod.val_lt _
  have hαa_pos : 0 < α.val ^ a :=
    pow_pos (Nat.pos_of_ne_zero fun h0 ↦ hα.ne_zero
      (by rw [← ZMod.natCast_zmod_val α, h0, Nat.cast_zero])) a
  have hk_lt : k < α.val ^ a :=
    Nat.div_lt_of_lt_mul (by nlinarith)
  have hra_mod : ra = (α.val ^ a * r) % p := by
    have hcast : (((α.val ^ a * r : ℕ) : ZMod p)) = α ^ (x + a) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, pow_add, mul_comm]
    have hval := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast, eq_comm] at hval
  have hdiv_eq : ra + p * k = α.val ^ a * r := by
    dsimp [k]
    rw [hra_mod]
    exact Nat.mod_add_div (α.val ^ a * r) p
  have hβ_pow_p : β ^ p = β := ZMod.pow_card β
  have hβ_lemma : β ^ ra * β ^ k = (β ^ r) ^ (α.val ^ a) := by
    calc
      β ^ ra * β ^ k = β ^ ra * (β ^ p) ^ k := by rw [hβ_pow_p]
      _ = β ^ (ra + p * k) := by rw [← pow_mul, ← pow_add]
      _ = β ^ (α.val ^ a * r) := by rw [hdiv_eq]
      _ = (β ^ r) ^ (α.val ^ a) := by rw [mul_comm, pow_mul]
  have hβ_diff : β ^ ra = β ^ r + β ^ (1 - v) * (a : ZMod p) := by
    dsimp [ra, r]
    rw [hxa_eq, hx_eq, Nat.cast_add]
    ring
  refine ⟨k, Finset.mem_range.mpr hk_lt, ?_⟩
  change (β ^ r) ^ (α.val ^ a) + (-β ^ k) * (β ^ r) ^ 1 +
    (-β ^ k * β ^ (1 - v) * (a : ZMod p)) = 0
  rw [← hβ_lemma, hβ_diff]
  ring

/-- The coincidence set of `crossCorr (expWelchPerm hα 0) (logWelchPerm hβ 0) u v`, mapped to
`Finset.range (p - 1)`, satisfies the identity
`β ^ ((α ^ x).val) = β ^ (1 - v) * ((x : ZMod p) + 1 + (u : ZMod p))`. -/
private lemma coincidence_beta_pow_eq {p : ℕ} [Fact p.Prime]
    {α β : ZMod p} (hα : IsPrimitiveElement α) (hβ : IsPrimitiveElement β)
    (u v : ℤ) (i j : Fin (p - 1))
    (hj : (j : ℤ) = (i : ℤ) + u)
    (hgf : (logWelchPerm hβ 0 j : ℤ) = (expWelchPerm hα 0 i : ℤ) + v) :
    β ^ ((α ^ (i : ℕ)).val) = β ^ (1 - v) * (((i : ℕ) : ZMod p) + 1 + (u : ZMod p)) := by
  have hval_exp := val_expWelchPerm_add_one hα 0 i
  simp only [add_zero, zpow_natCast] at hval_exp
  have hlog_eq := natCast_val_logWelchPerm_add_one hβ 0 j
  simp only [sub_zero] at hlog_eq
  have hexp_z : ((logWelchPerm hβ 0 j : ℤ)) = (((α ^ (i : ℕ)).val : ℤ) + (v - 1)) := by
    omega
  rw [hexp_z, zpow_add₀ hβ.ne_zero, zpow_natCast] at hlog_eq
  have hj_cast : (((j : ℕ) + 1 : ZMod p)) = (((i : ℕ) : ZMod p) + 1 + (u : ZMod p)) := by
    have hZ : (((j : ℕ) : ℤ) + 1) = (((i : ℕ) : ℤ) + 1 + u) := by omega
    have h := congrArg (Int.cast : ℤ → ZMod p) hZ
    simpa using h
  rw [hj_cast] at hlog_eq
  calc
    β ^ ((α ^ (i : ℕ)).val)
      = β ^ ((α ^ (i : ℕ)).val) * β ^ (v - 1) * β ^ (1 - v) := by
        rw [mul_assoc, ← zpow_add₀ hβ.ne_zero, show v - 1 + (1 - v) = 0 by ring,
          zpow_zero, mul_one]
    _ = (((i : ℕ) : ZMod p) + 1 + (u : ZMod p)) * β ^ (1 - v) := by rw [hlog_eq]
    _ = β ^ (1 - v) * (((i : ℕ) : ZMod p) + 1 + (u : ZMod p)) := mul_comm _ _

/-- For any positive exponent `n > 0` and coefficients `c₁, c₀ : ZMod p`, the trinomial filter
`{t : ZMod p | t ^ n + c₁ * t ^ 1 + c₀ = 0}` has cardinality at most `n` whenever `1 < n`. -/
private lemma card_filter_trinomial_le_degree {p : ℕ} [Fact p.Prime]
    {n : ℕ} (hn : 1 < n) (c₁ c₀ : ZMod p) :
    ((Finset.univ : Finset (ZMod p)).filter fun t : ZMod p ↦
      t ^ n + c₁ * t ^ 1 + c₀ = 0).card ≤ n := by
  let P : Polynomial (ZMod p) := X ^ n + (C c₁ * X + C c₀)
  have hdeg_lt :
      (C c₁ * X + C c₀ : Polynomial (ZMod p)).natDegree <
        (X ^ n : Polynomial (ZMod p)).natDegree := by
    rw [natDegree_X_pow]
    have hle1 : (C c₁ * X + C c₀ : Polynomial (ZMod p)).natDegree ≤ 1 := by
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine natDegree_mul_le.trans ?_
        rw [natDegree_C, zero_add]
        exact natDegree_X_le
      · rw [natDegree_C]
        exact Nat.zero_le 1
    exact hle1.trans_lt hn
  have hdeg : P.natDegree = n := by
    dsimp [P]
    rw [natDegree_add_eq_left_of_natDegree_lt hdeg_lt, natDegree_X_pow]
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdeg
    omega
  have hsub : ((Finset.univ : Finset (ZMod p)).filter fun t : ZMod p ↦
      t ^ n + c₁ * t ^ 1 + c₀ = 0) ⊆ P.roots.toFinset := by
    intro t ht
    have ht_eq := (Finset.mem_filter.mp ht).2
    rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot.def]
    simpa [P, add_assoc] using ht_eq
  calc
    ((Finset.univ : Finset (ZMod p)).filter fun t : ZMod p ↦
        t ^ n + c₁ * t ^ 1 + c₀ = 0).card
      ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := card_roots' P
    _ = n := hdeg

/-- **Parametric Kelley–Owen step-size bound in Lemma 4 (`\label{lemma-Wpel}`, line 468)**:
for any prime `p > 2`, primitive elements `α, β : ZMod p`, shifts `u, v : ℤ`, and integer
threshold `1 ≤ z ≤ p`,
`crossCorr (expWelchPerm hα 0) (logWelchPerm hβ 0) u v ≤
  p / z + 1 + ((α.val ^ z - α.val) / (α.val - 1)) * (1 + Real.sqrt p)`. -/
theorem crossCorr_expWelchPerm_logWelchPerm_step_le_kelley_owen {p : ℕ} [Fact p.Prime]
    (hp : 2 < p) {α β : ZMod p} (hα : IsPrimitiveElement α) (hβ : IsPrimitiveElement β)
    (u v : ℤ) {z : ℕ} (hz1 : 1 ≤ z) (hzp : z ≤ p) :
    (crossCorr (expWelchPerm hα 0) (logWelchPerm hβ 0) u v : ℝ) ≤
      (p : ℝ) / (z : ℝ) + 1 +
        (((α.val : ℝ) ^ z - (α.val : ℝ)) / ((α.val : ℝ) - 1)) * (1 + Real.sqrt (p : ℝ)) := by
  have hα_ge2 : 2 ≤ α.val := hα.two_le_val hp
  rw [crossCorr_eq_card_filter]
  let F := (Finset.univ : Finset (Fin (p - 1))).filter fun i : Fin (p - 1) ↦
    ∃ j : Fin (p - 1), (j : ℤ) = (i : ℤ) + u ∧
      (logWelchPerm hβ 0 j : ℤ) = (expWelchPerm hα 0 i : ℤ) + v
  let S : Finset ℕ := F.image Fin.val
  have hS_sub : S ⊆ Finset.range (p - 1) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact Finset.mem_range.mpr i.isLt
  have hF_card : F.card = S.card :=
    (Finset.card_image_of_injective F Fin.val_injective).symm
  have hS_spec : ∀ x ∈ S,
      β ^ ((α ^ x).val) = β ^ (1 - v) * ((x : ZMod p) + 1 + (u : ZMod p)) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hiF, rfl⟩
    rcases (Finset.mem_filter.mp hiF).2 with ⟨j, hj, hgf⟩
    exact coincidence_beta_pow_eq hα hβ u v i j hj hgf
  let S₀ := S.filter fun x ↦ ∀ a ∈ Finset.Ico 1 z, x + a ∉ S
  let Sa (a : ℕ) := S.filter fun x ↦ x + a ∈ S
  have hS_cover : S ⊆ S₀ ∪ (Finset.Ico 1 z).biUnion Sa := by
    intro x hx
    by_cases hnear : ∀ a ∈ Finset.Ico 1 z, x + a ∉ S
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hnear⟩)
    · push Not at hnear
      rcases hnear with ⟨a, ha_mem, hxa⟩
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨a, ha_mem, Finset.mem_filter.mpr ⟨hx, hxa⟩⟩)
  have hSa_card : ∀ a ∈ Finset.Ico 1 z,
      (Sa a).card ≤ α.val ^ a * Nat.floor (1 / 2 + Real.sqrt ((p - 1 : ℕ) : ℝ)) := by
    intro a ha_mem
    rcases Finset.mem_Ico.mp ha_mem with ⟨ha1, haz⟩
    let Rak (k : ℕ) := (Finset.univ : Finset (ZMod p)).filter fun t : ZMod p ↦
      t ^ (α.val ^ a) + (-β ^ k) * t ^ 1 + (-β ^ k * β ^ (1 - v) * (a : ZMod p)) = 0
    have hmaps : Set.MapsTo (fun x : ℕ ↦ β ^ ((α ^ x).val))
        (Sa a : Set ℕ)
        (((Finset.range (α.val ^ a)).biUnion Rak : Finset (ZMod p)) : Set (ZMod p)) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxS, hxaS⟩
      obtain ⟨k, hk_mem, hroot⟩ :=
        exists_trinomial_root_of_mem_pair hα u v (hS_spec x hxS) (hS_spec (x + a) hxaS)
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
        ⟨k, hk_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hroot⟩⟩)
    have hinj : (Sa a : Set ℕ).InjOn (fun x : ℕ ↦ β ^ ((α ^ x).val)) := by
      intro x₁ hx₁ x₂ hx₂ h
      have hx₁S : x₁ ∈ S := (Finset.mem_filter.mp hx₁).1
      have hx₂S : x₂ ∈ S := (Finset.mem_filter.mp hx₂).1
      dsimp only at h
      rw [hS_spec x₁ hx₁S, hS_spec x₂ hx₂S] at h
      have h1 := mul_left_cancel₀ (zpow_ne_zero (1 - v) hβ.ne_zero) h
      have hcast : (x₁ : ZMod p) = (x₂ : ZMod p) := by linear_combination h1
      have hx₁_lt : x₁ < p := (Finset.mem_range.mp (hS_sub hx₁S)).trans (by omega)
      have hx₂_lt : x₂ < p := (Finset.mem_range.mp (hS_sub hx₂S)).trans (by omega)
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt hx₁_lt, ZMod.val_natCast_of_lt hx₂_lt] at hval
    have hle_bi : (Sa a).card ≤ ((Finset.range (α.val ^ a)).biUnion Rak).card :=
      Finset.card_le_card_of_injOn _ hmaps hinj
    refine hle_bi.trans ((Finset.card_biUnion_le).trans ?_)
    have hRak_le : ∀ k ∈ Finset.range (α.val ^ a),
        (Rak k).card ≤ Nat.floor (1 / 2 + Real.sqrt ((p - 1 : ℕ) : ℝ)) := by
      intro k _
      have hn_pos : 0 < α.val ^ a := pow_pos (by omega) a
      have hgcd : Nat.gcd (Nat.gcd (α.val ^ a) 1) (p - 1) = 1 := by simp
      have hc1 : (-β ^ k) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero k hβ.ne_zero)
      have ha_ne0 : (a : ZMod p) ≠ 0 := by
        intro ha0
        have hdvd : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp ha0
        have : p ≤ a := Nat.le_of_dvd (by omega) hdvd
        omega
      have hc0 : (-β ^ k * β ^ (1 - v) * (a : ZMod p)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hc1 (zpow_ne_zero (1 - v) hβ.ne_zero)) ha_ne0
      exact Nat.le_floor
        (card_roots_trinomial_le_of_gcd_eq_one p hn_pos zero_lt_one hgcd hc1 hc0)
    calc
      ∑ k ∈ Finset.range (α.val ^ a), (Rak k).card
        ≤ ∑ _k ∈ Finset.range (α.val ^ a),
            Nat.floor (1 / 2 + Real.sqrt ((p - 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum hRak_le
      _ = α.val ^ a * Nat.floor (1 / 2 + Real.sqrt ((p - 1 : ℕ) : ℝ)) := by
        rw [Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.card_range]
  have hS_le : S.card ≤ (p / z + 1) +
      (∑ a ∈ Finset.Ico 1 z, α.val ^ a) * Nat.floor (1 / 2 + Real.sqrt ((p - 1 : ℕ) : ℝ)) := by
    calc
      S.card ≤ (S₀ ∪ (Finset.Ico 1 z).biUnion Sa).card := Finset.card_le_card hS_cover
      _ ≤ S₀.card + ((Finset.Ico 1 z).biUnion Sa).card := Finset.card_union_le _ _
      _ ≤ (p / z + 1) + ∑ a ∈ Finset.Ico 1 z, (Sa a).card :=
        Nat.add_le_add (card_filter_no_near_succ_le hz1 S hS_sub) Finset.card_biUnion_le
      _ ≤ (p / z + 1) + ∑ a ∈ Finset.Ico 1 z,
            (α.val ^ a * Nat.floor (1 / 2 + Real.sqrt ((p - 1 : ℕ) : ℝ))) :=
        Nat.add_le_add_left (Finset.sum_le_sum hSa_card) _
      _ = (p / z + 1) +
            (∑ a ∈ Finset.Ico 1 z, α.val ^ a) *
              Nat.floor (1 / 2 + Real.sqrt ((p - 1 : ℕ) : ℝ)) := by
        rw [← Finset.sum_mul]
  rw [hF_card]
  have hcast_S := (Nat.cast_le (α := ℝ)).mpr hS_le
  push_cast at hcast_S
  have hdiv_le : ((p / z : ℕ) : ℝ) ≤ (p : ℝ) / (z : ℝ) :=
    Nat.cast_div_le
  have hfl_le : (Nat.floor (1 / 2 + Real.sqrt ((p - 1 : ℕ) : ℝ)) : ℝ) ≤
      1 + Real.sqrt (p : ℝ) := by
    have h1 : (Nat.floor (1 / 2 + Real.sqrt ((p - 1 : ℕ) : ℝ)) : ℝ) ≤
        1 / 2 + Real.sqrt ((p - 1 : ℕ) : ℝ) := Nat.floor_le (by positivity)
    have h2 : Real.sqrt ((p - 1 : ℕ) : ℝ) ≤ Real.sqrt (p : ℝ) :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega))
    linarith
  have hgeom : (∑ a ∈ Finset.Ico 1 z, (α.val : ℝ) ^ a) =
      ((α.val : ℝ) ^ z - (α.val : ℝ)) / ((α.val : ℝ) - 1) := by
    have hα_ne1 : (α.val : ℝ) ≠ 1 := by
      have : (2 : ℝ) ≤ (α.val : ℝ) := by exact_mod_cast hα_ge2
      linarith
    rw [geom_sum_Ico hα_ne1 hz1, pow_one]
  have hsum_nonneg : 0 ≤ ∑ a ∈ Finset.Ico 1 z, (α.val : ℝ) ^ a :=
    Finset.sum_nonneg fun a _ ↦ by positivity
  calc
    (S.card : ℝ)
      ≤ ((p / z : ℕ) : ℝ) + 1 +
          (∑ a ∈ Finset.Ico 1 z, (α.val : ℝ) ^ a) *
            (Nat.floor (1 / 2 + Real.sqrt ((p - 1 : ℕ) : ℝ)) : ℝ) := by
        linarith
    _ ≤ (p : ℝ) / (z : ℝ) + 1 +
          (∑ a ∈ Finset.Ico 1 z, (α.val : ℝ) ^ a) * (1 + Real.sqrt (p : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left hfl_le hsum_nonneg
        linarith
    _ = (p : ℝ) / (z : ℝ) + 1 +
          (((α.val : ℝ) ^ z - (α.val : ℝ)) / ((α.val : ℝ) - 1)) * (1 + Real.sqrt (p : ℝ)) := by
        rw [hgeom]

/-- **Parametric degree step-size bound in Lemma 4 (`\label{lemma-Wpel}`)**:
for any prime `p > 2`, primitive elements `α, β : ZMod p`, shifts `u, v : ℤ`, and integer
threshold `1 ≤ z`,
`crossCorr (expWelchPerm hα 0) (logWelchPerm hβ 0) u v ≤
  p / z + 1 + ∑ a ∈ Finset.Ico 1 z, (α.val ^ 2) ^ a`. -/
theorem crossCorr_expWelchPerm_logWelchPerm_step_le_degree {p : ℕ} [Fact p.Prime]
    (hp : 2 < p) {α β : ZMod p} (hα : IsPrimitiveElement α) (hβ : IsPrimitiveElement β)
    (u v : ℤ) {z : ℕ} (hz1 : 1 ≤ z) :
    crossCorr (expWelchPerm hα 0) (logWelchPerm hβ 0) u v ≤
      p / z + 1 + ∑ a ∈ Finset.Ico 1 z, (α.val ^ 2) ^ a := by
  have hα_ge2 : 2 ≤ α.val := hα.two_le_val hp
  rw [crossCorr_eq_card_filter]
  let F := (Finset.univ : Finset (Fin (p - 1))).filter fun i : Fin (p - 1) ↦
    ∃ j : Fin (p - 1), (j : ℤ) = (i : ℤ) + u ∧
      (logWelchPerm hβ 0 j : ℤ) = (expWelchPerm hα 0 i : ℤ) + v
  let S : Finset ℕ := F.image Fin.val
  have hS_sub : S ⊆ Finset.range (p - 1) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact Finset.mem_range.mpr i.isLt
  have hF_card : F.card = S.card :=
    (Finset.card_image_of_injective F Fin.val_injective).symm
  have hS_spec : ∀ x ∈ S,
      β ^ ((α ^ x).val) = β ^ (1 - v) * ((x : ZMod p) + 1 + (u : ZMod p)) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hiF, rfl⟩
    rcases (Finset.mem_filter.mp hiF).2 with ⟨j, hj, hgf⟩
    exact coincidence_beta_pow_eq hα hβ u v i j hj hgf
  let S₀ := S.filter fun x ↦ ∀ a ∈ Finset.Ico 1 z, x + a ∉ S
  let Sa (a : ℕ) := S.filter fun x ↦ x + a ∈ S
  have hS_cover : S ⊆ S₀ ∪ (Finset.Ico 1 z).biUnion Sa := by
    intro x hx
    by_cases hnear : ∀ a ∈ Finset.Ico 1 z, x + a ∉ S
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hnear⟩)
    · push Not at hnear
      rcases hnear with ⟨a, ha_mem, hxa⟩
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨a, ha_mem, Finset.mem_filter.mpr ⟨hx, hxa⟩⟩)
  have hSa_card : ∀ a ∈ Finset.Ico 1 z, (Sa a).card ≤ (α.val ^ 2) ^ a := by
    intro a ha_mem
    rcases Finset.mem_Ico.mp ha_mem with ⟨ha1, _⟩
    let Rak (k : ℕ) := (Finset.univ : Finset (ZMod p)).filter fun t : ZMod p ↦
      t ^ (α.val ^ a) + (-β ^ k) * t ^ 1 + (-β ^ k * β ^ (1 - v) * (a : ZMod p)) = 0
    have hmaps : Set.MapsTo (fun x : ℕ ↦ β ^ ((α ^ x).val))
        (Sa a : Set ℕ)
        (((Finset.range (α.val ^ a)).biUnion Rak : Finset (ZMod p)) : Set (ZMod p)) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxS, hxaS⟩
      obtain ⟨k, hk_mem, hroot⟩ :=
        exists_trinomial_root_of_mem_pair hα u v (hS_spec x hxS) (hS_spec (x + a) hxaS)
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
        ⟨k, hk_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hroot⟩⟩)
    have hinj : (Sa a : Set ℕ).InjOn (fun x : ℕ ↦ β ^ ((α ^ x).val)) := by
      intro x₁ hx₁ x₂ hx₂ h
      have hx₁S : x₁ ∈ S := (Finset.mem_filter.mp hx₁).1
      have hx₂S : x₂ ∈ S := (Finset.mem_filter.mp hx₂).1
      dsimp only at h
      rw [hS_spec x₁ hx₁S, hS_spec x₂ hx₂S] at h
      have h1 := mul_left_cancel₀ (zpow_ne_zero (1 - v) hβ.ne_zero) h
      have hcast : (x₁ : ZMod p) = (x₂ : ZMod p) := by linear_combination h1
      have hx₁_lt : x₁ < p := (Finset.mem_range.mp (hS_sub hx₁S)).trans (by omega)
      have hx₂_lt : x₂ < p := (Finset.mem_range.mp (hS_sub hx₂S)).trans (by omega)
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt hx₁_lt, ZMod.val_natCast_of_lt hx₂_lt] at hval
    have hle_bi : (Sa a).card ≤ ((Finset.range (α.val ^ a)).biUnion Rak).card :=
      Finset.card_le_card_of_injOn _ hmaps hinj
    refine hle_bi.trans ((Finset.card_biUnion_le).trans ?_)
    have hdeg_gt1 : 1 < α.val ^ a := by
      calc
        1 < 2 ^ 1 := by decide
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha1
        _ ≤ α.val ^ a := Nat.pow_le_pow_left hα_ge2 a
    calc
      ∑ k ∈ Finset.range (α.val ^ a), (Rak k).card
        ≤ ∑ _k ∈ Finset.range (α.val ^ a), α.val ^ a :=
          Finset.sum_le_sum fun k _ ↦ card_filter_trinomial_le_degree hdeg_gt1 _ _
      _ = α.val ^ a * α.val ^ a := by
        rw [Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.card_range]
      _ = (α.val ^ 2) ^ a := by
        rw [← pow_add, ← two_mul, pow_mul]
  rw [hF_card]
  calc
    S.card ≤ (S₀ ∪ (Finset.Ico 1 z).biUnion Sa).card := Finset.card_le_card hS_cover
    _ ≤ S₀.card + ((Finset.Ico 1 z).biUnion Sa).card := Finset.card_union_le _ _
    _ ≤ (p / z + 1) + ∑ a ∈ Finset.Ico 1 z, (Sa a).card :=
      Nat.add_le_add (card_filter_no_near_succ_le hz1 S hS_sub) Finset.card_biUnion_le
    _ ≤ (p / z + 1) + ∑ a ∈ Finset.Ico 1 z, (α.val ^ 2) ^ a :=
      Nat.add_le_add_left (Finset.sum_le_sum hSa_card) _

private lemma le_two_pow_sub_two : ∀ z : ℕ, 4 ≤ z → z ≤ 2 ^ (z - 2)
  | 4, _ => by decide
  | z + 5, _ => by
    have ih := le_two_pow_sub_two (z + 4) (by omega)
    have hpos : 1 ≤ 2 ^ (z + 2) := Nat.one_le_two_pow
    have hrew : z + 5 - 2 = (z + 4 - 2) + 1 := by omega
    rw [hrew, pow_succ]
    omega

private lemma le_two_pow_sub_one : ∀ z : ℕ, 1 ≤ z → z ≤ 2 ^ (z - 1)
  | 1, _ => by decide
  | z + 2, _ => by
    have ih := le_two_pow_sub_one (z + 1) (by omega)
    have hpos : 1 ≤ 2 ^ z := Nat.one_le_two_pow
    have hrew : z + 2 - 1 = (z + 1 - 1) + 1 := by omega
    rw [hrew, pow_succ]
    omega

private lemma nat_geom_sum_Ico_mul {q : ℕ} (hq : 1 ≤ q) :
    ∀ {z : ℕ}, 1 ≤ z → (∑ a ∈ Finset.Ico 1 z, q ^ a) * (q - 1) = q ^ z - q
  | 1, _ => by simp
  | z + 1, _ => by
    rcases eq_or_lt_of_le (Nat.zero_le z) with rfl | hz
    · simp
    · rw [Finset.sum_Ico_succ_top hz, add_mul, nat_geom_sum_Ico_mul hq hz, pow_succ,
        Nat.mul_sub, mul_one]
      have h1 : q ≤ q ^ z := le_self_pow₀ hq hz.ne'
      have h2 : q ^ z ≤ q ^ z * q := Nat.le_mul_of_pos_right _ hq
      omega

/-- Key exponential-polynomial comparison for `z = (k + 2) / 3` (`k ≥ 4`, `a ≥ 2`):
`((a ^ 2) ^ z - a ^ 2) * (k + 1) * z ≤ a ^ k * (4 * z - (k + 1)) * (a ^ 2 - 1)`. -/
private lemma geom_sum_step_bound {a k : ℕ} (ha : 2 ≤ a) (hk : 4 ≤ k) :
    let z := (k + 2) / 3
    ((a ^ 2) ^ z - a ^ 2) * (k + 1) * z ≤ a ^ k * (4 * z - (k + 1)) * (a ^ 2 - 1) := by
  intro z
  have ha_sq : 4 ≤ a ^ 2 := by nlinarith
  have ha2 : 3 ≤ a ^ 2 - 1 := by omega
  by_cases hk6 : k ≤ 6
  · have hz2 : z = 2 := by dsimp [z]; omega
    have hfactor : (a ^ 2) ^ 2 - a ^ 2 = a ^ 2 * (a ^ 2 - 1) := by
      have : a ^ 2 ≤ (a ^ 2) ^ 2 := Nat.le_self_pow two_ne_zero _
      zify [this, show 1 ≤ a ^ 2 by omega]
      ring
    interval_cases k
    · rw [hz2, hfactor]
      have h10 : 10 ≤ 3 * a ^ 2 := by omega
      calc
        a ^ 2 * (a ^ 2 - 1) * 5 * 2 = a ^ 2 * 10 * (a ^ 2 - 1) := by ring
        _ ≤ a ^ 2 * (3 * a ^ 2) * (a ^ 2 - 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h10)
        _ = a ^ 4 * (4 * 2 - (4 + 1)) * (a ^ 2 - 1) := by ring
    · rw [hz2, hfactor]
      have h6 : 6 ≤ a ^ 3 := by
        calc
          6 ≤ 2 ^ 3 := by decide
          _ ≤ a ^ 3 := Nat.pow_le_pow_left ha 3
      calc
        a ^ 2 * (a ^ 2 - 1) * 6 * 2 = a ^ 2 * (2 * 6) * (a ^ 2 - 1) := by ring
        _ ≤ a ^ 2 * (2 * a ^ 3) * (a ^ 2 - 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 h6))
        _ = a ^ 5 * (4 * 2 - (5 + 1)) * (a ^ 2 - 1) := by ring
    · rw [hz2, hfactor]
      have h14 : 14 ≤ a ^ 4 := by
        calc
          14 ≤ 2 ^ 4 := by decide
          _ ≤ a ^ 4 := Nat.pow_le_pow_left ha 4
      calc
        a ^ 2 * (a ^ 2 - 1) * 7 * 2 = a ^ 2 * 14 * (a ^ 2 - 1) := by ring
        _ ≤ a ^ 2 * a ^ 4 * (a ^ 2 - 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h14)
        _ = a ^ 6 * (4 * 2 - (6 + 1)) * (a ^ 2 - 1) := by ring
  · push Not at hk6
    have hz3 : 3 ≤ z := by dsimp [z]; omega
    have hrem : (k + 2) % 3 = 0 ∨ (k + 2) % 3 = 1 ∨ (k + 2) % 3 = 2 := by omega
    have hdiv_mod : 3 * z + (k + 2) % 3 = k + 2 := Nat.div_add_mod (k + 2) 3
    have hsub_le : (a ^ 2) ^ z - a ^ 2 ≤ a ^ (2 * z) := by
      rw [pow_mul]
      exact Nat.sub_le _ _
    rcases hrem with hr0 | hr1 | hr2
    · have hk_eq : k = 3 * z - 2 := by omega
      by_cases hz_eq3 : z = 3
      · have hk7 : k = 7 := by omega
        subst hk7
        have h6 : 6 ≤ a * (a ^ 2 - 1) := by
          calc
            6 = 2 * 3 := by rfl
            _ ≤ a * (a ^ 2 - 1) := Nat.mul_le_mul ha ha2
        calc
          ((a ^ 2) ^ z - a ^ 2) * (7 + 1) * z
            = ((a ^ 2) ^ 3 - a ^ 2) * 24 := by rw [hz_eq3]; ring
          _ ≤ a ^ 6 * (4 * 6) := by
            have : (a ^ 2) ^ 3 - a ^ 2 ≤ a ^ 6 := by
              rw [← pow_mul]; exact Nat.sub_le _ _
            exact Nat.mul_le_mul_right 24 this
          _ ≤ a ^ 6 * (4 * (a * (a ^ 2 - 1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 h6)
          _ = a ^ 7 * (4 * z - (7 + 1)) * (a ^ 2 - 1) := by rw [hz_eq3]; ring
      · have hz4 : 4 ≤ z := by omega
        have hz_pow : z ≤ a ^ (z - 2) :=
          (le_two_pow_sub_two z hz4).trans (Nat.pow_le_pow_left ha (z - 2))
        have h1 : (k + 1) * z ≤ 3 * (z + 1) * z :=
          Nat.mul_le_mul_right z (by omega)
        have h2 : 4 * z - (k + 1) = z + 1 := by omega
        have h3 : a ^ (2 * z) * a ^ (z - 2) = a ^ k := by
          rw [← pow_add, show 2 * z + (z - 2) = k by omega]
        calc
          ((a ^ 2) ^ z - a ^ 2) * (k + 1) * z
            ≤ a ^ (2 * z) * (3 * (z + 1) * z) := by
              rw [mul_assoc]
              exact Nat.mul_le_mul hsub_le h1
          _ = a ^ (2 * z) * (z * (z + 1) * 3) := by ring
          _ ≤ a ^ (2 * z) * (a ^ (z - 2) * (z + 1) * (a ^ 2 - 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right (z + 1) hz_pow) ha2)
          _ = (a ^ (2 * z) * a ^ (z - 2)) * (z + 1) * (a ^ 2 - 1) := by ring
          _ = a ^ k * (4 * z - (k + 1)) * (a ^ 2 - 1) := by rw [h3, h2]
    · have hk1 : k + 1 = 3 * z := by omega
      have h2 : 4 * z - (k + 1) = z := by omega
      have hz_pow : z ≤ a ^ (z - 1) :=
        (le_two_pow_sub_one z (by omega)).trans (Nat.pow_le_pow_left ha (z - 1))
      have h3 : a ^ (2 * z) * a ^ (z - 1) = a ^ k := by
        rw [← pow_add, show 2 * z + (z - 1) = k by omega]
      calc
        ((a ^ 2) ^ z - a ^ 2) * (k + 1) * z
          ≤ a ^ (2 * z) * (3 * z * z) := by
            rw [hk1, mul_assoc]
            exact Nat.mul_le_mul_right _ hsub_le
        _ = a ^ (2 * z) * (z * z * 3) := by ring
        _ ≤ a ^ (2 * z) * (a ^ (z - 1) * z * (a ^ 2 - 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right z hz_pow) ha2)
        _ = (a ^ (2 * z) * a ^ (z - 1)) * z * (a ^ 2 - 1) := by ring
        _ = a ^ k * (4 * z - (k + 1)) * (a ^ 2 - 1) := by rw [h3, h2]
    · have hk1 : k + 1 = 3 * z + 1 := by omega
      have h2 : 4 * z - (k + 1) = z - 1 := by omega
      have hz_pow : z ≤ a ^ (z - 1) :=
        (le_two_pow_sub_one z (by omega)).trans (Nat.pow_le_pow_left ha (z - 1))
      have hlin : 3 * z + 1 ≤ 2 * (z - 1) * 3 := by omega
      have hlin_a : 3 * z + 1 ≤ a * (z - 1) * (a ^ 2 - 1) :=
        hlin.trans (Nat.mul_le_mul (Nat.mul_le_mul_right (z - 1) ha) ha2)
      have h3 : a ^ (2 * z) * a ^ (z - 1) * a = a ^ k := by
        rw [mul_assoc, ← pow_succ, show z - 1 + 1 = z by omega, ← pow_add,
          show 2 * z + z = k by omega]
      calc
        ((a ^ 2) ^ z - a ^ 2) * (k + 1) * z
          ≤ a ^ (2 * z) * ((3 * z + 1) * z) := by
            rw [hk1, mul_assoc]
            exact Nat.mul_le_mul_right _ hsub_le
        _ ≤ a ^ (2 * z) * ((a * (z - 1) * (a ^ 2 - 1)) * a ^ (z - 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hlin_a hz_pow)
        _ = (a ^ (2 * z) * a ^ (z - 1) * a) * (z - 1) * (a ^ 2 - 1) := by ring
        _ = a ^ k * (4 * z - (k + 1)) * (a ^ 2 - 1) := by rw [h3, h2]

/-- **Lemma 4 (`\label{lemma-Wpel}`)**: for any prime `p` and primitive elements `α, β : ZMod p`,
the cross-correlation between `f = expWelchPerm hα 0` ($W_1^{\exp}(p, \alpha, 0)$) and
`g = logWelchPerm hβ 0` ($W_1^{\log}(p, \beta, 0)$) at any shift `(u, v) : ℤ × ℤ` satisfies
`(crossCorr (expWelchPerm hα 0) (logWelchPerm hβ 0) u v : ℝ) ≤ 4 * p * Real.logb p α.val + 1`. -/
theorem crossCorr_expWelchPerm_logWelchPerm_le {p : ℕ} [Fact p.Prime]
    {α β : ZMod p} (hα : IsPrimitiveElement α) (hβ : IsPrimitiveElement β) (u v : ℤ) :
    (crossCorr (expWelchPerm hα 0) (logWelchPerm hβ 0) u v : ℝ) ≤
      4 * (p : ℝ) * Real.logb (p : ℝ) (α.val : ℝ) + 1 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  by_cases hp_eq2 : p = 2
  · have hα_ne0 : α ≠ 0 := hα.ne_zero
    have hα_lt : α.val < 2 := hp_eq2 ▸ ZMod.val_lt α
    have hα_pos : 0 < α.val :=
      Nat.pos_of_ne_zero fun h0 ↦ hα_ne0 (by rw [← ZMod.natCast_zmod_val α, h0, Nat.cast_zero])
    have hα_val1 : α.val = 1 := by omega
    have hle : crossCorr (expWelchPerm hα 0) (logWelchPerm hβ 0) u v ≤ 1 := by
      have h := crossCorr_le (expWelchPerm hα 0) (logWelchPerm hβ 0) u v
      omega
    rw [hα_val1, Nat.cast_one, Real.logb_one, mul_zero, zero_add]
    exact_mod_cast hle
  · have hp_gt2 : 2 < p := by omega
    have hα_ge2 : 2 ≤ α.val := hα.two_le_val hp_gt2
    have hlog_p_pos : 0 < Real.log (p : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < p))
    have hlog_α_pos : 0 < Real.log (α.val : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < α.val))
    by_cases hα4 : p < α.val ^ 4
    · have hlog_le : Real.log (p : ℝ) ≤ 4 * Real.log (α.val : ℝ) := by
        have hlt_real : (p : ℝ) < ((α.val : ℝ)) ^ 4 := by exact_mod_cast hα4
        have hlog := Real.log_le_log (by positivity) hlt_real.le
        rwa [Real.log_pow, Nat.cast_ofNat] at hlog
      have hlogb_ge : (1 / 4 : ℝ) ≤ Real.logb (p : ℝ) (α.val : ℝ) := by
        rw [Real.logb, div_le_div_iff₀ (by norm_num) hlog_p_pos]
        linarith
      have hcc_le : (crossCorr (expWelchPerm hα 0) (logWelchPerm hβ 0) u v : ℝ) ≤ (p : ℝ) := by
        have h := crossCorr_le (expWelchPerm hα 0) (logWelchPerm hβ 0) u v
        have hle_p : crossCorr (expWelchPerm hα 0) (logWelchPerm hβ 0) u v ≤ p := h.trans (by omega)
        exact_mod_cast hle_p
      have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
      nlinarith
    · push Not at hα4
      let k : ℕ := Nat.log α.val p
      have hk4 : 4 ≤ k := Nat.le_log_of_pow_le (by omega) hα4
      have hpow_le_p : α.val ^ k ≤ p := Nat.pow_log_le_self α.val (by omega)
      have hp_lt_pow : p < α.val ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) p
      let z : ℕ := (k + 2) / 3
      have hz1 : 1 ≤ z := by dsimp [z]; omega
      have hstep := crossCorr_expWelchPerm_logWelchPerm_step_le_degree hp_gt2 hα hβ u v hz1
      have hα_sq_ge4 : 4 ≤ α.val ^ 2 := by nlinarith
      have hgeom_nat :
          (∑ a ∈ Finset.Ico 1 z, (α.val ^ 2) ^ a) * (α.val ^ 2 - 1) =
            (α.val ^ 2) ^ z - α.val ^ 2 :=
        nat_geom_sum_Ico_mul (by omega) hz1
      have hbound_nat := geom_sum_step_bound hα_ge2 hk4
      dsimp only at hbound_nat
      change ((α.val ^ 2) ^ z - α.val ^ 2) * (k + 1) * z ≤
        α.val ^ k * (4 * z - (k + 1)) * (α.val ^ 2 - 1) at hbound_nat
      rw [← hgeom_nat] at hbound_nat
      have hα2_pos : 0 < α.val ^ 2 - 1 := by omega
      have hsum_mul_le :
          (∑ a ∈ Finset.Ico 1 z, (α.val ^ 2) ^ a) * (k + 1) * z ≤
            p * (4 * z - (k + 1)) := by
        have h1 :
            (∑ a ∈ Finset.Ico 1 z, (α.val ^ 2) ^ a) * (k + 1) * z * (α.val ^ 2 - 1) ≤
              p * (4 * z - (k + 1)) * (α.val ^ 2 - 1) := by
          calc
            (∑ a ∈ Finset.Ico 1 z, (α.val ^ 2) ^ a) * (k + 1) * z * (α.val ^ 2 - 1)
              = (∑ a ∈ Finset.Ico 1 z, (α.val ^ 2) ^ a) * (α.val ^ 2 - 1) * (k + 1) * z := by
                ring
            _ ≤ α.val ^ k * (4 * z - (k + 1)) * (α.val ^ 2 - 1) := hbound_nat
            _ ≤ p * (4 * z - (k + 1)) * (α.val ^ 2 - 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpow_le_p)
        exact Nat.le_of_mul_le_mul_right h1 hα2_pos
      have h4z_gt : k + 1 < 4 * z := by dsimp [z]; omega
      have hcast_ineq :
          ((∑ a ∈ Finset.Ico 1 z, (α.val ^ 2) ^ a : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (z : ℝ) ≤
            (p : ℝ) * ((4 : ℝ) * (z : ℝ) - ((k + 1 : ℕ) : ℝ)) := by
        have h := (Nat.cast_le (α := ℝ)).mpr hsum_mul_le
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h4z_gt.le,
          Nat.cast_mul, Nat.cast_ofNat] at h
        exact h
      have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz1
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hstep_real :
          (crossCorr (expWelchPerm hα 0) (logWelchPerm hβ 0) u v : ℝ) ≤
            (p : ℝ) / (z : ℝ) + 1 + ((∑ a ∈ Finset.Ico 1 z, (α.val ^ 2) ^ a : ℕ) : ℝ) := by
        have h1 := (Nat.cast_le (α := ℝ)).mpr hstep
        have h2 : ((p / z : ℕ) : ℝ) ≤ (p : ℝ) / (z : ℝ) := Nat.cast_div_le
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at h1
        linarith
      have hsum_le_div :
          (p : ℝ) / (z : ℝ) + ((∑ a ∈ Finset.Ico 1 z, (α.val ^ 2) ^ a : ℕ) : ℝ) ≤
            4 * (p : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        rw [← le_sub_iff_add_le', div_sub_div _ _ hk1_pos.ne' hz_pos.ne',
          le_div_iff₀ (mul_pos hk1_pos hz_pos)]
        linarith
      have hlogb_ge : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.logb (p : ℝ) (α.val : ℝ) := by
        rw [Real.logb, div_le_div_iff₀ hk1_pos hlog_p_pos]
        have hlt_real : (p : ℝ) < ((α.val : ℝ)) ^ (k + 1) := by exact_mod_cast hp_lt_pow
        have hlog := Real.log_le_log (by positivity) hlt_real.le
        rw [Real.log_pow] at hlog
        linarith
      have h4p_le : 4 * (p : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
          4 * (p : ℝ) * Real.logb (p : ℝ) (α.val : ℝ) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hlogb_ge (by positivity)
      linarith

/-- Symmetric form of Lemma 4 (`\label{lemma-Wpel}`) with `logWelchPerm hβ 0` as the first argument
and `expWelchPerm hα 0` as the second argument. -/
theorem crossCorr_logWelchPerm_expWelchPerm_le {p : ℕ} [Fact p.Prime]
    {α β : ZMod p} (hα : IsPrimitiveElement α) (hβ : IsPrimitiveElement β) (u v : ℤ) :
    (crossCorr (logWelchPerm hβ 0) (expWelchPerm hα 0) u v : ℝ) ≤
      4 * (p : ℝ) * Real.logb (p : ℝ) (α.val : ℝ) + 1 := by
  rw [crossCorr_comm]
  exact crossCorr_expWelchPerm_logWelchPerm_le hα hβ (-u) (-v)

end Lemma4

/-! ### 3. Theorem 1 (`\label{thm_Wpel}`) and Remark 1 (Bounded-Generator Subfamilies) -/

section Theorem1AndRemark1

/-- The largest natural value `α.val ∈ {1, ..., p - 1}` of a primitive element `α : ZMod p`. -/
noncomputable def maxPrimitiveVal (p : ℕ) [Fact p.Prime] : ℕ :=
  ((Finset.univ : Finset (ZMod p)).filter IsPrimitiveElement).sup ZMod.val

/-- Definitional equality unfolding `maxPrimitiveVal`. -/
theorem maxPrimitiveVal_def (p : ℕ) [Fact p.Prime] :
    maxPrimitiveVal p =
      ((Finset.univ : Finset (ZMod p)).filter IsPrimitiveElement).sup ZMod.val :=
  rfl

/-- Every primitive element `α : ZMod p` satisfies `α.val ≤ maxPrimitiveVal p`. -/
theorem IsPrimitiveElement.val_le_maxPrimitiveVal {p : ℕ} [Fact p.Prime] {α : ZMod p}
    (hα : IsPrimitiveElement α) :
    α.val ≤ maxPrimitiveVal p :=
  Finset.le_sup (f := ZMod.val) (Finset.mem_filter.mpr ⟨Finset.mem_univ α, hα⟩)

/-- For any prime `p`, there exists a primitive element `α : ZMod p` with
`α.val = maxPrimitiveVal p`. -/
theorem exists_isPrimitiveElement_val_eq_maxPrimitiveVal (p : ℕ) [Fact p.Prime] :
    ∃ α : ZMod p, IsPrimitiveElement α ∧ α.val = maxPrimitiveVal p := by
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hα₀ : IsPrimitiveElement (g₀ : ZMod p) := by
    rw [isPrimitiveElement_iff, orderOf_units, ← ZMod.card_units p,
      ← Nat.card_eq_fintype_card, ← orderOf_eq_card_of_forall_mem_zpowers hg₀]
  have hne : ((Finset.univ : Finset (ZMod p)).filter IsPrimitiveElement).Nonempty :=
    ⟨(g₀ : ZMod p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα₀⟩⟩
  obtain ⟨α, hα_mem, hα_sup⟩ := Finset.exists_mem_eq_sup _ hne ZMod.val
  exact ⟨α, (Finset.mem_filter.mp hα_mem).2, hα_sup.symm⟩

/-- Monotonicity of `Real.logb p` on positive natural arguments for prime `p`. -/
private lemma logb_le_logb_of_le {p a b : ℕ} [Fact p.Prime] (ha : 0 < a) (hab : a ≤ b) :
    Real.logb (p : ℝ) (a : ℝ) ≤ Real.logb (p : ℝ) (b : ℝ) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hlog_p : 0 ≤ Real.log (p : ℝ) :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < p))).le
  rw [Real.logb, Real.logb]
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hab)) hlog_p

/-- **Theorem 1 (`\label{thm_Wpel}`, safe prime case)**: for any safe prime `p ≥ 7`, the maximal
cross-correlation of the combined Welch Costas family $\mathcal{W}_p^{el}$ satisfies
`(maxCrossCorr (combinedWelchFamily p) : ℝ) ≤
  max (4 * p * Real.logb p (maxPrimitiveVal p) + 1)
    (1 + Nat.floor ((1 - 2 / (p - 1)) * Real.sqrt p))`. -/
theorem maxCrossCorr_combinedWelchFamily_le_of_isSafePrime {p : ℕ} [Fact p.Prime]
    (hp : 7 ≤ p) (hs : IsSafePrime p) :
    (maxCrossCorr (combinedWelchFamily p) : ℝ) ≤
      max (4 * (p : ℝ) * Real.logb (p : ℝ) (maxPrimitiveVal p : ℝ) + 1)
        ((1 + Nat.floor ((1 - 2 / ((p - 1 : ℕ) : ℝ)) * Real.sqrt (p : ℝ)) : ℕ) : ℝ) := by
  let B : ℝ :=
    max (4 * (p : ℝ) * Real.logb (p : ℝ) (maxPrimitiveVal p : ℝ) + 1)
      ((1 + Nat.floor ((1 - 2 / ((p - 1 : ℕ) : ℝ)) * Real.sqrt (p : ℝ)) : ℕ) : ℝ)
  have hB_nonneg : 0 ≤ B := le_max_of_le_right (Nat.cast_nonneg _)
  have hle_fl : maxCrossCorr (combinedWelchFamily p) ≤ Nat.floor B := by
    rw [maxCrossCorr_le_iff]
    intro f hf g hg hfg u v
    apply Nat.le_floor
    rw [combinedWelchFamily_def, Finset.mem_union] at hf hg
    rcases hf with hfE | hfL
    · rcases hg with hgE | hgL
      · have h1 := (crossCorr_le_maxCrossCorr hfE hgE hfg u v).trans
          (maxCrossCorr_expWelchFamily_le_of_isSafePrime (by omega) hs)
        exact ((Nat.cast_le (α := ℝ)).mpr h1).trans (le_max_right _ _)
      · rcases mem_expWelchFamily_iff.mp hfE with ⟨α, hα, rfl⟩
        rcases mem_logWelchFamily_iff.mp hgL with ⟨β, hβ, rfl⟩
        have hα_pos : 0 < α.val := by have := hα.two_le_val (by omega); omega
        have hlog_le := logb_le_logb_of_le (p := p) hα_pos hα.val_le_maxPrimitiveVal
        have h1 := crossCorr_expWelchPerm_logWelchPerm_le hα hβ u v
        have h2 : 4 * (p : ℝ) * Real.logb (p : ℝ) (α.val : ℝ) + 1 ≤
            4 * (p : ℝ) * Real.logb (p : ℝ) (maxPrimitiveVal p : ℝ) + 1 := by
          have hp_nonneg : (0 : ℝ) ≤ 4 * (p : ℝ) := by positivity
          linarith [mul_le_mul_of_nonneg_left hlog_le hp_nonneg]
        exact (h1.trans h2).trans (le_max_left _ _)
    · rcases hg with hgE | hgL
      · rcases mem_logWelchFamily_iff.mp hfL with ⟨β, hβ, rfl⟩
        rcases mem_expWelchFamily_iff.mp hgE with ⟨α, hα, rfl⟩
        have hα_pos : 0 < α.val := by have := hα.two_le_val (by omega); omega
        have hlog_le := logb_le_logb_of_le (p := p) hα_pos hα.val_le_maxPrimitiveVal
        have h1 := crossCorr_logWelchPerm_expWelchPerm_le hα hβ u v
        have h2 : 4 * (p : ℝ) * Real.logb (p : ℝ) (α.val : ℝ) + 1 ≤
            4 * (p : ℝ) * Real.logb (p : ℝ) (maxPrimitiveVal p : ℝ) + 1 := by
          have hp_nonneg : (0 : ℝ) ≤ 4 * (p : ℝ) := by positivity
          linarith [mul_le_mul_of_nonneg_left hlog_le hp_nonneg]
        exact (h1.trans h2).trans (le_max_left _ _)
      · have h1 : crossCorr f g u v ≤
            1 + Nat.floor ((1 - 2 / ((p - 1 : ℕ) : ℝ)) * Real.sqrt (p : ℝ)) := by
          calc
            crossCorr f g u v ≤ maxCrossCorr (logWelchFamily p) :=
              crossCorr_le_maxCrossCorr hfL hgL hfg u v
            _ = maxCrossCorr (expWelchFamily p) := maxCrossCorr_logWelchFamily_eq p
            _ ≤ 1 + Nat.floor ((1 - 2 / ((p - 1 : ℕ) : ℝ)) * Real.sqrt (p : ℝ)) :=
              maxCrossCorr_expWelchFamily_le_of_isSafePrime (by omega) hs
        exact ((Nat.cast_le (α := ℝ)).mpr h1).trans (le_max_right _ _)
  exact ((Nat.cast_le (α := ℝ)).mpr hle_fl).trans (Nat.floor_le hB_nonneg)

/-- **Theorem 1 (`\label{thm_Wpel}`, non-safe prime case)**: for any prime `p ≥ 7` that is not a
safe prime, the maximal cross-correlation of the combined Welch Costas family $\mathcal{W}_p^{el}$
satisfies
`(maxCrossCorr (combinedWelchFamily p) : ℝ) ≤
  max (4 * p * Real.logb p (maxPrimitiveVal p) + 1) ((p - 1) / minPrimeDivHalfPred p)`. -/
theorem maxCrossCorr_combinedWelchFamily_le_of_not_isSafePrime {p : ℕ} [Fact p.Prime]
    (hp : 7 ≤ p) (hns : ¬ IsSafePrime p) :
    (maxCrossCorr (combinedWelchFamily p) : ℝ) ≤
      max (4 * (p : ℝ) * Real.logb (p : ℝ) (maxPrimitiveVal p : ℝ) + 1)
        (((p - 1) / minPrimeDivHalfPred p : ℕ) : ℝ) := by
  let B : ℝ :=
    max (4 * (p : ℝ) * Real.logb (p : ℝ) (maxPrimitiveVal p : ℝ) + 1)
      (((p - 1) / minPrimeDivHalfPred p : ℕ) : ℝ)
  have hB_nonneg : 0 ≤ B := le_max_of_le_right (Nat.cast_nonneg _)
  have hle_fl : maxCrossCorr (combinedWelchFamily p) ≤ Nat.floor B := by
    rw [maxCrossCorr_le_iff]
    intro f hf g hg hfg u v
    apply Nat.le_floor
    rw [combinedWelchFamily_def, Finset.mem_union] at hf hg
    rcases hf with hfE | hfL
    · rcases hg with hgE | hgL
      · have h1 := (crossCorr_le_maxCrossCorr hfE hgE hfg u v).trans_eq
          (maxCrossCorr_expWelchFamily_eq_of_not_isSafePrime (by omega) hns)
        exact ((Nat.cast_le (α := ℝ)).mpr h1).trans (le_max_right _ _)
      · rcases mem_expWelchFamily_iff.mp hfE with ⟨α, hα, rfl⟩
        rcases mem_logWelchFamily_iff.mp hgL with ⟨β, hβ, rfl⟩
        have hα_pos : 0 < α.val := by have := hα.two_le_val (by omega); omega
        have hlog_le := logb_le_logb_of_le (p := p) hα_pos hα.val_le_maxPrimitiveVal
        have h1 := crossCorr_expWelchPerm_logWelchPerm_le hα hβ u v
        have h2 : 4 * (p : ℝ) * Real.logb (p : ℝ) (α.val : ℝ) + 1 ≤
            4 * (p : ℝ) * Real.logb (p : ℝ) (maxPrimitiveVal p : ℝ) + 1 := by
          have hp_nonneg : (0 : ℝ) ≤ 4 * (p : ℝ) := by positivity
          linarith [mul_le_mul_of_nonneg_left hlog_le hp_nonneg]
        exact (h1.trans h2).trans (le_max_left _ _)
    · rcases hg with hgE | hgL
      · rcases mem_logWelchFamily_iff.mp hfL with ⟨β, hβ, rfl⟩
        rcases mem_expWelchFamily_iff.mp hgE with ⟨α, hα, rfl⟩
        have hα_pos : 0 < α.val := by have := hα.two_le_val (by omega); omega
        have hlog_le := logb_le_logb_of_le (p := p) hα_pos hα.val_le_maxPrimitiveVal
        have h1 := crossCorr_logWelchPerm_expWelchPerm_le hα hβ u v
        have h2 : 4 * (p : ℝ) * Real.logb (p : ℝ) (α.val : ℝ) + 1 ≤
            4 * (p : ℝ) * Real.logb (p : ℝ) (maxPrimitiveVal p : ℝ) + 1 := by
          have hp_nonneg : (0 : ℝ) ≤ 4 * (p : ℝ) := by positivity
          linarith [mul_le_mul_of_nonneg_left hlog_le hp_nonneg]
        exact (h1.trans h2).trans (le_max_left _ _)
      · have h1 : crossCorr f g u v ≤ (p - 1) / minPrimeDivHalfPred p := by
          calc
            crossCorr f g u v ≤ maxCrossCorr (logWelchFamily p) :=
              crossCorr_le_maxCrossCorr hfL hgL hfg u v
            _ = maxCrossCorr (expWelchFamily p) := maxCrossCorr_logWelchFamily_eq p
            _ = (p - 1) / minPrimeDivHalfPred p :=
              maxCrossCorr_expWelchFamily_eq_of_not_isSafePrime (by omega) hns
        exact ((Nat.cast_le (α := ℝ)).mpr h1).trans (le_max_right _ _)
  exact ((Nat.cast_le (α := ℝ)).mpr hle_fl).trans (Nat.floor_le hB_nonneg)

/-- **Remark 1 subfamily**: the family combining all logarithmic Welch Costas arrays
$\mathcal{W}_p^l$ with exponential Welch Costas arrays $W_1^{\exp}(p, \alpha, 0)$ generated by
primitive elements satisfying `α.val ≤ M`. -/
noncomputable def boundedCombinedWelchFamily (p : ℕ) [Fact p.Prime] (M : ℕ) :
    Finset (Equiv.Perm (Fin (p - 1))) :=
  ((@Finset.filter _ (fun α : ZMod p ↦ IsPrimitiveElement α ∧ α.val ≤ M)
      (Classical.decPred _) Finset.univ).attach.image
    fun α ↦ expWelchPerm ((@Finset.mem_filter _ (fun α : ZMod p ↦ IsPrimitiveElement α ∧ α.val ≤ M)
      (Classical.decPred _) _ _).mp α.2).2.1 0) ∪
    logWelchFamily p

/-- Membership characterization for `boundedCombinedWelchFamily`. -/
theorem mem_boundedCombinedWelchFamily_iff {p : ℕ} [Fact p.Prime] {M : ℕ}
    {f : Equiv.Perm (Fin (p - 1))} :
    f ∈ boundedCombinedWelchFamily p M ↔
      (∃ (α : ZMod p) (hα : IsPrimitiveElement α), α.val ≤ M ∧ expWelchPerm hα 0 = f) ∨
        f ∈ logWelchFamily p := by
  classical
  simp only [boundedCombinedWelchFamily, Finset.mem_union, Finset.mem_image, Finset.mem_attach,
    true_and, Subtype.exists, Finset.mem_filter, Finset.mem_univ]
  refine or_congr ⟨?_, ?_⟩ Iff.rfl
  · rintro ⟨α, ⟨hα, hM⟩, rfl⟩
    exact ⟨α, hα, hM, rfl⟩
  · rintro ⟨α, hα, hM, rfl⟩
    exact ⟨α, ⟨hα, hM⟩, rfl⟩

/-- Every `boundedCombinedWelchFamily p M` is a subfamily of `combinedWelchFamily p`. -/
theorem boundedCombinedWelchFamily_subset (p : ℕ) [Fact p.Prime] (M : ℕ) :
    boundedCombinedWelchFamily p M ⊆ combinedWelchFamily p := by
  intro f hf
  rw [mem_boundedCombinedWelchFamily_iff] at hf
  rw [combinedWelchFamily_def, Finset.mem_union]
  rcases hf with ⟨α, hα, _, rfl⟩ | hfL
  · exact Or.inl (mem_expWelchFamily_iff.mpr ⟨α, hα, rfl⟩)
  · exact Or.inr hfL

/-- When `maxPrimitiveVal p ≤ M`, `boundedCombinedWelchFamily p M` coincides with the full family
`combinedWelchFamily p`. -/
theorem boundedCombinedWelchFamily_eq_of_maxPrimitiveVal_le {p : ℕ} [Fact p.Prime] {M : ℕ}
    (hM : maxPrimitiveVal p ≤ M) :
    boundedCombinedWelchFamily p M = combinedWelchFamily p := by
  apply Finset.Subset.antisymm (boundedCombinedWelchFamily_subset p M)
  intro f hf
  rw [combinedWelchFamily_def, Finset.mem_union] at hf
  rw [mem_boundedCombinedWelchFamily_iff]
  rcases hf with hfE | hfL
  · rcases mem_expWelchFamily_iff.mp hfE with ⟨α, hα, rfl⟩
    exact Or.inl ⟨α, hα, hα.val_le_maxPrimitiveVal.trans hM, rfl⟩
  · exact Or.inr hfL

/-- **Remark 1 cardinality bounds**: for any prime `p > 5` and primitive element `α : ZMod p` with
`α.val ≤ M`, the cardinality of `boundedCombinedWelchFamily p M` strictly exceeds
`Nat.totient (p - 1)` and is at most `2 * Nat.totient (p - 1)`. -/
theorem card_boundedCombinedWelchFamily_bounds {p : ℕ} [Fact p.Prime] (hp : 5 < p)
    {M : ℕ} {α : ZMod p} (hα : IsPrimitiveElement α) (hαM : α.val ≤ M) :
    Nat.totient (p - 1) < (boundedCombinedWelchFamily p M).card ∧
      (boundedCombinedWelchFamily p M).card ≤ 2 * Nat.totient (p - 1) := by
  refine ⟨?_, ?_⟩
  · have hss : logWelchFamily p ⊂ boundedCombinedWelchFamily p M := by
      rw [Finset.ssubset_iff_of_subset (fun f hf ↦
        mem_boundedCombinedWelchFamily_iff.mpr (Or.inr hf))]
      refine ⟨expWelchPerm hα 0,
        mem_boundedCombinedWelchFamily_iff.mpr (Or.inl ⟨α, hα, hαM, rfl⟩), ?_⟩
      intro hlog
      rcases mem_logWelchFamily_iff.mp hlog with ⟨β, hβ, heq⟩
      exact expWelchPerm_zero_ne_logWelchPerm_zero hp hα hβ heq.symm
    rw [← card_logWelchFamily p (by omega)]
    exact Finset.card_lt_card hss
  · rw [← card_combinedWelchFamily p hp]
    exact Finset.card_le_card (boundedCombinedWelchFamily_subset p M)

/-- **Theorem 1 / Remark 1 (bounded-generator safe prime case)**: for any safe prime `p ≥ 7` and
primitive-element bound `M`, the maximal cross-correlation of `boundedCombinedWelchFamily p M`
is at most
`max (4 * p * Real.logb p M + 1) (1 + Nat.floor ((1 - 2 / (p - 1)) * Real.sqrt p))`. -/
theorem maxCrossCorr_boundedCombinedWelchFamily_le_of_isSafePrime {p : ℕ} [Fact p.Prime]
    (hp : 7 ≤ p) (hs : IsSafePrime p) (M : ℕ) :
    (maxCrossCorr (boundedCombinedWelchFamily p M) : ℝ) ≤
      max (4 * (p : ℝ) * Real.logb (p : ℝ) (M : ℝ) + 1)
        ((1 + Nat.floor ((1 - 2 / ((p - 1 : ℕ) : ℝ)) * Real.sqrt (p : ℝ)) : ℕ) : ℝ) := by
  let B : ℝ :=
    max (4 * (p : ℝ) * Real.logb (p : ℝ) (M : ℝ) + 1)
      ((1 + Nat.floor ((1 - 2 / ((p - 1 : ℕ) : ℝ)) * Real.sqrt (p : ℝ)) : ℕ) : ℝ)
  have hB_nonneg : 0 ≤ B := le_max_of_le_right (Nat.cast_nonneg _)
  have hle_fl : maxCrossCorr (boundedCombinedWelchFamily p M) ≤ Nat.floor B := by
    rw [maxCrossCorr_le_iff]
    intro f hf g hg hfg u v
    apply Nat.le_floor
    rw [mem_boundedCombinedWelchFamily_iff] at hf hg
    rcases hf with ⟨α, hα, hαM, rfl⟩ | hfL
    · rcases hg with ⟨β, hβ, _, rfl⟩ | hgL
      · have hfE : expWelchPerm hα 0 ∈ expWelchFamily p := mem_expWelchFamily_iff.mpr ⟨α, hα, rfl⟩
        have hgE : expWelchPerm hβ 0 ∈ expWelchFamily p := mem_expWelchFamily_iff.mpr ⟨β, hβ, rfl⟩
        have h1 := (crossCorr_le_maxCrossCorr hfE hgE hfg u v).trans
          (maxCrossCorr_expWelchFamily_le_of_isSafePrime (by omega) hs)
        exact ((Nat.cast_le (α := ℝ)).mpr h1).trans (le_max_right _ _)
      · rcases mem_logWelchFamily_iff.mp hgL with ⟨β, hβ, rfl⟩
        have hα_pos : 0 < α.val := by have := hα.two_le_val (by omega); omega
        have hlog_le := logb_le_logb_of_le (p := p) hα_pos hαM
        have h1 := crossCorr_expWelchPerm_logWelchPerm_le hα hβ u v
        have h2 : 4 * (p : ℝ) * Real.logb (p : ℝ) (α.val : ℝ) + 1 ≤
            4 * (p : ℝ) * Real.logb (p : ℝ) (M : ℝ) + 1 := by
          have hp_nonneg : (0 : ℝ) ≤ 4 * (p : ℝ) := by positivity
          linarith [mul_le_mul_of_nonneg_left hlog_le hp_nonneg]
        exact (h1.trans h2).trans (le_max_left _ _)
    · rcases hg with ⟨α, hα, hαM, rfl⟩ | hgL
      · rcases mem_logWelchFamily_iff.mp hfL with ⟨β, hβ, rfl⟩
        have hα_pos : 0 < α.val := by have := hα.two_le_val (by omega); omega
        have hlog_le := logb_le_logb_of_le (p := p) hα_pos hαM
        have h1 := crossCorr_logWelchPerm_expWelchPerm_le hα hβ u v
        have h2 : 4 * (p : ℝ) * Real.logb (p : ℝ) (α.val : ℝ) + 1 ≤
            4 * (p : ℝ) * Real.logb (p : ℝ) (M : ℝ) + 1 := by
          have hp_nonneg : (0 : ℝ) ≤ 4 * (p : ℝ) := by positivity
          linarith [mul_le_mul_of_nonneg_left hlog_le hp_nonneg]
        exact (h1.trans h2).trans (le_max_left _ _)
      · have h1 : crossCorr f g u v ≤
            1 + Nat.floor ((1 - 2 / ((p - 1 : ℕ) : ℝ)) * Real.sqrt (p : ℝ)) := by
          calc
            crossCorr f g u v ≤ maxCrossCorr (logWelchFamily p) :=
              crossCorr_le_maxCrossCorr hfL hgL hfg u v
            _ = maxCrossCorr (expWelchFamily p) := maxCrossCorr_logWelchFamily_eq p
            _ ≤ 1 + Nat.floor ((1 - 2 / ((p - 1 : ℕ) : ℝ)) * Real.sqrt (p : ℝ)) :=
              maxCrossCorr_expWelchFamily_le_of_isSafePrime (by omega) hs
        exact ((Nat.cast_le (α := ℝ)).mpr h1).trans (le_max_right _ _)
  exact ((Nat.cast_le (α := ℝ)).mpr hle_fl).trans (Nat.floor_le hB_nonneg)

/-- **Theorem 1 / Remark 1 (bounded-generator non-safe prime case)**: for any prime `p ≥ 7` that is
not a safe prime and primitive-element bound `M`, the maximal cross-correlation of
`boundedCombinedWelchFamily p M` is at most
`max (4 * p * Real.logb p M + 1) ((p - 1) / minPrimeDivHalfPred p)`. -/
theorem maxCrossCorr_boundedCombinedWelchFamily_le_of_not_isSafePrime {p : ℕ} [Fact p.Prime]
    (hp : 7 ≤ p) (hns : ¬ IsSafePrime p) (M : ℕ) :
    (maxCrossCorr (boundedCombinedWelchFamily p M) : ℝ) ≤
      max (4 * (p : ℝ) * Real.logb (p : ℝ) (M : ℝ) + 1)
        (((p - 1) / minPrimeDivHalfPred p : ℕ) : ℝ) := by
  let B : ℝ :=
    max (4 * (p : ℝ) * Real.logb (p : ℝ) (M : ℝ) + 1)
      (((p - 1) / minPrimeDivHalfPred p : ℕ) : ℝ)
  have hB_nonneg : 0 ≤ B := le_max_of_le_right (Nat.cast_nonneg _)
  have hle_fl : maxCrossCorr (boundedCombinedWelchFamily p M) ≤ Nat.floor B := by
    rw [maxCrossCorr_le_iff]
    intro f hf g hg hfg u v
    apply Nat.le_floor
    rw [mem_boundedCombinedWelchFamily_iff] at hf hg
    rcases hf with ⟨α, hα, hαM, rfl⟩ | hfL
    · rcases hg with ⟨β, hβ, _, rfl⟩ | hgL
      · have hfE : expWelchPerm hα 0 ∈ expWelchFamily p := mem_expWelchFamily_iff.mpr ⟨α, hα, rfl⟩
        have hgE : expWelchPerm hβ 0 ∈ expWelchFamily p := mem_expWelchFamily_iff.mpr ⟨β, hβ, rfl⟩
        have h1 := (crossCorr_le_maxCrossCorr hfE hgE hfg u v).trans_eq
          (maxCrossCorr_expWelchFamily_eq_of_not_isSafePrime (by omega) hns)
        exact ((Nat.cast_le (α := ℝ)).mpr h1).trans (le_max_right _ _)
      · rcases mem_logWelchFamily_iff.mp hgL with ⟨β, hβ, rfl⟩
        have hα_pos : 0 < α.val := by have := hα.two_le_val (by omega); omega
        have hlog_le := logb_le_logb_of_le (p := p) hα_pos hαM
        have h1 := crossCorr_expWelchPerm_logWelchPerm_le hα hβ u v
        have h2 : 4 * (p : ℝ) * Real.logb (p : ℝ) (α.val : ℝ) + 1 ≤
            4 * (p : ℝ) * Real.logb (p : ℝ) (M : ℝ) + 1 := by
          have hp_nonneg : (0 : ℝ) ≤ 4 * (p : ℝ) := by positivity
          linarith [mul_le_mul_of_nonneg_left hlog_le hp_nonneg]
        exact (h1.trans h2).trans (le_max_left _ _)
    · rcases hg with ⟨α, hα, hαM, rfl⟩ | hgL
      · rcases mem_logWelchFamily_iff.mp hfL with ⟨β, hβ, rfl⟩
        have hα_pos : 0 < α.val := by have := hα.two_le_val (by omega); omega
        have hlog_le := logb_le_logb_of_le (p := p) hα_pos hαM
        have h1 := crossCorr_logWelchPerm_expWelchPerm_le hα hβ u v
        have h2 : 4 * (p : ℝ) * Real.logb (p : ℝ) (α.val : ℝ) + 1 ≤
            4 * (p : ℝ) * Real.logb (p : ℝ) (M : ℝ) + 1 := by
          have hp_nonneg : (0 : ℝ) ≤ 4 * (p : ℝ) := by positivity
          linarith [mul_le_mul_of_nonneg_left hlog_le hp_nonneg]
        exact (h1.trans h2).trans (le_max_left _ _)
      · have h1 : crossCorr f g u v ≤ (p - 1) / minPrimeDivHalfPred p := by
          calc
            crossCorr f g u v ≤ maxCrossCorr (logWelchFamily p) :=
              crossCorr_le_maxCrossCorr hfL hgL hfg u v
            _ = maxCrossCorr (expWelchFamily p) := maxCrossCorr_logWelchFamily_eq p
            _ = (p - 1) / minPrimeDivHalfPred p :=
              maxCrossCorr_expWelchFamily_eq_of_not_isSafePrime (by omega) hns
        exact ((Nat.cast_le (α := ℝ)).mpr h1).trans (le_max_right _ _)
  exact ((Nat.cast_le (α := ℝ)).mpr hle_fl).trans (Nat.floor_le hB_nonneg)

end Theorem1AndRemark1

end Papers.arxiv_2506_12559
