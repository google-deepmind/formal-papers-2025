module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakob R. Juergens, "Jackknife Variance
   Estimation for Hájek-Dominated Generalized U-Statistics", arXiv:2509.12356,
   https://arxiv.org/abs/2509.12356. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12356.BinomialCountBounds
public import Papers.arxiv_2509_12356.GenUStatAssumptions

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2509_12356.HoeffdingOrthogonality
import Papers.arxiv_2509_12356.IncompleteNormBounds
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Coupled Horvitz--Thompson Normalization Remainder for the Incomplete Jackknife

Coupled normalization remainder $R_\ell = \Delta_\ell[U_{n,s,N,\omega}] - \overline{\Delta}_\ell$
for incomplete generalized $U$-statistics, its finite-sample $L^2$ error bound
(`eq:coupled_R_bound`), and total remainder energy vanishing
$\sum_\ell \mathbb{E}[\overline{Z}_\ell^2] \to 0$ (`Supp_VarEst_incompl.tex`, lines 721--1032)
under standard Lean axioms.

## Main declarations

- `memLp_two_genUStatDel_of_memLp_kernel`, `memLp_two_htGenUStat_of_memLp_kernel`,
  `memLp_two_htGenUStatDel_of_memLp_kernel`: $L^2$ integrability of deleted empirical and
  Horvitz--Thompson incomplete generalized $U$-statistics.
- `incomplHtRem`, `memLp_two_incomplHtRem`, `integral_incomplHtRem_sq_le`,
  `tendsto_sum_incomplHtRem_sq_zero`: coupled normalization remainder $R_\ell$, its $L^2$ bound
  (`eq:coupled_R_bound`), and $\sum_\ell \mathbb{E}[\overline{Z}_\ell^2] \to 0$.

## Source correspondence

From `arXiv:2509.12356` (`Parts/Supp_VarEst_incompl.tex`, lines 721--1032) under standard Lean
axioms:

- Eq. (6.114): `incomplHtRem`, `integral_incomplHtRem_sq_le`.
- Lines 1009--1032 ($\sum_{\ell} \mathbb{E}[\overline{Z}_\ell^2] \to 0$):
  `tendsto_sum_incomplHtRem_sq_zero`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval Topology

namespace Papers.arxiv_2509_12356

section CoupledRemainder

/-- Coupled Horvitz--Thompson normalization remainder
$R_\ell = \Delta_\ell[U_{n,s,N,\omega}] - \overline{\Delta}_\ell$. -/
noncomputable def incomplHtRem {α β : Type*} (s d n : ℕ) (p : ℝ) (h : (Fin s → α) → β → ℝ)
    (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β) (ρ : (Fin s ↪o Fin n) → Bool)
    (ℓ : Fin d ↪o Fin n) : ℝ :=
  genUStatDeleteDiff s d n h Z W ρ ℓ -
    (htGenUStat s n (p * (n.choose s : ℝ)) h Z W ρ -
      htGenUStatDel s d n (p * ((n - d).choose s : ℝ)) h Z W ρ ℓ)

/-- Unfolding lemma for `incomplHtRem`. -/
lemma incomplHtRem_def {α β : Type*} (s d n : ℕ) (p : ℝ) (h : (Fin s → α) → β → ℝ)
    (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β) (ρ : (Fin s ↪o Fin n) → Bool)
    (ℓ : Fin d ↪o Fin n) :
    incomplHtRem s d n p h Z W ρ ℓ =
      genUStatDeleteDiff s d n h Z W ρ ℓ -
        (htGenUStat s n (p * (n.choose s : ℝ)) h Z W ρ -
          htGenUStatDel s d n (p * ((n - d).choose s : ℝ)) h Z W ρ ℓ) := (rfl)

/-- Deleted incomplete generalized $U$-statistic with $L^2$ kernel lies in $L^2(P)$. -/
theorem memLp_two_genUStatDel_of_memLp_kernel {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {μ : Measure α} {ν : Measure β}
    {s d n : ℕ} {p : unitInterval} {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    {ρ : (Fin s ↪o Fin n) → Ω → Bool} {h : (Fin s → α) → β → ℝ}
    (hD : IsGenUStatDesign P μ ν s n p Z W ρ)
    (hh : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    (ℓ : Fin d ↪o Fin n) :
    MemLp (fun ω ↦ genUStatDel s d n h (fun i ↦ Z i ω) (fun e ↦ W e ω) (fun e ↦ ρ e ω) ℓ)
      2 P := by
  have hmlp := memLp_two_finite_rho_mul_sum_ite hD hh (avoidingTuples s d n ℓ)
    fun r ↦ if realizedAvoidCount r ℓ = 0 then 0 else (realizedAvoidCount r ℓ : ℝ)⁻¹
  refine (memLp_congr_ae (Eventually.of_forall fun ω ↦ ?_)).mp hmlp
  rw [genUStatDel_def]; by_cases h0 : realizedAvoidCount (fun e ↦ ρ e ω) ℓ = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, Function.comp_def]

/-- Horvitz--Thompson full $U$-statistic with $L^2$ kernel lies in $L^2(P)$. -/
theorem memLp_two_htGenUStat_of_memLp_kernel {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {μ : Measure α} {ν : Measure β}
    {s n : ℕ} {p : unitInterval} {N : ℝ} {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    {ρ : (Fin s ↪o Fin n) → Ω → Bool} {h : (Fin s → α) → β → ℝ}
    (hD : IsGenUStatDesign P μ ν s n p Z W ρ)
    (hh : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν)) :
    MemLp (fun ω ↦ htGenUStat s n N h (fun i ↦ Z i ω) (fun e ↦ W e ω) (fun e ↦ ρ e ω)) 2 P := by
  simpa only [htGenUStat_def, Function.comp_def] using
    memLp_two_finite_rho_mul_sum_ite hD hh Finset.univ (fun _ ↦ N⁻¹)

/-- Horvitz--Thompson deleted $U$-statistic with $L^2$ kernel lies in $L^2(P)$. -/
theorem memLp_two_htGenUStatDel_of_memLp_kernel {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {μ : Measure α} {ν : Measure β}
    {s d n : ℕ} {p : unitInterval} {Nd : ℝ} {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    {ρ : (Fin s ↪o Fin n) → Ω → Bool} {h : (Fin s → α) → β → ℝ}
    (hD : IsGenUStatDesign P μ ν s n p Z W ρ)
    (hh : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    (ℓ : Fin d ↪o Fin n) :
    MemLp (fun ω ↦ htGenUStatDel s d n Nd h (fun i ↦ Z i ω) (fun e ↦ W e ω) (fun e ↦ ρ e ω) ℓ)
      2 P := by
  simpa only [htGenUStatDel_def, Function.comp_def] using
    memLp_two_finite_rho_mul_sum_ite hD hh (avoidingTuples s d n ℓ) (fun _ ↦ Nd⁻¹)

/-- Coupled Horvitz--Thompson remainder `incomplHtRem` lies in $L^2(P)$. -/
theorem memLp_two_incomplHtRem {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} {μ : Measure α} {ν : Measure β} {s d n : ℕ}
    {p : unitInterval} {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    {ρ : (Fin s ↪o Fin n) → Ω → Bool} {h : (Fin s → α) → β → ℝ}
    (hD : IsGenUStatDesign P μ ν s n p Z W ρ)
    (hh : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    (ℓ : Fin d ↪o Fin n) :
    MemLp (fun ω ↦ incomplHtRem s d n (p : ℝ) h (fun i ↦ Z i ω) (fun e ↦ W e ω)
      (fun e ↦ ρ e ω) ℓ) 2 P := by
  have hU := memLp_two_genUStat_of_memLp_kernel hD hh
  have hUd := memLp_two_genUStatDel_of_memLp_kernel hD hh ℓ
  have hHT := memLp_two_htGenUStat_of_memLp_kernel (N := (p : ℝ) * (n.choose s : ℝ)) hD hh
  have hHTd := memLp_two_htGenUStatDel_of_memLp_kernel
    (Nd := (p : ℝ) * ((n - d).choose s : ℝ)) hD hh ℓ
  refine (memLp_congr_ae (Eventually.of_forall fun ω ↦ ?_)).mp ((hU.sub hUd).sub (hHT.sub hHTd))
  rw [incomplHtRem_def, genUStatDeleteDiff_def]; rfl

private lemma disjoint_avoidingTuples_hittingTuples {s d n : ℕ} (ℓ : Fin d ↪o Fin n) :
    Disjoint (avoidingTuples s d n ℓ) (hittingTuples s d n ℓ) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (mem_hittingTuples_iff.mp h2) (mem_avoidingTuples_iff.mp h1)

private lemma sum_univ_eq_avoid_add_hit {s d n : ℕ} (ℓ : Fin d ↪o Fin n)
    (f : (Fin s ↪o Fin n) → ℝ) :
    ∑ e : Fin s ↪o Fin n, f e =
      (∑ e ∈ avoidingTuples s d n ℓ, f e) + ∑ e ∈ hittingTuples s d n ℓ, f e := by
  classical
  have hunion : avoidingTuples s d n ℓ ∪ hittingTuples s d n ℓ = Finset.univ := by
    ext e; simp only [Finset.mem_union, mem_avoidingTuples_iff, mem_hittingTuples_iff,
      Finset.mem_univ, iff_true]; exact em _
  rw [← hunion, Finset.sum_union (disjoint_avoidingTuples_hittingTuples ℓ)]

private noncomputable def avoidHitTerm {α β : Type*} (s d n : ℕ) (p : ℝ)
    (h : (Fin s → α) → β → ℝ) (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β)
    (ρ : (Fin s ↪o Fin n) → Bool) (ℓ : Fin d ↪o Fin n) : ℝ :=
  let N : ℝ := p * (n.choose s : ℝ)
  let Nd : ℝ := p * ((n - d).choose s : ℝ)
  let N₁ : ℝ := p * ((hittingTuples s d n ℓ).card : ℝ)
  let K : ℝ := (realizedCount ρ : ℝ)
  let K₀ : ℝ := (realizedAvoidCount ρ ℓ : ℝ)
  let H₁ : ℝ := (realizedHitCount ρ ℓ : ℝ)
  let S₀ : ℝ := ∑ e ∈ avoidingTuples s d n ℓ, if ρ e then h (Z ∘ e) (W e) else 0
  (N₁ / (N * Nd) - H₁ / (K * K₀)) * S₀

private lemma pos_of_four_le_mul_choose {p : ℝ} {s d n : ℕ}
    (hNd4 : 4 ≤ p * ((n - d).choose s : ℝ)) : 0 < p := by
  by_contra hle
  have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) (Nat.cast_nonneg ((n - d).choose s))
  linarith

private lemma mul_choose_eq_avoid_add_hit {s d n : ℕ} (p : ℝ) (ℓ : Fin d ↪o Fin n) :
    p * (n.choose s : ℝ) =
      p * ((n - d).choose s : ℝ) + p * ((hittingTuples s d n ℓ).card : ℝ) := by
  rw [card_hittingTuples, Nat.cast_sub (Nat.choose_le_choose s (Nat.sub_le n d))]; ring

private lemma nullMeasurableSet_goodCountEvent_avoid {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {μ : Measure α} {ν : Measure β}
    {s d n : ℕ} {p : unitInterval} {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    {ρ : (Fin s ↪o Fin n) → Ω → Bool} (hD : IsGenUStatDesign P μ ν s n p Z W ρ)
    (Nd : ℝ) (ℓ : Fin d ↪o Fin n) :
    NullMeasurableSet
      (goodCountEvent Nd fun ω ↦ (realizedAvoidCount (fun e ↦ ρ e ω) ℓ : ℝ)) P := by
  have hset : goodCountEvent Nd (fun ω ↦ (realizedAvoidCount (fun e ↦ ρ e ω) ℓ : ℝ)) =
      (fun ω ↦ realizedAvoidCount (fun e ↦ ρ e ω) ℓ) ⁻¹'
        {k : ℕ | Nd / 2 ≤ (k : ℝ) ∧ (k : ℝ) ≤ 2 * Nd} := by
    ext ω; simp [mem_goodCountEvent_iff]
  exact hset ▸ nullMeasurableSet_preimage_discrete (hD.hasLaw_realizedAvoidCount ℓ).aemeasurable _

private lemma hasLaw_countOn_avoid_erase {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} {μ : Measure α} {ν : Measure β} {s d n : ℕ}
    [DecidableEq (Fin s ↪o Fin n)] {p : unitInterval} {Z : Fin n → Ω → α}
    {W : (Fin s ↪o Fin n) → Ω → β} {ρ : (Fin s ↪o Fin n) → Ω → Bool}
    (hD : IsGenUStatDesign P μ ν s n p Z W ρ) {ℓ : Fin d ↪o Fin n} {e : Fin s ↪o Fin n}
    (he : e ∈ avoidingTuples s d n ℓ) :
    HasLaw (fun ω ↦ countOn ((avoidingTuples s d n ℓ).erase e) (fun e' ↦ ρ e' ω))
      Bin((n - d).choose s - 1, p) P := by
  simpa only [Finset.card_erase_of_mem he, card_avoidingTuples] using
    hasLaw_countOn hD ((avoidingTuples s d n ℓ).erase e)

private lemma sq_sum_avoid_le {α β : Type*} {s d n : ℕ} (h : (Fin s → α) → β → ℝ)
    (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β) (r : (Fin s ↪o Fin n) → Bool)
    (ℓ : Fin d ↪o Fin n) :
    (∑ e ∈ avoidingTuples s d n ℓ, if r e then h (Z ∘ e) (W e) else 0) ^ 2 ≤
      (realizedAvoidCount r ℓ : ℝ) *
        ∑ e ∈ avoidingTuples s d n ℓ, if r e then (h (Z ∘ e) (W e)) ^ 2 else 0 := by
  simpa only [countOn_avoid, Function.comp_def] using
    sq_sum_ite_le_countOn_mul (avoidingTuples s d n ℓ) r fun e ↦ h (Z ∘ e) (W e)

private lemma incomplHtRem_eq_split {α β : Type*} {s d n : ℕ} {p : ℝ} (hp : p ≠ 0)
    (hsd : s + d ≤ n) (h : (Fin s → α) → β → ℝ) (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β)
    (ρ : (Fin s ↪o Fin n) → Bool) (ℓ : Fin d ↪o Fin n) :
    let N : ℝ := p * (n.choose s : ℝ)
    let K : ℝ := (realizedCount ρ : ℝ)
    let S₁ : ℝ := ∑ e ∈ hittingTuples s d n ℓ, if ρ e then h (Z ∘ e) (W e) else 0
    incomplHtRem s d n p h Z W ρ ℓ =
      (if realizedCount ρ = 0 then 0 else K⁻¹ - N⁻¹) * S₁ +
        avoidHitTerm s d n p h Z W ρ ℓ := by
  intro N K S₁
  let Nd : ℝ := p * ((n - d).choose s : ℝ)
  let N₁ : ℝ := p * ((hittingTuples s d n ℓ).card : ℝ)
  let K₀ : ℝ := (realizedAvoidCount ρ ℓ : ℝ)
  let H₁ : ℝ := (realizedHitCount ρ ℓ : ℝ)
  let S₀ : ℝ := ∑ e ∈ avoidingTuples s d n ℓ, if ρ e then h (Z ∘ e) (W e) else 0
  have hS_split : (∑ e : Fin s ↪o Fin n, if ρ e then h (Z ∘ e) (W e) else 0) = S₀ + S₁ :=
    sum_univ_eq_avoid_add_hit ℓ _
  have hN_ne : N ≠ 0 := mul_ne_zero hp (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
  have hNd_ne : Nd ≠ 0 := mul_ne_zero hp (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
  have hN_eq : N = Nd + N₁ := mul_choose_eq_avoid_add_hit p ℓ
  have hK_nat : realizedCount ρ = realizedAvoidCount ρ ℓ + realizedHitCount ρ ℓ :=
    realizedCount_eq_avoid_add_hit ρ ℓ
  have hK_eq : K = K₀ + H₁ := by dsimp only [K, K₀, H₁]; exact_mod_cast hK_nat
  have hS0_zero : realizedAvoidCount ρ ℓ = 0 → S₀ = 0 := fun h0 ↦
    Finset.sum_eq_zero fun e he ↦ by
      have hf : ρ e = false := Bool.eq_false_iff.mpr fun ht ↦ by
        have : 0 < realizedAvoidCount ρ ℓ := by
          rw [realizedAvoidCount_def, Finset.card_pos]
          exact ⟨e, Finset.mem_filter.mpr ⟨he, ht⟩⟩
        omega
      simp [hf]
  have hS1_zero : realizedHitCount ρ ℓ = 0 → S₁ = 0 := fun h0 ↦
    Finset.sum_eq_zero fun e he ↦ by
      have hf : ρ e = false := Bool.eq_false_iff.mpr fun ht ↦ by
        have : 0 < realizedHitCount ρ ℓ := by
          rw [realizedHitCount_def, Finset.card_pos]
          exact ⟨e, Finset.mem_filter.mpr ⟨he, ht⟩⟩
        omega
      simp [hf]
  rw [incomplHtRem_def, genUStatDeleteDiff_def, genUStat_def, genUStatDel_def,
    htGenUStat_def, htGenUStatDel_def, avoidHitTerm, hS_split]
  change (if realizedCount ρ = 0 then 0 else K⁻¹ * (S₀ + S₁)) -
      (if realizedAvoidCount ρ ℓ = 0 then 0 else K₀⁻¹ * S₀) -
      (N⁻¹ * (S₀ + S₁) - Nd⁻¹ * S₀) =
    (if realizedCount ρ = 0 then 0 else K⁻¹ - N⁻¹) * S₁ + (N₁ / (N * Nd) - H₁ / (K * K₀)) * S₀
  by_cases hK0 : realizedCount ρ = 0
  · have hA0 : realizedAvoidCount ρ ℓ = 0 := by omega
    have hH0 : realizedHitCount ρ ℓ = 0 := by omega
    rw [ite_eq_left hK0, ite_eq_left hA0, ite_eq_left hK0, hS0_zero hA0, hS1_zero hH0]; ring
  · by_cases hA0 : realizedAvoidCount ρ ℓ = 0
    · rw [ite_eq_right hK0, ite_eq_left hA0, ite_eq_right hK0, hS0_zero hA0]; ring
    · have hK_ne : K ≠ 0 := Nat.cast_ne_zero.mpr hK0
      have hA_ne : K₀ ≠ 0 := Nat.cast_ne_zero.mpr hA0
      rw [ite_eq_right hK0, ite_eq_right hA0, ite_eq_right hK0, hN_eq, hK_eq]
      have hK_ne' : K₀ + H₁ ≠ 0 := hK_eq ▸ hK_ne
      have hN_ne' : Nd + N₁ ≠ 0 := hN_eq ▸ hN_ne
      field_simp [hK_ne', hA_ne, hN_ne', hNd_ne]; ring

private lemma abs_rational_diff_le {k₁ k₂ u₁ u₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : k₁ / 2 ≤ k₂)
    (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) :
    |u₁ / (k₁ * (k₁ + u₁)) - u₂ / (k₂ * (k₂ + u₂))| ≤
      4 * |u₂ - u₁| / k₁ ^ 2 + 6 * u₁ * |k₂ - k₁| / k₁ ^ 3 := by
  have hk₂_pos : 0 < k₂ := lt_of_lt_of_le (half_pos hk₁) hk₂
  have hd₁ : 0 < k₁ + u₁ := by linarith
  have hd₂ : 0 < k₂ + u₁ := by linarith
  have hd₃ : 0 < k₂ + u₂ := by linarith
  have hstep1 : u₁ / (k₂ * (k₂ + u₁)) - u₂ / (k₂ * (k₂ + u₂)) =
      (u₁ - u₂) / ((k₂ + u₁) * (k₂ + u₂)) := by
    field_simp [hk₂_pos.ne', hd₂.ne', hd₃.ne']; ring
  have h1 : |u₁ / (k₂ * (k₂ + u₁)) - u₂ / (k₂ * (k₂ + u₂))| ≤ 4 * |u₂ - u₁| / k₁ ^ 2 := by
    rw [hstep1, abs_div, abs_of_pos (mul_pos hd₂ hd₃), abs_sub_comm u₁ u₂,
      div_le_div_iff₀ (mul_pos hd₂ hd₃) (sq_pos_of_pos hk₁)]
    have hprod_ge : k₁ ^ 2 ≤ 4 * ((k₂ + u₁) * (k₂ + u₂)) := by nlinarith
    exact (mul_le_mul_of_nonneg_left hprod_ge (abs_nonneg _)).trans_eq (by ring)
  have hstep2 : u₁ / (k₁ * (k₁ + u₁)) - u₁ / (k₂ * (k₂ + u₁)) =
      u₁ * (k₂ - k₁) * (k₁ + k₂ + u₁) / (k₁ * k₂ * (k₁ + u₁) * (k₂ + u₁)) := by
    field_simp [hk₁.ne', hk₂_pos.ne', hd₁.ne', hd₂.ne']; ring
  have h2 : |u₁ / (k₁ * (k₁ + u₁)) - u₁ / (k₂ * (k₂ + u₁))| ≤
      6 * u₁ * |k₂ - k₁| / k₁ ^ 3 := by
    have hden_pos : 0 < k₁ * k₂ * (k₁ + u₁) * (k₂ + u₁) := by positivity
    rw [hstep2, abs_div, abs_mul, abs_mul, abs_of_nonneg hu₁,
      abs_of_pos (by linarith : 0 < k₁ + k₂ + u₁), abs_of_pos hden_pos,
      div_le_div_iff₀ hden_pos (pow_pos hk₁ 3)]
    have hk12 : k₁ ^ 2 ≤ 4 * k₂ ^ 2 := by nlinarith
    have ha : k₁ ^ 3 ≤ 4 * k₁ * k₂ ^ 2 := by nlinarith
    have hpoly : k₁ ^ 2 * (k₁ + k₂ + u₁) ≤ 6 * k₂ * (k₁ + u₁) * (k₂ + u₁) := by
      have hb : k₁ ^ 2 * k₂ ≤ 2 * k₁ * k₂ ^ 2 := by nlinarith
      have hc : k₁ ^ 2 * u₁ ≤ 2 * k₁ * k₂ * u₁ := by nlinarith
      nlinarith [mul_nonneg hk₂_pos.le (sq_nonneg u₁),
        mul_nonneg hk₂_pos.le (mul_nonneg hk₂_pos.le hu₁)]
    have hmul := mul_le_mul_of_nonneg_left hpoly (mul_nonneg hu₁ (abs_nonneg (k₂ - k₁)))
    calc u₁ * |k₂ - k₁| * (k₁ + k₂ + u₁) * k₁ ^ 3
        = k₁ * (u₁ * |k₂ - k₁| * (k₁ ^ 2 * (k₁ + k₂ + u₁))) := by ring
      _ ≤ k₁ * (u₁ * |k₂ - k₁| * (6 * k₂ * (k₁ + u₁) * (k₂ + u₁))) :=
          mul_le_mul_of_nonneg_left hmul hk₁.le
      _ = 6 * u₁ * |k₂ - k₁| * (k₁ * k₂ * (k₁ + u₁) * (k₂ + u₁)) := by ring
  calc |u₁ / (k₁ * (k₁ + u₁)) - u₂ / (k₂ * (k₂ + u₂))|
      = |(u₁ / (k₁ * (k₁ + u₁)) - u₁ / (k₂ * (k₂ + u₁))) +
          (u₁ / (k₂ * (k₂ + u₁)) - u₂ / (k₂ * (k₂ + u₂)))| := by ring_nf
    _ ≤ |u₁ / (k₁ * (k₁ + u₁)) - u₁ / (k₂ * (k₂ + u₁))| +
          |u₁ / (k₂ * (k₂ + u₁)) - u₂ / (k₂ * (k₂ + u₂))| := abs_add_le _ _
    _ ≤ 6 * u₁ * |k₂ - k₁| / k₁ ^ 3 + 4 * |u₂ - u₁| / k₁ ^ 2 := add_le_add h2 h1
    _ = 4 * |u₂ - u₁| / k₁ ^ 2 + 6 * u₁ * |k₂ - k₁| / k₁ ^ 3 := add_comm _ _

private lemma integral_hit_avoid_mul {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} {μ : Measure α} {ν : Measure β} {s d n : ℕ}
    {p : unitInterval} {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    {ρ : (Fin s ↪o Fin n) → Ω → Bool} (hD : IsGenUStatDesign P μ ν s n p Z W ρ)
    (ℓ : Fin d ↪o Fin n) (φ_hit : (hittingTuples s d n ℓ → Bool) → ℝ)
    (φ_avoid : (avoidingTuples s d n ℓ → Bool) → ℝ) :
    ∫ ω, φ_hit (fun e ↦ ρ e.1 ω) * φ_avoid (fun e ↦ ρ e.1 ω) ∂P =
      (∫ ω, φ_hit (fun e ↦ ρ e.1 ω) ∂P) * ∫ ω, φ_avoid (fun e ↦ ρ e.1 ω) ∂P := by
  have := hD.prob_P
  let A := hittingTuples s d n ℓ
  let B := avoidingTuples s d n ℓ
  have hdisj : Disjoint A B := (disjoint_avoidingTuples_hittingTuples ℓ).symm
  have hind : IndepFun (fun ω (x : A) ↦ ρ x.1 ω) (fun ω (x : B) ↦ ρ x.1 ω) P :=
    hD.indep_ρ.indepFun_finset₀ A B hdisj fun e ↦ (hD.hasLaw_ρ e).aemeasurable
  have hA_aem : AEMeasurable (fun ω (x : A) ↦ ρ x.1 ω) P :=
    AEMeasurable.of_eval fun x ↦ (hD.hasLaw_ρ x.1).aemeasurable
  have hB_aem : AEMeasurable (fun ω (x : B) ↦ ρ x.1 ω) P :=
    AEMeasurable.of_eval fun x ↦ (hD.hasLaw_ρ x.1).aemeasurable
  exact hind.integral_fun_comp_mul_comp hA_aem hB_aem
    Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete.aestronglyMeasurable

private lemma memLp_two_avoidHitTerm {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} {μ : Measure α} {ν : Measure β} {s d n : ℕ}
    {p : unitInterval} {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    {ρ : (Fin s ↪o Fin n) → Ω → Bool} (hD : IsGenUStatDesign P μ ν s n p Z W ρ)
    (hp : 0 < (p : ℝ)) (hsd : s + d ≤ n) {h : (Fin s → α) → β → ℝ}
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    (ℓ : Fin d ↪o Fin n) :
    MemLp (fun ω ↦ avoidHitTerm s d n (p : ℝ) h (fun i ↦ Z i ω) (fun e ↦ W e ω)
      (fun e ↦ ρ e ω) ℓ) 2 P := by
  let N : ℝ := (p : ℝ) * (n.choose s : ℝ)
  have hS1_mlp := memLp_two_finite_rho_mul_sum_ite hD hh2 (hittingTuples s d n ℓ)
    fun r ↦ if realizedCount r = 0 then 0 else (realizedCount r : ℝ)⁻¹ - N⁻¹
  refine (memLp_congr_ae (Eventually.of_forall fun ω ↦ ?_)).mp
    ((memLp_two_incomplHtRem hD hh2 ℓ).sub hS1_mlp)
  dsimp only [N, Pi.sub_apply]
  rw [incomplHtRem_eq_split hp.ne' hsd h]; dsimp only [Function.comp_def]; ring

private lemma integral_avoid_term_good_le {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {μ : Measure α} {ν : Measure β}
    {s d n : ℕ} {p : unitInterval} {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    {ρ : (Fin s ↪o Fin n) → Ω → Bool} (hD : IsGenUStatDesign P μ ν s n p Z W ρ)
    (hsd : s + d ≤ n) (hNd4 : 4 ≤ (p : ℝ) * ((n - d).choose s : ℝ)) {h : (Fin s → α) → β → ℝ}
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    (ℓ : Fin d ↪o Fin n) :
    let Nd : ℝ := (p : ℝ) * ((n - d).choose s : ℝ)
    let N₁ : ℝ := (p : ℝ) * ((hittingTuples s d n ℓ).card : ℝ)
    let M2 : ℝ := ∫ q : (Fin s → α) × β, (h q.1 q.2) ^ 2
        ∂((Measure.pi fun _ : Fin s ↦ μ).prod ν)
    ∫ ω, (goodCountEvent Nd fun ω' ↦ (realizedAvoidCount (fun e ↦ ρ e ω') ℓ : ℝ)).indicator
        (fun ω' ↦ avoidHitTerm s d n (p : ℝ) h (fun i ↦ Z i ω') (fun e ↦ W e ω')
          (fun e ↦ ρ e ω') ℓ ^ 2) ω ∂P ≤
      64 * (N₁ / Nd ^ 2) * M2 + 432 * (N₁ ^ 2 / Nd ^ 3) * M2 := by
  classical
  intro Nd N₁ M2
  have := hD.prob_P; have := hD.prob_μ; have := hD.prob_ν
  let N : ℝ := (p : ℝ) * (n.choose s : ℝ)
  have hp : 0 < (p : ℝ) := pos_of_four_le_mul_choose hNd4
  have hNd_pos : 0 < Nd := by linarith
  have hN_eq : N = Nd + N₁ := mul_choose_eq_avoid_add_hit (p : ℝ) ℓ
  let K : Ω → ℝ := fun ω ↦ (realizedCount (fun e ↦ ρ e ω) : ℝ)
  let K₀ : Ω → ℝ := fun ω ↦ (realizedAvoidCount (fun e ↦ ρ e ω) ℓ : ℝ)
  let H₁ : Ω → ℝ := fun ω ↦ (realizedHitCount (fun e ↦ ρ e ω) ℓ : ℝ)
  let S₀ : Ω → ℝ := fun ω ↦ ∑ e ∈ avoidingTuples s d n ℓ,
    if ρ e ω then h (fun i ↦ Z (e i) ω) (W e ω) else 0
  let A_fn : ((Fin s ↪o Fin n) → Bool) → ℝ := fun r ↦
    if (realizedAvoidCount r ℓ : ℝ) ∈ Set.Icc (Nd / 2) (2 * Nd) then
      64 / Nd ^ 3 * ((realizedHitCount r ℓ : ℝ) - N₁) ^ 2 +
        144 * N₁ ^ 2 / Nd ^ 5 * ((realizedAvoidCount r ℓ : ℝ) - Nd) ^ 2
    else 0
  have hpt : ∀ ω, (goodCountEvent Nd K₀).indicator (fun ω' ↦ avoidHitTerm s d n (p : ℝ) h
      (fun i ↦ Z i ω') (fun e ↦ W e ω') (fun e ↦ ρ e ω') ℓ ^ 2) ω ≤
      ∑ e ∈ avoidingTuples s d n ℓ,
        (if ρ e ω then A_fn (fun e' ↦ ρ e' ω) else 0) *
          (h (fun i ↦ Z (e i) ω) (W e ω)) ^ 2 := fun ω ↦ by
    by_cases hω : ω ∈ goodCountEvent Nd K₀
    · rw [indicator_of_mem hω]
      change ((N₁ / (N * Nd) - H₁ ω / (K ω * K₀ ω)) * S₀ ω) ^ 2 ≤ _
      obtain ⟨hK₀_lo, hK₀_hi⟩ := mem_goodCountEvent_iff.mp hω
      have hK_eq : K ω = K₀ ω + H₁ ω := by
        dsimp only [K, K₀, H₁]; exact_mod_cast realizedCount_eq_avoid_add_hit (fun e ↦ ρ e ω) ℓ
      have hrat := abs_rational_diff_le hNd_pos hK₀_lo (by positivity : 0 ≤ N₁)
        (Nat.cast_nonneg (realizedHitCount (fun e ↦ ρ e ω) ℓ))
      have hN_eq' : Nd + N₁ = N := hN_eq.symm
      have hK_eq' : K₀ ω + H₁ ω = K ω := hK_eq.symm
      rw [hN_eq', hK_eq'] at hrat
      have hdiff_sq : (N₁ / (N * Nd) - H₁ ω / (K ω * K₀ ω)) ^ 2 ≤
          32 * (H₁ ω - N₁) ^ 2 / Nd ^ 4 + 72 * N₁ ^ 2 * (K₀ ω - Nd) ^ 2 / Nd ^ 6 := by
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hrat 2; rw [sq_abs] at hsq
        have h2ab : (4 * |H₁ ω - N₁| / Nd ^ 2 + 6 * N₁ * |K₀ ω - Nd| / Nd ^ 3) ^ 2 ≤
            2 * (4 * |H₁ ω - N₁| / Nd ^ 2) ^ 2 + 2 * (6 * N₁ * |K₀ ω - Nd| / Nd ^ 3) ^ 2 := by
          nlinarith [sq_nonneg (4 * |H₁ ω - N₁| / Nd ^ 2 - 6 * N₁ * |K₀ ω - Nd| / Nd ^ 3)]
        dsimp only [H₁] at *; rw [mul_comm N Nd, mul_comm (K ω) (K₀ ω)]
        refine hsq.trans (h2ab.trans_eq ?_)
        simp only [div_pow, mul_pow, sq_abs]; dsimp only [Nd]; ring
      have hcs := sq_sum_avoid_le h (fun i ↦ Z i ω) (fun e ↦ W e ω) (fun e ↦ ρ e ω) ℓ
      have hS₀_sq : (S₀ ω) ^ 2 ≤
          2 * Nd * ∑ e ∈ avoidingTuples s d n ℓ,
            if ρ e ω then (h (fun i ↦ Z (e i) ω) (W e ω)) ^ 2 else 0 :=
        hcs.trans (mul_le_mul_of_nonneg_right hK₀_hi
          (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity))
      have hA_eq : A_fn (fun e' ↦ ρ e' ω) = 64 / Nd ^ 3 * (H₁ ω - N₁) ^ 2 +
          144 * N₁ ^ 2 / Nd ^ 5 * (K₀ ω - Nd) ^ 2 := ite_eq_left ⟨hK₀_lo, hK₀_hi⟩
      have hcomb : (N₁ / (N * Nd) - H₁ ω / (K ω * K₀ ω)) ^ 2 * (2 * Nd) ≤
          A_fn (fun e' ↦ ρ e' ω) := by
        rw [hA_eq]
        exact (mul_le_mul_of_nonneg_right hdiff_sq (by linarith)).trans_eq
          (by field_simp [hNd_pos.ne']; ring)
      calc ((N₁ / (N * Nd) - H₁ ω / (K ω * K₀ ω)) * S₀ ω) ^ 2
          = (N₁ / (N * Nd) - H₁ ω / (K ω * K₀ ω)) ^ 2 * (S₀ ω) ^ 2 := by ring
        _ ≤ (N₁ / (N * Nd) - H₁ ω / (K ω * K₀ ω)) ^ 2 * (2 * Nd * ∑ e ∈ avoidingTuples s d n ℓ,
              if ρ e ω then (h (fun i ↦ Z (e i) ω) (W e ω)) ^ 2 else 0) :=
            mul_le_mul_of_nonneg_left hS₀_sq (sq_nonneg _)
        _ ≤ A_fn (fun e' ↦ ρ e' ω) * ∑ e ∈ avoidingTuples s d n ℓ,
              if ρ e ω then (h (fun i ↦ Z (e i) ω) (W e ω)) ^ 2 else 0 := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hcomb
              (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
        _ = ∑ e ∈ avoidingTuples s d n ℓ, (if ρ e ω then A_fn (fun e' ↦ ρ e' ω) else 0) *
              (h (fun i ↦ Z (e i) ω) (W e ω)) ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ ↦ by cases ρ e ω <;> simp
    · rw [indicator_of_notMem hω]
      exact Finset.sum_nonneg fun e _ ↦
        mul_nonneg (by dsimp only [A_fn]; split_ifs <;> positivity) (sq_nonneg _)
  have hG_null : NullMeasurableSet (goodCountEvent Nd K₀) P :=
    nullMeasurableSet_goodCountEvent_avoid hD Nd ℓ
  have hLHS_int : Integrable (fun ω ↦ (goodCountEvent Nd K₀).indicator (fun ω' ↦
      avoidHitTerm s d n (p : ℝ) h (fun i ↦ Z i ω') (fun e ↦ W e ω')
        (fun e ↦ ρ e ω') ℓ ^ 2) ω) P :=
    (memLp_two_avoidHitTerm hD hp hsd hh2 ℓ).integrable_sq.indicator₀ hG_null
  have hw_int : ∀ e ∈ avoidingTuples s d n ℓ, Integrable (fun ω ↦
      (if ρ e ω then A_fn (fun e' ↦ ρ e' ω) else 0) *
        (h (fun i ↦ Z (e i) ω) (W e ω)) ^ 2) P := fun e _ ↦
    (integral_fun_rho_mul_kernel_sq hD hh2 (fun r ↦ if r e then A_fn r else 0) e).1
  have hH₁_law := hasLaw_countOn hD (hittingTuples s d n ℓ)
  have hH₁_real := hasLaw_natCast_binomial_of_hasLaw hH₁_law
  have hH₁_var : ∫ ω, (H₁ ω - N₁) ^ 2 ∂P ≤ N₁ := by
    have hmean : ∫ ω, H₁ ω ∂P = N₁ := by
      simpa only [countOn_hit, H₁, N₁] using integral_of_hasLaw_binomial hH₁_real
    have hH₁_aem : AEMeasurable H₁ P := by
      simpa only [countOn_hit, H₁] using hH₁_real.aemeasurable
    have heq : ∫ ω, (H₁ ω - N₁) ^ 2 ∂P = Var[H₁; P] := by
      rw [← hmean, ← variance_eq_integral hH₁_aem]
    have hvar : Var[H₁; P] = (p : ℝ) * (1 - (p : ℝ)) * ((hittingTuples s d n ℓ).card : ℝ) := by
      simpa only [countOn_hit] using TauCeti.Probability.variance_of_hasLaw_binomial hH₁_real
    rw [heq, hvar]; dsimp only [N₁]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right p.2.1 (sub_le_self 1 p.2.1)) (Nat.cast_nonneg _)
  have hM2_nn : 0 ≤ M2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hρ_aem : AEMeasurable (fun ω e' ↦ ρ e' ω) P :=
    AEMeasurable.of_eval fun e' ↦ (hD.hasLaw_ρ e').aemeasurable
  have hsum_hit : ∀ ω,
      ∑ x : hittingTuples s d n ℓ, (if ρ x.1 ω then (1 : ℝ) else 0) = H₁ ω := fun ω ↦ by
    dsimp only [H₁]; rw [← countOn_hit, countOn_eq_sum]
    exact Finset.sum_coe_sort (hittingTuples s d n ℓ) fun e' ↦ if ρ e' ω then (1 : ℝ) else 0
  have hterm_le : ∀ e ∈ avoidingTuples s d n ℓ,
      ∫ ω, (if ρ e ω then A_fn (fun e' ↦ ρ e' ω) else 0) *
          (h (fun i ↦ Z (e i) ω) (W e ω)) ^ 2 ∂P ≤
        ((p : ℝ) * (64 * N₁ / Nd ^ 3 + 432 * N₁ ^ 2 / Nd ^ 4)) * M2 := fun e he ↦ by
    have hsplit := (integral_fun_rho_mul_kernel_sq hD hh2
      (fun r ↦ if r e then A_fn r else 0) e).2
    let f₁ : ((Fin s ↪o Fin n) → Bool) → ℝ :=
      fun r ↦ if r e then (64 / Nd ^ 3) * ((realizedHitCount r ℓ : ℝ) - N₁) ^ 2 else 0
    let f₂ : ((Fin s ↪o Fin n) → Bool) → ℝ := fun r ↦
      if r e then (144 * N₁ ^ 2 / Nd ^ 5) * ((realizedAvoidCount r ℓ : ℝ) - Nd) ^ 2 else 0
    have hpt_r : ∀ ω, (if ρ e ω then A_fn (fun e' ↦ ρ e' ω) else 0) ≤
        f₁ (fun e' ↦ ρ e' ω) + f₂ (fun e' ↦ ρ e' ω) := fun ω ↦ by
      dsimp only [f₁, f₂, A_fn]
      by_cases hre : ρ e ω = true
      · simp only [hre, ↓reduceIte]; split_ifs
        · exact le_rfl
        · positivity
      · simp [hre]
    have h1_int : Integrable (fun ω ↦ f₁ (fun e' ↦ ρ e' ω)) P := integrable_comp_finite hρ_aem f₁
    have h2_int : Integrable (fun ω ↦ f₂ (fun e' ↦ ρ e' ω)) P := integrable_comp_finite hρ_aem f₂
    have hint_f : Integrable (fun ω ↦ if ρ e ω then A_fn (fun e' ↦ ρ e' ω) else 0) P :=
      integrable_comp_finite hρ_aem fun r ↦ if r e then A_fn r else 0
    have hpart1 : ∫ ω, f₁ (fun e' ↦ ρ e' ω) ∂P ≤ (p : ℝ) * (64 * N₁ / Nd ^ 3) := by
      let φh : (hittingTuples s d n ℓ → Bool) → ℝ := fun f ↦
        ((∑ x : hittingTuples s d n ℓ, if f x then (1 : ℝ) else 0) - N₁) ^ 2
      let φa : (avoidingTuples s d n ℓ → Bool) → ℝ :=
        fun f ↦ if f ⟨e, he⟩ then 64 / Nd ^ 3 else 0
      have hfactor : (fun ω ↦ f₁ (fun e' ↦ ρ e' ω)) =
          fun ω ↦ φh (fun x ↦ ρ x.1 ω) * φa (fun x ↦ ρ x.1 ω) := funext fun ω ↦ by
        dsimp only [f₁, φh, φa, H₁]; rw [hsum_hit ω]
        by_cases hre : ρ e ω = true
        · simp [hre]; ring
        · simp [hre]
      have hp_avoid : ∫ ω, φa (fun x ↦ ρ x.1 ω) ∂P = (p : ℝ) * (64 / Nd ^ 3) := by
        have h1 : (fun ω ↦ φa (fun x ↦ ρ x.1 ω)) =
            fun ω ↦ (fun b : Bool ↦ if b then 64 / Nd ^ 3 else 0) (ρ e ω) := rfl
        have hf_aes : AEStronglyMeasurable (fun b : Bool ↦ if b then 64 / Nd ^ 3 else 0)
            Ber(true, false, p) := Measurable.of_discrete.aestronglyMeasurable
        rw [h1, integral_comp_hasLaw (hD.hasLaw_ρ e) hf_aes, integral_bernoulliMeasure]
        simp
      have hH₁_int : ∫ ω, φh (fun x ↦ ρ x.1 ω) ∂P = ∫ ω, (H₁ ω - N₁) ^ 2 ∂P :=
        integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only [φh]; rw [hsum_hit ω])
      rw [hfactor, integral_hit_avoid_mul hD ℓ φh φa, hp_avoid, hH₁_int]
      exact (mul_le_mul_of_nonneg_right hH₁_var (by positivity)).trans_eq (by ring)
    have hpart2 : ∫ ω, f₂ (fun e' ↦ ρ e' ω) ∂P ≤ (p : ℝ) * (432 * N₁ ^ 2 / Nd ^ 4) := by
      let G₀ : ℕ → ℝ := fun k ↦ (144 * N₁ ^ 2 / Nd ^ 5) * ((k : ℝ) - Nd) ^ 2
      have heq_G : (fun ω ↦ f₂ (fun e' ↦ ρ e' ω)) = fun ω ↦
          if ρ e ω then G₀ (countOn (avoidingTuples s d n ℓ) (fun e' ↦ ρ e' ω)) else 0 :=
        funext fun ω ↦ by dsimp only [f₂, G₀]; rw [countOn_avoid]
      rw [heq_G, integral_ite_rho_mul_countOn hD he G₀]
      have hB_law := hasLaw_countOn_avoid_erase hD he
      have hB_real := hasLaw_natCast_binomial_of_hasLaw hB_law
      have hm1 : 1 ≤ (n - d).choose s := Nat.choose_pos (by omega)
      let m := (n - d).choose s; let μB := (p : ℝ) * ((m - 1 : ℕ) : ℝ)
      have hB_mem := memLp_natCast_binomial_of_hasLaw hB_law
      have hB_sub : Integrable (fun ω ↦
          ((countOn ((avoidingTuples s d n ℓ).erase e) (fun e' ↦ ρ e' ω) : ℝ) - μB) ^ 2) P :=
        (hB_mem.sub (memLp_const _)).integrable_sq
      have hVarB : ∫ ω, ((countOn ((avoidingTuples s d n ℓ).erase e) (fun e' ↦ ρ e' ω) : ℝ) -
          μB) ^ 2 ∂P = (p : ℝ) * (1 - (p : ℝ)) * ((m - 1 : ℕ) : ℝ) := by
        dsimp only [μB, m]
        rw [← integral_of_hasLaw_binomial hB_real, ← variance_eq_integral hB_real.aemeasurable,
          TauCeti.Probability.variance_of_hasLaw_binomial hB_real]
      have hK_sub_int : Integrable (fun ω ↦ (((1 + countOn ((avoidingTuples s d n ℓ).erase e)
          (fun e' ↦ ρ e' ω) : ℕ) : ℝ) - Nd) ^ 2) P :=
        ((memLp_congr_ae (Eventually.of_forall fun ω ↦ by
            dsimp only [Pi.add_apply, Pi.sub_apply]; push_cast; ring)).mp
          ((memLp_const (1 : ℝ)).add hB_mem |>.sub (memLp_const Nd))).integrable_sq
      have hK_sub_le : ∫ ω, (((1 + countOn ((avoidingTuples s d n ℓ).erase e)
          (fun e' ↦ ρ e' ω) : ℕ) : ℝ) - Nd) ^ 2 ∂P ≤ 3 * Nd := by
        calc ∫ ω, (((1 + countOn ((avoidingTuples s d n ℓ).erase e)
              (fun e' ↦ ρ e' ω) : ℕ) : ℝ) - Nd) ^ 2 ∂P
            ≤ ∫ ω, (2 * ((countOn ((avoidingTuples s d n ℓ).erase e)
                (fun e' ↦ ρ e' ω) : ℝ) - μB) ^ 2 + 2 * (1 - (p : ℝ)) ^ 2) ∂P :=
              integral_mono hK_sub_int ((hB_sub.const_mul 2).add (integrable_const _)) fun ω ↦ by
                have hμB_eq : Nd = μB + (p : ℝ) := by
                  dsimp only [Nd, μB, m]; rw [Nat.cast_sub hm1, Nat.cast_one]; ring
                push_cast; rw [hμB_eq]
                nlinarith [sq_nonneg (((countOn ((avoidingTuples s d n ℓ).erase e)
                  (fun e' ↦ ρ e' ω) : ℝ) - μB) - (1 - (p : ℝ)))]
          _ = 2 * ((p : ℝ) * (1 - (p : ℝ)) * ((m - 1 : ℕ) : ℝ)) + 2 * (1 - (p : ℝ)) ^ 2 := by
              rw [integral_add (hB_sub.const_mul 2) (integrable_const _), integral_const_mul,
                integral_const, smul_eq_mul, probReal_univ, one_mul, hVarB]
          _ ≤ 3 * Nd := by
              have h1m : (p : ℝ) * (1 - (p : ℝ)) * ((m - 1 : ℕ) : ℝ) ≤ Nd := by
                dsimp only [Nd, m]
                have hmn : (((n - d).choose s - 1 : ℕ) : ℝ) ≤ ((n - d).choose s : ℝ) := by
                  exact_mod_cast Nat.sub_le _ 1
                have hp1 : (p : ℝ) * (1 - (p : ℝ)) ≤ (p : ℝ) := by nlinarith [p.2.1, p.2.2]
                exact (mul_le_mul_of_nonneg_left hmn
                    (mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2))).trans
                  (mul_le_mul_of_nonneg_right hp1 (Nat.cast_nonneg _))
              have h2p : (1 - (p : ℝ)) ^ 2 ≤ 1 := by nlinarith [p.2.1, p.2.2]
              dsimp only [Nd] at hNd4 ⊢; linarith
      have hG_int_le : ∫ ω, G₀ (1 + countOn ((avoidingTuples s d n ℓ).erase e)
          (fun e' ↦ ρ e' ω)) ∂P ≤ 432 * N₁ ^ 2 / Nd ^ 4 := by
        have hpull : (fun ω ↦ G₀ (1 + countOn ((avoidingTuples s d n ℓ).erase e)
            (fun e' ↦ ρ e' ω))) = fun ω ↦ (144 * N₁ ^ 2 / Nd ^ 5) *
              (((1 + countOn ((avoidingTuples s d n ℓ).erase e)
                (fun e' ↦ ρ e' ω) : ℕ) : ℝ) - Nd) ^ 2 := rfl
        rw [hpull, integral_const_mul]
        calc (144 * N₁ ^ 2 / Nd ^ 5) * ∫ ω, (((1 + countOn ((avoidingTuples s d n ℓ).erase e)
              (fun e' ↦ ρ e' ω) : ℕ) : ℝ) - Nd) ^ 2 ∂P
            ≤ (144 * N₁ ^ 2 / Nd ^ 5) * (3 * Nd) :=
              mul_le_mul_of_nonneg_left hK_sub_le (by positivity)
          _ = 432 * N₁ ^ 2 / Nd ^ 4 := by field_simp [hNd_pos.ne']; ring
      exact mul_le_mul_of_nonneg_left hG_int_le p.2.1
    have hA_int_le : ∫ ω, (if ρ e ω then A_fn (fun e' ↦ ρ e' ω) else 0) ∂P ≤
        (p : ℝ) * (64 * N₁ / Nd ^ 3 + 432 * N₁ ^ 2 / Nd ^ 4) := by
      calc ∫ ω, (if ρ e ω then A_fn (fun e' ↦ ρ e' ω) else 0) ∂P
          ≤ ∫ ω, (f₁ (fun e' ↦ ρ e' ω) + f₂ (fun e' ↦ ρ e' ω)) ∂P :=
            integral_mono hint_f (h1_int.add h2_int) hpt_r
        _ = (∫ ω, f₁ (fun e' ↦ ρ e' ω) ∂P) + ∫ ω, f₂ (fun e' ↦ ρ e' ω) ∂P :=
            integral_add h1_int h2_int
        _ ≤ (p : ℝ) * (64 * N₁ / Nd ^ 3) + (p : ℝ) * (432 * N₁ ^ 2 / Nd ^ 4) :=
            add_le_add hpart1 hpart2
        _ = (p : ℝ) * (64 * N₁ / Nd ^ 3 + 432 * N₁ ^ 2 / Nd ^ 4) := by ring
    rw [hsplit]
    exact (mul_le_mul_of_nonneg_left hA_int_le hM2_nn).trans_eq (mul_comm _ _)
  calc ∫ ω, (goodCountEvent Nd K₀).indicator (fun ω' ↦ avoidHitTerm s d n (p : ℝ) h
        (fun i ↦ Z i ω') (fun e ↦ W e ω') (fun e ↦ ρ e ω') ℓ ^ 2) ω ∂P
      ≤ ∫ ω, ∑ e ∈ avoidingTuples s d n ℓ, (if ρ e ω then A_fn (fun e' ↦ ρ e' ω) else 0) *
          (h (fun i ↦ Z (e i) ω) (W e ω)) ^ 2 ∂P :=
        integral_mono hLHS_int (integrable_finset_sum_fun (avoidingTuples s d n ℓ) hw_int) hpt
    _ = ∑ e ∈ avoidingTuples s d n ℓ, ∫ ω, (if ρ e ω then A_fn (fun e' ↦ ρ e' ω) else 0) *
          (h (fun i ↦ Z (e i) ω) (W e ω)) ^ 2 ∂P :=
        integral_finset_sum_fun (avoidingTuples s d n ℓ) hw_int
    _ ≤ ∑ _ ∈ avoidingTuples s d n ℓ,
          ((p : ℝ) * (64 * N₁ / Nd ^ 3 + 432 * N₁ ^ 2 / Nd ^ 4)) * M2 :=
        Finset.sum_le_sum hterm_le
    _ = 64 * (N₁ / Nd ^ 2) * M2 + 432 * (N₁ ^ 2 / Nd ^ 3) * M2 := by
        rw [Finset.sum_const, card_avoidingTuples, nsmul_eq_mul]
        dsimp only [Nd]; field_simp [hNd_pos.ne']

private lemma integral_avoid_term_compl_le {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {μ : Measure α} {ν : Measure β}
    {s d n : ℕ} {p : unitInterval} {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    {ρ : (Fin s ↪o Fin n) → Ω → Bool} (hD : IsGenUStatDesign P μ ν s n p Z W ρ)
    (hsd : s + d ≤ n) (hNd4 : 4 ≤ (p : ℝ) * ((n - d).choose s : ℝ)) {h : (Fin s → α) → β → ℝ}
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    (ℓ : Fin d ↪o Fin n) :
    let Nd : ℝ := (p : ℝ) * ((n - d).choose s : ℝ)
    let M2 : ℝ := ∫ q : (Fin s → α) × β, (h q.1 q.2) ^ 2
        ∂((Measure.pi fun _ : Fin s ↦ μ).prod ν)
    ∫ ω, (goodCountEvent Nd fun ω' ↦ (realizedAvoidCount (fun e ↦ ρ e ω') ℓ : ℝ))ᶜ.indicator
        (fun ω' ↦ avoidHitTerm s d n (p : ℝ) h (fun i ↦ Z i ω') (fun e ↦ W e ω')
          (fun e ↦ ρ e ω') ℓ ^ 2) ω ∂P ≤
      264 * M2 * Real.exp (-Nd / 64) := by
  classical
  intro Nd M2
  have := hD.prob_P; have := hD.prob_μ; have := hD.prob_ν
  let N : ℝ := (p : ℝ) * (n.choose s : ℝ)
  let N₁ : ℝ := (p : ℝ) * ((hittingTuples s d n ℓ).card : ℝ)
  have hp : 0 < (p : ℝ) := pos_of_four_le_mul_choose hNd4
  have hNd_pos : 0 < Nd := by linarith
  have hN_eq : N = Nd + N₁ := mul_choose_eq_avoid_add_hit (p : ℝ) ℓ
  have hN_pos : 0 < N := by linarith [show 0 ≤ N₁ by positivity]
  let K : Ω → ℝ := fun ω ↦ (realizedCount (fun e ↦ ρ e ω) : ℝ)
  let K₀ : Ω → ℝ := fun ω ↦ (realizedAvoidCount (fun e ↦ ρ e ω) ℓ : ℝ)
  let H₁ : Ω → ℝ := fun ω ↦ (realizedHitCount (fun e ↦ ρ e ω) ℓ : ℝ)
  let S₀ : Ω → ℝ := fun ω ↦ ∑ e ∈ avoidingTuples s d n ℓ,
    if ρ e ω then h (fun i ↦ Z (e i) ω) (W e ω) else 0
  let B_fn : ((Fin s ↪o Fin n) → Bool) → ℝ := fun r ↦
    if (realizedAvoidCount r ℓ : ℝ) < Nd / 2 ∨ 2 * Nd < (realizedAvoidCount r ℓ : ℝ) then
      2 * ((realizedAvoidCount r ℓ : ℝ) / Nd ^ 2 + 1)
    else 0
  have hpt : ∀ ω, (goodCountEvent Nd K₀)ᶜ.indicator (fun ω' ↦ avoidHitTerm s d n (p : ℝ) h
      (fun i ↦ Z i ω') (fun e ↦ W e ω') (fun e ↦ ρ e ω') ℓ ^ 2) ω ≤
      ∑ e ∈ avoidingTuples s d n ℓ,
        (if ρ e ω then B_fn (fun e' ↦ ρ e' ω) else 0) *
          (h (fun i ↦ Z (e i) ω) (W e ω)) ^ 2 := fun ω ↦ by
    by_cases hω : ω ∈ (goodCountEvent Nd K₀)ᶜ
    · rw [indicator_of_mem hω]
      change ((N₁ / (N * Nd) - H₁ ω / (K ω * K₀ ω)) * S₀ ω) ^ 2 ≤ _
      by_cases hK₀0 : realizedAvoidCount (fun e ↦ ρ e ω) ℓ = 0
      · have hcs := sq_sum_avoid_le h (fun i ↦ Z i ω) (fun e ↦ W e ω) (fun e ↦ ρ e ω) ℓ
        rw [hK₀0, Nat.cast_zero, zero_mul] at hcs
        have hS0 : (S₀ ω) ^ 2 = 0 := le_antisymm hcs (sq_nonneg _)
        rw [mul_pow, hS0, mul_zero]
        exact Finset.sum_nonneg fun e _ ↦
          mul_nonneg (by dsimp only [B_fn]; split_ifs <;> positivity) (sq_nonneg _)
      · have hK₀1 : 1 ≤ K₀ ω := by dsimp only [K₀]; exact_mod_cast Nat.pos_of_ne_zero hK₀0
        have hK₀_pos : 0 < K₀ ω := by linarith
        have hK_eq : K ω = K₀ ω + H₁ ω := by
          dsimp only [K, K₀, H₁]; exact_mod_cast realizedCount_eq_avoid_add_hit (fun e ↦ ρ e ω) ℓ
        have hK_pos : 0 < K ω := by rw [hK_eq]; linarith [show 0 ≤ H₁ ω by positivity]
        have h1 : N₁ / (N * Nd) ≤ 1 / Nd := by
          have : N₁ ≤ N := by linarith
          exact (div_le_div_of_nonneg_right this (mul_pos hN_pos hNd_pos).le).trans_eq
            (by field_simp [hN_pos.ne', hNd_pos.ne'])
        have h2 : H₁ ω / (K ω * K₀ ω) ≤ 1 / K₀ ω := by
          have : H₁ ω ≤ K ω := by linarith [hK_eq]
          exact (div_le_div_of_nonneg_right this (mul_pos hK_pos hK₀_pos).le).trans_eq
            (by field_simp [hK_pos.ne', hK₀_pos.ne'])
        have hdiff_abs : |N₁ / (N * Nd) - H₁ ω / (K ω * K₀ ω)| ≤ 1 / Nd + 1 / K₀ ω := by
          have : 0 ≤ N₁ / (N * Nd) := by positivity
          have : 0 ≤ H₁ ω / (K ω * K₀ ω) := by positivity
          rw [abs_le]; constructor <;> linarith
        have hdiff_sq : (N₁ / (N * Nd) - H₁ ω / (K ω * K₀ ω)) ^ 2 ≤
            2 / Nd ^ 2 + 2 / (K₀ ω) ^ 2 := by
          have hsq := pow_le_pow_left₀ (abs_nonneg _) hdiff_abs 2; rw [sq_abs] at hsq
          refine hsq.trans ((by nlinarith [sq_nonneg (1 / Nd - 1 / K₀ ω)] :
            (1 / Nd + 1 / K₀ ω) ^ 2 ≤ 2 * (1 / Nd) ^ 2 + 2 * (1 / K₀ ω) ^ 2).trans_eq (by ring))
        have hcs := sq_sum_avoid_le h (fun i ↦ Z i ω) (fun e ↦ W e ω) (fun e ↦ ρ e ω) ℓ
        have hB_mem : K₀ ω < Nd / 2 ∨ 2 * Nd < K₀ ω := by
          rw [mem_compl_iff, mem_goodCountEvent_iff, not_and_or, not_le, not_le] at hω
          exact hω
        have hcoef : (N₁ / (N * Nd) - H₁ ω / (K ω * K₀ ω)) ^ 2 * K₀ ω ≤
            B_fn (fun e' ↦ ρ e' ω) := by
          have hK₀_inv : 1 / K₀ ω ≤ 1 := by rw [one_div]; exact inv_le_one_of_one_le₀ hK₀1
          have hmul := mul_le_mul_of_nonneg_right hdiff_sq hK₀_pos.le
          have hsimp : (2 / Nd ^ 2 + 2 / (K₀ ω) ^ 2) * K₀ ω =
              2 * (K₀ ω / Nd ^ 2 + 1 / K₀ ω) := by
            field_simp [hNd_pos.ne', hK₀_pos.ne']
          rw [hsimp] at hmul
          have hB_eq : B_fn (fun e' ↦ ρ e' ω) = 2 * (K₀ ω / Nd ^ 2 + 1) := ite_eq_left hB_mem
          linarith
        calc ((N₁ / (N * Nd) - H₁ ω / (K ω * K₀ ω)) * S₀ ω) ^ 2
            = (N₁ / (N * Nd) - H₁ ω / (K ω * K₀ ω)) ^ 2 * (S₀ ω) ^ 2 := by ring
          _ ≤ (N₁ / (N * Nd) - H₁ ω / (K ω * K₀ ω)) ^ 2 * (K₀ ω *
                ∑ e ∈ avoidingTuples s d n ℓ,
                  if ρ e ω then (h (fun i ↦ Z (e i) ω) (W e ω)) ^ 2 else 0) :=
              mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
          _ ≤ B_fn (fun e' ↦ ρ e' ω) * ∑ e ∈ avoidingTuples s d n ℓ,
                if ρ e ω then (h (fun i ↦ Z (e i) ω) (W e ω)) ^ 2 else 0 := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right hcoef
                (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
          _ = ∑ e ∈ avoidingTuples s d n ℓ, (if ρ e ω then B_fn (fun e' ↦ ρ e' ω) else 0) *
                (h (fun i ↦ Z (e i) ω) (W e ω)) ^ 2 := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ ↦ by cases ρ e ω <;> simp
    · rw [indicator_of_notMem hω]
      exact Finset.sum_nonneg fun e _ ↦
        mul_nonneg (by dsimp only [B_fn]; split_ifs <;> positivity) (sq_nonneg _)
  have hGc_null : NullMeasurableSet (goodCountEvent Nd K₀)ᶜ P :=
    (nullMeasurableSet_goodCountEvent_avoid hD Nd ℓ).compl
  have hLHS_int : Integrable (fun ω ↦ (goodCountEvent Nd K₀)ᶜ.indicator (fun ω' ↦
      avoidHitTerm s d n (p : ℝ) h (fun i ↦ Z i ω') (fun e ↦ W e ω')
        (fun e ↦ ρ e ω') ℓ ^ 2) ω) P :=
    (memLp_two_avoidHitTerm hD hp hsd hh2 ℓ).integrable_sq.indicator₀ hGc_null
  have hw_int : ∀ e ∈ avoidingTuples s d n ℓ, Integrable (fun ω ↦
      (if ρ e ω then B_fn (fun e' ↦ ρ e' ω) else 0) *
        (h (fun i ↦ Z (e i) ω) (W e ω)) ^ 2) P := fun e _ ↦
    (integral_fun_rho_mul_kernel_sq hD hh2 (fun r ↦ if r e then B_fn r else 0) e).1
  have hM2_nn : 0 ≤ M2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hterm_le : ∀ e ∈ avoidingTuples s d n ℓ,
      ∫ ω, (if ρ e ω then B_fn (fun e' ↦ ρ e' ω) else 0) *
          (h (fun i ↦ Z (e i) ω) (W e ω)) ^ 2 ∂P ≤
        ((p : ℝ) * ((8 / Nd + 4) * Real.exp (-Nd / 32))) * M2 := fun e he ↦ by
    have hsplit := (integral_fun_rho_mul_kernel_sq hD hh2
      (fun r ↦ if r e then B_fn r else 0) e).2
    let G₀ : ℕ → ℝ := fun k ↦
      if (k : ℝ) < Nd / 2 ∨ 2 * Nd < (k : ℝ) then 2 * ((k : ℝ) / Nd ^ 2 + 1) else 0
    have heq_G : (fun ω ↦ if ρ e ω then B_fn (fun e' ↦ ρ e' ω) else 0) =
        fun ω ↦ if ρ e ω then G₀ (countOn (avoidingTuples s d n ℓ) (fun e' ↦ ρ e' ω))
          else 0 := funext fun ω ↦ by dsimp only [B_fn, G₀]; rw [countOn_avoid]
    have hcond : ∫ ω, (if ρ e ω then B_fn (fun e' ↦ ρ e' ω) else 0) ∂P =
        (p : ℝ) * ∫ ω, G₀ (1 + countOn ((avoidingTuples s d n ℓ).erase e)
          (fun e' ↦ ρ e' ω)) ∂P := by
      rw [heq_G]; exact integral_ite_rho_mul_countOn hD he G₀
    have hB_law := hasLaw_countOn_avoid_erase hD he
    let K_e : Ω → ℝ := fun ω ↦
      ((1 + countOn ((avoidingTuples s d n ℓ).erase e) (fun e' ↦ ρ e' ω) : ℕ) : ℝ)
    let Ge : Set Ω := goodCountEvent Nd K_e
    have hGe_eq : Geᶜ = (fun ω ↦
        countOn ((avoidingTuples s d n ℓ).erase e) (fun e' ↦ ρ e' ω)) ⁻¹'
        {k : ℕ | Nd / 2 ≤ ((1 + k : ℕ) : ℝ) ∧ ((1 + k : ℕ) : ℝ) ≤ 2 * Nd}ᶜ := by
      ext ω; simp [Ge, K_e, mem_goodCountEvent_iff]
    have hGe_null : NullMeasurableSet Geᶜ P :=
      hGe_eq ▸ nullMeasurableSet_preimage_discrete hB_law.aemeasurable _
    have hG₀_eq : (fun ω ↦ G₀ (1 + countOn ((avoidingTuples s d n ℓ).erase e)
        (fun e' ↦ ρ e' ω))) =
        fun ω ↦ (2 / Nd ^ 2) * (K_e ω * Geᶜ.indicator 1 ω) + 2 * Geᶜ.indicator 1 ω := by
      ext ω; dsimp only [G₀]
      by_cases hmem : ω ∈ Ge
      · have hnot : ¬(K_e ω < Nd / 2 ∨ 2 * Nd < K_e ω) := by
          have := mem_goodCountEvent_iff.mp hmem; push Not; exact this
        rw [ite_eq_right hnot, indicator_of_notMem (Set.notMem_compl_iff.mpr hmem)]; ring
      · have hor : K_e ω < Nd / 2 ∨ 2 * Nd < K_e ω := by
          by_contra hcon; push Not at hcon; exact hmem (mem_goodCountEvent_iff.mpr hcon)
        rw [ite_eq_left hor, indicator_of_mem (mem_compl hmem)]
        dsimp only [Pi.one_apply]; ring
    have hK_mem : MemLp K_e 2 P := (memLp_congr_ae (Eventually.of_forall fun ω ↦ by
      dsimp only [Pi.add_apply]; dsimp only [K_e]; push_cast; ring)).mp
        ((memLp_const (1 : ℝ)).add (memLp_natCast_binomial_of_hasLaw hB_law))
    have hind_int : Integrable (Geᶜ.indicator (1 : Ω → ℝ)) P :=
      (integrable_const (1 : ℝ)).indicator₀ hGe_null
    have hind_mem : MemLp (Geᶜ.indicator (1 : Ω → ℝ)) 2 P :=
      (memLp_const (1 : ℝ)).indicator hGe_null
    have hK_ind_int : Integrable (fun ω ↦ K_e ω * Geᶜ.indicator 1 ω) P :=
      hK_mem.integrable_mul hind_mem
    have hμe : ((n - d).choose s : ℝ) * (p : ℝ) = Nd := mul_comm _ _
    have hK_tail := hμe ▸ integral_mul_indicator_compl_goodCountEvent_le hB_law
      (hNd4.trans_eq hμe.symm)
    have hG_tail := hμe ▸ measureReal_compl_goodCountEvent_le hB_law
      (hNd4.trans_eq hμe.symm)
    have h16_32 : Real.exp (-Nd / 16) ≤ Real.exp (-Nd / 32) :=
      Real.exp_le_exp.mpr (by linarith)
    have hint_G₀ : ∫ ω, G₀ (1 + countOn ((avoidingTuples s d n ℓ).erase e)
          (fun e' ↦ ρ e' ω)) ∂P ≤
        (8 / Nd + 4) * Real.exp (-Nd / 32) := by
      rw [hG₀_eq, integral_add (hK_ind_int.const_mul _) (hind_int.const_mul _),
        integral_const_mul, integral_const_mul,
        show ∫ ω, Geᶜ.indicator (1 : Ω → ℝ) ω ∂P = P.real Geᶜ from by
          rw [show Geᶜ.indicator (1 : Ω → ℝ) = Geᶜ.indicator (fun _ ↦ 1) from rfl,
            integral_indicator₀ hGe_null, setIntegral_const, smul_eq_mul, mul_one]]
      calc (2 / Nd ^ 2) * ∫ ω, K_e ω * Geᶜ.indicator 1 ω ∂P + 2 * P.real Geᶜ
          ≤ (2 / Nd ^ 2) * (4 * Nd * Real.exp (-Nd / 32)) +
              2 * (2 * Real.exp (-Nd / 16)) := by gcongr
        _ ≤ (2 / Nd ^ 2) * (4 * Nd * Real.exp (-Nd / 32)) +
              2 * (2 * Real.exp (-Nd / 32)) := by gcongr
        _ = (8 / Nd + 4) * Real.exp (-Nd / 32) := by field_simp [hNd_pos.ne']; ring
    rw [hsplit, hcond]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_G₀ p.2.1) hM2_nn).trans_eq
      (mul_comm _ _)
  have hNd_exp : Nd * Real.exp (-Nd / 64) ≤ 64 := by
    have h64 := Real.add_one_le_exp (Nd / 64)
    rw [show -Nd / 64 = -(Nd / 64) from by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)]
    linarith
  have hcomb_exp : (8 + 4 * Nd) * Real.exp (-Nd / 32) ≤ 264 * Real.exp (-Nd / 64) := by
    have hexp_sq : Real.exp (-Nd / 32) = Real.exp (-Nd / 64) * Real.exp (-Nd / 64) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_le1 : Real.exp (-Nd / 64) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [hexp_sq]
    calc (8 + 4 * Nd) * (Real.exp (-Nd / 64) * Real.exp (-Nd / 64))
        = (8 * Real.exp (-Nd / 64) + 4 * (Nd * Real.exp (-Nd / 64))) *
            Real.exp (-Nd / 64) := by ring
      _ ≤ (8 * 1 + 4 * 64) * Real.exp (-Nd / 64) := by gcongr
      _ = 264 * Real.exp (-Nd / 64) := by ring
  calc ∫ ω, (goodCountEvent Nd K₀)ᶜ.indicator (fun ω' ↦ avoidHitTerm s d n (p : ℝ) h
        (fun i ↦ Z i ω') (fun e ↦ W e ω') (fun e ↦ ρ e ω') ℓ ^ 2) ω ∂P
      ≤ ∫ ω, ∑ e ∈ avoidingTuples s d n ℓ, (if ρ e ω then B_fn (fun e' ↦ ρ e' ω) else 0) *
          (h (fun i ↦ Z (e i) ω) (W e ω)) ^ 2 ∂P :=
        integral_mono hLHS_int (integrable_finset_sum_fun (avoidingTuples s d n ℓ) hw_int) hpt
    _ = ∑ e ∈ avoidingTuples s d n ℓ, ∫ ω, (if ρ e ω then B_fn (fun e' ↦ ρ e' ω) else 0) *
          (h (fun i ↦ Z (e i) ω) (W e ω)) ^ 2 ∂P :=
        integral_finset_sum_fun (avoidingTuples s d n ℓ) hw_int
    _ ≤ ∑ _ ∈ avoidingTuples s d n ℓ, ((p : ℝ) * ((8 / Nd + 4) * Real.exp (-Nd / 32))) * M2 :=
        Finset.sum_le_sum hterm_le
    _ = ((8 + 4 * Nd) * Real.exp (-Nd / 32)) * M2 := by
        have hm_ne : ((n - d).choose s : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
        rw [Finset.sum_const, card_avoidingTuples, nsmul_eq_mul]
        dsimp only [Nd]; field_simp [hNd_pos.ne', hm_ne]
    _ ≤ (264 * Real.exp (-Nd / 64)) * M2 := mul_le_mul_of_nonneg_right hcomb_exp hM2_nn
    _ = 264 * M2 * Real.exp (-Nd / 64) := by ring

/-- Coupled Horvitz--Thompson remainder $L^2$ error bound (`eq:coupled_R_bound`):
$\mathbb{E}[R_\ell^2] \le 7940 \frac{sd}{n}\frac{M_2}{N} + 528 M_2 \exp(-N_d^\circ / 64)$. -/
theorem integral_incomplHtRem_sq_le {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} {μ : Measure α} {ν : Measure β} {s d n : ℕ}
    {p : unitInterval} {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    {ρ : (Fin s ↪o Fin n) → Ω → Bool} (hD : IsGenUStatDesign P μ ν s n p Z W ρ)
    (hsd : s + d ≤ n) (h2s : 2 * s ≤ n + 1)
    (hNd_half : (n.choose s : ℝ) / 2 ≤ ((n - d).choose s : ℝ))
    (hNd4 : 4 ≤ (p : ℝ) * ((n - d).choose s : ℝ)) {h : (Fin s → α) → β → ℝ}
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    (ℓ : Fin d ↪o Fin n) :
    let N : ℝ := (p : ℝ) * (n.choose s : ℝ)
    let Nd : ℝ := (p : ℝ) * ((n - d).choose s : ℝ)
    let M2 : ℝ := ∫ q : (Fin s → α) × β, (h q.1 q.2) ^ 2
        ∂((Measure.pi fun _ : Fin s ↦ μ).prod ν)
    ∫ ω, (incomplHtRem s d n (p : ℝ) h (fun i ↦ Z i ω) (fun e ↦ W e ω)
      (fun e ↦ ρ e ω) ℓ) ^ 2 ∂P ≤
        7940 * ((s : ℝ) * (d : ℝ) / (n : ℝ)) * (M2 / N) +
          528 * M2 * Real.exp (-Nd / 64) := by
  intro N Nd M2
  have := hD.prob_P; have := hD.prob_μ; have := hD.prob_ν
  have hp : 0 < (p : ℝ) := pos_of_four_le_mul_choose hNd4
  have hNd_pos : 0 < Nd := by linarith
  have hN_half_le_Nd : N / 2 ≤ Nd := by
    dsimp only [N, Nd]; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hNd_half p.2.1
  have hN_pos : 0 < N := mul_pos hp (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  let N₁ : ℝ := (p : ℝ) * ((hittingTuples s d n ℓ).card : ℝ)
  have hN₁_eq : N₁ = N - Nd := by
    have := mul_choose_eq_avoid_add_hit (s := s) (p : ℝ) ℓ; linarith
  have hN₁_le_Nd : N₁ ≤ Nd := by linarith [hN_half_le_Nd, hN₁_eq]
  let T₁ : Ω → ℝ := fun ω ↦
    (if countOn Finset.univ (fun e' ↦ ρ e' ω) = 0 then 0
      else ((realizedCount (fun e ↦ ρ e ω) : ℝ))⁻¹ - N⁻¹) *
      ∑ e ∈ hittingTuples s d n ℓ, if ρ e ω then h (fun i ↦ Z (e i) ω) (W e ω) else 0
  let T₂ : Ω → ℝ := fun ω ↦
    avoidHitTerm s d n (p : ℝ) h (fun i ↦ Z i ω) (fun e ↦ W e ω) (fun e ↦ ρ e ω) ℓ
  have hsplit_pt : ∀ ω, incomplHtRem s d n (p : ℝ) h (fun i ↦ Z i ω) (fun e ↦ W e ω)
      (fun e ↦ ρ e ω) ℓ = T₁ ω + T₂ ω := fun ω ↦ by
    dsimp only [T₁, T₂]; rw [countOn_univ]
    exact incomplHtRem_eq_split hp.ne' hsd h _ _ _ ℓ
  have hT₁_mlp : MemLp T₁ 2 P :=
    (memLp_congr_ae (Eventually.of_forall fun ω ↦ by
      dsimp only [T₁]; rw [countOn_univ])).mp
      (memLp_two_finite_rho_mul_sum_ite hD hh2 (hittingTuples s d n ℓ)
        fun r ↦ if countOn Finset.univ r = 0 then 0 else (countOn Finset.univ r : ℝ)⁻¹ - N⁻¹)
  have hT₂_mlp : MemLp T₂ 2 P := memLp_two_avoidHitTerm hD hp hsd hh2 ℓ
  have hM2_nn : 0 ≤ M2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hhit_frac : N₁ / N ≤ 2 * ((s : ℝ) * (d : ℝ) / (n : ℝ)) := by
    have hch_ne : (n.choose s : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
    have heq : N₁ / N = 1 - ((n - d).choose s : ℝ) / (n.choose s : ℝ) := by
      rw [hN₁_eq]; dsimp only [N, Nd]; field_simp [hp.ne', hch_ne]
    rw [heq]; exact (one_sub_avoidChoose_div_choose_le_two_mul hsd h2s).trans_eq (by ring)
  have hT₁_sq : ∫ ω, (T₁ ω) ^ 2 ∂P ≤ 2 * ((s : ℝ) * (d : ℝ) / (n : ℝ)) * (M2 / N) := by
    have hS1 : 1 ≤ (Finset.univ : Finset (Fin s ↪o Fin n)).card := by
      rw [Finset.card_univ, card_orderEmbedding_fin]; exact Nat.choose_pos (by omega)
    have hbnd := integral_inv_count_sub_sq_sum_le hD hp
      (Finset.subset_univ (hittingTuples s d n ℓ)) hS1 hh2
    have hcard_univ : (Finset.univ : Finset (Fin s ↪o Fin n)).card = n.choose s := by
      rw [Finset.card_univ, card_orderEmbedding_fin]
    rw [hcard_univ] at hbnd
    have hT₁_eq : (fun ω ↦ (T₁ ω) ^ 2) = fun ω ↦ ((if countOn Finset.univ (fun e' ↦ ρ e' ω) = 0
        then 0 else (countOn Finset.univ (fun e' ↦ ρ e' ω) : ℝ)⁻¹ - N⁻¹) *
        ∑ e ∈ hittingTuples s d n ℓ, if ρ e ω then h (fun i ↦ Z (e i) ω) (W e ω) else 0) ^ 2 := by
      ext ω; dsimp only [T₁]; rw [countOn_univ]
    rw [hT₁_eq]
    calc ∫ ω, ((if countOn Finset.univ (fun e' ↦ ρ e' ω) = 0 then 0
            else (countOn Finset.univ (fun e' ↦ ρ e' ω) : ℝ)⁻¹ - N⁻¹) *
            ∑ e ∈ hittingTuples s d n ℓ,
              if ρ e ω then h (fun i ↦ Z (e i) ω) (W e ω) else 0) ^ 2 ∂P
        ≤ ((p : ℝ) * ((hittingTuples s d n ℓ).card : ℝ) / N ^ 2) * M2 := hbnd
      _ = (N₁ / N) * (M2 / N) := by dsimp only [N₁]; ring
      _ ≤ (2 * ((s : ℝ) * (d : ℝ) / (n : ℝ))) * (M2 / N) :=
          mul_le_mul_of_nonneg_right hhit_frac (div_nonneg hM2_nn hN_pos.le)
      _ = 2 * ((s : ℝ) * (d : ℝ) / (n : ℝ)) * (M2 / N) := by ring
  let G : Set Ω := goodCountEvent Nd fun ω' ↦ (realizedAvoidCount (fun e ↦ ρ e ω') ℓ : ℝ)
  have hG_null : NullMeasurableSet G P := nullMeasurableSet_goodCountEvent_avoid hD Nd ℓ
  have hT₂_good := integral_avoid_term_good_le hD hsd hNd4 hh2 ℓ
  have hT₂_compl := integral_avoid_term_compl_le hD hsd hNd4 hh2 ℓ
  have hT₂_sq : ∫ ω, (T₂ ω) ^ 2 ∂P ≤
      3968 * ((s : ℝ) * (d : ℝ) / (n : ℝ)) * (M2 / N) + 264 * M2 * Real.exp (-Nd / 64) := by
    have hsplit_ind : (fun ω ↦ (T₂ ω) ^ 2) = fun ω ↦
        G.indicator (fun ω ↦ (T₂ ω) ^ 2) ω + Gᶜ.indicator (fun ω ↦ (T₂ ω) ^ 2) ω :=
      (Set.indicator_self_add_compl G (fun ω ↦ (T₂ ω) ^ 2)).symm
    have hgood_simp : 64 * (N₁ / Nd ^ 2) * M2 + 432 * (N₁ ^ 2 / Nd ^ 3) * M2 ≤
        3968 * ((s : ℝ) * (d : ℝ) / (n : ℝ)) * (M2 / N) := by
      have hN₁_nn : 0 ≤ N₁ := mul_nonneg p.2.1 (Nat.cast_nonneg _)
      have hNd_sq_ge : (N / 2) ^ 2 ≤ Nd ^ 2 := pow_le_pow_left₀ (by positivity) hN_half_le_Nd 2
      have hfrac1 : N₁ / Nd ^ 2 ≤ 4 * (N₁ / N) / N := by
        rw [mul_div_assoc', div_div,
          div_le_div_iff₀ (sq_pos_of_pos hNd_pos) (mul_pos hN_pos hN_pos)]
        calc N₁ * (N * N) = 4 * (N₁ * (N / 2) ^ 2) := by ring
          _ ≤ 4 * (N₁ * Nd ^ 2) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hNd_sq_ge hN₁_nn) (by norm_num)
          _ = 4 * N₁ * Nd ^ 2 := by ring
      have hfrac2 : N₁ ^ 2 / Nd ^ 3 ≤ N₁ / Nd ^ 2 := by
        rw [div_le_div_iff₀ (pow_pos hNd_pos 3) (sq_pos_of_pos hNd_pos)]
        calc N₁ ^ 2 * Nd ^ 2 = (N₁ * N₁) * Nd ^ 2 := by ring
          _ ≤ (N₁ * Nd) * Nd ^ 2 := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hN₁_le_Nd hN₁_nn) (sq_nonneg _)
          _ = N₁ * Nd ^ 3 := by ring
      calc 64 * (N₁ / Nd ^ 2) * M2 + 432 * (N₁ ^ 2 / Nd ^ 3) * M2
          ≤ 64 * (N₁ / Nd ^ 2) * M2 + 432 * (N₁ / Nd ^ 2) * M2 := by gcongr
        _ = 496 * (N₁ / Nd ^ 2) * M2 := by ring
        _ ≤ 496 * (4 * (N₁ / N) / N) * M2 := by gcongr
        _ = 1984 * (N₁ / N) * (M2 / N) := by ring
        _ ≤ 1984 * (2 * ((s : ℝ) * (d : ℝ) / (n : ℝ))) * (M2 / N) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhit_frac (by norm_num))
              (div_nonneg hM2_nn hN_pos.le)
        _ = 3968 * ((s : ℝ) * (d : ℝ) / (n : ℝ)) * (M2 / N) := by ring
    rw [hsplit_ind, integral_add (hT₂_mlp.integrable_sq.indicator₀ hG_null)
      (hT₂_mlp.integrable_sq.indicator₀ hG_null.compl)]
    exact add_le_add (hT₂_good.trans hgood_simp) hT₂_compl
  have hR_le : (fun ω ↦ (incomplHtRem s d n (p : ℝ) h (fun i ↦ Z i ω) (fun e ↦ W e ω)
      (fun e ↦ ρ e ω) ℓ) ^ 2) ≤ fun ω ↦ 2 * (T₁ ω) ^ 2 + 2 * (T₂ ω) ^ 2 := fun ω ↦ by
    dsimp only; rw [hsplit_pt ω]; nlinarith [sq_nonneg (T₁ ω - T₂ ω)]
  calc ∫ ω, (incomplHtRem s d n (p : ℝ) h (fun i ↦ Z i ω) (fun e ↦ W e ω)
        (fun e ↦ ρ e ω) ℓ) ^ 2 ∂P
      ≤ ∫ ω, (2 * (T₁ ω) ^ 2 + 2 * (T₂ ω) ^ 2) ∂P :=
        integral_mono (memLp_two_incomplHtRem hD hh2 ℓ).integrable_sq
          ((hT₁_mlp.integrable_sq.const_mul 2).add (hT₂_mlp.integrable_sq.const_mul 2)) hR_le
    _ = 2 * ∫ ω, (T₁ ω) ^ 2 ∂P + 2 * ∫ ω, (T₂ ω) ^ 2 ∂P := by
        rw [integral_add (hT₁_mlp.integrable_sq.const_mul 2) (hT₂_mlp.integrable_sq.const_mul 2),
          integral_const_mul, integral_const_mul]
    _ ≤ 2 * (2 * ((s : ℝ) * (d : ℝ) / (n : ℝ)) * (M2 / N)) +
          2 * (3968 * ((s : ℝ) * (d : ℝ) / (n : ℝ)) * (M2 / N) +
            264 * M2 * Real.exp (-Nd / 64)) := by gcongr
    _ = 7940 * ((s : ℝ) * (d : ℝ) / (n : ℝ)) * (M2 / N) +
          528 * M2 * Real.exp (-Nd / 64) := by ring

/-- Convergence to zero of the total normalized coupled-remainder energy
$\sum_{\ell \in L_{n,d}} \mathbb{E}[\overline{Z}_\ell^2] \to 0$
(`Supp_VarEst_incompl.tex`, lines 1009--1032). -/
theorem tendsto_sum_incomplHtRem_sq_zero {Ω α β : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, MeasurableSpace (α n)] [∀ n, MeasurableSpace (β n)]
    (P : ∀ n, Measure (Ω n)) (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n))
    (s d : ℕ → ℕ) (p : ℕ → unitInterval)
    (Z : ∀ n, Fin n → Ω n → α n) (W : ∀ n, (Fin (s n) ↪o Fin n) → Ω n → β n)
    (ρ : ∀ n, (Fin (s n) ↪o Fin n) → Ω n → Bool)
    (h : ∀ n, (Fin (s n) → α n) → β n → ℝ)
    (hD : ∀ᶠ n in atTop, IsGenUStatDesign (P n) (μ n) (ν n) (s n) n (p n) (Z n) (W n) (ρ n))
    (hd : ∀ᶠ n in atTop, 1 ≤ d n)
    (hsd : ∀ᶠ n in atTop, s n + d n ≤ n)
    (hsd_lim : Tendsto (fun n : ℕ ↦ (s n : ℝ) * (d n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hh2 : ∀ᶠ n in atTop, MemLp (Function.uncurry (h n)) 2
      ((Measure.pi fun _ : Fin (s n) ↦ μ n).prod (ν n)))
    (hM2_bdd : ∃ C : ℝ, ∀ᶠ n in atTop,
      ∫ q : (Fin (s n) → α n) × β n, (h n q.1 q.2) ^ 2
        ∂((Measure.pi fun _ : Fin (s n) ↦ μ n).prod (ν n)) ≤ C)
    (hAS : IsAsymptoticallySufficientSampling s μ ν h
      (fun n ↦ (p n : ℝ) * (n.choose (s n) : ℝ)))
    (hN_div_n : Tendsto (fun n : ℕ ↦ (p n : ℝ) * (n.choose (s n) : ℝ) / (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦ ∑ ℓ : Fin (d n) ↪o Fin n, ∫ ω,
      (Real.sqrt (((n : ℝ) * ((n - d n : ℕ) : ℝ)) /
        ((s n : ℝ) ^ 2 * (d n : ℝ) * (n.choose (d n) : ℝ) *
          hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)) *
        incomplHtRem (s n) (d n) n (p n : ℝ) (h n) (fun i ↦ Z n i ω)
          (fun e ↦ W n e ω) (fun e ↦ ρ n e ω) ℓ) ^ 2 ∂(P n)) atTop (𝓝 0) := by
  obtain ⟨hAS_s, hAS_N0, _, hAS_ζ, hAS_lim⟩ :=
    (isAsymptoticallySufficientSampling_iff s μ ν h _).mp hAS
  obtain ⟨C₀, hC₀⟩ := hM2_bdd
  let C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM2_le : ∀ᶠ n in atTop,
      ∫ q : (Fin (s n) → α n) × β n, (h n q.1 q.2) ^ 2
        ∂((Measure.pi fun _ : Fin (s n) ↦ μ n).prod (ν n)) ≤ C :=
    hC₀.mono fun _ hn ↦ hn.trans (le_max_left _ _)
  have hratio := tendsto_avoidChoose_div_choose_one hsd hsd_lim
  have hN_ge_n : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ (p n : ℝ) * (n.choose (s n) : ℝ) := by
    filter_upwards [eventually_ge_atTop 1, hN_div_n.eventually_ge_atTop 1] with n hn hdiv
    simpa only [one_mul] using (le_div_iff₀ (Nat.cast_pos.mpr hn)).mp hdiv
  have hNd_half : ∀ᶠ n in atTop,
      (n.choose (s n) : ℝ) / 2 ≤ ((n - d n).choose (s n) : ℝ) := by
    filter_upwards [hsd, Metric.tendsto_nhds.mp hratio (1 / 2) (by norm_num)] with n hsdn hlt
    rw [Real.dist_eq] at hlt
    have hpos : (0 : ℝ) < n.choose (s n) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h1 : (1 / 2 : ℝ) ≤ ((n - d n).choose (s n) : ℝ) / (n.choose (s n) : ℝ) := by
      linarith [(abs_lt.mp hlt).1]
    have h2 := (le_div_iff₀ hpos).mp h1
    linarith
  have hN_atTop : Tendsto (fun n : ℕ ↦ (p n : ℝ) * (n.choose (s n) : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop hN_ge_n tendsto_natCast_atTop_atTop
  have hNd_atTop : Tendsto (fun n : ℕ ↦ (p n : ℝ) * ((n - d n).choose (s n) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (hN_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hNd_half] with n hhalf
    calc 1 / 2 * ((p n : ℝ) * (n.choose (s n) : ℝ))
        = (p n : ℝ) * ((n.choose (s n) : ℝ) / 2) := by ring
      _ ≤ (p n : ℝ) * ((n - d n).choose (s n) : ℝ) :=
          mul_le_mul_of_nonneg_left hhalf (p n).2.1
  have hAS_le1 : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) / ((p n : ℝ) * (n.choose (s n) : ℝ) * (s n : ℝ) *
        hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) ≤ 1 :=
    (hAS_lim.eventually (gt_mem_nhds one_pos)).mono fun _ hlt ↦ hlt.le
  have hstep : ∀ᶠ n in atTop,
      0 ≤ ∑ ℓ : Fin (d n) ↪o Fin n, ∫ ω,
        (Real.sqrt (((n : ℝ) * ((n - d n : ℕ) : ℝ)) /
          ((s n : ℝ) ^ 2 * (d n : ℝ) * (n.choose (d n) : ℝ) *
            hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)) *
          incomplHtRem (s n) (d n) n (p n : ℝ) (h n) (fun i ↦ Z n i ω)
            (fun e ↦ W n e ω) (fun e ↦ ρ n e ω) ℓ) ^ 2 ∂(P n) ∧
      ∑ ℓ : Fin (d n) ↪o Fin n, ∫ ω,
        (Real.sqrt (((n : ℝ) * ((n - d n : ℕ) : ℝ)) /
          ((s n : ℝ) ^ 2 * (d n : ℝ) * (n.choose (d n) : ℝ) *
            hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)) *
          incomplHtRem (s n) (d n) n (p n : ℝ) (h n) (fun i ↦ Z n i ω)
            (fun e ↦ W n e ω) (fun e ↦ ρ n e ω) ℓ) ^ 2 ∂(P n) ≤
        7940 * C * ((n : ℝ) / ((p n : ℝ) * (n.choose (s n) : ℝ) * (s n : ℝ) *
          hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)) +
          3321888768 * C / ((p n : ℝ) * ((n - d n).choose (s n) : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1, hD, hAS_s, hd, hsd,
      (Metric.tendsto_nhds.mp hsd_lim) (1 / 2) (by norm_num), hh2, hM2_le, hAS_N0,
      hAS_ζ, hN_ge_n, hNd_half, hNd_atTop.eventually_ge_atTop 4, hAS_le1] with
        n hn1 hDn hs1n hd1n hsdn hsd_lt hh2n hM2n hNn hζn hN_n hNd_hn hNd4 hAS1
    let N : ℝ := (p n : ℝ) * (n.choose (s n) : ℝ)
    let Nd : ℝ := (p n : ℝ) * ((n - d n).choose (s n) : ℝ)
    let ζ₁ : ℝ := hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1
    let M2 : ℝ := ∫ q : (Fin (s n) → α n) × β n, (h n q.1 q.2) ^ 2
      ∂((Measure.pi fun _ : Fin (s n) ↦ μ n).prod (ν n))
    let c : ℝ := ((n : ℝ) * ((n - d n : ℕ) : ℝ)) /
      ((s n : ℝ) ^ 2 * (d n : ℝ) * (n.choose (d n) : ℝ) * ζ₁)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hs_pos : (0 : ℝ) < s n := Nat.cast_pos.mpr hs1n
    have hd_pos : (0 : ℝ) < d n := Nat.cast_pos.mpr hd1n
    have hch_d_pos : (0 : ℝ) < n.choose (d n) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega : d n ≤ n))
    have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
    have h2s : 2 * s n ≤ n + 1 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsd_lt
      have hs_lt : (s n : ℝ) / (n : ℝ) < 1 / 2 :=
        (div_le_div_of_nonneg_right (le_mul_of_one_le_right hs_pos.le
          (by exact_mod_cast hd1n)) hn_pos.le).trans_lt hsd_lt
      have : (s n : ℝ) < (1 / 2) * n := (div_lt_iff₀ hn_pos).mp hs_lt
      exact_mod_cast (by linarith : (2 : ℝ) * s n ≤ (n : ℝ) + 1)
    have hM2_nn : 0 ≤ M2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hR_sq : ∀ ℓ : Fin (d n) ↪o Fin n,
        ∫ ω, (Real.sqrt c * incomplHtRem (s n) (d n) n (p n : ℝ) (h n)
          (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω) ℓ) ^ 2 ∂(P n) =
        c * ∫ ω, (incomplHtRem (s n) (d n) n (p n : ℝ) (h n)
          (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω) ℓ) ^ 2 ∂(P n) := fun ℓ ↦ by
      simp_rw [mul_pow, Real.sq_sqrt hc_nn, integral_const_mul]
    have hnn_sum : 0 ≤ ∑ ℓ : Fin (d n) ↪o Fin n, ∫ ω, (Real.sqrt c *
        incomplHtRem (s n) (d n) n (p n : ℝ) (h n) (fun i ↦ Z n i ω) (fun e ↦ W n e ω)
          (fun e ↦ ρ n e ω) ℓ) ^ 2 ∂(P n) :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hR_bnd : ∀ ℓ : Fin (d n) ↪o Fin n,
        ∫ ω, (incomplHtRem (s n) (d n) n (p n : ℝ) (h n) (fun i ↦ Z n i ω) (fun e ↦ W n e ω)
          (fun e ↦ ρ n e ω) ℓ) ^ 2 ∂(P n) ≤
        7940 * ((s n : ℝ) * (d n : ℝ) / (n : ℝ)) * (M2 / N) +
          528 * M2 * Real.exp (-Nd / 64) := fun ℓ ↦
      integral_incomplHtRem_sq_le hDn hsdn h2s hNd_hn hNd4 hh2n ℓ
    have hsum_bnd : ∑ ℓ : Fin (d n) ↪o Fin n, ∫ ω, (Real.sqrt c *
        incomplHtRem (s n) (d n) n (p n : ℝ) (h n) (fun i ↦ Z n i ω) (fun e ↦ W n e ω)
          (fun e ↦ ρ n e ω) ℓ) ^ 2 ∂(P n) ≤
        (n.choose (d n) : ℝ) * c * (7940 * ((s n : ℝ) * (d n : ℝ) / (n : ℝ)) * (M2 / N) +
          528 * M2 * Real.exp (-Nd / 64)) := by
      simp_rw [hR_sq]
      calc ∑ ℓ : Fin (d n) ↪o Fin n, c * ∫ ω, (incomplHtRem (s n) (d n) n (p n : ℝ) (h n)
              (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω) ℓ) ^ 2 ∂(P n)
          ≤ ∑ _ : Fin (d n) ↪o Fin n, c * (7940 * ((s n : ℝ) * (d n : ℝ) / (n : ℝ)) *
              (M2 / N) + 528 * M2 * Real.exp (-Nd / 64)) :=
            Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left (hR_bnd ℓ) hc_nn
        _ = (n.choose (d n) : ℝ) * c * (7940 * ((s n : ℝ) * (d n : ℝ) / (n : ℝ)) * (M2 / N) +
              528 * M2 * Real.exp (-Nd / 64)) := by
            rw [Finset.sum_const, Finset.card_univ, card_orderEmbedding_fin, nsmul_eq_mul]; ring
    have hc_simp : (n.choose (d n) : ℝ) * c =
        ((n : ℝ) * ((n - d n : ℕ) : ℝ)) / ((s n : ℝ) ^ 2 * (d n : ℝ) * ζ₁) := by
      dsimp only [c]; field_simp [hch_d_pos.ne', hs_pos.ne', hd_pos.ne', hζn.ne']
    have hnd_le : ((n - d n : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n (d n)
    have htermA : ((n.choose (d n) : ℝ) * c) *
        (7940 * ((s n : ℝ) * (d n : ℝ) / (n : ℝ)) * (M2 / N)) ≤
        7940 * C * ((n : ℝ) / (N * (s n : ℝ) * ζ₁)) := by
      rw [hc_simp]
      have heq : (((n : ℝ) * ((n - d n : ℕ) : ℝ)) / ((s n : ℝ) ^ 2 * (d n : ℝ) * ζ₁)) *
          (7940 * ((s n : ℝ) * (d n : ℝ) / (n : ℝ)) * (M2 / N)) =
          7940 * M2 * ((n - d n : ℕ) : ℝ) * (1 / (N * (s n : ℝ) * ζ₁)) := by
        field_simp [hn_pos.ne', hs_pos.ne', hd_pos.ne', hζn.ne', hNn.ne']
      rw [heq]
      calc 7940 * M2 * ((n - d n : ℕ) : ℝ) * (1 / (N * (s n : ℝ) * ζ₁))
          ≤ 7940 * C * (n : ℝ) * (1 / (N * (s n : ℝ) * ζ₁)) := by gcongr
        _ = 7940 * C * ((n : ℝ) / (N * (s n : ℝ) * ζ₁)) := by ring
    have hζ_inv : ζ₁⁻¹ ≤ N * (s n : ℝ) / (n : ℝ) := by
      have h1 := (div_le_one (mul_pos (mul_pos hNn hs_pos) hζn)).mp hAS1
      rw [inv_le_iff_one_le_mul₀ hζn]
      calc 1 ≤ N * (s n : ℝ) * ζ₁ / (n : ℝ) := (le_div_iff₀ hn_pos).mpr (by linarith)
        _ = (N * (s n : ℝ) / (n : ℝ)) * ζ₁ := by ring
    have hN_half_le_Nd : N / 2 ≤ Nd := by
      dsimp only [N, Nd]; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hNd_hn (p n).2.1
    have hpoly : ((n.choose (d n) : ℝ) * c) ≤ 4 * Nd ^ 2 := by
      rw [hc_simp]
      have hs1_r : (1 : ℝ) ≤ s n := by exact_mod_cast hs1n
      have hd1_r : (1 : ℝ) ≤ d n := by exact_mod_cast hd1n
      calc ((n : ℝ) * ((n - d n : ℕ) : ℝ)) / ((s n : ℝ) ^ 2 * (d n : ℝ) * ζ₁)
          = (((n : ℝ) * ((n - d n : ℕ) : ℝ)) / ((s n : ℝ) ^ 2 * (d n : ℝ))) * ζ₁⁻¹ := by ring
        _ ≤ (((n : ℝ) * (n : ℝ)) / ((s n : ℝ) * 1 * 1)) * (N * (s n : ℝ) / (n : ℝ)) := by
            refine mul_le_mul ?_ hζ_inv (inv_nonneg.mpr hζn.le) (by positivity)
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have h1 : (n : ℝ) * ((n - d n : ℕ) : ℝ) * ((s n : ℝ) * 1 * 1) ≤
                (n : ℝ) * (n : ℝ) * ((s n : ℝ) * 1 * 1) := by gcongr
            have h2 : (n : ℝ) * (n : ℝ) * ((s n : ℝ) * 1 * 1) ≤
                (n : ℝ) * (n : ℝ) * ((s n : ℝ) ^ 2 * (d n : ℝ)) :=
              mul_le_mul_of_nonneg_left (by nlinarith [hs1_r, hd1_r]) (by positivity)
            exact h1.trans h2
        _ = (n : ℝ) * N := by field_simp [hn_pos.ne', hs_pos.ne']
        _ ≤ N * N := mul_le_mul_of_nonneg_right hN_n hNn.le
        _ ≤ (2 * Nd) ^ 2 := by rw [← sq]; exact pow_le_pow_left₀ hNn.le (by linarith) 2
        _ = 4 * Nd ^ 2 := by ring
    have hexp_nd : Nd ^ 2 * Real.exp (-Nd / 64) ≤ 6 * 64 ^ 3 / Nd := by
      have hNd_pos : 0 < Nd := by linarith
      have he3 := Real.pow_div_factorial_le_exp (Nd / 64) (by linarith : 0 ≤ Nd / 64) 3
      rw [show (Nat.factorial 3 : ℝ) = 6 from by norm_num, div_le_iff₀ (by norm_num),
        div_pow] at he3
      rw [show -Nd / 64 = -(Nd / 64) from by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_div_iff₀ (Real.exp_pos _) hNd_pos]
      nlinarith
    have htermB : ((n.choose (d n) : ℝ) * c) * (528 * M2 * Real.exp (-Nd / 64)) ≤
        3321888768 * C / Nd := by
      calc ((n.choose (d n) : ℝ) * c) * (528 * M2 * Real.exp (-Nd / 64))
          ≤ (4 * Nd ^ 2) * (528 * C * Real.exp (-Nd / 64)) := by gcongr
        _ = 2112 * C * (Nd ^ 2 * Real.exp (-Nd / 64)) := by ring
        _ ≤ 2112 * C * (6 * 64 ^ 3 / Nd) := by gcongr
        _ = 3321888768 * C / Nd := by ring
    refine ⟨hnn_sum, hsum_bnd.trans ?_⟩; rw [mul_add]; exact add_le_add htermA htermB
  have h1_tend : Tendsto (fun n : ℕ ↦ 7940 * C *
      ((n : ℝ) / ((p n : ℝ) * (n.choose (s n) : ℝ) * (s n : ℝ) *
        hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hAS_lim
  have h2_tend : Tendsto (fun n : ℕ ↦
      3321888768 * C / ((p n : ℝ) * ((n - d n).choose (s n) : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hNd_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using h1_tend.add h2_tend)
    (hstep.mono fun _ h ↦ h.1) (hstep.mono fun _ h ↦ h.2)

end CoupledRemainder

end Papers.arxiv_2509_12356
