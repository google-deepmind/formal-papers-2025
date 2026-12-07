module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Lidón, Darío Martínez, Patrick
   Morris, Miquel Ortega, "Monochromatic products in random integer sets",
   arXiv:2512.04916 (v2), https://arxiv.org/abs/2512.04916v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04916.GreedyAlgorithm

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Tail-Supported Forbidden Configurations and Union-Bound Machinery

This module develops the probabilistic union bounds, asymptotic divisor-absorption lemmas, and
structural properties of forbidden configurations supported on `(n ^ (1 / 9), n]` used in Section 2
of *Monochromatic products in random integer sets* (`arXiv:2512.04916v2`), proved under standard
Lean axioms.

## Main declarations

- **Union bounds & asymptotic absorption**: `setBernoulli_real_exists_finset_subset_le_mul_pow`,
  `setBernoulli_real_exists_tuple_le`, `tendsto_rpow_mul_maxDivisors_pow_mul_omegaBound_zero`,
  `tendsto_tail_finset_of_bound`, `tendsto_tail_tuple_of_bound`.
- **Tail-supported forbidden tuples**: `IsTailForbiddenTuple`, `isTailForbiddenTuple_def`,
  `isTailForbiddenTuple_iff`, `isTailForbiddenTuple_mono_sub`, structural bounds and ordering
  accessors (`IsTailForbiddenTuple.one_le_n`, `two_le_*`, `*_lt_c`, `three_le_effectiveSize`,
  `four_le_effectiveSize_of_ne`), `tailForbiddenBox`,
  `mem_tailForbiddenBox_of_isTailForbiddenTuple`, `tailForbiddenFilter`,
  `mem_tailForbiddenFilter`, and `card_tailForbiddenFilter_of_c_mem_le`.

## Source correspondence

Formalizes equation `\eqref{eq:union_bound}` and the structural properties of forbidden
configurations in `[n]_p \cap (n^{1/9}, n]` from `main.tex`
(`arXiv:2512.04916v2`, lines 462--570) under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_04916

open Asymptotics Filter MeasureTheory ProbabilityTheory
open scoped Finset Topology

/-! ### 1. Generalized union bounds and asymptotic absorption -/

section UnionAndAsymptotic

/-- Generalized union bound: if every `A ∈ ℱ` satisfies `(A : Set ι) ⊆ u` and `k ≤ #A`, then
`(setBer(u, p)).real {S | ∃ A ∈ ℱ, (A : Set ι) ⊆ S} ≤ (#ℱ : ℝ) * (p : ℝ) ^ k`. -/
theorem setBernoulli_real_exists_finset_subset_le_mul_pow {ι : Type*}
    (u : Set ι) (p : unitInterval) (ℱ : Finset (Finset ι)) (k : ℕ)
    (hℱ : ∀ A ∈ ℱ, (A : Set ι) ⊆ u ∧ k ≤ #A) :
    (setBer(u, p)).real {S : Set ι | ∃ A ∈ ℱ, (A : Set ι) ⊆ S} ≤ (#ℱ : ℝ) * (p : ℝ) ^ k := by
  have heq : {S : Set ι | ∃ A ∈ ℱ, (A : Set ι) ⊆ S} =
      ⋃ A ∈ ℱ, {S : Set ι | (A : Set ι) ⊆ S} := by
    ext S
    simp
  rw [heq]
  calc
    (setBer(u, p)).real (⋃ A ∈ ℱ, {S : Set ι | (A : Set ι) ⊆ S})
        ≤ ∑ A ∈ ℱ, (setBer(u, p)).real {S : Set ι | (A : Set ι) ⊆ S} :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _A ∈ ℱ, (p : ℝ) ^ k := by
      refine Finset.sum_le_sum fun A hA ↦ ?_
      rw [setBernoulli_real_subset_finset p (hℱ A hA).1]
      exact pow_le_pow_of_le_one p.2.1 p.2.2 (hℱ A hA).2
    _ = (#ℱ : ℝ) * (p : ℝ) ^ k := by
      rw [Finset.sum_const, nsmul_eq_mul]

/-- Union bound specialized to a finite family of `ForbiddenTuple`s with effective size at least
`s₀`. -/
theorem setBernoulli_real_exists_tuple_le (n : ℕ) (p : unitInterval)
    (ℱ : Finset ForbiddenTuple) (s₀ : ℕ)
    (hℱ : ∀ M ∈ ℱ, (M.nonOneFinset : Set ℕ) ⊆ (Finset.Icc 1 n : Set ℕ) ∧ s₀ ≤ M.effectiveSize) :
    (setBer((Finset.Icc 1 n : Set ℕ), p)).real
      {S : Set ℕ | ∃ M ∈ ℱ, (M.nonOneFinset : Set ℕ) ⊆ S} ≤ (#ℱ : ℝ) * (p : ℝ) ^ s₀ := by
  classical
  let ℱ' : Finset (Finset ℕ) := ℱ.image ForbiddenTuple.nonOneFinset
  have hℱ' : ∀ A ∈ ℱ', (A : Set ℕ) ⊆ (Finset.Icc 1 n : Set ℕ) ∧ s₀ ≤ #A := by
    intro A hA
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨hsub, hsize⟩ := hℱ M hM
    rw [ForbiddenTuple.effectiveSize_def] at hsize
    exact ⟨hsub, hsize⟩
  have hsub_ev : {S : Set ℕ | ∃ M ∈ ℱ, (M.nonOneFinset : Set ℕ) ⊆ S} ⊆
      {S : Set ℕ | ∃ A ∈ ℱ', (A : Set ℕ) ⊆ S} := by
    rintro S ⟨M, hM, hMS⟩
    exact ⟨M.nonOneFinset, Finset.mem_image_of_mem _ hM, hMS⟩
  calc
    (setBer((Finset.Icc 1 n : Set ℕ), p)).real
        {S : Set ℕ | ∃ M ∈ ℱ, (M.nonOneFinset : Set ℕ) ⊆ S}
        ≤ (setBer((Finset.Icc 1 n : Set ℕ), p)).real
            {S : Set ℕ | ∃ A ∈ ℱ', (A : Set ℕ) ⊆ S} := measureReal_mono hsub_ev
    _ ≤ (#ℱ' : ℝ) * (p : ℝ) ^ s₀ :=
      setBernoulli_real_exists_finset_subset_le_mul_pow _ p ℱ' s₀ hℱ'
    _ ≤ (#ℱ : ℝ) * (p : ℝ) ^ s₀ := by
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg p.2.1 s₀)
      exact Nat.cast_le.mpr Finset.card_image_le

/-- Master asymptotic decay lemma: for `p(n) ≤ n ^ (-1/9) * ω(n)⁻¹`, `α ≤ s₀ / 9`, and
`k < 100 * s₀`, `C * n ^ α * D(n) ^ k * p(n) ^ s₀ → 0` as `n → ∞`. -/
theorem tendsto_rpow_mul_maxDivisors_pow_mul_omegaBound_zero {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 9 : ℝ)) * (omegaBound n : ℝ)⁻¹)
    {C α : ℝ} (hC : 0 ≤ C) {k s₀ : ℕ} (hα : α ≤ (s₀ : ℝ) / 9) (hk : k < 100 * s₀) :
    Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ α * (maxDivisors n : ℝ) ^ k * (p n : ℝ) ^ s₀)
      atTop (𝓝 0) := by
  have hinv_D : Tendsto (fun n : ℕ ↦ C * ((maxDivisors n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp tendsto_maxDivisors_atTop)).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun n ↦ ?_) ?_ hinv_D
  · have hpn0 : 0 ≤ (p n : ℝ) := (p n).2.1
    positivity
  filter_upwards [hp, eventually_ge_atTop 1] with n hpn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hD_pos : (0 : ℝ) < (maxDivisors n : ℝ) := by
    exact_mod_cast maxDivisors_pos hn1
  have h1D : (1 : ℝ) ≤ (maxDivisors n : ℝ) := by
    exact_mod_cast maxDivisors_pos hn1
  have hω_pos : (0 : ℝ) < (omegaBound n : ℝ) := by
    exact_mod_cast omegaBound_pos hn1
  have hpow_p : (p n : ℝ) ^ s₀ ≤
      ((n : ℝ) ^ (-(1 / 9 : ℝ)) * (omegaBound n : ℝ)⁻¹) ^ s₀ :=
    pow_le_pow_left₀ (p n).2.1 hpn s₀
  have hn_pow : ((n : ℝ) ^ (-(1 / 9 : ℝ))) ^ s₀ = (n : ℝ) ^ (-((s₀ : ℝ) / 9)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    congr 1
    ring
  have hω_pow : (omegaBound n : ℝ) ^ s₀ = (maxDivisors n : ℝ) ^ (100 * s₀) := by
    rw [omegaBound_def, Nat.cast_pow, ← pow_mul]
  have hrpow_le : (n : ℝ) ^ α * (n : ℝ) ^ (-((s₀ : ℝ) / 9)) ≤ 1 := by
    rw [← Real.rpow_add hn_pos]
    calc
      (n : ℝ) ^ (α + -((s₀ : ℝ) / 9)) ≤ (n : ℝ) ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1n (by linarith)
      _ = 1 := Real.rpow_zero _
  have hD_le : (maxDivisors n : ℝ) ^ k / (maxDivisors n : ℝ) ^ (100 * s₀) ≤
      ((maxDivisors n : ℝ))⁻¹ := by
    rw [div_le_iff₀ (pow_pos hD_pos (100 * s₀))]
    calc
      (maxDivisors n : ℝ) ^ k = (maxDivisors n : ℝ) ^ k * 1 := (mul_one _).symm
      _ = (maxDivisors n : ℝ) ^ k * ((maxDivisors n : ℝ)⁻¹ * (maxDivisors n : ℝ)) := by
        rw [inv_mul_cancel₀ hD_pos.ne']
      _ = ((maxDivisors n : ℝ))⁻¹ * (maxDivisors n : ℝ) ^ (k + 1) := by
        rw [pow_succ]; ring
      _ ≤ ((maxDivisors n : ℝ))⁻¹ * (maxDivisors n : ℝ) ^ (100 * s₀) := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1D (by omega)) (by positivity)
  calc
    C * (n : ℝ) ^ α * (maxDivisors n : ℝ) ^ k * (p n : ℝ) ^ s₀
        ≤ C * (n : ℝ) ^ α * (maxDivisors n : ℝ) ^ k *
            ((n : ℝ) ^ (-(1 / 9 : ℝ)) * (omegaBound n : ℝ)⁻¹) ^ s₀ := by
          exact mul_le_mul_of_nonneg_left hpow_p (by positivity)
    _ = C * ((n : ℝ) ^ α * (n : ℝ) ^ (-((s₀ : ℝ) / 9))) *
          ((maxDivisors n : ℝ) ^ k / (maxDivisors n : ℝ) ^ (100 * s₀)) := by
          rw [mul_pow, hn_pow, inv_pow, hω_pow]
          ring
    _ ≤ C * 1 * ((maxDivisors n : ℝ))⁻¹ := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hrpow_le hC) hD_le (by positivity)
            (mul_nonneg hC zero_le_one)
    _ = C * ((maxDivisors n : ℝ))⁻¹ := by rw [mul_one]

/-- Helper turning a finite-set cover bound into a vanishing probability limit on `[n]_{p(n)}`. -/
theorem tendsto_tail_finset_of_bound {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 9 : ℝ)) * (omegaBound n : ℝ)⁻¹)
    {E : ℕ → Set (Set ℕ)} {ℱ : ℕ → Finset (Finset ℕ)}
    {C α : ℝ} (hC : 0 ≤ C) {k s₀ : ℕ} (hα : α ≤ (s₀ : ℝ) / 9) (hk : k < 100 * s₀)
    (hcov : ∀ᶠ n : ℕ in atTop,
      (E n ⊆ {S : Set ℕ | ∃ A ∈ ℱ n, (A : Set ℕ) ⊆ S}) ∧
      (∀ A ∈ ℱ n, (A : Set ℕ) ⊆ (Finset.Icc 1 n : Set ℕ) ∧ s₀ ≤ #A) ∧
      (#(ℱ n) : ℝ) ≤ C * (n : ℝ) ^ α * (maxDivisors n : ℝ) ^ k) :
    Tendsto (fun n : ℕ ↦ (setBer((Finset.Icc 1 n : Set ℕ), p n)).real (E n)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_rpow_mul_maxDivisors_pow_mul_omegaBound_zero hp hC hα hk)
  filter_upwards [hcov] with n ⟨hE, hℱ, hcard⟩
  calc
    (setBer((Finset.Icc 1 n : Set ℕ), p n)).real (E n)
        ≤ (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
            {S : Set ℕ | ∃ A ∈ ℱ n, (A : Set ℕ) ⊆ S} := measureReal_mono hE
    _ ≤ (#(ℱ n) : ℝ) * (p n : ℝ) ^ s₀ :=
      setBernoulli_real_exists_finset_subset_le_mul_pow _ (p n) (ℱ n) s₀ hℱ
    _ ≤ C * (n : ℝ) ^ α * (maxDivisors n : ℝ) ^ k * (p n : ℝ) ^ s₀ :=
      mul_le_mul_of_nonneg_right hcard (pow_nonneg (p n).2.1 s₀)

/-- Helper turning a `ForbiddenTuple` family cardinality bound into a vanishing probability limit on
`[n]_{p(n)}`. -/
theorem tendsto_tail_tuple_of_bound {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 9 : ℝ)) * (omegaBound n : ℝ)⁻¹)
    {P : ℕ → ForbiddenTuple → Prop} {ℱ : ℕ → Finset ForbiddenTuple}
    {C α : ℝ} (hC : 0 ≤ C) {k s₀ : ℕ} (hα : α ≤ (s₀ : ℝ) / 9) (hk : k < 100 * s₀)
    (hcov : ∀ᶠ n : ℕ in atTop,
      (∀ M : ForbiddenTuple, P n M → M ∈ ℱ n) ∧
      (∀ M ∈ ℱ n, (M.nonOneFinset : Set ℕ) ⊆ (Finset.Icc 1 n : Set ℕ) ∧ s₀ ≤ M.effectiveSize) ∧
      (#(ℱ n) : ℝ) ≤ C * (n : ℝ) ^ α * (maxDivisors n : ℝ) ^ k) :
    Tendsto (fun n : ℕ ↦
      (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
        {S : Set ℕ | ∃ M : ForbiddenTuple, P n M ∧ (M.nonOneFinset : Set ℕ) ⊆ S})
      atTop (𝓝 0) := by
  classical
  refine tendsto_tail_finset_of_bound hp hC hα hk (ℱ := fun n ↦ (ℱ n).image
    ForbiddenTuple.nonOneFinset) ?_
  filter_upwards [hcov] with n ⟨hPM, hℱ, hcard⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro S ⟨M, hM, hMS⟩
    exact ⟨M.nonOneFinset, Finset.mem_image_of_mem _ (hPM M hM), hMS⟩
  · intro A hA
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hA
    simpa [ForbiddenTuple.effectiveSize_def] using hℱ M hM
  · calc
      (#((ℱ n).image ForbiddenTuple.nonOneFinset) : ℝ)
          ≤ (#(ℱ n) : ℝ) := Nat.cast_le.mpr Finset.card_image_le
      _ ≤ C * (n : ℝ) ^ α * (maxDivisors n : ℝ) ^ k := hcard

end UnionAndAsymptotic

/-! ### 2. Tail-supported forbidden tuples and structural accessors -/

section TailForbidden

/-- `IsTailForbiddenTuple n M` states that `M` is a valid forbidden configuration inside the tail
interval `[1, n] ∩ (n ^ (1 / 9), ∞)`. -/
def IsTailForbiddenTuple (n : ℕ) (M : ForbiddenTuple) : Prop :=
  IsForbiddenConfig ((Finset.Icc 1 n : Set ℕ) ∩ {k : ℕ | (n : ℝ) ^ (1 / 9 : ℝ) < (k : ℝ)}) M

/-- Definitional equality for `IsTailForbiddenTuple`. -/
theorem isTailForbiddenTuple_def (n : ℕ) (M : ForbiddenTuple) :
    IsTailForbiddenTuple n M =
      IsForbiddenConfig ((Finset.Icc 1 n : Set ℕ) ∩ {k : ℕ | (n : ℝ) ^ (1 / 9 : ℝ) < (k : ℝ)}) M :=
  by rfl

/-- Characterization of `IsTailForbiddenTuple`. -/
@[simp, grind =]
theorem isTailForbiddenTuple_iff {n : ℕ} {M : ForbiddenTuple} :
    IsTailForbiddenTuple n M ↔
      IsForbiddenConfig ((Finset.Icc 1 n : Set ℕ) ∩ {k : ℕ | (n : ℝ) ^ (1 / 9 : ℝ) < (k : ℝ)}) M :=
  Iff.rfl

/-- Any forbidden configuration inside `S ∩ (n ^ (1 / 9), ∞)` with `S ⊆ [1, n]` satisfies
`IsTailForbiddenTuple n M` and `(M.nonOneFinset : Set ℕ) ⊆ S`. -/
theorem isTailForbiddenTuple_mono_sub {n : ℕ} {S : Set ℕ} {M : ForbiddenTuple}
    (hSn : S ⊆ (Finset.Icc 1 n : Set ℕ))
    (hM : IsForbiddenConfig (S ∩ {k : ℕ | (n : ℝ) ^ (1 / 9 : ℝ) < (k : ℝ)}) M) :
    IsTailForbiddenTuple n M ∧ (M.nonOneFinset : Set ℕ) ⊆ S := by
  refine ⟨?_, ?_⟩
  · exact hM.mono (Set.inter_subset_inter_left _ hSn)
  · exact (nonOneFinset_subset_of_isForbiddenConfig hM).trans Set.inter_subset_left

private lemma one_le_n_of_tail_mem {n k : ℕ}
    (hk : k ∈ (Finset.Icc 1 n : Set ℕ) ∩ {m : ℕ | (n : ℝ) ^ (1 / 9 : ℝ) < (m : ℝ)}) : 1 ≤ n := by
  obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp hk.1)
  omega

private lemma two_le_of_tail_mem {n k : ℕ}
    (hk : k ∈ (Finset.Icc 1 n : Set ℕ) ∩ {m : ℕ | (n : ℝ) ^ (1 / 9 : ℝ) < (m : ℝ)}) : 2 ≤ k := by
  have hn1 : 1 ≤ n := one_le_n_of_tail_mem hk
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hrpow1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 9 : ℝ) := Real.one_le_rpow h1n (by norm_num)
  have hk_gt : (1 : ℝ) < (k : ℝ) := hrpow1.trans_lt hk.2
  have hk_nat : 1 < k := by exact_mod_cast hk_gt
  omega

private lemma mul_lt_prod_of_four_le {k A : ℕ} (hk : 1 ≤ k) (hA : 4 ≤ A) : k < k * A := by
  have hk4 : k * 4 ≤ k * A := Nat.mul_le_mul_left k hA
  omega

namespace IsTailForbiddenTuple

variable {n : ℕ} {M : ForbiddenTuple}

/-- Existence of a tail-supported forbidden tuple forces `1 ≤ n`. -/
theorem one_le_n (h : IsTailForbiddenTuple n M) : 1 ≤ n := by
  obtain ⟨-, ⟨ha, -⟩, -, -⟩ := isForbiddenConfig_iff.mp (isTailForbiddenTuple_iff.mp h)
  exact one_le_n_of_tail_mem ha

/-- Multiplicative relation `M.c = M.a * M.b`. -/
theorem c_eq_ab (h : IsTailForbiddenTuple n M) : M.c = M.a * M.b :=
  (isForbiddenConfig_iff.mp (isTailForbiddenTuple_iff.mp h)).1.1

/-- Multiplicative relation `M.a * M.b = M.d * M.e * M.f`. -/
theorem ab_eq_def (h : IsTailForbiddenTuple n M) : M.a * M.b = M.d * M.e * M.f :=
  (isForbiddenConfig_iff.mp (isTailForbiddenTuple_iff.mp h)).1.2.1

/-- Multiplicative relation `M.a = M.x * M.y * M.z`. -/
theorem a_eq_xyz (h : IsTailForbiddenTuple n M) : M.a = M.x * M.y * M.z :=
  (isForbiddenConfig_iff.mp (isTailForbiddenTuple_iff.mp h)).1.2.2.1

/-- Multiplicative relation `M.b = M.u * M.v * M.w`. -/
theorem b_eq_uvw (h : IsTailForbiddenTuple n M) : M.b = M.u * M.v * M.w :=
  (isForbiddenConfig_iff.mp (isTailForbiddenTuple_iff.mp h)).1.2.2.2

/-- Multiplicative relation `M.c = M.d * M.e * M.f`. -/
theorem c_eq_def (h : IsTailForbiddenTuple n M) : M.c = M.d * M.e * M.f :=
  h.c_eq_ab.trans h.ab_eq_def

/-- Six-factor identity `M.x * M.y * M.z * M.u * M.v * M.w = M.d * M.e * M.f`. -/
theorem xyzuvw_eq_def (h : IsTailForbiddenTuple n M) :
    M.x * M.y * M.z * M.u * M.v * M.w = M.d * M.e * M.f :=
  (isTailForbiddenTuple_iff.mp h).xyzuvw_eq_def

/-- Six-factor decomposition `M.c = M.x * M.y * M.z * M.u * M.v * M.w`. -/
theorem c_eq_xyzuvw (h : IsTailForbiddenTuple n M) :
    M.c = M.x * M.y * M.z * M.u * M.v * M.w :=
  h.c_eq_def.trans h.xyzuvw_eq_def.symm

/-- Every non-`1` entry of `M` lies in `[1, n] ∩ (n ^ (1 / 9), ∞)`. -/
theorem mem_tail_of_mem_nonOneFinset (h : IsTailForbiddenTuple n M) {k : ℕ}
    (hk : k ∈ M.nonOneFinset) :
    k ∈ (Finset.Icc 1 n : Set ℕ) ∩ {m : ℕ | (n : ℝ) ^ (1 / 9 : ℝ) < (m : ℝ)} :=
  nonOneFinset_subset_of_isForbiddenConfig (isTailForbiddenTuple_iff.mp h) hk

/-- Every non-`1` entry of `M` lies in `Finset.Icc 1 n`. -/
theorem mem_Icc_of_mem_nonOneFinset (h : IsTailForbiddenTuple n M) {k : ℕ}
    (hk : k ∈ M.nonOneFinset) : k ∈ Finset.Icc 1 n :=
  Finset.mem_coe.mp (h.mem_tail_of_mem_nonOneFinset hk).1

/-- Every non-`1` entry of `M` strictly exceeds `n ^ (1 / 9)`. -/
theorem rpow_lt_of_mem_nonOneFinset (h : IsTailForbiddenTuple n M) {k : ℕ}
    (hk : k ∈ M.nonOneFinset) : (n : ℝ) ^ (1 / 9 : ℝ) < (k : ℝ) :=
  (h.mem_tail_of_mem_nonOneFinset hk).2

/-- Every non-`1` entry of `M` is at least `2`. -/
theorem two_le_of_mem_nonOneFinset (h : IsTailForbiddenTuple n M) {k : ℕ}
    (hk : k ∈ M.nonOneFinset) : 2 ≤ k :=
  two_le_of_tail_mem (h.mem_tail_of_mem_nonOneFinset hk)

/-- The set `M.nonOneFinset` is contained in `[1, n]`. -/
theorem nonOneFinset_subset_Icc (h : IsTailForbiddenTuple n M) :
    (M.nonOneFinset : Set ℕ) ⊆ (Finset.Icc 1 n : Set ℕ) :=
  (nonOneFinset_subset_of_isForbiddenConfig (isTailForbiddenTuple_iff.mp h)).trans
    Set.inter_subset_left

/-- Lower bound `2 ≤ M.a`. -/
theorem two_le_a (h : IsTailForbiddenTuple n M) : 2 ≤ M.a :=
  two_le_of_tail_mem (isForbiddenConfig_iff.mp (isTailForbiddenTuple_iff.mp h)).2.1.1

/-- Lower bound `2 ≤ M.b`. -/
theorem two_le_b (h : IsTailForbiddenTuple n M) : 2 ≤ M.b :=
  two_le_of_tail_mem (isForbiddenConfig_iff.mp (isTailForbiddenTuple_iff.mp h)).2.1.2.1

/-- Lower bound `2 ≤ M.c`. -/
theorem two_le_c (h : IsTailForbiddenTuple n M) : 2 ≤ M.c :=
  two_le_of_tail_mem (isForbiddenConfig_iff.mp (isTailForbiddenTuple_iff.mp h)).2.1.2.2.1

/-- Lower bound `2 ≤ M.d`. -/
theorem two_le_d (h : IsTailForbiddenTuple n M) : 2 ≤ M.d :=
  two_le_of_tail_mem (isForbiddenConfig_iff.mp (isTailForbiddenTuple_iff.mp h)).2.1.2.2.2.1

/-- Lower bound `2 ≤ M.e`. -/
theorem two_le_e (h : IsTailForbiddenTuple n M) : 2 ≤ M.e :=
  two_le_of_tail_mem (isForbiddenConfig_iff.mp (isTailForbiddenTuple_iff.mp h)).2.1.2.2.2.2.1

/-- Lower bound `2 ≤ M.x`. -/
theorem two_le_x (h : IsTailForbiddenTuple n M) : 2 ≤ M.x :=
  two_le_of_tail_mem (isForbiddenConfig_iff.mp (isTailForbiddenTuple_iff.mp h)).2.1.2.2.2.2.2.1

/-- Lower bound `2 ≤ M.y`. -/
theorem two_le_y (h : IsTailForbiddenTuple n M) : 2 ≤ M.y :=
  two_le_of_tail_mem (isForbiddenConfig_iff.mp (isTailForbiddenTuple_iff.mp h)).2.1.2.2.2.2.2.2.1

/-- Lower bound `2 ≤ M.u`. -/
theorem two_le_u (h : IsTailForbiddenTuple n M) : 2 ≤ M.u :=
  two_le_of_tail_mem
    (isForbiddenConfig_iff.mp (isTailForbiddenTuple_iff.mp h)).2.1.2.2.2.2.2.2.2.1

/-- Lower bound `2 ≤ M.v`. -/
theorem two_le_v (h : IsTailForbiddenTuple n M) : 2 ≤ M.v :=
  two_le_of_tail_mem
    (isForbiddenConfig_iff.mp (isTailForbiddenTuple_iff.mp h)).2.1.2.2.2.2.2.2.2.2.1

/-- Non-unit property `M.a ≠ 1`. -/
theorem a_ne_one (h : IsTailForbiddenTuple n M) : M.a ≠ 1 := by have := h.two_le_a; omega
/-- Non-unit property `M.b ≠ 1`. -/
theorem b_ne_one (h : IsTailForbiddenTuple n M) : M.b ≠ 1 := by have := h.two_le_b; omega
/-- Non-unit property `M.c ≠ 1`. -/
theorem c_ne_one (h : IsTailForbiddenTuple n M) : M.c ≠ 1 := by have := h.two_le_c; omega
/-- Non-unit property `M.d ≠ 1`. -/
theorem d_ne_one (h : IsTailForbiddenTuple n M) : M.d ≠ 1 := by have := h.two_le_d; omega
/-- Non-unit property `M.e ≠ 1`. -/
theorem e_ne_one (h : IsTailForbiddenTuple n M) : M.e ≠ 1 := by have := h.two_le_e; omega
/-- Non-unit property `M.x ≠ 1`. -/
theorem x_ne_one (h : IsTailForbiddenTuple n M) : M.x ≠ 1 := by have := h.two_le_x; omega
/-- Non-unit property `M.y ≠ 1`. -/
theorem y_ne_one (h : IsTailForbiddenTuple n M) : M.y ≠ 1 := by have := h.two_le_y; omega
/-- Non-unit property `M.u ≠ 1`. -/
theorem u_ne_one (h : IsTailForbiddenTuple n M) : M.u ≠ 1 := by have := h.two_le_u; omega
/-- Non-unit property `M.v ≠ 1`. -/
theorem v_ne_one (h : IsTailForbiddenTuple n M) : M.v ≠ 1 := by have := h.two_le_v; omega

/-- Either `M.f` lies in `[1, n] ∩ (n ^ (1 / 9), ∞)` or `M.f = 1`. -/
theorem f_cond (h : IsTailForbiddenTuple n M) :
    (M.f ∈ Finset.Icc 1 n ∧ (n : ℝ) ^ (1 / 9 : ℝ) < (M.f : ℝ)) ∨ M.f = 1 := by
  have hf :=
    (isForbiddenConfig_iff.mp (isTailForbiddenTuple_iff.mp h)).2.1.2.2.2.2.2.2.2.2.2.1
  rcases hf with hf | hf1
  · exact Or.inl ⟨Finset.mem_coe.mp hf.1, hf.2⟩
  · exact Or.inr hf1

/-- Either `M.z` lies in `[1, n] ∩ (n ^ (1 / 9), ∞)` or `M.z = 1`. -/
theorem z_cond (h : IsTailForbiddenTuple n M) :
    (M.z ∈ Finset.Icc 1 n ∧ (n : ℝ) ^ (1 / 9 : ℝ) < (M.z : ℝ)) ∨ M.z = 1 := by
  have hz :=
    (isForbiddenConfig_iff.mp (isTailForbiddenTuple_iff.mp h)).2.1.2.2.2.2.2.2.2.2.2.2.1
  rcases hz with hz | hz1
  · exact Or.inl ⟨Finset.mem_coe.mp hz.1, hz.2⟩
  · exact Or.inr hz1

/-- Either `M.w` lies in `[1, n] ∩ (n ^ (1 / 9), ∞)` or `M.w = 1`. -/
theorem w_cond (h : IsTailForbiddenTuple n M) :
    (M.w ∈ Finset.Icc 1 n ∧ (n : ℝ) ^ (1 / 9 : ℝ) < (M.w : ℝ)) ∨ M.w = 1 := by
  have hw :=
    (isForbiddenConfig_iff.mp (isTailForbiddenTuple_iff.mp h)).2.1.2.2.2.2.2.2.2.2.2.2.2
  rcases hw with hw | hw1
  · exact Or.inl ⟨Finset.mem_coe.mp hw.1, hw.2⟩
  · exact Or.inr hw1

/-- Positivity bound `1 ≤ M.f`. -/
theorem one_le_f (h : IsTailForbiddenTuple n M) : 1 ≤ M.f :=
  h.f_cond.elim (fun hf ↦ (Finset.mem_Icc.mp hf.1).1) (fun hf1 ↦ hf1 ▸ le_rfl)

/-- Positivity bound `1 ≤ M.z`. -/
theorem one_le_z (h : IsTailForbiddenTuple n M) : 1 ≤ M.z :=
  h.z_cond.elim (fun hz ↦ (Finset.mem_Icc.mp hz.1).1) (fun hz1 ↦ hz1 ▸ le_rfl)

/-- Positivity bound `1 ≤ M.w`. -/
theorem one_le_w (h : IsTailForbiddenTuple n M) : 1 ≤ M.w :=
  h.w_cond.elim (fun hw ↦ (Finset.mem_Icc.mp hw.1).1) (fun hw1 ↦ hw1 ▸ le_rfl)

/-- Upper bound `M.f ≤ n`. -/
theorem f_le_n (h : IsTailForbiddenTuple n M) : M.f ≤ n :=
  h.f_cond.elim (fun hf ↦ (Finset.mem_Icc.mp hf.1).2) (fun hf1 ↦ hf1 ▸ h.one_le_n)

/-- Upper bound `M.z ≤ n`. -/
theorem z_le_n (h : IsTailForbiddenTuple n M) : M.z ≤ n :=
  h.z_cond.elim (fun hz ↦ (Finset.mem_Icc.mp hz.1).2) (fun hz1 ↦ hz1 ▸ h.one_le_n)

/-- Upper bound `M.w ≤ n`. -/
theorem w_le_n (h : IsTailForbiddenTuple n M) : M.w ≤ n :=
  h.w_cond.elim (fun hw ↦ (Finset.mem_Icc.mp hw.1).2) (fun hw1 ↦ hw1 ▸ h.one_le_n)

/-- Upper bound `M.c ≤ n`. -/
theorem c_le_n (h : IsTailForbiddenTuple n M) : M.c ≤ n :=
  (Finset.mem_Icc.mp (h.mem_Icc_of_mem_nonOneFinset
    (ForbiddenTuple.mem_nonOneFinset.mpr
      ⟨ForbiddenTuple.mem_allFinset.mpr (Or.inr (Or.inr (Or.inl rfl))), h.c_ne_one⟩))).2

/-- Strict tail bound `n ^ (1 / 9) < M.d`. -/
theorem d_rpow_lt (h : IsTailForbiddenTuple n M) : (n : ℝ) ^ (1 / 9 : ℝ) < (M.d : ℝ) :=
  h.rpow_lt_of_mem_nonOneFinset (ForbiddenTuple.mem_nonOneFinset.mpr
    ⟨ForbiddenTuple.mem_allFinset.mpr (by simp), h.d_ne_one⟩)

/-- Strict tail bound `n ^ (1 / 9) < M.e`. -/
theorem e_rpow_lt (h : IsTailForbiddenTuple n M) : (n : ℝ) ^ (1 / 9 : ℝ) < (M.e : ℝ) :=
  h.rpow_lt_of_mem_nonOneFinset (ForbiddenTuple.mem_nonOneFinset.mpr
    ⟨ForbiddenTuple.mem_allFinset.mpr (by simp), h.e_ne_one⟩)

/-- Exclusion condition `M.a ∉ {c, d, e, f, x, y, z, u, v, w}`. -/
theorem a_notMem (h : IsTailForbiddenTuple n M) :
    M.a ∉ ({M.c, M.d, M.e, M.f, M.x, M.y, M.z, M.u, M.v, M.w} : Finset ℕ) :=
  (isForbiddenConfig_iff.mp (isTailForbiddenTuple_iff.mp h)).2.2.1.1

/-- Exclusion condition `M.b ∉ {c, d, e, f, x, y, z, u, v, w}`. -/
theorem b_notMem (h : IsTailForbiddenTuple n M) :
    M.b ∉ ({M.c, M.d, M.e, M.f, M.x, M.y, M.z, M.u, M.v, M.w} : Finset ℕ) :=
  (isForbiddenConfig_iff.mp (isTailForbiddenTuple_iff.mp h)).2.2.1.2

/-- Pairwise-product freeness of `M.baseSet`. -/
theorem disjoint_baseSet_prod2 (h : IsTailForbiddenTuple n M) :
    Disjoint M.baseSet (finsetProd2 M.baseSet) :=
  (isForbiddenConfig_iff.mp (isTailForbiddenTuple_iff.mp h)).2.2.2.1

/-- Triple-product freeness of `M.baseSet`. -/
theorem disjoint_baseSet_prod3 (h : IsTailForbiddenTuple n M) :
    Disjoint M.baseSet (finsetProd3 M.baseSet) :=
  (isForbiddenConfig_iff.mp (isTailForbiddenTuple_iff.mp h)).2.2.2.2

/-- Strict inequality `M.a < M.c`. -/
theorem a_lt_c (h : IsTailForbiddenTuple n M) : M.a < M.c := by
  have ha := h.two_le_a; have hb := h.two_le_b; rw [h.c_eq_ab]; nlinarith

/-- Strict inequality `M.b < M.c`. -/
theorem b_lt_c (h : IsTailForbiddenTuple n M) : M.b < M.c := by
  have ha := h.two_le_a; have hb := h.two_le_b; rw [h.c_eq_ab]; nlinarith

private lemma mul3_four_le {p q r : ℕ} (hp : 2 ≤ p) (hq : 1 ≤ q) (hr : 2 ≤ r) :
    4 ≤ p * q * r := by
  have hpr : 4 ≤ p * r := by nlinarith
  calc
    4 ≤ p * r := hpr
    _ = p * 1 * r := by ring
    _ ≤ p * q * r := Nat.mul_le_mul_right r (Nat.mul_le_mul_left p hq)

/-- Strict inequality `M.d < M.c`. -/
theorem d_lt_c (h : IsTailForbiddenTuple n M) : M.d < M.c := by
  have hd := h.two_le_d; have he := h.two_le_e; have hf := h.one_le_f
  have hlt : M.d < M.d * (M.e * M.f) := by
    have hef : 2 ≤ M.e * M.f := by nlinarith
    have h1 : M.d * 2 ≤ M.d * (M.e * M.f) := Nat.mul_le_mul_left M.d hef
    omega
  rw [h.c_eq_def, mul_assoc]; exact hlt

/-- Strict inequality `M.e < M.c`. -/
theorem e_lt_c (h : IsTailForbiddenTuple n M) : M.e < M.c := by
  have hd := h.two_le_d; have he := h.two_le_e; have hf := h.one_le_f
  have hlt : M.e < M.e * (M.d * M.f) := by
    have hdf : 2 ≤ M.d * M.f := by nlinarith
    have h1 : M.e * 2 ≤ M.e * (M.d * M.f) := Nat.mul_le_mul_left M.e hdf
    omega
  rw [h.c_eq_def]; exact hlt.trans_eq (by ring)

/-- Strict inequality `M.f < M.c`. -/
theorem f_lt_c (h : IsTailForbiddenTuple n M) : M.f < M.c := by
  have hd := h.two_le_d; have he := h.two_le_e; have hf := h.one_le_f
  have hlt : M.f < M.f * (M.d * M.e) := mul_lt_prod_of_four_le hf (by nlinarith)
  rw [h.c_eq_def]; exact hlt.trans_eq (by ring)

/-- Strict inequality `M.x < M.c`. -/
theorem x_lt_c (h : IsTailForbiddenTuple n M) : M.x < M.c := by
  have hx := h.two_le_x; have hy := h.two_le_y; have hz := h.one_le_z; have hb := h.two_le_b
  have hlt := mul_lt_prod_of_four_le (by omega : 1 ≤ M.x) (mul3_four_le hy hz hb)
  rw [h.c_eq_ab, h.a_eq_xyz]; exact hlt.trans_eq (by ring)

/-- Strict inequality `M.y < M.c`. -/
theorem y_lt_c (h : IsTailForbiddenTuple n M) : M.y < M.c := by
  have hx := h.two_le_x; have hy := h.two_le_y; have hz := h.one_le_z; have hb := h.two_le_b
  have hlt := mul_lt_prod_of_four_le (by omega : 1 ≤ M.y) (mul3_four_le hx hz hb)
  rw [h.c_eq_ab, h.a_eq_xyz]; exact hlt.trans_eq (by ring)

/-- Strict inequality `M.z < M.c`. -/
theorem z_lt_c (h : IsTailForbiddenTuple n M) : M.z < M.c := by
  have hx := h.two_le_x; have hy := h.two_le_y; have hz := h.one_le_z; have hb := h.two_le_b
  have hlt := mul_lt_prod_of_four_le hz (mul3_four_le hx (by omega : 1 ≤ M.y) hb)
  rw [h.c_eq_ab, h.a_eq_xyz]; exact hlt.trans_eq (by ring)

/-- Strict inequality `M.u < M.c`. -/
theorem u_lt_c (h : IsTailForbiddenTuple n M) : M.u < M.c := by
  have hu := h.two_le_u; have hv := h.two_le_v; have hw := h.one_le_w; have ha := h.two_le_a
  have hlt := mul_lt_prod_of_four_le (by omega : 1 ≤ M.u) (mul3_four_le hv hw ha)
  rw [h.c_eq_ab, h.b_eq_uvw]; exact hlt.trans_eq (by ring)

/-- Strict inequality `M.v < M.c`. -/
theorem v_lt_c (h : IsTailForbiddenTuple n M) : M.v < M.c := by
  have hu := h.two_le_u; have hv := h.two_le_v; have hw := h.one_le_w; have ha := h.two_le_a
  have hlt := mul_lt_prod_of_four_le (by omega : 1 ≤ M.v) (mul3_four_le hu hw ha)
  rw [h.c_eq_ab, h.b_eq_uvw]; exact hlt.trans_eq (by ring)

/-- Strict inequality `M.w < M.c`. -/
theorem w_lt_c (h : IsTailForbiddenTuple n M) : M.w < M.c := by
  have hu := h.two_le_u; have hv := h.two_le_v; have hw := h.one_le_w; have ha := h.two_le_a
  have hlt := mul_lt_prod_of_four_le hw (mul3_four_le hu (by omega : 1 ≤ M.v) ha)
  rw [h.c_eq_ab, h.b_eq_uvw]; exact hlt.trans_eq (by ring)

/-- Every tail-supported forbidden tuple has effective size at least `3` (since `a, c, d` are
pairwise distinct and distinct from `1`). -/
theorem three_le_effectiveSize (h : IsTailForbiddenTuple n M) : 3 ≤ M.effectiveSize := by
  have ha_mem : M.a ∈ M.nonOneFinset :=
    ForbiddenTuple.mem_nonOneFinset.mpr ⟨by simp, h.a_ne_one⟩
  have hc_mem : M.c ∈ M.nonOneFinset :=
    ForbiddenTuple.mem_nonOneFinset.mpr ⟨by simp, h.c_ne_one⟩
  have hd_mem : M.d ∈ M.nonOneFinset :=
    ForbiddenTuple.mem_nonOneFinset.mpr ⟨by simp, h.d_ne_one⟩
  have hac : M.a ≠ M.c := h.a_lt_c.ne
  have had : M.a ≠ M.d := fun heq ↦ h.a_notMem (by simp [heq])
  have hdc : M.d ≠ M.c := h.d_lt_c.ne
  have hsub : ({M.a, M.c, M.d} : Finset ℕ) ⊆ M.nonOneFinset := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl <;> assumption
  have hcard : #({M.a, M.c, M.d} : Finset ℕ) = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hac, had]), Finset.card_pair hdc.symm]
  rw [ForbiddenTuple.effectiveSize_def]
  exact hcard ▸ Finset.card_le_card hsub

/-- Every tail-supported forbidden tuple with `M.a ≠ M.b` has effective size at least `4` (since
`a, b, c, d` are pairwise distinct and distinct from `1`). -/
theorem four_le_effectiveSize_of_ne (h : IsTailForbiddenTuple n M) (hab : M.a ≠ M.b) :
    4 ≤ M.effectiveSize := by
  have ha_mem : M.a ∈ M.nonOneFinset :=
    ForbiddenTuple.mem_nonOneFinset.mpr ⟨by simp, h.a_ne_one⟩
  have hb_mem : M.b ∈ M.nonOneFinset :=
    ForbiddenTuple.mem_nonOneFinset.mpr ⟨by simp, h.b_ne_one⟩
  have hc_mem : M.c ∈ M.nonOneFinset :=
    ForbiddenTuple.mem_nonOneFinset.mpr ⟨by simp, h.c_ne_one⟩
  have hd_mem : M.d ∈ M.nonOneFinset :=
    ForbiddenTuple.mem_nonOneFinset.mpr ⟨by simp, h.d_ne_one⟩
  have hac : M.a ≠ M.c := h.a_lt_c.ne
  have had : M.a ≠ M.d := fun heq ↦ h.a_notMem (by simp [heq])
  have hbc : M.b ≠ M.c := h.b_lt_c.ne
  have hbd : M.b ≠ M.d := fun heq ↦ h.b_notMem (by simp [heq])
  have hdc : M.d ≠ M.c := h.d_lt_c.ne
  have hsub : ({M.a, M.b, M.c, M.d} : Finset ℕ) ⊆ M.nonOneFinset := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> assumption
  have hcard : #({M.a, M.b, M.c, M.d} : Finset ℕ) = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hdc.symm]
  rw [ForbiddenTuple.effectiveSize_def]
  exact hcard ▸ Finset.card_le_card hsub

end IsTailForbiddenTuple

private def tupleOfFin11 (c : ℕ) (p : Fin 11 → ℕ) : ForbiddenTuple :=
  ⟨p 0, p 1, c, p 2, p 3, p 4, p 5, p 6, p 7, p 8, p 9, p 10⟩

private def fin11OfTuple (M : ForbiddenTuple) : Fin 11 → ℕ
  | 0 => M.a
  | 1 => M.b
  | 2 => M.d
  | 3 => M.e
  | 4 => M.f
  | 5 => M.x
  | 6 => M.y
  | 7 => M.z
  | 8 => M.u
  | 9 => M.v
  | 10 => M.w

private lemma tupleOfFin11_fin11OfTuple (M : ForbiddenTuple) :
    tupleOfFin11 M.c (fin11OfTuple M) = M := by
  ext <;> rfl

/-- Ambient finite box `(Finset.Icc 1 n) ^ 12` containing every `M` satisfying
`IsTailForbiddenTuple n M`. -/
noncomputable def tailForbiddenBox (n : ℕ) : Finset ForbiddenTuple :=
  (Finset.Icc 1 n ×ˢ (Fintype.piFinset fun _ : Fin 11 ↦ Finset.Icc 1 n)).image
    fun cp ↦ tupleOfFin11 cp.1 cp.2

/-- Every `M` with `IsTailForbiddenTuple n M` belongs to `tailForbiddenBox n`. -/
theorem mem_tailForbiddenBox_of_isTailForbiddenTuple {n : ℕ} {M : ForbiddenTuple}
    (h : IsTailForbiddenTuple n M) : M ∈ tailForbiddenBox n := by
  refine Finset.mem_image.mpr ⟨(M.c, fin11OfTuple M), ?_, tupleOfFin11_fin11OfTuple M⟩
  refine Finset.mem_product.mpr ⟨?_, Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
  · have hc2 := h.two_le_c
    exact Finset.mem_Icc.mpr ⟨by omega, h.c_le_n⟩
  · have hmem_icc : ∀ {k}, k ∈ M.nonOneFinset → k ∈ Finset.Icc 1 n := h.mem_Icc_of_mem_nonOneFinset
    fin_cases i <;> dsimp [fin11OfTuple]
    · exact hmem_icc (ForbiddenTuple.mem_nonOneFinset.mpr ⟨by simp, h.a_ne_one⟩)
    · exact hmem_icc (ForbiddenTuple.mem_nonOneFinset.mpr ⟨by simp, h.b_ne_one⟩)
    · exact hmem_icc (ForbiddenTuple.mem_nonOneFinset.mpr ⟨by simp, h.d_ne_one⟩)
    · exact hmem_icc (ForbiddenTuple.mem_nonOneFinset.mpr ⟨by simp, h.e_ne_one⟩)
    · exact Finset.mem_Icc.mpr ⟨h.one_le_f, h.f_le_n⟩
    · exact hmem_icc (ForbiddenTuple.mem_nonOneFinset.mpr ⟨by simp, h.x_ne_one⟩)
    · exact hmem_icc (ForbiddenTuple.mem_nonOneFinset.mpr ⟨by simp, h.y_ne_one⟩)
    · exact Finset.mem_Icc.mpr ⟨h.one_le_z, h.z_le_n⟩
    · exact hmem_icc (ForbiddenTuple.mem_nonOneFinset.mpr ⟨by simp, h.u_ne_one⟩)
    · exact hmem_icc (ForbiddenTuple.mem_nonOneFinset.mpr ⟨by simp, h.v_ne_one⟩)
    · exact Finset.mem_Icc.mpr ⟨h.one_le_w, h.w_le_n⟩

/-- Finite filtered set of tail forbidden tuples in `[1, n]` satisfying predicate `P`. -/
noncomputable def tailForbiddenFilter (n : ℕ) (P : ForbiddenTuple → Prop) :
    Finset ForbiddenTuple :=
  by classical exact (tailForbiddenBox n).filter fun M ↦ IsTailForbiddenTuple n M ∧ P M

/-- Membership characterization for `tailForbiddenFilter`. -/
@[simp, grind =]
theorem mem_tailForbiddenFilter {n : ℕ} {P : ForbiddenTuple → Prop} {M : ForbiddenTuple} :
    M ∈ tailForbiddenFilter n P ↔ IsTailForbiddenTuple n M ∧ P M := by
  classical
  simp only [tailForbiddenFilter, Finset.mem_filter, and_iff_right_iff_imp]
  intro ⟨hM, _⟩
  exact mem_tailForbiddenBox_of_isTailForbiddenTuple hM

/-- Universal divisor bound: if every `M` satisfying `IsTailForbiddenTuple n M ∧ P M` has `M.c` in
`C ⊆ [1, n]`, then `#(tailForbiddenFilter n P) ≤ #C * D(n) ^ 11`. -/
theorem card_tailForbiddenFilter_of_c_mem_le {n : ℕ} {P : ForbiddenTuple → Prop}
    (C : Finset ℕ) (hCn : ∀ c ∈ C, c ≤ n)
    (hMC : ∀ M : ForbiddenTuple, IsTailForbiddenTuple n M → P M → M.c ∈ C) :
    (#(tailForbiddenFilter n P) : ℝ) ≤ (#C : ℝ) * (maxDivisors n : ℝ) ^ 11 := by
  classical
  let amb : Finset (Σ c : ℕ, Fin 11 → ℕ) :=
    C.sigma fun c ↦ Fintype.piFinset fun _ : Fin 11 ↦ c.divisors
  let emb : ForbiddenTuple → Σ c : ℕ, Fin 11 → ℕ := fun M ↦ ⟨M.c, fin11OfTuple M⟩
  have hmaps : Set.MapsTo emb (tailForbiddenFilter n P : Set ForbiddenTuple)
      (amb : Set (Σ c : ℕ, Fin 11 → ℕ)) := by
    intro M hM
    obtain ⟨hTM, hPM⟩ := mem_tailForbiddenFilter.mp hM
    refine Finset.mem_sigma.mpr ⟨hMC M hTM hPM, Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
    have hc0 : M.c ≠ 0 := by have := hTM.two_le_c; omega
    refine Nat.mem_divisors.mpr ⟨?_, hc0⟩
    fin_cases i <;> dsimp [emb, fin11OfTuple]
    · exact ⟨M.b, hTM.c_eq_ab⟩
    · exact ⟨M.a, by rw [hTM.c_eq_ab, mul_comm]⟩
    · exact ⟨M.e * M.f, by rw [hTM.c_eq_def, mul_assoc]⟩
    · exact ⟨M.d * M.f, by rw [hTM.c_eq_def]; ring⟩
    · exact ⟨M.d * M.e, by rw [hTM.c_eq_def, mul_comm]⟩
    · exact ⟨M.y * M.z * M.b, by rw [hTM.c_eq_ab, hTM.a_eq_xyz]; ring⟩
    · exact ⟨M.x * M.z * M.b, by rw [hTM.c_eq_ab, hTM.a_eq_xyz]; ring⟩
    · exact ⟨M.x * M.y * M.b, by rw [hTM.c_eq_ab, hTM.a_eq_xyz]; ring⟩
    · exact ⟨M.a * M.v * M.w, by rw [hTM.c_eq_ab, hTM.b_eq_uvw]; ring⟩
    · exact ⟨M.a * M.u * M.w, by rw [hTM.c_eq_ab, hTM.b_eq_uvw]; ring⟩
    · exact ⟨M.a * M.u * M.v, by rw [hTM.c_eq_ab, hTM.b_eq_uvw]; ring⟩
  have hinj : Set.InjOn emb (tailForbiddenFilter n P : Set ForbiddenTuple) := by
    intro M₁ _ M₂ _ heq
    have hc : M₁.c = M₂.c := congrArg Sigma.fst heq
    have h11 : HEq (fin11OfTuple M₁) (fin11OfTuple M₂) :=
      Sigma.ext_iff.mp heq |>.2
    have h11_eq : fin11OfTuple M₁ = fin11OfTuple M₂ := eq_of_heq h11
    rw [← tupleOfFin11_fin11OfTuple M₁, ← tupleOfFin11_fin11OfTuple M₂, hc, h11_eq]
  have hcard_nat : #(tailForbiddenFilter n P) ≤ #C * (maxDivisors n) ^ 11 := by
    calc
      #(tailForbiddenFilter n P) ≤ #amb := Finset.card_le_card_of_injOn emb hmaps hinj
      _ = ∑ c ∈ C, #(Fintype.piFinset fun _ : Fin 11 ↦ c.divisors) := Finset.card_sigma _ _
      _ = ∑ c ∈ C, (c.divisors.card) ^ 11 := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        simp
      _ ≤ ∑ _c ∈ C, (maxDivisors n) ^ 11 := by
        refine Finset.sum_le_sum fun c hc ↦ ?_
        rcases eq_or_ne c 0 with rfl | hc0
        · simp
        · exact Nat.pow_le_pow_left
            (card_divisors_le_maxDivisors (Nat.pos_of_ne_zero hc0) (hCn c hc)) 11
      _ = #C * (maxDivisors n) ^ 11 := by rw [Finset.sum_const, smul_eq_mul]
  exact_mod_cast hcard_nat

end TailForbidden

end Papers.arxiv_2512_04916
