module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan J. S. Isneri, Josias V. Baca, Lucas
   M. Fernandes, "Norms and Non-Equivalence in Infinite-Dimensional Banach Spaces",
   arXiv:2508.15686, https://arxiv.org/abs/2508.15686. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15686.Defs
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Data.Finsupp.Basic

/-!
# Hamel-Basis `p`-Norms and Completeness/Separability of `(ι →₀ 𝕜, ‖·‖_p)`

Core definitions and basic properties of the `p`-norm (`1 ≤ p ≤ ∞`) on finitely supported functions
`ι →₀ 𝕜` (`finsuppPNorm`) and on a `𝕜`-vector space equipped with a Hamel basis (`hamelPNorm`),
together with the characterization of completeness and separability of `(ι →₀ 𝕜, ‖·‖_p)` for
infinite index sets `ι` and `1 ≤ p < ∞` (`lemma4_1_a`, `lemma4_1_b`), corresponding to Section 1
Eqs. (1.1)–(1.2) (`Ren-Jos-Luc__2025_.tex:134-140`) and Lemma 4.1 (`Ren-Jos-Luc__2025_.tex:528-534`)
of Isneri, Baca, and Fernandes (`arXiv:2508.15686`).
-/

public section

namespace Papers.arxiv_2508_15686

open scoped Topology NNReal ENNReal

section FinsuppPNorm

section PrivateHelpers

variable {𝕜 : Type*} {ι : Type*} [RCLike 𝕜]

private theorem rpow_toReal_pos {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) : 0 < p.toReal := by
  have h1 : (1 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  linarith

private theorem rpow_toReal_ge_one {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) : 1 ≤ p.toReal := by
  simpa using ENNReal.toReal_mono hp_top hp

private theorem sum_rpow_norm_eq_of_subset {q : ℝ} (hq : q ≠ 0) (u : ι →₀ 𝕜) {s : Finset ι}
    (hs : u.support ⊆ s) : ∑ i ∈ s, ‖u i‖ ^ q = ∑ i ∈ u.support, ‖u i‖ ^ q := by
  symm
  refine Finset.sum_subset hs fun i _ hi ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hi, norm_zero, Real.zero_rpow hq]

private noncomputable def finsuppPNormFun (p : ℝ≥0∞) (u : ι →₀ 𝕜) : ℝ :=
  if p = ⊤ then ((u.support.sup fun i ↦ ‖u i‖₊ : ℝ≥0) : ℝ)
  else (∑ i ∈ u.support, ‖u i‖ ^ p.toReal) ^ (1 / p.toReal)

private theorem finsuppPNormFun_top (u : ι →₀ 𝕜) :
    finsuppPNormFun (𝕜 := 𝕜) ⊤ u = ((u.support.sup fun i ↦ ‖u i‖₊ : ℝ≥0) : ℝ) := by
  simp [finsuppPNormFun]

private theorem finsuppPNormFun_ne_top {p : ℝ≥0∞} (hp_top : p ≠ ⊤) (u : ι →₀ 𝕜) :
    finsuppPNormFun (𝕜 := 𝕜) p u = (∑ i ∈ u.support, ‖u i‖ ^ p.toReal) ^ (1 / p.toReal) := by
  simp [finsuppPNormFun, hp_top]

private theorem finsuppPNormFun_zero {p : ℝ≥0∞} (hp : 1 ≤ p) :
    finsuppPNormFun (𝕜 := 𝕜) (ι := ι) p 0 = 0 := by
  by_cases hp_top : p = ⊤
  · subst hp_top; simp [finsuppPNormFun_top]
  · have hq : 0 < p.toReal := rpow_toReal_pos hp hp_top
    rw [finsuppPNormFun_ne_top hp_top, Finsupp.support_zero, Finset.sum_empty, one_div,
      Real.zero_rpow (inv_ne_zero hq.ne')]

private theorem finsuppPNormFun_add_le {p : ℝ≥0∞} (hp : 1 ≤ p) (u v : ι →₀ 𝕜) :
    finsuppPNormFun (𝕜 := 𝕜) p (u + v) ≤
      finsuppPNormFun (𝕜 := 𝕜) p u + finsuppPNormFun (𝕜 := 𝕜) p v := by
  classical
  by_cases hp_top : p = ⊤
  · subst hp_top
    simp only [finsuppPNormFun_top]
    have hle : ∀ (w : ι →₀ 𝕜) (i : ι), ‖w i‖₊ ≤ w.support.sup fun j ↦ ‖w j‖₊ := by
      intro w i
      by_cases hi : i ∈ w.support
      · exact Finset.le_sup (f := fun j ↦ ‖w j‖₊) hi
      · simp [Finsupp.notMem_support_iff.mp hi]
    have hsup : ((u + v).support.sup fun i ↦ ‖(u + v) i‖₊) ≤
        (u.support.sup fun i ↦ ‖u i‖₊) + (v.support.sup fun i ↦ ‖v i‖₊) :=
      Finset.sup_le fun i _ ↦ (nnNorm_add_le (u i) (v i)).trans (add_le_add (hle u i) (hle v i))
    exact_mod_cast hsup
  · have hq_one : 1 ≤ p.toReal := rpow_toReal_ge_one hp hp_top
    have hq_pos : 0 < p.toReal := by linarith
    have hq_ne : p.toReal ≠ 0 := hq_pos.ne'
    simp only [finsuppPNormFun_ne_top hp_top]
    rw [← sum_rpow_norm_eq_of_subset hq_ne (u + v) (s := u.support ∪ v.support) Finsupp.support_add,
      ← sum_rpow_norm_eq_of_subset hq_ne u (s := u.support ∪ v.support) Finset.subset_union_left,
      ← sum_rpow_norm_eq_of_subset hq_ne v (s := u.support ∪ v.support) Finset.subset_union_right]
    have hpoint : ∑ i ∈ u.support ∪ v.support, ‖(u + v) i‖ ^ p.toReal ≤
        ∑ i ∈ u.support ∪ v.support, (‖u i‖ + ‖v i‖) ^ p.toReal :=
      Finset.sum_le_sum fun i _ ↦
        Real.rpow_le_rpow (norm_nonneg _) (norm_add_le (u i) (v i)) hq_pos.le
    exact (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      hpoint (by positivity)).trans
      (Real.Lp_add_le_of_nonneg (u.support ∪ v.support) hq_one
        (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _))

private theorem finsuppPNormFun_neg (p : ℝ≥0∞) (u : ι →₀ 𝕜) :
    finsuppPNormFun (𝕜 := 𝕜) p (-u) = finsuppPNormFun (𝕜 := 𝕜) p u := by
  by_cases hp_top : p = ⊤
  · subst hp_top; simp [finsuppPNormFun_top]
  · simp [finsuppPNormFun_ne_top hp_top]

private theorem finsuppPNormFun_eq_zero {p : ℝ≥0∞} (hp : 1 ≤ p) (u : ι →₀ 𝕜)
    (hu : finsuppPNormFun (𝕜 := 𝕜) p u = 0) : u = 0 := by
  by_cases hp_top : p = ⊤
  · subst hp_top
    simp only [finsuppPNormFun_top, NNReal.coe_eq_zero] at hu
    ext i
    by_cases hi : i ∈ u.support
    · have hle : ‖u i‖₊ ≤ u.support.sup fun j ↦ ‖u j‖₊ :=
        Finset.le_sup (f := fun j ↦ ‖u j‖₊) hi
      rw [hu] at hle
      exact nnNorm_eq_zero.mp (le_antisymm hle zero_le)
    · exact Finsupp.notMem_support_iff.mp hi
  · have hq : 0 < p.toReal := rpow_toReal_pos hp hp_top
    simp only [finsuppPNormFun_ne_top hp_top] at hu
    have hsum_nonneg : 0 ≤ ∑ i ∈ u.support, ‖u i‖ ^ p.toReal :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hsum_zero : ∑ i ∈ u.support, ‖u i‖ ^ p.toReal = 0 := by
      have hpow := congrArg (fun x : ℝ ↦ x ^ p.toReal) hu
      rwa [one_div, Real.rpow_inv_rpow hsum_nonneg hq.ne', Real.zero_rpow hq.ne'] at hpow
    rw [Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)] at hsum_zero
    ext i
    by_cases hi : i ∈ u.support
    · exact norm_eq_zero.mp
        ((Real.rpow_eq_zero (norm_nonneg _) hq.ne').mp (hsum_zero i hi))
    · exact Finsupp.notMem_support_iff.mp hi

private theorem finsuppPNormFun_smul {p : ℝ≥0∞} (hp : 1 ≤ p) (c : 𝕜) (u : ι →₀ 𝕜) :
    finsuppPNormFun (𝕜 := 𝕜) p (c • u) = ‖c‖ * finsuppPNormFun (𝕜 := 𝕜) p u := by
  by_cases hc : c = 0
  · subst hc; simp [finsuppPNormFun_zero hp]
  · by_cases hp_top : p = ⊤
    · subst hp_top
      simp only [finsuppPNormFun_top, Finsupp.support_smul_eq hc, Finsupp.coe_smul, Pi.smul_apply,
        nnNorm_smul]
      have hsup : (u.support.sup fun i ↦ ‖c‖₊ * ‖u i‖₊) =
          ‖c‖₊ * (u.support.sup fun i ↦ ‖u i‖₊) := by
        refine le_antisymm
          (Finset.sup_le fun i hi ↦
            mul_le_mul_of_nonneg_left (Finset.le_sup (f := fun j ↦ ‖u j‖₊) hi) zero_le) ?_
        by_cases hsupp : u.support.Nonempty
        · obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup u.support hsupp (fun i ↦ ‖u i‖₊)
          rw [hmax]; exact Finset.le_sup (f := fun i ↦ ‖c‖₊ * ‖u i‖₊) hi₀
        · rw [Finset.not_nonempty_iff_eq_empty] at hsupp; simp [hsupp]
      rw [hsup, NNReal.coe_mul, coe_nnNorm]
    · have hq : 0 < p.toReal := rpow_toReal_pos hp hp_top
      simp only [finsuppPNormFun_ne_top hp_top, Finsupp.support_smul_eq hc, Finsupp.coe_smul,
        Pi.smul_apply, norm_smul]
      have hsum : ∑ i ∈ u.support, (‖c‖ * ‖u i‖) ^ p.toReal =
          ‖c‖ ^ p.toReal * ∑ i ∈ u.support, ‖u i‖ ^ p.toReal := by
        simp_rw [Real.mul_rpow (norm_nonneg c) (norm_nonneg _), ← Finset.mul_sum]
      rw [hsum, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) _)
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        one_div, Real.rpow_rpow_inv (norm_nonneg c) hq.ne']

end PrivateHelpers

/-- The `p`-norm (`1 ≤ p ≤ ∞`) on the space `ι →₀ 𝕜` of finitely supported functions from `ι` to
`𝕜`, given by `(∑ i, ‖u i‖ ^ p) ^ (1 / p)` for `1 ≤ p < ∞` and `max_i ‖u i‖` for `p = ∞`. -/
noncomputable def finsuppPNorm (𝕜 : Type*) (ι : Type*) [RCLike 𝕜] (p : ℝ≥0∞)
    (hp : 1 ≤ p) : VectorNorm 𝕜 (ι →₀ 𝕜) where
  toFun := finsuppPNormFun (𝕜 := 𝕜) (ι := ι) p
  map_zero' := finsuppPNormFun_zero (𝕜 := 𝕜) (ι := ι) hp
  add_le' := finsuppPNormFun_add_le (𝕜 := 𝕜) hp
  neg' := finsuppPNormFun_neg (𝕜 := 𝕜) p
  eq_zero_of_map_eq_zero' := finsuppPNormFun_eq_zero (𝕜 := 𝕜) hp
  map_smul' := finsuppPNormFun_smul (𝕜 := 𝕜) hp

section PublicAPI

variable {𝕜 : Type*} {ι : Type*} [RCLike 𝕜]

/-- Formula for `finsuppPNorm` when `1 ≤ p < ∞`. -/
theorem finsuppPNorm_apply_of_ne_top {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) (u : ι →₀ 𝕜) :
    finsuppPNorm 𝕜 ι p hp u = (∑ i ∈ u.support, ‖u i‖ ^ p.toReal) ^ (1 / p.toReal) :=
  finsuppPNormFun_ne_top (𝕜 := 𝕜) hp_top u

/-- Formula for `finsuppPNorm` when `p = ∞`. -/
theorem finsuppPNorm_apply_top (hp : 1 ≤ (⊤ : ℝ≥0∞)) (u : ι →₀ 𝕜) :
    finsuppPNorm 𝕜 ι ⊤ hp u = ((u.support.sup fun i ↦ ‖u i‖₊ : ℝ≥0) : ℝ) :=
  finsuppPNormFun_top (𝕜 := 𝕜) u

/-- Evaluation of `finsuppPNorm` over any finite superset `s` of `u.support` for `1 ≤ p < ∞`. -/
theorem finsuppPNorm_apply_eq_sum_of_support_subset {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (u : ι →₀ 𝕜) {s : Finset ι} (hs : u.support ⊆ s) :
    finsuppPNorm 𝕜 ι p hp u = (∑ i ∈ s, ‖u i‖ ^ p.toReal) ^ (1 / p.toReal) := by
  have hq : 0 < p.toReal := rpow_toReal_pos hp hp_top
  rw [finsuppPNorm_apply_of_ne_top hp hp_top, sum_rpow_norm_eq_of_subset hq.ne' u hs]

/-- The `p`-norm of a single supported element `Finsupp.single i a` equals `‖a‖`. -/
@[simp]
theorem finsuppPNorm_single {p : ℝ≥0∞} (hp : 1 ≤ p) (i : ι) (a : 𝕜) :
    finsuppPNorm 𝕜 ι p hp (Finsupp.single i a) = ‖a‖ := by
  by_cases ha : a = 0
  · subst ha; rw [Finsupp.single_zero, (finsuppPNorm 𝕜 ι p hp).map_zero', norm_zero]
  · by_cases hp_top : p = ⊤
    · subst hp_top; rw [finsuppPNorm_apply_top hp, Finsupp.support_single i ha]; simp
    · have hq : 0 < p.toReal := rpow_toReal_pos hp hp_top
      rw [finsuppPNorm_apply_of_ne_top hp hp_top, Finsupp.support_single i ha,
        Finset.sum_singleton, Finsupp.single_eq_same, one_div,
        Real.rpow_rpow_inv (norm_nonneg a) hq.ne']

/-- Every coordinate modulus `‖u i‖` is bounded above by `finsuppPNorm 𝕜 ι p hp u`. -/
theorem norm_apply_le_finsuppPNorm {p : ℝ≥0∞} (hp : 1 ≤ p) (u : ι →₀ 𝕜) (i : ι) :
    ‖u i‖ ≤ finsuppPNorm 𝕜 ι p hp u := by
  by_cases hi : i ∈ u.support
  · by_cases hp_top : p = ⊤
    · subst hp_top; rw [finsuppPNorm_apply_top hp]
      exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j ↦ ‖u j‖₊) hi)
    · have hq : 0 < p.toReal := rpow_toReal_pos hp hp_top
      rw [finsuppPNorm_apply_of_ne_top hp hp_top]
      have hle : ‖u i‖ ^ p.toReal ≤ ∑ j ∈ u.support, ‖u j‖ ^ p.toReal :=
        Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (norm_nonneg (u j)) _) hi
      calc ‖u i‖ = (‖u i‖ ^ p.toReal) ^ p.toReal⁻¹ :=
            (Real.rpow_rpow_inv (norm_nonneg (u i)) hq.ne').symm
        _ = (‖u i‖ ^ p.toReal) ^ (1 / p.toReal) := by rw [one_div]
        _ ≤ (∑ j ∈ u.support, ‖u j‖ ^ p.toReal) ^ (1 / p.toReal) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg (u i)) _) hle (by positivity)
  · rw [Finsupp.notMem_support_iff.mp hi, norm_zero]
    exact (finsuppPNorm 𝕜 ι p hp).nonneg u

/-- The Hamel-basis `p`-norm (`1 ≤ p ≤ ∞`) on a `𝕜`-vector space `E` equipped with a Hamel
basis `b : Module.Basis ι 𝕜 E`, obtained by pulling back `finsuppPNorm` along `b.repr`. -/
noncomputable def hamelPNorm {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    (b : Module.Basis ι 𝕜 E) (p : ℝ≥0∞) (hp : 1 ≤ p) : VectorNorm 𝕜 E :=
  @VectorNorm.induced 𝕜 _ E _ _ (ι →₀ 𝕜)
    (finsuppPNorm 𝕜 ι p hp).toNormedAddCommGroup (finsuppPNorm 𝕜 ι p hp).toNormedSpace b.repr

/-- Evaluation of `hamelPNorm b p hp u` in terms of `finsuppPNorm` on `b.repr u`. -/
@[simp]
theorem hamelPNorm_apply {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    (b : Module.Basis ι 𝕜 E) (p : ℝ≥0∞) (hp : 1 ≤ p) (u : E) :
    hamelPNorm b p hp u = finsuppPNorm 𝕜 ι p hp (b.repr u) :=
  @VectorNorm.induced_apply 𝕜 _ E _ _ (ι →₀ 𝕜)
    (finsuppPNorm 𝕜 ι p hp).toNormedAddCommGroup (finsuppPNorm 𝕜 ι p hp).toNormedSpace b.repr u

/-- Every Hamel basis vector `b i` has unit `hamelPNorm`. -/
theorem hamelPNorm_basis_apply {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    (b : Module.Basis ι 𝕜 E) (p : ℝ≥0∞) (hp : 1 ≤ p) (i : ι) :
    hamelPNorm b p hp (b i) = 1 := by
  rw [hamelPNorm_apply, b.repr_self, finsuppPNorm_single, norm_one]

end PublicAPI

end FinsuppPNorm

section Lemma41

section PrivateLemma41

variable {𝕜 : Type*} {ι : Type*} [RCLike 𝕜]

private theorem finsupp_finset_sum_apply {α : Type*} (s : Finset α) (f : α → (ι →₀ 𝕜)) (i : ι) :
    (∑ m ∈ s, f m) i = ∑ m ∈ s, f m i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

private theorem finset_sum_single_k_apply (s : Finset ℕ) (k : ℕ ↪ ι) (c : ℕ → 𝕜) {m : ℕ}
    (hm : m ∈ s) : (∑ m' ∈ s, Finsupp.single (k m') (c m')) (k m) = c m := by
  rw [finsupp_finset_sum_apply, Finset.sum_eq_single m
    (fun m' _ hm' ↦ Finsupp.single_eq_of_ne (fun h ↦ hm' (k.injective h.symm)))
    (fun hm_not ↦ False.elim (hm_not hm)), Finsupp.single_eq_same]

private noncomputable def incompletenessSeq (k : ℕ ↪ ι) (q : ℝ) (n : ℕ) : ι →₀ 𝕜 :=
  ∑ m ∈ Finset.range (n + 1), Finsupp.single (k m) ((((m + 1 : ℝ) ^ (-2 / q) : ℝ) : 𝕜))

private theorem incompletenessSeq_apply_of_le (k : ℕ ↪ ι) (q : ℝ) {j n : ℕ} (hjn : j ≤ n) :
    incompletenessSeq (𝕜 := 𝕜) k q n (k j) = (((j + 1 : ℝ) ^ (-2 / q) : ℝ) : 𝕜) :=
  finset_sum_single_k_apply (Finset.range (n +
    1)) k _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn))

private theorem incompletenessSeq_sub_norm {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (k : ℕ ↪ ι) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    finsuppPNorm 𝕜 ι p hp
        (incompletenessSeq (𝕜 := 𝕜) k p.toReal n₂ - incompletenessSeq (𝕜 := 𝕜) k p.toReal n₁) =
      (∑ m ∈ Finset.Ico (n₁ + 1) (n₂ + 1), (m + 1 : ℝ) ^ (-2 : ℝ)) ^ (1 / p.toReal) := by
  classical
  have hq : 0 < p.toReal := rpow_toReal_pos hp hp_top
  let q := p.toReal
  let s : Finset ℕ := Finset.Ico (n₁ + 1) (n₂ + 1)
  have hdiff : incompletenessSeq (𝕜 := 𝕜) k q n₂ - incompletenessSeq (𝕜 := 𝕜) k q n₁ =
      ∑ m ∈ s, Finsupp.single (k m) ((((m + 1 : ℝ) ^ (-2 / q) : ℝ) : 𝕜)) := by
    have hsplit := Finset.sum_range_add_sum_Ico
      (fun m ↦ Finsupp.single (k m) ((((m + 1 : ℝ) ^ (-2 / q) : ℝ) : 𝕜)))
      (Nat.succ_le_succ hn)
    simp only [incompletenessSeq, s]
    exact sub_eq_of_eq_add' hsplit.symm
  have hsupp : (incompletenessSeq (𝕜 := 𝕜) k q n₂ - incompletenessSeq (𝕜 := 𝕜) k q n₁).support ⊆
      s.image k := by
    intro i hi
    rw [hdiff, Finsupp.mem_support_iff, finsupp_finset_sum_apply] at hi
    obtain ⟨m, hm, hm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    refine Finset.mem_image.mpr ⟨m, hm, ?_⟩
    by_contra hne
    exact hm_ne (Finsupp.single_eq_of_ne (Ne.symm hne))
  rw [finsuppPNorm_apply_eq_sum_of_support_subset hp hp_top _ hsupp,
    Finset.sum_image k.injective.injOn]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [hdiff, finset_sum_single_k_apply s k _ hm]
  have hm_pos : 0 < (m + 1 : ℝ) := by positivity
  simp only [RCLike.norm_ofReal, abs_of_pos (Real.rpow_pos_of_pos hm_pos _)]
  rw [← Real.rpow_mul hm_pos.le, div_mul_cancel₀ _ hq.ne']

end PrivateLemma41

/-- If `ι` is infinite and `1 ≤ p < ∞`, then `(ι →₀ 𝕜, ‖·‖_p)` is not a Banach space. -/
theorem lemma4_1_a (𝕜 : Type*) (ι : Type*) [RCLike 𝕜] [Infinite ι]
    (p : ℝ≥0∞) (hp : 1 ≤ p) (hp_top : p ≠ ⊤) :
    ¬ @CompleteSpace (ι →₀ 𝕜) (finsuppPNorm 𝕜 ι p hp).toNormedAddCommGroup.toUniformSpace := by
  intro hcomp
  let _ := (finsuppPNorm 𝕜 ι p hp).toNormedAddCommGroup
  have hq : 0 < p.toReal := rpow_toReal_pos hp hp_top
  let k : ℕ ↪ ι := Infinite.natEmbedding ι
  let u : ℕ → ι →₀ 𝕜 := incompletenessSeq (𝕜 := 𝕜) k p.toReal
  have hsumm : Summable (fun m : ℕ ↦ (m + 1 : ℝ) ^ (-2 : ℝ)) := by
    have hbase : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ)) :=
      (Real.summable_nat_rpow (p := -2)).mpr (by norm_num)
    simpa [Nat.cast_add_one] using (summable_nat_add_iff 1).mpr hbase
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hsumm.hasSum.tendsto_sum_nat.cauchySeq
      (ε ^ p.toReal) (Real.rpow_pos_of_pos hε _)
    refine ⟨N, fun n₁ hn₁ n₂ hn₂ ↦ ?_⟩
    wlog hle : n₁ ≤ n₂ generalizing n₁ n₂
    · rw [dist_comm]; exact this n₂ hn₂ n₁ hn₁ (le_of_not_ge hle)
    have hsum_eq : ∑ m ∈ Finset.Ico (n₁ + 1) (n₂ + 1), (m + 1 : ℝ) ^ (-2 : ℝ) =
        (∑ m ∈ Finset.range (n₂ + 1), (m + 1 : ℝ) ^ (-2 : ℝ)) -
          (∑ m ∈ Finset.range (n₁ + 1), (m + 1 : ℝ) ^ (-2 : ℝ)) :=
      (sub_eq_of_eq_add' (Finset.sum_range_add_sum_Ico
        (fun m : ℕ ↦ (m + 1 : ℝ) ^ (-2 : ℝ)) (Nat.succ_le_succ hle)).symm).symm
    have hnonneg : 0 ≤ ∑ m ∈ Finset.Ico (n₁ + 1) (n₂ + 1), (m + 1 : ℝ) ^ (-2 : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hlt : ∑ m ∈ Finset.Ico (n₁ + 1) (n₂ + 1), (m + 1 : ℝ) ^ (-2 : ℝ) < ε ^ p.toReal := by
      have hd := hN (n₂ + 1) (by omega) (n₁ + 1) (by omega)
      rw [Real.dist_eq, abs_of_nonneg (by rwa [← hsum_eq])] at hd; rwa [hsum_eq]
    change finsuppPNorm 𝕜 ι p hp (u n₁ - u n₂) < ε
    rw [← (finsuppPNorm 𝕜 ι p hp).neg', neg_sub,
      incompletenessSeq_sub_norm (𝕜 := 𝕜) hp hp_top k hle]
    calc ((∑ m ∈ Finset.Ico (n₁ + 1) (n₂ + 1), (m + 1 : ℝ) ^ (-2 : ℝ)) ^ (1 / p.toReal))
      _ < (ε ^ p.toReal) ^ (1 / p.toReal) := Real.rpow_lt_rpow hnonneg hlt (by positivity)
      _ = ε := by rw [one_div, Real.rpow_rpow_inv hε.le hq.ne']
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hv_coord : ∀ j : ℕ, v (k j) = (((j + 1 : ℝ) ^ (-2 / p.toReal) : ℝ) : 𝕜) := by
    intro j
    let c : 𝕜 := (((j + 1 : ℝ) ^ (-2 / p.toReal) : ℝ) : 𝕜)
    suffices h0 : ‖c - v (k j)‖ = 0 from (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv ε hε
    let n := max N j
    have hdiff_j : (u n - v) (k j) = c - v (k j) := by
      dsimp only [u]
      rw [Finsupp.sub_apply, incompletenessSeq_apply_of_le (𝕜 := 𝕜) k p.toReal (le_max_right N j)]
    calc ‖c - v (k j)‖ = ‖(u n - v) (k j)‖ := by rw [hdiff_j]
      _ ≤ finsuppPNorm 𝕜 ι p hp (u n - v) := norm_apply_le_finsuppPNorm hp (u n - v) (k j)
      _ ≤ ε := (hN n (le_max_left N j)).le
      _ = 0 + ε := (zero_add ε).symm
  have hsub : Set.range k ⊆ v.support := by
    rintro _ ⟨j, rfl⟩
    simp only [Finset.mem_coe, Finsupp.mem_support_iff, hv_coord j]
    exact_mod_cast (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < j + 1) (-2 / p.toReal)).ne'
  exact (Set.infinite_range_of_injective k.injective) (v.support.finite_toSet.subset hsub)

section PrivateSeparable

variable {𝕜 : Type*} {ι : Type*} [RCLike 𝕜]

private noncomputable def ratScalar (a b : ℚ) : 𝕜 :=
  algebraMap ℝ 𝕜 (a : ℝ) + RCLike.I * algebraMap ℝ 𝕜 (b : ℝ)

private theorem exists_ratScalar_near (z : 𝕜) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ab : ℚ × ℚ, ‖z - ratScalar (𝕜 := 𝕜) ab.1 ab.2‖ < δ := by
  have hδ2 : 0 < δ / 2 := half_pos hδ
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (sub_lt_self (RCLike.re z) hδ2)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (sub_lt_self (RCLike.im z) hδ2)
  refine ⟨(a, b), ?_⟩
  have hre : |RCLike.re z - (a : ℝ)| < δ / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have him : |RCLike.im z - (b : ℝ)| < δ / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hI_le : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
    rcases RCLike.I_mul_I (K := 𝕜) with h0 | h1
    · simp [h0]
    · have hsq : ‖(RCLike.I : 𝕜)‖ ^ 2 = 1 := by
        rw [← norm_pow, sq, h1, norm_neg, norm_one]
      nlinarith [norm_nonneg (RCLike.I : 𝕜)]
  have hdecomp : z - ratScalar (𝕜 := 𝕜) a b =
      algebraMap ℝ 𝕜 (RCLike.re z - (a : ℝ)) +
        RCLike.I * algebraMap ℝ 𝕜 (RCLike.im z - (b : ℝ)) := by
    rw [map_sub, map_sub]; conv_lhs => rw [← RCLike.re_add_im z]
    simp only [ratScalar]; ring
  rw [hdecomp]
  calc ‖algebraMap ℝ 𝕜 (RCLike.re z - (a : ℝ)) +
          RCLike.I * algebraMap ℝ 𝕜 (RCLike.im z - (b : ℝ))‖
    _ ≤ |RCLike.re z - (a : ℝ)| + ‖(RCLike.I : 𝕜)‖ * |RCLike.im z - (b : ℝ)| := by
        have htri := norm_add_le (algebraMap ℝ 𝕜 (RCLike.re z - (a : ℝ)))
          (RCLike.I * algebraMap ℝ 𝕜 (RCLike.im z - (b : ℝ)))
        rwa [RCLike.norm_ofReal, norm_mul, RCLike.norm_ofReal] at htri
    _ ≤ |RCLike.re z - (a : ℝ)| + 1 * |RCLike.im z - (b : ℝ)| := by gcongr
    _ < δ := by linarith

private noncomputable def embedRatList (l : List (ι × ℚ × ℚ)) : ι →₀ 𝕜 :=
  (l.map fun p ↦ Finsupp.single p.1 (ratScalar (𝕜 := 𝕜) p.2.1 p.2.2)).sum

private theorem embedRatList_eq_sum (s : Finset ι) (ab : ι → ℚ × ℚ) :
    embedRatList (𝕜 := 𝕜) (s.toList.map fun i ↦ (i, ab i)) =
      ∑ i ∈ s, Finsupp.single i (ratScalar (𝕜 := 𝕜) (ab i).1 (ab i).2) := by
  simp only [embedRatList, List.map_map, Function.comp_def]
  exact Finset.sum_map_toList s fun i ↦ Finsupp.single i (ratScalar (𝕜 := 𝕜) (ab i).1 (ab i).2)

/-- For any countable index type `ι` and `1 ≤ p ≤ ∞`, `(ι →₀ 𝕜, ‖·‖_p)` is separable. -/
theorem finsuppPNorm_separable_of_countable [Countable ι] {p : ℝ≥0∞} (hp : 1 ≤ p) :
    @TopologicalSpace.SeparableSpace (ι →₀ 𝕜)
      (finsuppPNorm 𝕜 ι p hp).toNormedAddCommGroup.toUniformSpace.toTopologicalSpace := by
  let _ := (finsuppPNorm 𝕜 ι p hp).toNormedAddCommGroup
  refine @TopologicalSpace.SeparableSpace.of_denseRange (ι →₀ 𝕜)
    (finsuppPNorm 𝕜 ι p hp).toNormedAddCommGroup.toUniformSpace.toTopologicalSpace
    (List (ι × ℚ × ℚ)) _ (embedRatList (𝕜 := 𝕜) (ι := ι)) ?_
  rw [Metric.denseRange_iff]
  intro u ε hε
  by_cases hu : u = 0
  · refine ⟨[], ?_⟩; simp [hu, embedRatList, hε]
  · have hcard_pos : 0 < u.support.card := Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr hu)
    let δ : ℝ := ε / (u.support.card : ℝ)
    have hδ : 0 < δ := div_pos hε (Nat.cast_pos.mpr hcard_pos)
    choose ab hab using fun i : ι ↦ exists_ratScalar_near (𝕜 := 𝕜) (u i) hδ
    let f : ι →₀ 𝕜 := ∑ i ∈ u.support, Finsupp.single i (ratScalar (𝕜 := 𝕜) (ab i).1 (ab i).2)
    have hf_apply : ∀ i ∈ u.support, f i = ratScalar (𝕜 := 𝕜) (ab i).1 (ab i).2 := by
      intro i hi
      simp only [f, finsupp_finset_sum_apply]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ Finsupp.single_eq_of_ne hji.symm)
        (fun hi_not ↦ False.elim (hi_not hi)), Finsupp.single_eq_same]
    have hsupp_sub : (u - f).support ⊆ u.support := by
      intro i hi
      rw [Finsupp.mem_support_iff, Finsupp.sub_apply] at hi
      by_contra hi_not
      have hfi : f i = 0 := by
        simp only [f, finsupp_finset_sum_apply]
        exact Finset.sum_eq_zero fun j hj ↦ Finsupp.single_eq_of_ne (fun h ↦ hi_not (h ▸ hj))
      exact hi (by simp [Finsupp.notMem_support_iff.mp hi_not, hfi])
    refine ⟨u.support.toList.map fun i ↦ (i, ab i), ?_⟩
    rw [embedRatList_eq_sum u.support ab]
    change finsuppPNorm 𝕜 ι p hp (u - f) < ε
    by_cases hp_top : p = ⊤
    · subst hp_top
      rw [finsuppPNorm_apply_top]
      have hδ_le : δ ≤ ε := div_le_self hε.le (by exact_mod_cast hcard_pos)
      have hsup_lt : ((u - f).support.sup fun i ↦ ‖(u - f) i‖₊) < ⟨ε, hε.le⟩ := by
        rw [Finset.sup_lt_iff (show (0 : ℝ≥0) < ⟨ε, hε.le⟩ from hε)]
        intro i hi
        change ‖(u - f) i‖ < ε
        have hi' : i ∈ u.support := hsupp_sub hi
        rw [Finsupp.sub_apply, hf_apply i hi']
        exact (hab i).trans_le hδ_le
      exact hsup_lt
    · have hq_one : 1 ≤ p.toReal := rpow_toReal_ge_one hp hp_top
      have hq_pos : 0 < p.toReal := by linarith
      rw [finsuppPNorm_apply_eq_sum_of_support_subset hp hp_top _ hsupp_sub]
      have hsum_lt : ∑ i ∈ u.support, ‖(u - f) i‖ ^ p.toReal <
          ∑ _i ∈ u.support, δ ^ p.toReal :=
        Finset.sum_lt_sum_of_nonempty (Finsupp.support_nonempty_iff.mpr hu) fun i hi ↦ by
          rw [Finsupp.sub_apply, hf_apply i hi]
          exact Real.rpow_lt_rpow (norm_nonneg _) (hab i) hq_pos
      have hcard_ge_one : (1 : ℝ) ≤ (u.support.card : ℝ) := by exact_mod_cast hcard_pos
      have hcard_rpow : (u.support.card : ℝ) ^ (1 / p.toReal) ≤ (u.support.card : ℝ) := by
        have hexp : 1 / p.toReal ≤ 1 := div_le_one_of_le₀ hq_one hq_pos.le
        simpa using Real.rpow_le_rpow_of_exponent_le hcard_ge_one hexp
      calc (∑ i ∈ u.support, ‖(u - f) i‖ ^ p.toReal) ^ (1 / p.toReal)
        _ < ((u.support.card : ℝ) * δ ^ p.toReal) ^ (1 / p.toReal) := by
          simpa [Finset.sum_const, nsmul_eq_mul] using
            Real.rpow_lt_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              hsum_lt (by positivity)
        _ = (u.support.card : ℝ) ^ (1 / p.toReal) * δ := by
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hδ.le _),
            one_div, Real.rpow_rpow_inv hδ.le hq_pos.ne']
        _ ≤ (u.support.card : ℝ) * δ := mul_le_mul_of_nonneg_right hcard_rpow hδ.le
        _ = ε := mul_div_cancel₀ ε (Nat.cast_ne_zero.mpr hcard_pos.ne')

end PrivateSeparable

/-- For any index type `ι` and `1 ≤ p ≤ ∞`, `(ι →₀ 𝕜, ‖·‖_p)` is separable iff `ι` is countable. -/
theorem finsuppPNorm_separable_iff_countable (𝕜 : Type*) (ι : Type*) [RCLike 𝕜]
    (p : ℝ≥0∞) (hp : 1 ≤ p) :
    @TopologicalSpace.SeparableSpace (ι →₀ 𝕜)
      (finsuppPNorm 𝕜 ι p hp).toNormedAddCommGroup.toUniformSpace.toTopologicalSpace ↔
      Countable ι := by
  classical
  constructor
  · intro hsep
    by_contra huncount
    let _ := (finsuppPNorm 𝕜 ι p hp).toNormedAddCommGroup
    obtain ⟨A, hA_count, hA_dense⟩ :=
      @TopologicalSpace.exists_countable_dense (ι →₀ 𝕜) _ hsep
    rw [Metric.dense_iff] at hA_dense
    have hex : ∀ i : ι, ∃ w ∈ A, dist w (Finsupp.single i (1 : 𝕜)) < 1 / 2 := fun i ↦ by
      obtain ⟨w, hw_ball, hw_mem⟩ := hA_dense (Finsupp.single i (1 : 𝕜)) (1 / 2) (by norm_num)
      exact ⟨w, hw_mem, Metric.mem_ball.mp hw_ball⟩
    choose w hw_mem hw_dist using hex
    have hinj : Function.Injective (fun i : ι ↦ (⟨w i, hw_mem i⟩ : A)) := by
      intro i j hij
      have hwij : w i = w j := congrArg Subtype.val hij
      by_contra hne
      have hge_one : (1 : ℝ) ≤ finsuppPNorm 𝕜 ι p hp
          (Finsupp.single i (1 : 𝕜) - Finsupp.single j (1 : 𝕜)) := by
        have hle := norm_apply_le_finsuppPNorm (𝕜 := 𝕜) (ι := ι) hp
          (Finsupp.single i (1 : 𝕜) - Finsupp.single j (1 : 𝕜)) i
        simpa [hne] using hle
      have htri : finsuppPNorm 𝕜 ι p hp
          (Finsupp.single i (1 : 𝕜) - Finsupp.single j (1 : 𝕜)) ≤
          dist (w i) (Finsupp.single i (1 : 𝕜)) + dist (w j) (Finsupp.single j (1 : 𝕜)) := by
        have hrew : Finsupp.single i (1 : 𝕜) - Finsupp.single j (1 : 𝕜) =
            (Finsupp.single i (1 : 𝕜) - w i) + (w j - Finsupp.single j (1 : 𝕜)) := by
          rw [hwij]; abel
        rw [hrew, dist_comm (w i)]
        exact (finsuppPNorm 𝕜 ι p hp).add_le' _ _
      have hlt_one := add_lt_add (hw_dist i) (hw_dist j)
      linarith
    have := hA_count.to_subtype
    exact huncount hinj.countable
  · intro hcount
    exact finsuppPNorm_separable_of_countable hp

/-- **Lemma 4.1(b)**: For any index type `ι` and `1 ≤ p ≤ ∞` (in particular
infinite `ι` and `1 ≤ p < ∞`), `(ι →₀ 𝕜, ‖·‖_p)` is separable if and only if `ι` is countable. -/
theorem lemma4_1_b (𝕜 : Type*) (ι : Type*) [RCLike 𝕜]
    (p : ℝ≥0∞) (hp : 1 ≤ p) :
    @TopologicalSpace.SeparableSpace (ι →₀ 𝕜)
      (finsuppPNorm 𝕜 ι p hp).toNormedAddCommGroup.toUniformSpace.toTopologicalSpace ↔
      Countable ι :=
  finsuppPNorm_separable_iff_countable 𝕜 ι p hp

end Lemma41

end Papers.arxiv_2508_15686
