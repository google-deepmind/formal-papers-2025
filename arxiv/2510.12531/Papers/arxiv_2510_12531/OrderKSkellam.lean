module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Cinque, Enzo Orsingher,
   "Interacting point processes", arXiv:2510.12531, https://arxiv.org/abs/2510.12531, DOI:
   https://doi.org/10.1007/s10959-026-01502-8. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12531.GeneralizedSkellam

import Mathlib.Data.Fintype.Sum
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Interacting Generalized Skellam Processes of Order `K` (Remark 2.5)

Formalizes Remark 2.5 (lines 441–452) of Cinque and Orsingher (*Interacting point processes*,
`arXiv:2510.12531v1`) for symmetric jump sets `orderKJumpSet K = {-K, ..., -1, 1, ..., K}` and
migration steps `Finset.Icc 1 K`:
- order-`K` generalized Skellam components `S₁^K` (`orderKSkellamSum₁`), `S₂^K`
  (`orderKSkellamSum₂`), and migration process `S^N` (`orderKMigrationSkellam`);
- `IsGeneralizedSkellamProcess` proofs for `S₁^K`, `S₂^K`, and `S^N`, plus mutual independence of
  `(S₁^K, S₂^K, N^I, S^N)` (`orderK_components_iIndepFun`);
- order-`K` finite-dimensional and marginal decomposition (`identDistrib_finset_orderK`,
  `identDistrib_eval_orderK`) and symmetric marginal generalized Skellam laws
  (`orderK_marginal_fst`, `orderK_marginal_snd`).

## Source correspondence

- Remark 2.5 (Interacting Skellam processes of order $K$), lines 441–452.

## Formalization Notes

- Remark 2.5 (`arXiv:2510.12531v1`, line 444): inner subscript $h \ne 0$ is a typographical slip
  for $k \ne 0$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2510_12531

/-! ### Interacting Skellam processes of order `K` (Remark 2.5) -/

/-- Jump set `{-K, ..., -1, 1, ..., K}` of a generalized Skellam process of order `K`. -/
@[expose]
def orderKJumpSet (K : ℕ) : Finset ℤ := (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0

theorem zero_notMem_orderKJumpSet (K : ℕ) : (0 : ℤ) ∉ orderKJumpSet K :=
  Finset.notMem_erase 0 _

lemma orderKPosMem {K h : ℕ} (hh : h ∈ Finset.Icc 1 K) : (h : ℤ) ∈ orderKJumpSet K := by
  have := Finset.mem_Icc.mp hh
  exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

lemma orderKNegMem {K h : ℕ} (hh : h ∈ Finset.Icc 1 K) : -(h : ℤ) ∈ orderKJumpSet K := by
  have := Finset.mem_Icc.mp hh
  exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

/-- Order-`K` generalized Skellam component `S₁^K` in Remark 2.5 (with initial value `n₁`). -/
@[expose]
def orderKSkellamSum₁ (n₁ : ℤ) (K : ℕ) (N₁I : orderKJumpSet K → ℕ) : ℤ :=
  n₁ + ∑ h : Finset.Icc 1 K, (h.1 : ℤ) *
    ((N₁I ⟨(h.1 : ℤ), orderKPosMem h.2⟩ : ℤ) - (N₁I ⟨-(h.1 : ℤ), orderKNegMem h.2⟩ : ℤ))

/-- Order-`K` generalized Skellam component `S₂^K` in Remark 2.5 (with initial value `n₂`). -/
@[expose]
def orderKSkellamSum₂ (n₂ : ℤ) (K : ℕ) (N₂I : orderKJumpSet K → ℕ) : ℤ :=
  orderKSkellamSum₁ n₂ K N₂I

/-- Order-`K` migration Skellam component `S^N` in Remark 2.5. -/
@[expose]
def orderKMigrationSkellam (K : ℕ) (N₁N N₂N : Finset.Icc 1 K → ℕ) : ℤ :=
  ∑ h : Finset.Icc 1 K, (h.1 : ℤ) * ((N₂N h : ℤ) - (N₁N h : ℤ))

/-- Jump rate of `orderKMigrationSkellam` on `orderKJumpSet K`. -/
@[expose]
def orderKMigrationRate (eta₁₂ eta₂₁ : ℕ → ℝ → ℝ) (m : ℤ) (t : ℝ) : ℝ :=
  if 0 < m then eta₂₁ m.natAbs t else eta₁₂ m.natAbs t

private lemma mem_Icc_natAbs_of_mem_orderK {K : ℕ} {m : ℤ} (hm : m ∈ orderKJumpSet K) :
    m.natAbs ∈ Finset.Icc 1 K := by
  simp only [orderKJumpSet, Finset.mem_erase, Finset.mem_Icc] at hm
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private def orderKJumpSetEquiv (K : ℕ) :
    Finset.Icc 1 K ⊕ Finset.Icc 1 K ≃ orderKJumpSet K where
  toFun := Sum.elim (fun h ↦ ⟨(h.1 : ℤ), orderKPosMem h.2⟩)
    (fun h ↦ ⟨-(h.1 : ℤ), orderKNegMem h.2⟩)
  invFun m := if 0 < m.1 then Sum.inl ⟨m.1.natAbs, mem_Icc_natAbs_of_mem_orderK m.2⟩
    else Sum.inr ⟨m.1.natAbs, mem_Icc_natAbs_of_mem_orderK m.2⟩
  left_inv := by
    rintro (⟨h, hh⟩ | ⟨h, hh⟩) <;> have := Finset.mem_Icc.mp hh <;> dsimp <;> split_ifs <;>
      first | simp | omega
  right_inv := by
    rintro ⟨m, hm⟩; dsimp; split_ifs with hpos
    · exact Subtype.ext (Int.ofNat_natAbs_of_nonneg hpos.le)
    · exact Subtype.ext (neg_eq_iff_eq_neg.mpr (Int.ofNat_natAbs_of_nonpos (le_of_not_gt hpos)))

private lemma orderKJumpSet_sum_eq (K : ℕ) (f : orderKJumpSet K → ℤ) :
    (∑ h : orderKJumpSet K, (h.1 : ℤ) * f h) =
      ∑ h : Finset.Icc 1 K, (h.1 : ℤ) *
        (f ⟨(h.1 : ℤ), orderKPosMem h.2⟩ - f ⟨-(h.1 : ℤ), orderKNegMem h.2⟩) := by
  rw [← (orderKJumpSetEquiv K).sum_comp, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ ↦ ?_; dsimp [orderKJumpSetEquiv]; ring

/-- Algebraic reduction of `(2.20)`–`(2.21)` to Remark 2.5's order-`K` decomposition. -/
theorem orderK_sum_eq (n₁ n₂ : ℤ) (K : ℕ) (N₁I N₂I : orderKJumpSet K → ℕ)
    (NI : orderKJumpSet K → orderKJumpSet K → ℕ) (N₁N N₂N : Finset.Icc 1 K → ℕ) :
    bidimGeneralizedSkellamSum₁ n₁ (orderKJumpSet K) (orderKJumpSet K)
        (Finset.Icc 1 K) (Finset.Icc 1 K) N₁I NI N₁N N₂N =
      orderKSkellamSum₁ n₁ K N₁I +
        (∑ h : orderKJumpSet K, ∑ k : orderKJumpSet K, (h.1 : ℤ) * (NI h k : ℤ)) +
        orderKMigrationSkellam K N₁N N₂N ∧
    bidimGeneralizedSkellamSum₂ n₂ (orderKJumpSet K) (orderKJumpSet K)
        (Finset.Icc 1 K) (Finset.Icc 1 K) N₂I NI N₁N N₂N =
      orderKSkellamSum₂ n₂ K N₂I +
        (∑ h : orderKJumpSet K, ∑ k : orderKJumpSet K, (k.1 : ℤ) * (NI h k : ℤ)) -
        orderKMigrationSkellam K N₁N N₂N := by
  have hNI₁ : (∑ h : orderKJumpSet K, (h.1 : ℤ) * ∑ k : orderKJumpSet K, (NI h k : ℤ)) =
      ∑ h : orderKJumpSet K, ∑ k : orderKJumpSet K, (h.1 : ℤ) * (NI h k : ℤ) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  have hNI₂ : (∑ k : orderKJumpSet K, (k.1 : ℤ) * ∑ h : orderKJumpSet K, (NI h k : ℤ)) =
      ∑ h : orderKJumpSet K, ∑ k : orderKJumpSet K, (k.1 : ℤ) * (NI h k : ℤ) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  constructor
  · rw [bidimGeneralizedSkellamSum₁_def, hNI₁, orderKJumpSet_sum_eq]
    dsimp only [orderKSkellamSum₁, orderKMigrationSkellam]
    simp only [mul_sub, Finset.sum_sub_distrib, neg_mul, Finset.sum_neg_distrib]; ring
  · rw [bidimGeneralizedSkellamSum₂_def, hNI₂, orderKJumpSet_sum_eq]
    dsimp only [orderKSkellamSum₂, orderKSkellamSum₁, orderKMigrationSkellam]
    simp only [mul_sub, Finset.sum_sub_distrib, neg_mul, Finset.sum_neg_distrib]; ring

/-- Component codomain family for `orderK_components_iIndepFun`. -/
@[expose]
def OrderKComponent : Fin 4 → Type
  | ⟨0, _⟩ => ℝ≥0 → ℤ
  | ⟨1, _⟩ => ℝ≥0 → ℤ
  | ⟨2, _⟩ => ℝ≥0 → ℤ × ℤ
  | ⟨3, _⟩ => ℝ≥0 → ℤ

instance instMeasurableSpaceOrderKComponent (k : Fin 4) : MeasurableSpace (OrderKComponent k) :=
  match k with
  | ⟨0, _⟩ => inferInstanceAs (MeasurableSpace (ℝ≥0 → ℤ))
  | ⟨1, _⟩ => inferInstanceAs (MeasurableSpace (ℝ≥0 → ℤ))
  | ⟨2, _⟩ => inferInstanceAs (MeasurableSpace (ℝ≥0 → ℤ × ℤ))
  | ⟨3, _⟩ => inferInstanceAs (MeasurableSpace (ℝ≥0 → ℤ))

/-- Component `S₁^K` of Remark 2.5 is a generalized Skellam process of order `K`. -/
theorem orderKSkellamSum₁_isGeneralizedSkellamProcess {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} [IsProbabilityMeasure Q] {n₁ : ℤ} {K : ℕ} {lam₁ : ℤ → ℝ → ℝ}
    {delta₂ : ℝ → ℝ} {N₁I : orderKJumpSet K → ℝ → Ω' → ℕ}
    (hlam₁ : ∀ h ∈ orderKJumpSet K, ∀ r ≥ 0, 0 ≤ lam₁ h r) (hdelta₂ : ∀ r ≥ 0, 0 ≤ delta₂ r)
    (hN₁I : ∀ h : orderKJumpSet K,
      IsNonhomogeneousPoissonProcess Q (N₁I h) (fun r ↦ lam₁ h.1 r * delta₂ r))
    (hind : iIndepFun (fun (h : orderKJumpSet K) ω' (t : ℝ≥0) ↦ N₁I h t ω') Q) :
    IsGeneralizedSkellamProcess Q (fun t ω' ↦ orderKSkellamSum₁ n₁ K (N₁I · t ω'))
      n₁ (orderKJumpSet K) (fun h r ↦ lam₁ h r * delta₂ r) := by
  have heq : (fun t ω' ↦ orderKSkellamSum₁ n₁ K (N₁I · t ω')) =
      fun t ω' ↦ n₁ + ∑ h : orderKJumpSet K, (h.1 : ℤ) * (N₁I h t ω' : ℤ) := by
    ext t ω'; simp only [orderKSkellamSum₁, orderKJumpSet_sum_eq]
  rw [heq]
  exact isGeneralizedSkellamProcess_of_iIndepFun_poisson n₁
    (fun h hh r hr ↦ mul_nonneg (hlam₁ h hh r hr) (hdelta₂ r hr)) hN₁I hind

/-- Component `S₂^K` of Remark 2.5 is a generalized Skellam process of order `K`. -/
theorem orderKSkellamSum₂_isGeneralizedSkellamProcess {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} [IsProbabilityMeasure Q] {n₂ : ℤ} {K : ℕ} {delta₁ : ℝ → ℝ}
    {lam₂ : ℤ → ℝ → ℝ} {N₂I : orderKJumpSet K → ℝ → Ω' → ℕ}
    (hdelta₁ : ∀ r ≥ 0, 0 ≤ delta₁ r) (hlam₂ : ∀ k ∈ orderKJumpSet K, ∀ r ≥ 0, 0 ≤ lam₂ k r)
    (hN₂I : ∀ k : orderKJumpSet K,
      IsNonhomogeneousPoissonProcess Q (N₂I k) (fun r ↦ delta₁ r * lam₂ k.1 r))
    (hind : iIndepFun (fun (k : orderKJumpSet K) ω' (t : ℝ≥0) ↦ N₂I k t ω') Q) :
    IsGeneralizedSkellamProcess Q (fun t ω' ↦ orderKSkellamSum₂ n₂ K (N₂I · t ω'))
      n₂ (orderKJumpSet K) (fun k r ↦ delta₁ r * lam₂ k r) := by
  have heq : (fun t ω' ↦ orderKSkellamSum₂ n₂ K (N₂I · t ω')) =
      fun t ω' ↦ n₂ + ∑ k : orderKJumpSet K, (k.1 : ℤ) * (N₂I k t ω' : ℤ) := by
    ext t ω'; simp only [orderKSkellamSum₂, orderKSkellamSum₁, orderKJumpSet_sum_eq]
  rw [heq]
  exact isGeneralizedSkellamProcess_of_iIndepFun_poisson n₂
    (fun k hk r hr ↦ mul_nonneg (hdelta₁ r hr) (hlam₂ k hk r hr)) hN₂I hind

/-- Migration component `S^N` of Remark 2.5 is a generalized Skellam process of order `K`. -/
theorem orderKMigrationSkellam_isGeneralizedSkellamProcess {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} [IsProbabilityMeasure Q] {K : ℕ} {eta₁₂ eta₂₁ : ℕ → ℝ → ℝ}
    {N₁N N₂N : Finset.Icc 1 K → ℝ → Ω' → ℕ}
    (he₁₂ : ∀ h ∈ Finset.Icc 1 K, ∀ r ≥ 0, 0 ≤ eta₁₂ h r)
    (he₂₁ : ∀ k ∈ Finset.Icc 1 K, ∀ r ≥ 0, 0 ≤ eta₂₁ k r)
    (hN₁N : ∀ h : Finset.Icc 1 K, IsNonhomogeneousPoissonProcess Q (N₁N h) (eta₁₂ h.1))
    (hN₂N : ∀ k : Finset.Icc 1 K, IsNonhomogeneousPoissonProcess Q (N₂N k) (eta₂₁ k.1))
    (hind : iIndepFun (fun (c : Finset.Icc 1 K ⊕ Finset.Icc 1 K) ω' (t : ℝ≥0) ↦
      Sum.elim N₁N N₂N c t ω') Q) :
    IsGeneralizedSkellamProcess Q (fun t ω' ↦ orderKMigrationSkellam K (N₁N · t ω') (N₂N · t ω'))
      0 (orderKJumpSet K) (orderKMigrationRate eta₁₂ eta₂₁) := by
  let e := orderKJumpSetEquiv K
  let swapSum := Equiv.sumComm (Finset.Icc 1 K) (Finset.Icc 1 K)
  let ιMap : orderKJumpSet K ≃ Finset.Icc 1 K ⊕ Finset.Icc 1 K := e.symm.trans swapSum
  let M : orderKJumpSet K → ℝ → Ω' → ℕ := fun m ↦ Sum.elim N₁N N₂N (ιMap m)
  have hM : ∀ m : orderKJumpSet K,
      IsNonhomogeneousPoissonProcess Q (M m) (orderKMigrationRate eta₁₂ eta₂₁ m.1) := by
    rintro ⟨m, hm⟩
    have hm_in := mem_Icc_natAbs_of_mem_orderK hm
    by_cases hpos : 0 < m
    · have hmap : ιMap ⟨m, hm⟩ = Sum.inr ⟨m.natAbs, hm_in⟩ := by
        dsimp [ιMap, swapSum, e, orderKJumpSetEquiv]; split_ifs; rfl
      have hr : orderKMigrationRate eta₁₂ eta₂₁ m = eta₂₁ m.natAbs := by
        funext t; dsimp [orderKMigrationRate]; split_ifs; rfl
      have hMeq : M ⟨m, hm⟩ = N₂N ⟨m.natAbs, hm_in⟩ := by dsimp [M]; rw [hmap]; rfl
      rw [hMeq, hr]; exact hN₂N ⟨m.natAbs, hm_in⟩
    · have hmap : ιMap ⟨m, hm⟩ = Sum.inl ⟨m.natAbs, hm_in⟩ := by
        dsimp [ιMap, swapSum, e, orderKJumpSetEquiv]; split_ifs; rfl
      have hr : orderKMigrationRate eta₁₂ eta₂₁ m = eta₁₂ m.natAbs := by
        funext t; dsimp [orderKMigrationRate]; split_ifs; rfl
      have hMeq : M ⟨m, hm⟩ = N₁N ⟨m.natAbs, hm_in⟩ := by dsimp [M]; rw [hmap]; rfl
      rw [hMeq, hr]; exact hN₁N ⟨m.natAbs, hm_in⟩
  have hr_nn : ∀ m ∈ orderKJumpSet K, ∀ r ≥ 0, 0 ≤ orderKMigrationRate eta₁₂ eta₂₁ m r := by
    intro m hm r hr
    have hm_in := mem_Icc_natAbs_of_mem_orderK hm
    dsimp [orderKMigrationRate]; split_ifs
    · exact he₂₁ m.natAbs hm_in r hr
    · exact he₁₂ m.natAbs hm_in r hr
  have heq : (fun t ω' ↦ orderKMigrationSkellam K (N₁N · t ω') (N₂N · t ω')) =
      fun t ω' ↦ (0 : ℤ) + ∑ m : orderKJumpSet K, (m.1 : ℤ) * (M m t ω' : ℤ) := by
    ext t ω'; rw [zero_add, orderKJumpSet_sum_eq]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    have hp := Finset.mem_Icc.mp h.2
    have h1 : ιMap ⟨(h.1 : ℤ), orderKPosMem h.2⟩ = Sum.inr h := by
      dsimp [ιMap, swapSum, e, orderKJumpSetEquiv]; split_ifs <;> try omega
      simp [Equiv.sumComm]
    have h2 : ιMap ⟨-(h.1 : ℤ), orderKNegMem h.2⟩ = Sum.inl h := by
      dsimp [ιMap, swapSum, e, orderKJumpSetEquiv]; split_ifs <;> try omega
      simp [Equiv.sumComm]
    simp [M, h1, h2]
  rw [heq]
  exact isGeneralizedSkellamProcess_of_iIndepFun_poisson 0 hr_nn hM
    (hind.precomp ιMap.injective)

/-- Mutual independence of `(S₁^K, S₂^K, (∑ N^I, ∑ N^I), S^N)` in Remark 2.5. -/
theorem orderK_components_iIndepFun {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {n₁ n₂ : ℤ} {K : ℕ} {lam₁ lam₂ : ℤ → ℝ → ℝ}
    {delta₁ delta₂ : ℝ → ℝ} {eta₁₂ eta₂₁ : ℕ → ℝ → ℝ}
    {N₁I N₂I : orderKJumpSet K → ℝ → Ω' → ℕ} {NI : orderKJumpSet K → orderKJumpSet K → ℝ → Ω' → ℕ}
    {N₁N N₂N : Finset.Icc 1 K → ℝ → Ω' → ℕ}
    (hN₁I : ∀ h : orderKJumpSet K,
      IsNonhomogeneousPoissonProcess Q (N₁I h) (fun r ↦ lam₁ h.1 r * delta₂ r))
    (hN₂I : ∀ k : orderKJumpSet K,
      IsNonhomogeneousPoissonProcess Q (N₂I k) (fun r ↦ delta₁ r * lam₂ k.1 r))
    (hNI : ∀ h k : orderKJumpSet K,
      IsNonhomogeneousPoissonProcess Q (NI h k) (fun r ↦ lam₁ h.1 r * lam₂ k.1 r))
    (hN₁N : ∀ h : Finset.Icc 1 K, IsNonhomogeneousPoissonProcess Q (N₁N h) (eta₁₂ h.1))
    (hN₂N : ∀ k : Finset.Icc 1 K, IsNonhomogeneousPoissonProcess Q (N₂N k) (eta₂₁ k.1))
    (hind : iIndepFun (fun c ω' (t : ℝ≥0) ↦ bidimPoissonFamily N₁I N₂I NI N₁N N₂N c t ω') Q) :
    iIndepFun (fun (k : Fin 4) ω' ↦ (match k with
      | ⟨0, _⟩ => fun (t : ℝ≥0) ↦ orderKSkellamSum₁ n₁ K (N₁I · t ω')
      | ⟨1, _⟩ => fun (t : ℝ≥0) ↦ orderKSkellamSum₂ n₂ K (N₂I · t ω')
      | ⟨2, _⟩ => fun (t : ℝ≥0) ↦
          (∑ h : orderKJumpSet K, ∑ k : orderKJumpSet K, (h.1 : ℤ) * (NI h k t ω' : ℤ),
            ∑ h : orderKJumpSet K, ∑ k : orderKJumpSet K, (k.1 : ℤ) * (NI h k t ω' : ℤ))
      | ⟨3, _⟩ => fun (t : ℝ≥0) ↦ orderKMigrationSkellam K (N₁N · t ω') (N₂N · t ω') :
        OrderKComponent k)) Q := by
  let idx := orderKJumpSet K ⊕ orderKJumpSet K ⊕ (orderKJumpSet K × orderKJumpSet K) ⊕
    Finset.Icc 1 K ⊕ Finset.Icc 1 K
  let Z : idx → Ω' → ℝ≥0 → ℕ := fun c ω' t ↦ bidimPoissonFamily N₁I N₂I NI N₁N N₂N c t ω'
  have hmZ : ∀ c : idx, Measurable (Z c) := fun c ↦ measurable_pi_iff.mpr fun t ↦ match c with
    | .inl h => (hN₁I h).measurable_eval t.2 | .inr (.inl k) => (hN₂I k).measurable_eval t.2
    | .inr (.inr (.inl hk)) => (hNI hk.1 hk.2).measurable_eval t.2
    | .inr (.inr (.inr (.inl h))) => (hN₁N h).measurable_eval t.2
    | .inr (.inr (.inr (.inr k))) => (hN₂N k).measurable_eval t.2
  let tag : idx → Fin 4 := fun
    | .inl _ => 0 | .inr (.inl _) => 1 | .inr (.inr (.inl _)) => 2 | .inr (.inr (.inr _)) => 3
  let B : Fin 4 → Set idx := fun j ↦ {c | tag c = j}
  have hdisj : Pairwise (fun a b : Fin 4 ↦ Disjoint (B a) (B b)) := fun _ _ hab ↦
    Set.disjoint_left.mpr fun _ ha hb ↦ hab (ha.symm.trans hb)
  let g : ∀ j : Fin 4, (B j → ℝ≥0 → ℕ) → OrderKComponent j := fun j f ↦ match j with
    | ⟨0, _⟩ => fun t ↦ orderKSkellamSum₁ n₁ K fun h ↦ f ⟨.inl h, rfl⟩ t
    | ⟨1, _⟩ => fun t ↦ orderKSkellamSum₂ n₂ K fun k ↦ f ⟨.inr (.inl k), rfl⟩ t
    | ⟨2, _⟩ => fun t ↦ (∑ h : orderKJumpSet K, ∑ k : orderKJumpSet K,
          (h.1 : ℤ) * (f ⟨.inr (.inr (.inl (h, k))), rfl⟩ t : ℤ),
        ∑ h : orderKJumpSet K, ∑ k : orderKJumpSet K,
          (k.1 : ℤ) * (f ⟨.inr (.inr (.inl (h, k))), rfl⟩ t : ℤ))
    | ⟨3, _⟩ => fun t ↦ orderKMigrationSkellam K
        (fun h ↦ f ⟨.inr (.inr (.inr (.inl h))), rfl⟩ t)
        (fun k ↦ f ⟨.inr (.inr (.inr (.inr k))), rfl⟩ t)
  have hmg : ∀ j : Fin 4, Measurable (g j) := fun j ↦ match j with
    | ⟨0, _⟩ => measurable_pi_iff.mpr fun t ↦ measurable_const.add
        (Finset.measurable_sum _ fun _ _ ↦ measurable_const.mul ((Measurable.of_discrete.comp
          ((measurable_pi_apply t).comp (measurable_pi_apply _))).sub (Measurable.of_discrete.comp
          ((measurable_pi_apply t).comp (measurable_pi_apply _)))))
    | ⟨1, _⟩ => measurable_pi_iff.mpr fun t ↦ measurable_const.add
        (Finset.measurable_sum _ fun _ _ ↦ measurable_const.mul ((Measurable.of_discrete.comp
          ((measurable_pi_apply t).comp (measurable_pi_apply _))).sub (Measurable.of_discrete.comp
          ((measurable_pi_apply t).comp (measurable_pi_apply _)))))
    | ⟨2, _⟩ => measurable_pi_iff.mpr fun t ↦ (Finset.measurable_sum _ fun _ _ ↦
        Finset.measurable_sum _ fun _ _ ↦ measurable_const.mul (Measurable.of_discrete.comp
          ((measurable_pi_apply t).comp (measurable_pi_apply _)))).prodMk
        (Finset.measurable_sum _ fun _ _ ↦ Finset.measurable_sum _ fun _ _ ↦ measurable_const.mul
          (Measurable.of_discrete.comp ((measurable_pi_apply t).comp (measurable_pi_apply _))))
    | ⟨3, _⟩ => measurable_pi_iff.mpr fun t ↦ Finset.measurable_sum _ fun _ _ ↦
        measurable_const.mul ((Measurable.of_discrete.comp
          ((measurable_pi_apply t).comp (measurable_pi_apply _))).sub (Measurable.of_discrete.comp
          ((measurable_pi_apply t).comp (measurable_pi_apply _))))
  refine (iIndepFun_fin_of_disjoint_blocks hind hmZ B g hdisj hmg).congr fun j ↦
    Eventually.of_forall fun ω' ↦ ?_
  fin_cases j <;> rfl

section OrderKTheorems

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X₁ X₂ : ℝ → Ω → ℤ} {n₁ n₂ : ℤ} {K : ℕ}
  {lam₁ lam₂ : ℤ → ℝ → ℝ} {delta₁ delta₂ : ℝ → ℝ} {eta₁₂ eta₂₁ : ℕ → ℝ → ℝ}
  (hproc : IsBidimGeneralizedSkellamProcess P X₁ X₂ n₁ n₂
    (orderKJumpSet K) (orderKJumpSet K) (Finset.Icc 1 K) (Finset.Icc 1 K)
    lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁)
  (hl₁ : ∀ h ∈ orderKJumpSet K, ∀ r ≥ 0, 0 ≤ lam₁ h r)
  (hl₂ : ∀ k ∈ orderKJumpSet K, ∀ r ≥ 0, 0 ≤ lam₂ k r)
  (hd₁ : ∀ r ≥ 0, 0 ≤ delta₁ r) (hd₂ : ∀ r ≥ 0, 0 ≤ delta₂ r)
  (he₁₂ : ∀ h ∈ Finset.Icc 1 K, ∀ r ≥ 0, 0 ≤ eta₁₂ h r)
  (he₂₁ : ∀ k ∈ Finset.Icc 1 K, ∀ r ≥ 0, 0 ≤ eta₂₁ k r)
  (hcl₁ : ∀ h ∈ orderKJumpSet K, ContinuousOn (lam₁ h) (Ici 0))
  (hcl₂ : ∀ k ∈ orderKJumpSet K, ContinuousOn (lam₂ k) (Ici 0))
  (hcd₁ : ContinuousOn delta₁ (Ici 0)) (hcd₂ : ContinuousOn delta₂ (Ici 0))
  (hce₁₂ : ∀ h ∈ Finset.Icc 1 K, ContinuousOn (eta₁₂ h) (Ici 0))
  (hce₂₁ : ∀ k ∈ Finset.Icc 1 K, ContinuousOn (eta₂₁ k) (Ici 0))

include hproc hl₁ hl₂ hd₁ hd₂ he₁₂ he₂₁ hcl₁ hcl₂ hcd₁ hcd₂ hce₁₂ hce₂₁

omit hd₁ in
/-- Symmetric marginal generalized Skellam law of order `K` for `X₁` in Remark 2.5. -/
theorem IsBidimGeneralizedSkellamProcess.orderK_marginal_fst :
    IsGeneralizedSkellamProcess P X₁ n₁ (orderKJumpSet K)
      (fun m t ↦ lam₁ m t * (delta₂ t + ∑ k ∈ orderKJumpSet K, lam₂ k t) +
        orderKMigrationRate eta₁₂ eta₂₁ m t) := by
  have hm := hproc.marginal_fst (zero_notMem_orderKJumpSet K) (zero_notMem_orderKJumpSet K)
    (by simp) (by simp) hcl₁ hcl₂ hcd₁ hcd₂ hce₁₂ hce₂₁ hl₁ hl₂ hd₂ he₁₂ he₂₁
  have hJ : bidimMarginalJumpSet₁ (orderKJumpSet K) (Finset.Icc 1 K) (Finset.Icc 1 K) =
      orderKJumpSet K := by
    ext m; simp only [bidimMarginalJumpSet₁_def, Finset.mem_union, Finset.mem_image]
    refine ⟨?_, fun h ↦ Or.inl (Or.inl h)⟩
    rintro ((h | ⟨h, hh, rfl⟩) | ⟨k, hk, rfl⟩)
    · exact h
    · exact orderKNegMem hh
    · exact orderKPosMem hk
  rw [hJ] at hm
  rcases (isGeneralizedSkellamProcess_iff _ _ _ _ _).mp hm with ⟨hP, hmX, hX0, hii, hpgf⟩
  refine (isGeneralizedSkellamProcess_iff _ _ _ _ _).mpr
    ⟨hP, hmX, hX0, hii, fun {s t} hs hst {u} hu ↦ ?_⟩
  rcases hpgf hs hst hu with ⟨hint, heq⟩
  refine ⟨hint, heq.trans (congrArg Real.exp (congrArg Neg.neg
    (Finset.sum_congr rfl fun m hmK ↦ congrArg (· * (1 - u ^ m)) ?_)))⟩
  rw [cumulativeRate_def, cumulativeRate_def]
  refine setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_
  have h0m : m ≠ 0 := fun h0 ↦ zero_notMem_orderKJumpSet K (h0 ▸ hmK)
  have hm_in := mem_Icc_natAbs_of_mem_orderK hmK
  rw [bidimMarginalRate₁_def]
  simp only [orderKMigrationRate, hmK, ↓reduceIte, hm_in, and_true]
  by_cases hpos : 0 < m
  · simp [hpos, show ¬m < 0 by omega]
  · simp [hpos, show m < 0 by omega]

omit hd₂ in
/-- Symmetric marginal generalized Skellam law of order `K` for `X₂` in Remark 2.5. -/
theorem IsBidimGeneralizedSkellamProcess.orderK_marginal_snd :
    IsGeneralizedSkellamProcess P X₂ n₂ (orderKJumpSet K)
      (fun m t ↦ lam₂ m t * (delta₁ t + ∑ h ∈ orderKJumpSet K, lam₁ h t) +
        orderKMigrationRate eta₂₁ eta₁₂ m t) :=
  hproc.swap.orderK_marginal_fst hl₂ hl₁ hd₁ he₂₁ he₁₂ hcl₂ hcl₁ hcd₂ hcd₁ hce₂₁ hce₁₂

section OrderKJoint

variable {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {N₁I N₂I : orderKJumpSet K → ℝ → Ω' → ℕ} {NI : orderKJumpSet K → orderKJumpSet K → ℝ → Ω' → ℕ}
  {N₁N N₂N : Finset.Icc 1 K → ℝ → Ω' → ℕ}
  (hN₁I : ∀ h : orderKJumpSet K,
    IsNonhomogeneousPoissonProcess Q (N₁I h) (fun r ↦ lam₁ h.1 r * delta₂ r))
  (hN₂I : ∀ k : orderKJumpSet K,
    IsNonhomogeneousPoissonProcess Q (N₂I k) (fun r ↦ delta₁ r * lam₂ k.1 r))
  (hNI : ∀ h k : orderKJumpSet K,
    IsNonhomogeneousPoissonProcess Q (NI h k) (fun r ↦ lam₁ h.1 r * lam₂ k.1 r))
  (hN₁N : ∀ h : Finset.Icc 1 K, IsNonhomogeneousPoissonProcess Q (N₁N h) (eta₁₂ h.1))
  (hN₂N : ∀ k : Finset.Icc 1 K, IsNonhomogeneousPoissonProcess Q (N₂N k) (eta₂₁ k.1))
  (hind : iIndepFun (fun c ω' (t : ℝ≥0) ↦ bidimPoissonFamily N₁I N₂I NI N₁N N₂N c t ω') Q)

include hN₁I hN₂I hNI hN₁N hN₂N hind

/-- Order-`K` finite-dimensional decomposition of Remark 2.5 on any `T : Finset ℝ≥0`. -/
theorem IsBidimGeneralizedSkellamProcess.identDistrib_finset_orderK (T : Finset ℝ≥0) :
    IdentDistrib (fun ω (t : T) ↦ (X₁ (t : ℝ) ω, X₂ (t : ℝ) ω))
      (fun ω' (t : T) ↦
        (orderKSkellamSum₁ n₁ K (N₁I · (t : ℝ) ω') +
            (∑ h : orderKJumpSet K, ∑ k : orderKJumpSet K, (h.1 : ℤ) * (NI h k (t : ℝ) ω' : ℤ)) +
            orderKMigrationSkellam K (N₁N · (t : ℝ) ω') (N₂N · (t : ℝ) ω'),
          orderKSkellamSum₂ n₂ K (N₂I · (t : ℝ) ω') +
            (∑ h : orderKJumpSet K, ∑ k : orderKJumpSet K, (k.1 : ℤ) * (NI h k (t : ℝ) ω' : ℤ)) -
            orderKMigrationSkellam K (N₁N · (t : ℝ) ω') (N₂N · (t : ℝ) ω'))) P Q := by
  have h0K := zero_notMem_orderKJumpSet K; have h0M : 0 ∉ Finset.Icc 1 K := by simp
  have hid := hproc.identDistrib_finset h0K h0K h0M h0M hcl₁ hcl₂ hcd₁ hcd₂ hce₁₂ hce₂₁
    hl₁ hl₂ hd₁ hd₂ he₁₂ he₂₁ hN₁I hN₂I hNI hN₁N hN₂N hind T
  have heq : (fun ω' (t : T) ↦
      (bidimGeneralizedSkellamSum₁ n₁ (orderKJumpSet K) (orderKJumpSet K)
          (Finset.Icc 1 K) (Finset.Icc 1 K) (N₁I · (t : ℝ) ω') (NI · · (t : ℝ) ω')
          (N₁N · (t : ℝ) ω') (N₂N · (t : ℝ) ω'),
        bidimGeneralizedSkellamSum₂ n₂ (orderKJumpSet K) (orderKJumpSet K)
          (Finset.Icc 1 K) (Finset.Icc 1 K) (N₂I · (t : ℝ) ω') (NI · · (t : ℝ) ω')
          (N₁N · (t : ℝ) ω') (N₂N · (t : ℝ) ω'))) =
      fun ω' (t : T) ↦
        (orderKSkellamSum₁ n₁ K (N₁I · (t : ℝ) ω') +
            (∑ h : orderKJumpSet K, ∑ k : orderKJumpSet K, (h.1 : ℤ) * (NI h k (t : ℝ) ω' : ℤ)) +
            orderKMigrationSkellam K (N₁N · (t : ℝ) ω') (N₂N · (t : ℝ) ω'),
          orderKSkellamSum₂ n₂ K (N₂I · (t : ℝ) ω') +
            (∑ h : orderKJumpSet K, ∑ k : orderKJumpSet K, (k.1 : ℤ) * (NI h k (t : ℝ) ω' : ℤ)) -
            orderKMigrationSkellam K (N₁N · (t : ℝ) ω') (N₂N · (t : ℝ) ω')) :=
    funext fun ω' ↦ funext fun t ↦ Prod.ext
      (orderK_sum_eq n₁ n₂ K (N₁I · (t : ℝ) ω') (N₂I · (t : ℝ) ω') (NI · · (t : ℝ) ω')
        (N₁N · (t : ℝ) ω') (N₂N · (t : ℝ) ω')).1
      (orderK_sum_eq n₁ n₂ K (N₁I · (t : ℝ) ω') (N₂I · (t : ℝ) ω') (NI · · (t : ℝ) ω')
        (N₁N · (t : ℝ) ω') (N₂N · (t : ℝ) ω')).2
  rwa [heq] at hid

/-- Single-time marginal equality in law at `t ≥ 0` for Remark 2.5. -/
theorem IsBidimGeneralizedSkellamProcess.identDistrib_eval_orderK {t : ℝ} (ht : 0 ≤ t) :
    IdentDistrib (fun ω ↦ (X₁ t ω, X₂ t ω))
      (fun ω' ↦
        (orderKSkellamSum₁ n₁ K (N₁I · t ω') +
            (∑ h : orderKJumpSet K, ∑ k : orderKJumpSet K, (h.1 : ℤ) * (NI h k t ω' : ℤ)) +
            orderKMigrationSkellam K (N₁N · t ω') (N₂N · t ω'),
          orderKSkellamSum₂ n₂ K (N₂I · t ω') +
            (∑ h : orderKJumpSet K, ∑ k : orderKJumpSet K, (k.1 : ℤ) * (NI h k t ω' : ℤ)) -
            orderKMigrationSkellam K (N₁N · t ω') (N₂N · t ω'))) P Q := by
  let t₀ : ℝ≥0 := ⟨t, ht⟩
  convert (hproc.identDistrib_finset_orderK hl₁ hl₂ hd₁ hd₂ he₁₂ he₂₁ hcl₁ hcl₂ hcd₁ hcd₂
    hce₁₂ hce₂₁ hN₁I hN₂I hNI hN₁N hN₂N hind ({t₀} : Finset ℝ≥0)).comp
    (measurable_pi_apply (⟨t₀, Finset.mem_singleton_self t₀⟩ : ({t₀} : Finset ℝ≥0))) <;> rfl

end OrderKJoint

end OrderKTheorems

end Papers.arxiv_2510_12531
