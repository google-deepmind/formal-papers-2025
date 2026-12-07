module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Schleppy, Emina Soljanin, "Winning
   Rates of $(n,k)$ Quantum Coset Monogamy Games", arXiv:2501.17736 (v2),
   https://arxiv.org/abs/2501.17736v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17736.CosetMonogamyGame

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Unentangled Strategies and Theorem 2

This module formalizes the deterministic unentangled strategy formulation and **Theorem 2** of
Section 5 of Schleppy and Soljanin (`arXiv:2501.17736v2`, *Winning Rates of $(n,k)$ Quantum Coset
Monogamy Games*):

1. **Deterministic unentangled strategies (`unentangledStrategyOp`, `unentangledStrategyWinProb`,
   `optUnentangledWinProb`)**:
   - Models the averaged operator
     $\mathbb{E}_{W \in \mathrm{Gr}_2(n, k)} \ket{W_{f(W), g(W)}}\bra{W_{f(W), g(W)}}$ for
     deterministic functions $f, g : \mathrm{Gr}_2(n, k) \to \mathbb{F}_2^n$, its operator norm
     winning probability, and the optimal deterministic unentangled winning probability
     $p_{\mathrm{opt}}^u(n, k)$.
2. **Upper bound via mutually orthogonal subspace permutations (`unentangledStrategyWinProb_le`)**:
   - Applies the Tomamichel–Fehr norm-of-sum inequality with the $f(n, k, m)$ mutually orthogonal
     permutations of `exists_orthogonal_perms_all` to show
     $\left\| \mathbb{E}_W \ket{W_{f(W), g(W)}}\bra{W_{f(W), g(W)}} \right\| \le g_u(n, k)$.
3. **Exact achievability at $f = g = 0$ and Theorem 2 (`unentangledZeroEigenvec`,
   `unentangledStrategyWinProb_zero_zero`, `optUnentangledWinProb_eq`,
   `optUnentangledWinProb_bound`)**:
   - Shows that $\ket{\phi} = \sum_{W \in \mathrm{Gr}_2(n, k)} \ket{W}$ is a nonzero eigenvector
     of the $f = g = 0$ strategy operator with eigenvalue $g_u(n, k)$, establishing
     $$p_{\mathrm{opt}}^u(n, k) = \frac{1}{\binom{n}{k}_2}
       \sum_{m=0}^k 2^{m^2} \binom{n-k}{m}_2 \binom{k}{m}_2 2^{-m}
       \le \frac{23}{5} \cdot 2^{-\min\{k, n-k\}}.$$

## Main declarations

- `Papers.arxiv_2501_17736.unentangledStrategyOp`,
  `Papers.arxiv_2501_17736.unentangledStrategyWinProb`,
  `Papers.arxiv_2501_17736.optUnentangledWinProb`: deterministic unentangled strategy operator,
  winning probability, and optimum $p_{\mathrm{opt}}^u(n, k)$.
- `Papers.arxiv_2501_17736.unentangledZeroEigenvec`,
  `Papers.arxiv_2501_17736.unentangledZeroEigenvec_spec`,
  `Papers.arxiv_2501_17736.unentangledStrategyWinProb_zero_zero`: explicit $f = g = 0$
  eigenvector and achievability.
- `Papers.arxiv_2501_17736.optUnentangledWinProb_eq`,
  `Papers.arxiv_2501_17736.optUnentangledWinProb_bound`: **Theorem 2**.

## Source correspondence

- `Allerton2025.tex`:
  - Section 5 (`\label{sec:other}`, Eq. (10)) & Theorem 2:
    `unentangledStrategyOp`, `unentangledStrategyWinProb`, `optUnentangledWinProb`,
    `unentangledStrategyWinProb_le`, `unentangledZeroEigenvec`,
    `unentangledStrategyWinProb_zero_zero`, `optUnentangledWinProb_eq`,
    `optUnentangledWinProb_bound`

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace InnerProduct TensorProduct ComplexOrder Papers.arxiv_2501_17736

namespace Papers.arxiv_2501_17736

section UnentangledStrategies

/-- The averaged operator $\mathbb{E}_{W \in \mathrm{Gr}_2(n, k)}
\ket{W_{f(W), g(W)}}\bra{W_{f(W), g(W)}}$ associated with an unentangled deterministic strategy
$f, g : \mathrm{Gr}_2(n, k) \to \mathbb{F}_2^n$. -/
noncomputable def unentangledStrategyOp {n k : ℕ}
    (f g : BinSubspace n k → (Fin n → ZMod 2)) : QubitVec n →L[ℂ] QubitVec n :=
  ((qBinom 2 n k : ℕ) : ℝ)⁻¹ •
    ∑ W : BinSubspace n k,
      InnerProductSpace.rankOne ℂ (cosetState W (f W) (g W)) (cosetState W (f W) (g W))

theorem unentangledStrategyOp_def {n k : ℕ}
    (f g : BinSubspace n k → (Fin n → ZMod 2)) :
    unentangledStrategyOp f g =
      ((qBinom 2 n k : ℕ) : ℝ)⁻¹ •
        ∑ W : BinSubspace n k,
          InnerProductSpace.rankOne ℂ (cosetState W (f W) (g W)) (cosetState W (f W) (g W)) :=
  rfl

/-- Winning probability $\left\| \mathbb{E}_{W \in \mathrm{Gr}_2(n, k)}
\ket{W_{f(W), g(W)}}\bra{W_{f(W), g(W)}} \right\|$ of a deterministic unentangled strategy
$(f, g)$. -/
noncomputable def unentangledStrategyWinProb {n k : ℕ}
    (f g : BinSubspace n k → (Fin n → ZMod 2)) : ℝ :=
  ‖unentangledStrategyOp f g‖

theorem unentangledStrategyWinProb_def {n k : ℕ}
    (f g : BinSubspace n k → (Fin n → ZMod 2)) :
    unentangledStrategyWinProb f g = ‖unentangledStrategyOp f g‖ :=
  rfl

/-- The optimal unentangled winning probability
$$p_{\mathrm{opt}}^u(n, k) = \max_{f, g : \mathrm{Gr}_2(n, k) \to \mathbb{F}_2^n}
  \left\| \underset{W}{\mathbb{E}} \ket{W_{f(W), g(W)}}\bra{W_{f(W), g(W)}} \right\|.$$ -/
noncomputable def optUnentangledWinProb (n k : ℕ) : ℝ :=
  sSup (Set.range fun p : (BinSubspace n k → (Fin n → ZMod 2)) ×
    (BinSubspace n k → (Fin n → ZMod 2)) ↦ unentangledStrategyWinProb p.1 p.2)

theorem optUnentangledWinProb_def (n k : ℕ) :
    optUnentangledWinProb n k =
      sSup (Set.range fun p : (BinSubspace n k → (Fin n → ZMod 2)) ×
        (BinSubspace n k → (Fin n → ZMod 2)) ↦ unentangledStrategyWinProb p.1 p.2) :=
  rfl

/-- Every deterministic unentangled strategy $(f, g)$ has winning probability at most
`unentangledWinProbVal n k`. -/
theorem unentangledStrategyWinProb_le {n k : ℕ} (hkn : k ≤ n)
    (f g : BinSubspace n k → (Fin n → ZMod 2)) :
    unentangledStrategyWinProb f g ≤ unentangledWinProbVal n k := by
  classical
  let _ := FiniteDimensional.completeSpace ℂ (QubitVec n)
  rw [unentangledStrategyWinProb_def, unentangledStrategyOp_def, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  obtain ⟨π, mOf, hπ_orth, hπ_int, hπ_card⟩ := exists_orthogonal_perms_all hkn
  let P : BinSubspace n k → (QubitVec n →L[ℂ] QubitVec n) := fun W ↦
    InnerProductSpace.rankOne ℂ (cosetState W (f W) (g W)) (cosetState W (f W) (g W))
  have hP : ∀ W, IsStarProjection (P W) := fun W ↦
    isStarProjection_rankOne_self (norm_cosetState W (f W) (g W))
  have hnorm_sum := norm_sum_le_of_isStarProjection_of_mutuallyOrthogonalPerms hP hπ_orth
  have hterm_le : ∀ j : BinSubspace n k,
      finSupNorm (fun W : BinSubspace n k ↦ P W ∘L P (π j W)) ≤
        ((2 : ℝ)⁻¹) ^ (k - mOf j) := by
    intro j
    refine finSupNorm_le (by positivity) fun W ↦ ?_
    have hcomp_norm :
        ‖P W ∘L P (π j W)‖ ≤
          ‖⟪cosetState W (f W) (g W), cosetState (π j W) (f (π j W)) (g (π j W))⟫_ℂ‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ψ ↦ ?_
      dsimp only [P]
      rw [ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply,
        InnerProductSpace.rankOne_apply, inner_smul_right, norm_smul, norm_cosetState, mul_one,
        norm_mul, mul_comm]
      calc
        ‖⟪cosetState W (f W) (g W), cosetState (π j W) (f (π j W)) (g (π j W))⟫_ℂ‖ *
            ‖⟪cosetState (π j W) (f (π j W)) (g (π j W)), ψ⟫_ℂ‖
            ≤ ‖⟪cosetState W (f W) (g W), cosetState (π j W) (f (π j W)) (g (π j W))⟫_ℂ‖ *
                (‖cosetState (π j W) (f (π j W)) (g (π j W))‖ * ‖ψ‖) :=
              mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
        _ = ‖⟪cosetState W (f W) (g W), cosetState (π j W) (f (π j W)) (g (π j W))⟫_ℂ‖ *
              ‖ψ‖ := by
              rw [norm_cosetState, one_mul]
    have hinner_le :
        ‖⟪cosetState W (f W) (g W), cosetState (π j W) (f (π j W)) (g (π j W))⟫_ℂ‖ ≤
          ((2 : ℝ)⁻¹) ^ (k - mOf j) := by
      rw [norm_inner_cosetState]
      split_ifs
      · have hint : Module.finrank (ZMod 2) ↥(W.submodule ⊓ (π j W).submodule) = mOf j :=
          (hπ_int j).2 W
        have hmk : mOf j ≤ k := (hπ_int j).1
        have hsub : ((mOf j : ℤ) - (k : ℤ)) = -((k - mOf j : ℕ) : ℤ) := by omega
        rw [hint, hsub, zpow_neg, zpow_natCast, inv_pow]
      · positivity
    exact hcomp_norm.trans hinner_le
  have hsum_j :
      (∑ j : BinSubspace n k,
        finSupNorm (fun W : BinSubspace n k ↦ P W ∘L P (π j W))) ≤
        ∑ m ∈ Finset.range (k + 1),
          (subspaceIntersectionCount n k m : ℝ) * ((2 : ℝ)⁻¹) ^ (k - m) := by
    have hfib :
        (∑ m ∈ Finset.range (k + 1),
          ∑ j ∈ Finset.univ.filter (fun j : BinSubspace n k ↦ mOf j = m),
            ((2 : ℝ)⁻¹) ^ (k - mOf j)) =
          ∑ j : BinSubspace n k, ((2 : ℝ)⁻¹) ^ (k - mOf j) :=
      Finset.sum_fiberwise_of_maps_to
        (fun j _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hπ_int j).1))
        (fun j ↦ ((2 : ℝ)⁻¹) ^ (k - mOf j))
    calc
      ∑ j : BinSubspace n k,
          finSupNorm (fun W : BinSubspace n k ↦ P W ∘L P (π j W))
          ≤ ∑ j : BinSubspace n k, ((2 : ℝ)⁻¹) ^ (k - mOf j) :=
            Finset.sum_le_sum fun j _ ↦ hterm_le j
      _ = ∑ m ∈ Finset.range (k + 1),
            ∑ j ∈ Finset.univ.filter (fun j : BinSubspace n k ↦ mOf j = m),
              ((2 : ℝ)⁻¹) ^ (k - mOf j) := hfib.symm
      _ = ∑ m ∈ Finset.range (k + 1),
            ∑ _j ∈ Finset.univ.filter (fun j : BinSubspace n k ↦ mOf j = m),
              ((2 : ℝ)⁻¹) ^ (k - m) := by
            refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
            rw [(Finset.mem_filter.mp hj).2]
      _ = ∑ m ∈ Finset.range (k + 1),
            (subspaceIntersectionCount n k m : ℝ) * ((2 : ℝ)⁻¹) ^ (k - m) := by
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            rw [Finset.sum_const, hπ_card m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)),
              nsmul_eq_mul]
  calc
    ((qBinom 2 n k : ℕ) : ℝ)⁻¹ * ‖∑ W : BinSubspace n k, P W‖
        ≤ ((qBinom 2 n k : ℕ) : ℝ)⁻¹ *
            ∑ j : BinSubspace n k, finSupNorm (fun W : BinSubspace n k ↦ P W ∘L P (π j W)) :=
          mul_le_mul_of_nonneg_left hnorm_sum (by positivity)
    _ ≤ ((qBinom 2 n k : ℕ) : ℝ)⁻¹ *
          ∑ m ∈ Finset.range (k + 1),
            (subspaceIntersectionCount n k m : ℝ) * ((2 : ℝ)⁻¹) ^ (k - m) :=
          mul_le_mul_of_nonneg_left hsum_j (by positivity)
    _ = unentangledWinProbVal n k :=
          unentangledWinProbVal_eq_sum_subspaceIntersectionCount.symm

/-- The uniform superposition $\sum_{W \in \mathrm{Gr}_2(n, k)} \ket{W}$ achieving the optimal
unentangled winning probability at $f = g = 0$. -/
noncomputable def unentangledZeroEigenvec (n k : ℕ) : QubitVec n :=
  ∑ W : BinSubspace n k, subspaceState W

theorem unentangledZeroEigenvec_def (n k : ℕ) :
    unentangledZeroEigenvec n k = ∑ W : BinSubspace n k, subspaceState W :=
  rfl

/-- For all $k \le n$, `unentangledZeroEigenvec n k` is a nonzero eigenvector of the $f = g = 0$
strategy operator with eigenvalue `unentangledWinProbVal n k`. -/
theorem unentangledZeroEigenvec_spec {n k : ℕ} (hkn : k ≤ n) :
    unentangledZeroEigenvec n k ≠ 0 ∧
      unentangledStrategyOp (fun _ : BinSubspace n k ↦ (0 : Fin n → ZMod 2))
        (fun _ : BinSubspace n k ↦ (0 : Fin n → ZMod 2)) (unentangledZeroEigenvec n k) =
        unentangledWinProbVal n k • unentangledZeroEigenvec n k := by
  classical
  let f0 : BinSubspace n k → (Fin n → ZMod 2) := fun _ ↦ 0
  let φ : QubitVec n := unentangledZeroEigenvec n k
  have h0_inner : ∀ W : BinSubspace n k,
      ⟪compKet (0 : Fin n → ZMod 2), subspaceState W⟫_ℂ = (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ := by
    intro W
    rw [subspaceState_def, inner_smul_right, inner_sum]
    simp only [inner_compKet]
    have hsum :
        (∑ u : W.submodule, if (0 : Fin n → ZMod 2) = u.1 then (1 : ℂ) else 0) = 1 := by
      rw [Finset.sum_eq_single (0 : W.submodule)]
      · simp
      · intro u _ hu
        exact ite_eq_right fun h ↦ hu (Subtype.ext h.symm)
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ 0))
    rw [hsum, mul_one]
  have hφ_ne : φ ≠ 0 := by
    intro hzero
    have h1 : ⟪compKet (0 : Fin n → ZMod 2), φ⟫_ℂ = 0 := by rw [hzero, inner_zero_right]
    dsimp only [φ] at h1
    rw [unentangledZeroEigenvec_def, inner_sum] at h1
    simp_rw [h0_inner] at h1
    rw [Finset.sum_const, Finset.card_univ, card_binSubspace, nsmul_eq_mul] at h1
    have hq_ne : ((qBinom 2 n k : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.qBinom_pos 2 hkn).ne'
    have hsqrt_ne : (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ ≠ 0 := by positivity
    exact mul_ne_zero hq_ne hsqrt_ne h1
  have hsub_inner : ∀ V W : BinSubspace n k,
      ⟪subspaceState V, subspaceState W⟫_ℂ =
        (((2 : ℝ)⁻¹ ^ (k - Module.finrank (ZMod 2) ↥(V.submodule ⊓ W.submodule))) : ℂ) := by
    intro V W
    have hnonneg :
        (⟪subspaceState V, subspaceState W⟫_ℂ : ℂ) =
          (‖⟪subspaceState V, subspaceState W⟫_ℂ‖ : ℂ) := by
      have hre : 0 ≤ (⟪subspaceState V, subspaceState W⟫_ℂ).re ∧
          (⟪subspaceState V, subspaceState W⟫_ℂ).im = 0 := by
        rw [subspaceState_def, subspaceState_def, inner_smul_left, inner_smul_right, inner_sum]
        simp_rw [sum_inner, inner_compKet]
        rw [← Complex.ofReal_inv, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul]
        have hsum :
            (∑ x : W.submodule, ∑ x_1 : V.submodule,
              if x_1.1 = x.1 then (1 : ℂ) else 0) =
              (((∑ x : W.submodule, ∑ x_1 : V.submodule,
                if x_1.1 = x.1 then (1 : ℝ) else 0) : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          split_ifs <;> rfl
        have hsum_im :
            (∑ x : W.submodule, ∑ x_1 : V.submodule,
              if x_1.1 = x.1 then (1 : ℂ) else 0).im = 0 := by
          rw [hsum, Complex.ofReal_im]
        have hsum_re :
            0 ≤ (∑ x : W.submodule, ∑ x_1 : V.submodule,
              if x_1.1 = x.1 then (1 : ℂ) else 0).re := by
          rw [hsum, Complex.ofReal_re]
          exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
            split_ifs <;> norm_num
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
          zero_mul, sub_zero, add_zero]
        exact ⟨mul_nonneg (mul_nonneg (by positivity) (by positivity)) hsum_re,
          by rw [hsum_im, mul_zero]⟩
      have hnorm : ‖⟪subspaceState V, subspaceState W⟫_ℂ‖ =
          (⟪subspaceState V, subspaceState W⟫_ℂ).re := by
        conv_lhs =>
          rw [← Complex.re_add_im ⟪subspaceState V, subspaceState W⟫_ℂ, hre.2,
            Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real, Real.norm_of_nonneg hre.1]
      rw [hnorm]
      calc
        ⟪subspaceState V, subspaceState W⟫_ℂ
            = ((⟪subspaceState V, subspaceState W⟫_ℂ).re : ℂ) +
                ((⟪subspaceState V, subspaceState W⟫_ℂ).im : ℂ) * Complex.I :=
              (Complex.re_add_im _).symm
        _ = ((⟪subspaceState V, subspaceState W⟫_ℂ).re : ℂ) := by
              rw [hre.2, Complex.ofReal_zero, zero_mul, add_zero]
    rw [hnonneg]
    have hcoset :
        ‖⟪cosetState V 0 0, cosetState W 0 0⟫_ℂ‖ =
          (2 : ℝ) ^ ((Module.finrank (ZMod 2) ↥(V.submodule ⊓ W.submodule) : ℤ) - (k : ℤ)) := by
      rw [norm_inner_cosetState]
      simp
    rw [cosetState_zero_zero, cosetState_zero_zero] at hcoset
    rw [hcoset]
    have hle_dim : Module.finrank (ZMod 2) ↥(V.submodule ⊓ W.submodule) ≤ k := by
      calc
        Module.finrank (ZMod 2) ↥(V.submodule ⊓ W.submodule)
            ≤ Module.finrank (ZMod 2) V.submodule := Submodule.finrank_mono inf_le_left
        _ = k := V.finrank_submodule
    have hsub_z :
        ((Module.finrank (ZMod 2) ↥(V.submodule ⊓ W.submodule) : ℤ) - (k : ℤ)) =
          -((k - Module.finrank (ZMod 2) ↥(V.submodule ⊓ W.submodule) : ℕ) : ℤ) := by
      omega
    rw [hsub_z, zpow_neg, zpow_natCast]
    simp only [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat, inv_pow]
  let lamVal : ℝ :=
    ∑ m ∈ Finset.range (k + 1),
      (subspaceIntersectionCount n k m : ℝ) * ((2 : ℝ)⁻¹) ^ (k - m)
  have hinner_φ : ∀ V : BinSubspace n k, ⟪subspaceState V, φ⟫_ℂ = (lamVal : ℂ) := by
    intro V
    dsimp only [φ]
    rw [unentangledZeroEigenvec_def, inner_sum]
    simp_rw [hsub_inner V]
    have hle_dim : ∀ W : BinSubspace n k,
        Module.finrank (ZMod 2) ↥(V.submodule ⊓ W.submodule) ≤ k := fun W ↦ by
      calc
        Module.finrank (ZMod 2) ↥(V.submodule ⊓ W.submodule)
            ≤ Module.finrank (ZMod 2) V.submodule := Submodule.finrank_mono inf_le_left
        _ = k := V.finrank_submodule
    have hfib :
        (∑ W : BinSubspace n k,
          (((2 : ℝ)⁻¹ ^ (k - Module.finrank (ZMod 2) ↥(V.submodule ⊓ W.submodule))) : ℂ)) =
          ∑ m ∈ Finset.range (k + 1),
            ∑ _W ∈ Finset.univ.filter (fun W : BinSubspace n k ↦
              Module.finrank (ZMod 2) ↥(V.submodule ⊓ W.submodule) = m),
              (((2 : ℝ)⁻¹ ^ (k - m)) : ℂ) := by
      have hfw :
          (∑ m ∈ Finset.range (k + 1),
            ∑ W ∈ Finset.univ.filter (fun W : BinSubspace n k ↦
              Module.finrank (ZMod 2) ↥(V.submodule ⊓ W.submodule) = m),
              (((2 : ℝ)⁻¹ ^ (k - Module.finrank (ZMod 2) ↥(V.submodule ⊓ W.submodule))) : ℂ)) =
            ∑ W : BinSubspace n k,
              (((2 : ℝ)⁻¹ ^ (k - Module.finrank (ZMod 2) ↥(V.submodule ⊓ W.submodule))) : ℂ) :=
        Finset.sum_fiberwise_of_maps_to
          (fun W _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hle_dim W)))
          (fun W ↦ (((2 : ℝ)⁻¹ ^ (k - Module.finrank (ZMod 2) ↥(V.submodule ⊓ W.submodule))) : ℂ))
      rw [← hfw]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun W hW ↦ ?_
      rw [(Finset.mem_filter.mp hW).2]
    rw [hfib]
    dsimp only [lamVal]
    push_cast
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hinf_comm :
        (Finset.univ.filter fun W : BinSubspace n k ↦
          Module.finrank (ZMod 2) ↥(V.submodule ⊓ W.submodule) = m) =
          Finset.univ.filter fun W : BinSubspace n k ↦
            Module.finrank (ZMod 2) ↥(W.submodule ⊓ V.submodule) = m := by
      refine Finset.filter_congr fun W _ ↦ ?_
      rw [inf_comm]
    rw [hinf_comm, Finset.sum_const,
      card_binSubspace_finrank_inf_eq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) V,
      nsmul_eq_mul]
  refine ⟨hφ_ne, ?_⟩
  rw [unentangledStrategyOp_def, smul_apply, sum_apply]
  have hsum_V :
      (∑ V : BinSubspace n k,
        InnerProductSpace.rankOne ℂ (cosetState V (f0 V) (f0 V))
          (cosetState V (f0 V) (f0 V)) φ) =
        (lamVal : ℂ) • φ := by
    have hterm : ∀ V : BinSubspace n k,
        InnerProductSpace.rankOne ℂ (cosetState V 0 0) (cosetState V 0 0) φ =
          (lamVal : ℂ) • subspaceState V := fun V ↦ by
      rw [cosetState_zero_zero, InnerProductSpace.rankOne_apply, hinner_φ V]
    simp_rw [f0, hterm, ← Finset.smul_sum]
    rfl
  rw [hsum_V]
  ext i
  simp only [PiLp.smul_apply, smul_eq_mul, Complex.real_smul,
    unentangledWinProbVal_eq_sum_subspaceIntersectionCount, lamVal]
  push_cast
  ring

/-- Achievability of `unentangledWinProbVal n k` by the constant strategy $f(W) = g(W) = 0$
with eigenvector $\ket{\phi} = \sum_{W \in \mathrm{Gr}_2(n, k)} \ket{W}$. -/
theorem unentangledStrategyWinProb_zero_zero {n k : ℕ} (hkn : k ≤ n) :
    unentangledStrategyWinProb (fun _ : BinSubspace n k ↦ (0 : Fin n → ZMod 2))
      (fun _ : BinSubspace n k ↦ (0 : Fin n → ZMod 2)) = unentangledWinProbVal n k := by
  refine le_antisymm (unentangledStrategyWinProb_le hkn _ _) ?_
  obtain ⟨hφ_ne, heig⟩ := unentangledZeroEigenvec_spec hkn
  have hnorm_ge :
      unentangledWinProbVal n k * ‖unentangledZeroEigenvec n k‖ ≤
        unentangledStrategyWinProb (fun _ : BinSubspace n k ↦ (0 : Fin n → ZMod 2))
          (fun _ : BinSubspace n k ↦ (0 : Fin n → ZMod 2)) *
          ‖unentangledZeroEigenvec n k‖ := by
    have hle :=
      (unentangledStrategyOp (fun _ : BinSubspace n k ↦ (0 : Fin n → ZMod 2))
        (fun _ : BinSubspace n k ↦ (0 : Fin n → ZMod 2))).le_opNorm
        (unentangledZeroEigenvec n k)
    rw [heig, norm_smul, Real.norm_of_nonneg (unentangledWinProbVal_pos hkn).le] at hle
    exact hle
  exact le_of_mul_le_mul_right hnorm_ge (norm_pos_iff.mpr hφ_ne)

/-- For all $0 \le k \le n$, the optimal deterministic unentangled winning probability equals
$$p_{\mathrm{opt}}^u(n, k) = \frac{1}{\binom{n}{k}_2}
  \sum_{m=0}^k 2^{m^2} \binom{n-k}{m}_2 \binom{k}{m}_2 2^{-m}.$$ -/
theorem optUnentangledWinProb_eq {n k : ℕ} (hkn : k ≤ n) :
    optUnentangledWinProb n k = unentangledWinProbVal n k := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨unentangledWinProbVal n k, ⟨(fun _ ↦ 0, fun _ ↦ 0),
      unentangledStrategyWinProb_zero_zero hkn⟩⟩ ?_
    rintro p ⟨⟨f, g⟩, rfl⟩
    exact unentangledStrategyWinProb_le hkn f g
  · have hbdd :
        BddAbove (Set.range fun p : (BinSubspace n k → (Fin n → ZMod 2)) ×
          (BinSubspace n k → (Fin n → ZMod 2)) ↦ unentangledStrategyWinProb p.1 p.2) := by
      refine ⟨unentangledWinProbVal n k, ?_⟩
      rintro p ⟨⟨f, g⟩, rfl⟩
      exact unentangledStrategyWinProb_le hkn f g
    exact le_csSup hbdd ⟨(fun _ ↦ 0, fun _ ↦ 0), unentangledStrategyWinProb_zero_zero hkn⟩

/-- Exponential decay bound for the optimal unentangled winning probability:
$$p_{\mathrm{opt}}^u(n, k) \le \frac{23}{5} \cdot 2^{-\min\{k, n - k\}} = O(2^{-\min\{k, n-k\}})$$
for all $0 \le k \le n$. -/
theorem optUnentangledWinProb_bound {n k : ℕ} (hkn : k ≤ n) :
    optUnentangledWinProb n k ≤ (23 / 5 : ℝ) * ((2 : ℝ)⁻¹) ^ min k (n - k) := by
  rw [optUnentangledWinProb_eq hkn]
  exact unentangledWinProbVal_le_const_mul hkn

end UnentangledStrategies

end Papers.arxiv_2501_17736
