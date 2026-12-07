module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyu Wang, Molei Liu, Jing Lei, Francis
   Bach, Zijian Guo, "StablePCA: Distributionally Robust Learning of Shared Representations from
   Multi-Source Data", arXiv:2505.00940 (v3), https://arxiv.org/abs/2505.00940. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00940.MatrixEntropyConvexity
public import Papers.arxiv_2505_00940.VonNeumannTraceIneq

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Closed-Form Fantope Mirror Update

This module formalizes the closed-form Fantope mirror update in Proposition 1 and Appendix B.1 of
Wang, Liu, Lei, Bach, and Guo (`arXiv:2505.00940v3`):

1. **Threshold normalization (Proposition 1)**: `fantopeClippedSum`,
   `existsUnique_fantopeClippedSum_eq`, and `fantopeThresholdNu`.
2. **Closed-form Fantope mirror update**: `fantopeMirrorThreshold`, `fantopeMirrorFromDual`,
   `fantopeMirrorUpdate`, spectral characterization, Fantope/PosDef invariants,
   eigenvalue reduction via `VonNeumannTraceIneq`, Bregman proximal inequality
   `fantopeMirrorUpdate_bregman_prox_le`, and unique global minimality
   `fantopeMirrorUpdate_eq_iff_obj_eq`.

## Main declarations

- `Papers.arxiv_2505_00940.fantopeClippedSum`, `Papers.arxiv_2505_00940.fantopeThresholdNu`,
  `Papers.arxiv_2505_00940.fantopeMirrorFromDual`,
  `Papers.arxiv_2505_00940.fantopeMirrorUpdate`: closed-form truncated exponential Fantope
  mirror update.
- `Papers.arxiv_2505_00940.fantopeMirrorFromDual_eq_sortedEigenDecomp`: sorted-eigenbasis
  representation with clipped exponential eigenvalues summing to `k`.
- `Papers.arxiv_2505_00940.fantopeMirrorUpdate_mem_fantope`,
  `Papers.arxiv_2505_00940.fantopeMirrorUpdate_posDef`,
  `Papers.arxiv_2505_00940.fantopeMirrorUpdate_bregman_prox_le`,
  `Papers.arxiv_2505_00940.fantopeMirrorUpdate_le_obj`,
  `Papers.arxiv_2505_00940.fantopeMirrorUpdate_eq_iff_obj_eq`: feasibility, positive
  definiteness, proximal inequality, and unique optimality on `fantope d k`.

## Source correspondence

- `main.tex`:
  - Section 3.2 (Proposition 1 and Mirror-Prox updates): `fantopeMirrorUpdate` and
    sorted-eigendecomposition formula.
  - Appendix B.1 (closed-form derivation): Bregman proximal optimality on `fantope d k`.

## Formalization notes

None (see `VonNeumannTraceIneq.lean`, `WitnessesAndErrata.lean`, and `README.md` for Lemma 5).
-/

public section

namespace Papers.arxiv_2505_00940

open Finset Real Set
open scoped BigOperators InnerProductSpace Matrix

/-! ### Closed-Form Fantope Mirror Update (`\label{prop: closed form revised}`) -/

section FantopeMirrorUpdate

/-- Clipped exponential eigenvalue sum $g(\nu) = \sum_{j=1}^d \min\{\exp(\lambda_j + \nu), 1\}$
for solving the trace normalization constraint in Proposition `\label{prop: closed form revised}`.
-/
@[expose]
noncomputable def fantopeClippedSum {d : ℕ} (lam : Fin d → ℝ) (ν : ℝ) : ℝ :=
  ∑ j : Fin d, min (Real.exp (lam j + ν)) 1

/-- Definitional equation for `fantopeClippedSum`. -/
theorem fantopeClippedSum_def {d : ℕ} (lam : Fin d → ℝ) (ν : ℝ) :
    fantopeClippedSum lam ν = ∑ j : Fin d, min (Real.exp (lam j + ν)) 1 :=
  rfl

/-- `fantopeClippedSum lam` is continuous on `ℝ`. -/
theorem continuous_fantopeClippedSum {d : ℕ} (lam : Fin d → ℝ) :
    Continuous (fantopeClippedSum lam) := by
  unfold fantopeClippedSum
  fun_prop

/-- `fantopeClippedSum lam` is monotone on `ℝ`. -/
theorem monotone_fantopeClippedSum {d : ℕ} (lam : Fin d → ℝ) :
    Monotone (fantopeClippedSum lam) := by
  intro ν₁ ν₂ hν
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact min_le_min (Real.exp_le_exp.mpr (add_le_add_right hν (lam j))) le_rfl

/-- **Existence and uniqueness of the Fantope normalization shift $\nu$**
(`\label{prop: closed form revised}`): whenever `0 < k < d`, there exists a unique `ν : ℝ` such
that $\sum_{j=1}^d \min\{\exp(\lambda_j + \nu), 1\} = k$. -/
theorem existsUnique_fantopeClippedSum_eq {d k : ℕ} (hk0 : 0 < k) (hkd : k < d)
    (lam : Fin d → ℝ) :
    ∃! ν : ℝ, fantopeClippedSum lam ν = (k : ℝ) := by
  have hd : 0 < d := lt_trans hk0 hkd
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    @Finset.univ_nonempty (Fin d) _ (Fin.pos_iff_nonempty.mp hd)
  let lamMax : ℝ := Finset.univ.sup' hne lam
  let lamMin : ℝ := Finset.univ.inf' hne lam
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let ν₀ : ℝ := Real.log ((k : ℝ) / (d : ℝ)) - lamMax
  let ν₁ : ℝ := max ν₀ (-lamMin)
  have hle_k : fantopeClippedSum lam ν₀ ≤ (k : ℝ) := by
    calc fantopeClippedSum lam ν₀
      _ ≤ ∑ _j : Fin d, (k : ℝ) / (d : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          refine (min_le_left _ _).trans ?_
          have hle_max : lam j ≤ lamMax := Finset.le_sup' lam (Finset.mem_univ j)
          have hexp : lam j + ν₀ ≤ Real.log ((k : ℝ) / (d : ℝ)) := by
            dsimp [ν₀]
            linarith
          calc Real.exp (lam j + ν₀)
            _ ≤ Real.exp (Real.log ((k : ℝ) / (d : ℝ))) := Real.exp_le_exp.mpr hexp
            _ = (k : ℝ) / (d : ℝ) := Real.exp_log (div_pos hk_pos hd_pos)
      _ = (k : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_div_cancel₀ _ hd_pos.ne']
  have hd_le : (k : ℝ) ≤ fantopeClippedSum lam ν₁ := by
    have hval : fantopeClippedSum lam ν₁ = (d : ℝ) := by
      rw [fantopeClippedSum_def]
      have hterm : ∀ j : Fin d, min (Real.exp (lam j + ν₁)) 1 = 1 := fun j ↦ by
        have hmin_le : lamMin ≤ lam j := Finset.inf'_le lam (Finset.mem_univ j)
        have hge0 : 0 ≤ lam j + ν₁ := by
          have h1 : -lamMin ≤ ν₁ := le_max_right _ _
          linarith
        exact min_eq_right (Real.one_le_exp hge0)
      simp [hterm]
    rw [hval]
    exact_mod_cast hkd.le
  have hν₀_le_ν₁ : ν₀ ≤ ν₁ := le_max_left _ _
  have hmem := intermediate_value_Icc hν₀_le_ν₁ (continuous_fantopeClippedSum lam).continuousOn
    ⟨hle_k, hd_le⟩
  rcases hmem with ⟨ν, _, hν_eq⟩
  refine ⟨ν, hν_eq, fun ν' hν'_eq ↦ ?_⟩
  by_contra hne_ν
  have hstrict : ∀ {a b : ℝ}, a < b → fantopeClippedSum lam a = (k : ℝ) →
      fantopeClippedSum lam b = (k : ℝ) → False := by
    intro a b hab ha hb
    have hex_lt1 : ∃ j₀ : Fin d, min (Real.exp (lam j₀ + a)) 1 < 1 := by
      by_contra hnot
      push Not at hnot
      have hge_d : (d : ℝ) ≤ fantopeClippedSum lam a := by
        calc (d : ℝ)
          _ = ∑ _j : Fin d, (1 : ℝ) := by simp
          _ ≤ ∑ j : Fin d, min (Real.exp (lam j + a)) 1 := Finset.sum_le_sum fun j _ ↦ hnot j
      have hk_lt_d : (k : ℝ) < (d : ℝ) := by exact_mod_cast hkd
      linarith
    rcases hex_lt1 with ⟨j₀, hj₀⟩
    have hj₀_exp : Real.exp (lam j₀ + a) < 1 := by
      by_contra hge1
      push Not at hge1
      rw [min_eq_right hge1] at hj₀
      exact lt_irrefl 1 hj₀
    have hj₀_strict : min (Real.exp (lam j₀ + a)) 1 < min (Real.exp (lam j₀ + b)) 1 := by
      rw [min_eq_left hj₀_exp.le]
      exact lt_min (Real.exp_lt_exp.mpr (add_lt_add_right hab (lam j₀))) hj₀_exp
    have hall : ∀ j : Fin d, min (Real.exp (lam j + a)) 1 ≤ min (Real.exp (lam j + b)) 1 :=
      fun j ↦ min_le_min (Real.exp_le_exp.mpr (add_le_add_right hab.le (lam j))) le_rfl
    have hsum_lt : fantopeClippedSum lam a < fantopeClippedSum lam b :=
      Finset.sum_lt_sum (fun j _ ↦ hall j) ⟨j₀, Finset.mem_univ j₀, hj₀_strict⟩
    linarith
  rcases lt_or_gt_of_ne hne_ν with hlt | hgt
  · exact hstrict hlt hν'_eq hν_eq
  · exact hstrict hgt hν_eq hν'_eq

/-- Canonical threshold parameter $\nu$ solving $\sum_j \min\{\exp(\lambda_j + \nu), 1\} = k$.
When `0 < k < d`, this is the unique solution from `existsUnique_fantopeClippedSum_eq`; when
`k = d` and `0 < d`, it equals $-\min_j \lambda_j$, making every clipped eigenvalue `1`. -/
@[expose]
noncomputable def fantopeThresholdNu {d : ℕ} (lam : Fin d → ℝ) (k : ℕ) : ℝ :=
  if hk : 0 < k ∧ k < d then
    Classical.choose (existsUnique_fantopeClippedSum_eq hk.1 hk.2 lam).exists
  else if hk_eq : k = d ∧ 0 < d then
    -(Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk_eq.2)) lam)
  else 0

/-- For `0 < k ≤ d`, `fantopeThresholdNu lam k` satisfies
`fantopeClippedSum lam (fantopeThresholdNu lam k) = k`. -/
theorem fantopeClippedSum_fantopeThresholdNu_eq {d k : ℕ} (hk0 : 0 < k) (hkd : k ≤ d)
    (lam : Fin d → ℝ) :
    fantopeClippedSum lam (fantopeThresholdNu lam k) = (k : ℝ) := by
  rw [fantopeThresholdNu]
  split_ifs with h1 h2
  · exact Classical.choose_spec (existsUnique_fantopeClippedSum_eq h1.1 h1.2 lam).exists
  · rcases h2 with ⟨rfl, _⟩
    rw [fantopeClippedSum_def]
    have hterm : ∀ j : Fin k,
        min (Real.exp (lam j + -Finset.univ.inf'
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk0)) lam)) 1 = 1 := by
      intro j
      have hinf : Finset.univ.inf'
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk0)) lam ≤ lam j :=
        Finset.inf'_le lam (Finset.mem_univ j)
      exact min_eq_right (Real.one_le_exp (by linarith))
    simp [hterm]
  · exfalso
    rcases lt_or_eq_of_le hkd with hlt | rfl
    · exact h1 ⟨hk0, hlt⟩
    · exact h2 ⟨rfl, hk0⟩

/-- Uniqueness of `fantopeThresholdNu lam k` when `0 < k < d`. -/
theorem fantopeThresholdNu_eq_of_eq {d k : ℕ} (hk0 : 0 < k) (hkd : k < d)
    (lam : Fin d → ℝ) {ν : ℝ} (hν : fantopeClippedSum lam ν = (k : ℝ)) :
    ν = fantopeThresholdNu lam k := by
  have hu := existsUnique_fantopeClippedSum_eq hk0 hkd lam
  have h1 := fantopeClippedSum_fantopeThresholdNu_eq hk0 hkd.le lam
  exact hu.unique hν h1

private lemma cfc_eq_orthogonal_diagonal {d : ℕ} {A U : Matrix (Fin d) (Fin d) ℝ}
    {lam : Fin d → ℝ} (heig : Matrix.IsSortedEigenDecomp A lam U) (f : ℝ → ℝ) :
    cfc f A = U * Matrix.diagonal (fun j ↦ f (lam j)) * Uᵀ := by
  rcases Matrix.isSortedEigenDecomp_iff.mp heig with ⟨hU, _, hA_eq⟩
  have hAh : A.IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_of_isSortedEigenDecomp heig)
  have hUtU : Uᵀ * U = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hU
  have hUUt : U * Uᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hU
  have hmulU : cfc f A * U = U * Matrix.diagonal (fun j ↦ f (lam j)) := by
    ext i j
    let vj : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun r ↦ U r j)
    have hvj : A.toEuclideanLin vj = lam j • vj := by
      ext r
      change (A *ᵥ fun s ↦ U s j) r = lam j * U r j
      have hcol : (A *ᵥ fun s ↦ U s j) r = (A * U) r j := rfl
      have hAU : A * U = U * Matrix.diagonal lam := by
        calc A * U
          _ = (U * Matrix.diagonal lam * Uᵀ) * U := by rw [← hA_eq]
          _ = U * Matrix.diagonal lam * (Uᵀ * U) := by simp [Matrix.mul_assoc]
          _ = U * Matrix.diagonal lam := by rw [hUtU, Matrix.mul_one]
      rw [hcol, hAU, Matrix.mul_diagonal]
      ring
    have hcfc_vj := hAh.toEuclideanLin_cfc_apply_of_apply_eq_smul f hvj
    have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i) hcfc_vj
    change ((cfc f A) * U) i j = f (lam j) * U i j at hcoord
    rw [hcoord, Matrix.mul_diagonal]
    ring
  calc cfc f A
    _ = cfc f A * (U * Uᵀ) := by rw [hUUt, Matrix.mul_one]
    _ = (cfc f A * U) * Uᵀ := (Matrix.mul_assoc (cfc f A) U Uᵀ).symm
    _ = U * Matrix.diagonal (fun j ↦ f (lam j)) * Uᵀ := by rw [hmulU]

/-- Basis-independent dual threshold $\nu$ associated to the matrix `A` for the Fantope trace
constraint $\mathrm{Tr}(\min\{\exp(A + \nu I_d), I_d\}) = k$. -/
@[expose]
noncomputable def fantopeMirrorThreshold {d : ℕ} (k : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  if hA : A.IsHermitian then fantopeThresholdNu hA.eigenvalues k else 0

/-- Basis-independent closed-form Fantope mirror map from a dual matrix `A`:
$\min\{\exp(A + \nu I_d), I_d\} = \mathrm{cfc}(\lambda \mapsto \min\{\exp(\lambda + \nu), 1\}, A)$.
-/
@[expose]
noncomputable def fantopeMirrorFromDual {d : ℕ} (k : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  let ν := fantopeMirrorThreshold k A
  cfc (fun x : ℝ ↦ min (Real.exp (x + ν)) 1) A

/-- Definitional equation for `fantopeMirrorFromDual`. -/
theorem fantopeMirrorFromDual_def {d : ℕ} (k : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) :
    fantopeMirrorFromDual k A =
      cfc (fun x : ℝ ↦ min (Real.exp (x + fantopeMirrorThreshold k A)) 1) A :=
  rfl

/-- Closed-form Fantope mirror update (`\label{prop: closed form revised}`):
given current iterate $M' \succ 0$ and scaled symmetric gradient step $G$ (e.g.
$G = \eta_M \nabla_M f(M_{\mathrm{grad}}, \omega) = -\eta_M \Sigma(\omega)$), evaluates
`fantopeMirrorFromDual k (cfc Real.log M' - G)`. -/
@[expose]
noncomputable def fantopeMirrorUpdate {d : ℕ} (k : ℕ) (M' G : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fantopeMirrorFromDual k (cfc Real.log M' - G)

/-- Definitional equation for `fantopeMirrorUpdate`. -/
theorem fantopeMirrorUpdate_def {d : ℕ} (k : ℕ) (M' G : Matrix (Fin d) (Fin d) ℝ) :
    fantopeMirrorUpdate k M' G = fantopeMirrorFromDual k (cfc Real.log M' - G) :=
  rfl

/-- `fantopeMirrorFromDual k A` is always Hermitian. -/
theorem isHermitian_fantopeMirrorFromDual {d : ℕ} (k : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) :
    (fantopeMirrorFromDual k A).IsHermitian :=
  Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ A)

/-- `fantopeMirrorFromDual k A` is always symmetric. -/
theorem isSymm_fantopeMirrorFromDual {d : ℕ} (k : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) :
    (fantopeMirrorFromDual k A).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (isHermitian_fantopeMirrorFromDual k A)

/-- `fantopeMirrorUpdate k M' G` is always Hermitian. -/
theorem isHermitian_fantopeMirrorUpdate {d : ℕ} (k : ℕ) (M' G : Matrix (Fin d) (Fin d) ℝ) :
    (fantopeMirrorUpdate k M' G).IsHermitian :=
  isHermitian_fantopeMirrorFromDual k _

/-- `fantopeMirrorUpdate k M' G` is always symmetric. -/
theorem isSymm_fantopeMirrorUpdate {d : ℕ} (k : ℕ) (M' G : Matrix (Fin d) (Fin d) ℝ) :
    (fantopeMirrorUpdate k M' G).IsSymm :=
  isSymm_fantopeMirrorFromDual k _

private lemma fantopeClippedSum_sorted_eq_eigenvalues {d : ℕ}
    {A U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (heig : Matrix.IsSortedEigenDecomp A lam U) (ν : ℝ) :
    fantopeClippedSum lam ν =
      fantopeClippedSum
        (Matrix.isHermitian_iff_isSymm.mpr (isSymm_of_isSortedEigenDecomp heig)).eigenvalues ν := by
  let hAh : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (isSymm_of_isSortedEigenDecomp heig)
  let f : ℝ → ℝ := fun x ↦ min (Real.exp (x + ν)) 1
  have hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ := (Matrix.isSortedEigenDecomp_iff.mp heig).1
  have hUtU : Uᵀ * U = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hU
  have h1 : (cfc f A).trace = ∑ j : Fin d, f (hAh.eigenvalues j) := by
    rw [hAh.trace_cfc]
    rfl
  have h2 : (cfc f A).trace = ∑ j : Fin d, f (lam j) := by
    rw [cfc_eq_orthogonal_diagonal heig f, Matrix.trace_mul_comm (U * Matrix.diagonal _),
      ← Matrix.mul_assoc, hUtU, Matrix.one_mul, Matrix.trace_diagonal]
  rw [fantopeClippedSum_def, fantopeClippedSum_def]
  exact h2.symm.trans h1

/-- **Spectral characterization of `fantopeMirrorFromDual`**
(`\label{prop: closed form revised}`, `\label{eq: omega update 1}`--`\label{eq: omega update 2}`):
for `0 < k ≤ d` and any sorted eigendecomposition `Matrix.IsSortedEigenDecomp A lam U`,
`fantopeMirrorFromDual k A` equals
$U \mathrm{Diag}(\min\{\exp(\lambda_j + \nu), 1\}) U^\top$ where
$\nu = \mathrm{fantopeThresholdNu}\ \lambda\ k$ (uniquely determined when $k < d$). -/
theorem fantopeMirrorFromDual_eq_sortedEigenDecomp {d k : ℕ} (hk0 : 0 < k) (hkd : k ≤ d)
    {A U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (heig : Matrix.IsSortedEigenDecomp A lam U) :
    fantopeMirrorFromDual k A =
      U * Matrix.diagonal (fun j ↦ min (Real.exp (lam j + fantopeMirrorThreshold k A)) 1) * Uᵀ ∧
      fantopeClippedSum lam (fantopeMirrorThreshold k A) = (k : ℝ) ∧
      (k < d → fantopeMirrorThreshold k A = fantopeThresholdNu lam k) := by
  let hAh : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (isSymm_of_isSortedEigenDecomp heig)
  have hthr_eq : fantopeMirrorThreshold k A = fantopeThresholdNu hAh.eigenvalues k := by
    rw [fantopeMirrorThreshold]
    simp only [hAh, ↓reduceDIte]
  have hsum : fantopeClippedSum lam (fantopeMirrorThreshold k A) = (k : ℝ) := by
    rw [hthr_eq, fantopeClippedSum_sorted_eq_eigenvalues heig]
    exact fantopeClippedSum_fantopeThresholdNu_eq hk0 hkd hAh.eigenvalues
  refine ⟨?_, hsum, fun hlt ↦ fantopeThresholdNu_eq_of_eq hk0 hlt lam hsum⟩
  rw [fantopeMirrorFromDual_def]
  exact cfc_eq_orthogonal_diagonal heig _

/-- For `0 < k ≤ d` and Hermitian `A`, `fantopeMirrorFromDual k A` belongs to `fantope d k`. -/
theorem fantopeMirrorFromDual_mem_fantope {d k : ℕ} (hk0 : 0 < k) (hkd : k ≤ d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    fantopeMirrorFromDual k A ∈ fantope d k := by
  obtain ⟨lam, U, heig⟩ := hA.exists_isSortedEigenDecomp
  rcases fantopeMirrorFromDual_eq_sortedEigenDecomp hk0 hkd heig with ⟨hdecomp, hsum, _⟩
  let hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ := (Matrix.isSortedEigenDecomp_iff.mp heig).1
  let hUtU : Uᵀ * U = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hU
  let ξ : Fin d → ℝ := fun j ↦ min (Real.exp (lam j + fantopeMirrorThreshold k A)) 1
  have hξ_nn : ∀ j : Fin d, 0 ≤ ξ j := fun j ↦
    le_min (Real.exp_pos _).le zero_le_one
  have hξ_le1 : ∀ j : Fin d, ξ j ≤ 1 := fun j ↦ min_le_right _ _
  have hdiag_mem : Matrix.diagonal ξ ∈ fantope d k := by
    refine ⟨Matrix.PosSemidef.diagonal hξ_nn, ?_, ?_⟩
    · have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) - Matrix.diagonal ξ =
          Matrix.diagonal (fun j ↦ 1 - ξ j) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp [Matrix.one_apply_eq]
        · simp [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
      rw [h1]
      exact Matrix.PosSemidef.diagonal fun j ↦ sub_nonneg.mpr (hξ_le1 j)
    · rw [Matrix.trace_diagonal]
      exact hsum
  rw [hdecomp]
  have hUt_orth : Uᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    simpa [Matrix.transpose_transpose] using hUtU
  simpa [Matrix.transpose_transpose] using orthogonal_conj_mem_fantope hdiag_mem hUt_orth

/-- For `0 < k ≤ d` and Hermitian `A`, `fantopeMirrorFromDual k A` is strictly positive definite.
-/
theorem fantopeMirrorFromDual_posDef {d k : ℕ} (hk0 : 0 < k) (hkd : k ≤ d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    (fantopeMirrorFromDual k A).PosDef := by
  obtain ⟨lam, U, heig⟩ := hA.exists_isSortedEigenDecomp
  have hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ := (Matrix.isSortedEigenDecomp_iff.mp heig).1
  have hUUt : U * Uᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hU
  have hdecomp := (fantopeMirrorFromDual_eq_sortedEigenDecomp hk0 hkd heig).1
  let ξ : Fin d → ℝ := fun j ↦ min (Real.exp (lam j + fantopeMirrorThreshold k A)) 1
  have hξ_pos : ∀ j : Fin d, 0 < ξ j := fun j ↦ lt_min (Real.exp_pos _) zero_lt_one
  rw [hdecomp]
  have hdiag_pd : (Matrix.diagonal ξ).PosDef := Matrix.PosDef.diagonal hξ_pos
  have hU_inj : Function.Injective (fun v : Fin d → ℝ ↦ Matrix.vecMul v U) := by
    intro x y hxy
    have h1 := congrArg (fun v ↦ Matrix.vecMul v Uᵀ) hxy
    simpa only [Matrix.vecMul_vecMul, hUUt, Matrix.vecMul_one] using h1
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hdiag_pd.mul_mul_conjTranspose_same hU_inj

/-- For `0 < k ≤ d` and symmetric `G`, `fantopeMirrorUpdate k M' G` lies in `fantope d k` and is
strictly positive definite. -/
theorem fantopeMirrorUpdate_mem_fantope_and_posDef {d k : ℕ} (hk0 : 0 < k) (hkd : k ≤ d)
    (M' : Matrix (Fin d) (Fin d) ℝ) {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.IsSymm) :
    fantopeMirrorUpdate k M' G ∈ fantope d k ∧ (fantopeMirrorUpdate k M' G).PosDef := by
  have hlog : (cfc Real.log M').IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log M')
  have hA : (cfc Real.log M' - G).IsHermitian :=
    hlog.sub (Matrix.isHermitian_iff_isSymm.mpr hG)
  rw [fantopeMirrorUpdate_def]
  exact ⟨fantopeMirrorFromDual_mem_fantope hk0 hkd hA, fantopeMirrorFromDual_posDef hk0 hkd hA⟩

/-- For `0 < k ≤ d` and symmetric `G`, `fantopeMirrorUpdate k M' G` belongs to `fantope d k`.
-/
theorem fantopeMirrorUpdate_mem_fantope {d k : ℕ} (hk0 : 0 < k) (hkd : k ≤ d)
    (M' : Matrix (Fin d) (Fin d) ℝ) {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.IsSymm) :
    fantopeMirrorUpdate k M' G ∈ fantope d k :=
  (fantopeMirrorUpdate_mem_fantope_and_posDef hk0 hkd M' hG).1

/-- For `0 < k ≤ d` and symmetric `G`, `fantopeMirrorUpdate k M' G` is strictly positive
definite. -/
theorem fantopeMirrorUpdate_posDef {d k : ℕ} (hk0 : 0 < k) (hkd : k ≤ d)
    (M' : Matrix (Fin d) (Fin d) ℝ) {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.IsSymm) :
    (fantopeMirrorUpdate k M' G).PosDef :=
  (fantopeMirrorUpdate_mem_fantope_and_posDef hk0 hkd M' hG).2

/-- **Eigenvalue reduction of the Fantope mirror objective** (`\label{eq:M_simplified}` to
`\label{eq:xi_problem}`): by the symmetric von Neumann trace inequality
`\label{lemma: trace inequality}`, for any `M ∈ fantope d k` with sorted eigendecomposition
`heigM : Matrix.IsSortedEigenDecomp M ξ V` and `A = U * Diagonal(lam) * Uᵀ`,
$\langle -A, M\rangle + \psi_1(M) \ge -\sum_{j=1}^d \lambda_j \xi_j +
\sum_{j=1}^d \xi_j \log \xi_j$. -/
theorem fantope_mirror_obj_ge_eigenvalue_obj {d : ℕ}
    {A U M V : Matrix (Fin d) (Fin d) ℝ} {lam ξ : Fin d → ℝ}
    (heigA : Matrix.IsSortedEigenDecomp A lam U)
    (heigM : Matrix.IsSortedEigenDecomp M ξ V) :
    -(∑ j : Fin d, lam j * ξ j) + ∑ j : Fin d, ξ j * Real.log (ξ j) ≤
      traceInner (-A) M + matrixNegEntropy M := by
  have hvn := traceInner_le_sum_mul_eigenvalues heigA heigM
  have hV : V ∈ Matrix.orthogonalGroup (Fin d) ℝ := (Matrix.isSortedEigenDecomp_iff.mp heigM).1
  have hVtV : Vᵀ * V = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hV
  have hent : matrixNegEntropy M = ∑ j : Fin d, ξ j * Real.log (ξ j) := by
    rw [matrixNegEntropy_def, cfc_eq_orthogonal_diagonal heigM (fun x ↦ x * Real.log x),
      Matrix.trace_mul_comm (V * Matrix.diagonal _), ← Matrix.mul_assoc, hVtV, Matrix.one_mul,
      Matrix.trace_diagonal]
  rw [traceInner_neg_left, hent]
  linarith

private lemma log_min_exp_eq_min {x ν : ℝ} :
    Real.log (min (Real.exp (x + ν)) 1) = min (x + ν) 0 := by
  by_cases h : x + ν ≤ 0
  · have hexp : Real.exp (x + ν) ≤ 1 := Real.exp_le_one_iff.mpr h
    rw [min_eq_left hexp, Real.log_exp, min_eq_left h]
  · have hgt : 0 < x + ν := lt_of_not_ge h
    have hexp : 1 ≤ Real.exp (x + ν) := Real.one_le_exp hgt.le
    rw [min_eq_right hexp, Real.log_one, min_eq_right hgt.le]

private lemma min_sub_id_eq_sub_max (x ν : ℝ) :
    min (x + ν) 0 - x = ν - max (x + ν) 0 := by
  by_cases h : x + ν ≤ 0
  · rw [min_eq_left h, max_eq_right h]
    ring
  · have hgt : 0 < x + ν := lt_of_not_ge h
    rw [min_eq_right hgt.le, max_eq_left hgt.le]
    ring

/-- **Exact Bregman proximal optimality gap for `fantopeMirrorFromDual`**: for `0 < k ≤ d`,
Hermitian `A`, `M* = fantopeMirrorFromDual k A`, and any `M ∈ fantope d k`,
$(-\langle A, M \rangle + \psi_1(M)) - (-\langle A, M^* \rangle + \psi_1(M^*)) \ge
D_{\psi_1}(M, M^*)$. -/
theorem fantopeMirrorFromDual_obj_sub_ge_matrixKLDiv {d k : ℕ} (hk0 : 0 < k) (hkd : k ≤ d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M ∈ fantope d k) :
    matrixKLDiv M (fantopeMirrorFromDual k A) ≤
      (traceInner (-A) M + matrixNegEntropy M) -
        (traceInner (-A) (fantopeMirrorFromDual k A) +
          matrixNegEntropy (fantopeMirrorFromDual k A)) := by
  let MStar := fantopeMirrorFromDual k A
  let ν := fantopeMirrorThreshold k A
  have hMStar_fan : MStar ∈ fantope d k := fantopeMirrorFromDual_mem_fantope hk0 hkd hA
  have hMStar_symm : MStar.IsSymm := isSymm_of_mem_fantope hMStar_fan
  have hM_symm : M.IsSymm := isSymm_of_mem_fantope hM
  have hbreg :
      matrixKLDiv M MStar =
        (matrixNegEntropy M - matrixNegEntropy MStar) -
          traceInner (matrixNegEntropyGrad MStar) (M - MStar) := by
    rw [← matrixKLDiv_eq_bregmanDiv hM_symm hMStar_symm (hM.2.2.trans hMStar_fan.2.2.symm),
      bregmanDiv_def]
  have hgrad_decomp :
      matrixNegEntropyGrad MStar - A =
        (ν + 1) • (1 : Matrix (Fin d) (Fin d) ℝ) -
          cfc (fun x : ℝ ↦ max (x + ν) 0) A := by
    have hlogMStar : cfc Real.log MStar = cfc (fun x : ℝ ↦ min (x + ν) 0) A := by
      let f : ℝ → ℝ := fun x : ℝ ↦ min (Real.exp (x + ν)) 1
      have hf_cont : ContinuousOn f (spectrum ℝ A) :=
        ((Real.continuous_exp.comp (continuous_id.add continuous_const)).min
          continuous_const).continuousOn
      have hlog_cont : ContinuousOn Real.log (f '' spectrum ℝ A) := by
        rintro _ ⟨x, _, rfl⟩
        exact (Real.continuousAt_log (lt_min (Real.exp_pos _) zero_lt_one).ne').continuousWithinAt
      have hcomp := (cfc_comp Real.log f A hA.isSelfAdjoint hlog_cont hf_cont).symm
      dsimp [MStar]
      rw [fantopeMirrorFromDual_def]
      change cfc Real.log (cfc f A) = _
      rw [hcomp]
      refine cfc_congr fun x _ ↦ ?_
      exact log_min_exp_eq_min
    have hcont : ∀ g : ℝ → ℝ, ContinuousOn g (spectrum ℝ A) := fun g ↦
      A.finite_real_spectrum.continuousOn g
    have hsub1 : cfc (fun x : ℝ ↦ min (x + ν) 0) A - A =
        cfc (fun x : ℝ ↦ ν - max (x + ν) 0) A := by
      have hid : A = cfc (fun x : ℝ ↦ x) A := (cfc_id' ℝ A hA.isSelfAdjoint).symm
      conv_lhs => rhs; rw [hid]
      rw [← cfc_sub _ _ A (hcont _) (hcont _)]
      exact cfc_congr fun x _ ↦ min_sub_id_eq_sub_max x ν
    have hsub2 : cfc (fun x : ℝ ↦ ν - max (x + ν) 0) A =
        ν • (1 : Matrix (Fin d) (Fin d) ℝ) - cfc (fun x : ℝ ↦ max (x + ν) 0) A := by
      rw [cfc_sub _ _ A (hcont _) (hcont _), cfc_const ν A hA.isSelfAdjoint,
        Algebra.algebraMap_eq_smul_one]
    rw [matrixNegEntropyGrad_def, hlogMStar, add_sub_right_comm, hsub1, hsub2, add_smul, one_smul]
    abel
  have hdiff_eq :
      ((traceInner (-A) M + matrixNegEntropy M) -
          (traceInner (-A) MStar + matrixNegEntropy MStar)) - matrixKLDiv M MStar =
        traceInner (matrixNegEntropyGrad MStar - A) (M - MStar) := by
    rw [hbreg, traceInner_neg_left, traceInner_neg_left, traceInner_sub_left,
      traceInner_sub_right, traceInner_sub_right]
    ring
  have hRHS :
      traceInner (matrixNegEntropyGrad MStar - A) (M - MStar) =
        traceInner (cfc (fun x : ℝ ↦ max (x + ν) 0) A) (MStar - M) := by
    rw [hgrad_decomp, traceInner_sub_left, traceInner_smul_left]
    have htr0 : traceInner (1 : Matrix (Fin d) (Fin d) ℝ) (M - MStar) = 0 := by
      rw [traceInner_eq_trace_mul_of_isSymm Matrix.isSymm_one, Matrix.one_mul, Matrix.trace_sub,
        hM.2.2, hMStar_fan.2.2, sub_self]
    rw [htr0, mul_zero, zero_sub, ← traceInner_neg_right, neg_sub]
  obtain ⟨lam, U, heig⟩ := hA.exists_isSortedEigenDecomp
  have hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ := (Matrix.isSortedEigenDecomp_iff.mp heig).1
  have hUtU : Uᵀ * U = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hU
  have hC_diag : cfc (fun x : ℝ ↦ max (x + ν) 0) A =
      U * Matrix.diagonal (fun j ↦ max (lam j + ν) 0) * Uᵀ :=
    cfc_eq_orthogonal_diagonal heig _
  have hMStar_diag : MStar =
      U * Matrix.diagonal (fun j ↦ min (Real.exp (lam j + ν)) 1) * Uᵀ :=
    (fantopeMirrorFromDual_eq_sortedEigenDecomp hk0 hkd heig).1
  let D : Matrix (Fin d) (Fin d) ℝ := Uᵀ * M * U
  have hD_fan : D ∈ fantope d k := orthogonal_conj_mem_fantope hM hU
  have hD_le1 : ∀ j : Fin d, D j j ≤ 1 := diag_le_one_of_mem_fantope hD_fan
  have hconj :
      Uᵀ * (MStar - M) * U =
        Matrix.diagonal (fun j ↦ min (Real.exp (lam j + ν)) 1) - D := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hMStar_diag]
    have h1 : Uᵀ * (U * Matrix.diagonal (fun j ↦ min (Real.exp (lam j + ν)) 1) * Uᵀ) * U =
        Matrix.diagonal (fun j ↦ min (Real.exp (lam j + ν)) 1) := by
      calc Uᵀ * (U * Matrix.diagonal (fun j ↦ min (Real.exp (lam j + ν)) 1) * Uᵀ) * U
        _ = (Uᵀ * U) * Matrix.diagonal (fun j ↦ min (Real.exp (lam j + ν)) 1) * (Uᵀ * U) := by
          simp [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun j ↦ min (Real.exp (lam j + ν)) 1) := by
          rw [hUtU, Matrix.one_mul, Matrix.mul_one]
    rw [h1]
  have htr_sum :
      traceInner (cfc (fun x : ℝ ↦ max (x + ν) 0) A) (MStar - M) =
        ∑ j : Fin d, max (lam j + ν) 0 * (min (Real.exp (lam j + ν)) 1 - D j j) := by
    have hCsymm : (cfc (fun x : ℝ ↦ max (x + ν) 0) A).IsSymm :=
      Matrix.isHermitian_iff_isSymm.mp
        (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ A))
    rw [traceInner_eq_trace_mul_of_isSymm hCsymm, hC_diag]
    have hmul :
        (U * Matrix.diagonal (fun j ↦ max (lam j + ν) 0) * Uᵀ * (MStar - M)).trace =
          (Matrix.diagonal (fun j ↦ max (lam j + ν) 0) * (Uᵀ * (MStar - M) * U)).trace := by
      have hassoc : U * Matrix.diagonal (fun j ↦ max (lam j + ν) 0) * Uᵀ * (MStar - M) =
          U * (Matrix.diagonal (fun j ↦ max (lam j + ν) 0) * (Uᵀ * (MStar - M))) := by
        simp [Matrix.mul_assoc]
      rw [hassoc, Matrix.trace_mul_comm U]
      congr 1
      simp [Matrix.mul_assoc]
    rw [hmul, hconj, Matrix.trace]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.diag_apply, Matrix.diagonal_mul]
  have hRHS_nonneg : 0 ≤ traceInner (cfc (fun x : ℝ ↦ max (x + ν) 0) A) (MStar - M) := by
    rw [htr_sum]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    by_cases hpos : lam j + ν ≤ 0
    · rw [max_eq_right hpos, zero_mul]
    · have hgt : 0 < lam j + ν := lt_of_not_ge hpos
      have hexp : 1 ≤ Real.exp (lam j + ν) := Real.one_le_exp hgt.le
      rw [max_eq_left hgt.le, min_eq_right hexp]
      exact mul_nonneg hgt.le (sub_nonneg.mpr (hD_le1 j))
  change matrixKLDiv M MStar ≤
    (traceInner (-A) M + matrixNegEntropy M) - (traceInner (-A) MStar + matrixNegEntropy MStar)
  linarith

/-- **Bregman proximal inequality for `fantopeMirrorUpdate`** (exact form required by
`mirror_prox_conv_general_paper_of_step`): for `0 < k ≤ d`, arbitrary reference matrix `M'`,
symmetric `G`, and `M* = fantopeMirrorUpdate k M' G`,
$\langle G, M^* - M\rangle \le D_{\psi_1}(M, M') - D_{\psi_1}(M, M^*) - D_{\psi_1}(M^*, M')$
for all $M \in \mathcal{F}^k$. -/
theorem fantopeMirrorUpdate_bregman_prox_le {d k : ℕ} (hk0 : 0 < k) (hkd : k ≤ d)
    (M' : Matrix (Fin d) (Fin d) ℝ) {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.IsSymm) {M : Matrix (Fin d) (Fin d) ℝ} (hM : M ∈ fantope d k) :
    traceInner G (fantopeMirrorUpdate k M' G - M) ≤
      matrixKLDiv M M' - matrixKLDiv M (fantopeMirrorUpdate k M' G) -
        matrixKLDiv (fantopeMirrorUpdate k M' G) M' := by
  let A : Matrix (Fin d) (Fin d) ℝ := cfc Real.log M' - G
  let MStar : Matrix (Fin d) (Fin d) ℝ := fantopeMirrorUpdate k M' G
  have hlog : (cfc Real.log M').IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log M')
  have hA : A.IsHermitian := hlog.sub (Matrix.isHermitian_iff_isSymm.mpr hG)
  have hgap := fantopeMirrorFromDual_obj_sub_ge_matrixKLDiv hk0 hkd hA hM
  have hMStar_fan : MStar ∈ fantope d k := fantopeMirrorUpdate_mem_fantope hk0 hkd M' hG
  have hkl_exp : ∀ X ∈ fantope d k,
      traceInner (-A) X + matrixNegEntropy X = traceInner G X + matrixKLDiv X M' := by
    intro X hX
    have hX_h : X.IsHermitian := isHermitian_of_mem_fantope hX
    have hentX : matrixNegEntropy X = (X * cfc Real.log X).trace :=
      matrixNegEntropy_eq_trace_mul_cfc_log hX_h
    have hlog_tr : traceInner (cfc Real.log M') X = (X * cfc Real.log M').trace := by
      rw [traceInner_eq_trace_mul_of_isSymm (Matrix.isHermitian_iff_isSymm.mp hlog) X,
        Matrix.trace_mul_comm]
    have hkl : matrixKLDiv X M' = matrixNegEntropy X - traceInner (cfc Real.log M') X := by
      rw [matrixKLDiv_def, Matrix.mul_sub, Matrix.trace_sub, hentX, hlog_tr]
    have hneg_A : traceInner (-A) X = traceInner G X - traceInner (cfc Real.log M') X := by
      have h1 : -A = G - cfc Real.log M' := by
        dsimp [A]
        abel
      rw [h1, traceInner_sub_left]
    linarith
  have h1 := hkl_exp M hM
  have h2 := hkl_exp MStar hMStar_fan
  have hsub : traceInner G MStar - traceInner G M = traceInner G (MStar - M) :=
    (traceInner_sub_right G MStar M).symm
  change matrixKLDiv M MStar ≤
    (traceInner (-A) M + matrixNegEntropy M) - (traceInner (-A) MStar + matrixNegEntropy MStar)
    at hgap
  rw [h1, h2] at hgap
  linarith

/-- **Global optimality of `fantopeMirrorUpdate`** (`\label{prop: closed form revised}`):
`M* = fantopeMirrorUpdate k M' G` minimizes $M \mapsto \langle G, M\rangle + D_{\psi_1}(M, M')$
over `fantope d k`. -/
theorem fantopeMirrorUpdate_le_obj {d k : ℕ} (hk0 : 0 < k) (hkd : k ≤ d)
    (M' : Matrix (Fin d) (Fin d) ℝ) {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.IsSymm) {M : Matrix (Fin d) (Fin d) ℝ} (hM : M ∈ fantope d k) :
    traceInner G (fantopeMirrorUpdate k M' G) + matrixKLDiv (fantopeMirrorUpdate k M' G) M' ≤
      traceInner G M + matrixKLDiv M M' := by
  have hprox := fantopeMirrorUpdate_bregman_prox_le hk0 hkd M' hG hM
  have hMStar_pd := fantopeMirrorUpdate_posDef hk0 hkd M' hG
  have hkl_nn := matrixKLDiv_nonneg_of_posDef hM.1 hMStar_pd
    (hM.2.2.trans (fantopeMirrorUpdate_mem_fantope hk0 hkd M' hG).2.2.symm)
  rw [traceInner_sub_right] at hprox
  linarith

/-- **Unique global minimality of `fantopeMirrorUpdate` on `fantope d k`**
(`\label{prop: closed form revised}`): an element $M \in \mathcal{F}^k$ attains the minimum of
$M \mapsto \langle G, M\rangle + D_{\psi_1}(M, M')$ if and only if
$M = \mathrm{fantopeMirrorUpdate}\ k\ M'\ G$. -/
theorem fantopeMirrorUpdate_eq_iff_obj_eq {d k : ℕ} (hk0 : 0 < k) (hkd : k ≤ d)
    (M' : Matrix (Fin d) (Fin d) ℝ) {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.IsSymm) {M : Matrix (Fin d) (Fin d) ℝ} (hM : M ∈ fantope d k) :
    traceInner G M + matrixKLDiv M M' =
        traceInner G (fantopeMirrorUpdate k M' G) +
          matrixKLDiv (fantopeMirrorUpdate k M' G) M' ↔
      M = fantopeMirrorUpdate k M' G := by
  let MStar := fantopeMirrorUpdate k M' G
  have hMStar_fan := fantopeMirrorUpdate_mem_fantope hk0 hkd M' hG
  have hMStar_pd := fantopeMirrorUpdate_posDef hk0 hkd M' hG
  constructor
  · intro heq
    have hprox := fantopeMirrorUpdate_bregman_prox_le hk0 hkd M' hG hM
    rw [traceInner_sub_right] at hprox
    have hkl0 : matrixKLDiv M MStar ≤ 0 := by linarith
    have hkl_nn : 0 ≤ matrixKLDiv M MStar :=
      matrixKLDiv_nonneg_of_posDef hM.1 hMStar_pd (hM.2.2.trans hMStar_fan.2.2.symm)
    exact (matrixKLDiv_eq_zero_iff_of_mem_fantope hk0 hM hMStar_fan hMStar_pd).mp
      (le_antisymm hkl0 hkl_nn)
  · rintro rfl
    rfl

end FantopeMirrorUpdate

end Papers.arxiv_2505_00940
