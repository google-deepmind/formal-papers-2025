module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abraham Khan, Chao Chen, Vishwas Rao,
   Arvind K. Saibaba, "Parametric Hierarchical Matrix Approximations to Kernel Matrices",
   arXiv:2511.03109v2, https://arxiv.org/abs/2511.03109. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03109.PTTK

/-!
# Near-Field PTTK Approximation

Formalization of `main_draft.tex` (`arXiv:2511.03109v2`,
*Parametric Hierarchical Matrix Approximations to Kernel Matrices*), Section 4.3,
under standard Lean axioms:

1. **Near-field $(d_\theta + 1)$-way PTTK coefficient tensor** (`nfTTModeDims`, `nfMultiIdx`,
   `nfTensor`) and mode-$2, \dots, d_\theta + 1$ parametric contraction (`nfContractVec`,
   `nfVec`), together with the exact reshaped interpolation identity
   `reshapeVec_nfVec_eq_psiInterp`.
2. **Compressed TT near-field evaluation** (`nfTTFirstMat`, `nfTTParamCoreMat`,
   `nfTTParamPrefix`, `nfTTVec`, `nfBlockMat`), proving exact agreement with contracting
   `Tnf.eval` against the parametric vectors (`nfTTVec_eq_contract_eval`) and recovery of the
   parameter-interpolated near-field block $\psi(\mathbf{x}_{\sigma, i}, \mathbf{x}_{\tau, j};
   \vec{\theta})$ (`nfBlockMat_eq_psiInterp`).

## Main declarations

* `Papers.arxiv_2511_03109.nfTTModeDims`, `Papers.arxiv_2511_03109.nfMultiIdx`,
  `Papers.arxiv_2511_03109.nfTensor`, `Papers.arxiv_2511_03109.nfContractVec`,
  `Papers.arxiv_2511_03109.nfVec`, `Papers.arxiv_2511_03109.reshapeVec_nfVec_eq_psiInterp`.
* `Papers.arxiv_2511_03109.nfTTFirstMat`, `Papers.arxiv_2511_03109.nfTTParamCoreMat`,
  `Papers.arxiv_2511_03109.nfTTParamPrefix`, `Papers.arxiv_2511_03109.nfTTVec`,
  `Papers.arxiv_2511_03109.nfBlockMat`, `Papers.arxiv_2511_03109.nfTTVec_eq_contract_eval`,
  `Papers.arxiv_2511_03109.nfBlockMat_eq_psiInterp`.

## Source correspondence

Corresponds to `main_draft.tex` (`arXiv:2511.03109v2`):
* Section 4.3: `nfTensor`, `nfVec`, `reshapeVec_nfVec_eq_psiInterp`,
  `nfTTVec`, `nfBlockMat`, `nfTTVec_eq_contract_eval`, `nfBlockMat_eq_psiInterp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_03109

open scoped Matrix

private lemma nf_coreMode2Contract_eq_sum_slice {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TensorTrain.TTDecomposition d n r ℝ) (p : Fin d) {m : ℕ} (hm : n p = m)
    (v : Fin m → ℝ) :
    coreMode2Contract (T.cores p) (fun s ↦ v (Fin.cast hm s)) =
      ∑ s : Fin m, v s • T.slice p (Fin.cast hm.symm s) := by
  ext α β; rw [coreMode2Contract_apply, Matrix.sum_apply]
  exact Fintype.sum_equiv (finCongr hm) _ _ fun s ↦ by
    simp [Matrix.smul_apply, smul_eq_mul, mul_comm]

private def nfFinSnocEquiv (m p : ℕ) : (Fin m → Fin p) × Fin p ≃ (Fin (m + 1) → Fin p) where
  toFun q := Fin.snoc q.1 q.2
  invFun kv := (fun a ↦ kv a.castSucc, kv (Fin.last m))
  left_inv q := Prod.ext (by ext a; simp) (by simp)
  right_inv kv := by funext a; exact congrFun (Fin.snoc_init_self kv) a

/-- Mode dimensions of the $(d_\theta + 1)$-way near-field PTTK tensor
$\boldsymbol{\mathcal{A}}_b$: mode `0` has size `m` (`n_τ * n_σ`) and modes `1, …, d_\theta`
have size `pθ`. -/
def nfTTModeDims (m dθ pθ : ℕ) : Fin (dθ + 1) → ℕ := fun k ↦ if k.1 = 0 then m else pθ

/-- Definitional expansion of `nfTTModeDims`. -/
theorem nfTTModeDims_def (m dθ pθ : ℕ) :
    nfTTModeDims m dθ pθ = fun k ↦ if k.1 = 0 then m else pθ := by rfl

/-- Spatial mode dimension `nfTTModeDims m dθ pθ 0 = m`. -/
@[simp, grind =]
theorem nfTTModeDims_zero (m dθ pθ : ℕ) : nfTTModeDims m dθ pθ 0 = m := by
  rw [nfTTModeDims_def]; simp

/-- Parameter mode dimension `nfTTModeDims m dθ pθ a.succ = pθ`. -/
@[simp, grind =]
theorem nfTTModeDims_succ (m dθ pθ : ℕ) (a : Fin dθ) : nfTTModeDims m dθ pθ a.succ = pθ := by
  rw [nfTTModeDims_def]; simp

/-- Assemble a flattened spatial index `r : Fin m` and parameter multi-index `k : Fin dθ → Fin pθ`
into a $(d_\theta + 1)$-way near-field PTTK multi-index. -/
def nfMultiIdx {m dθ pθ : ℕ} (r : Fin m) (k : Fin dθ → Fin pθ) (q : Fin (dθ + 1)) :
    Fin (nfTTModeDims m dθ pθ q) :=
  if h : q.1 = 0 then Fin.cast (by rw [nfTTModeDims_def]; simp [h]) r
  else Fin.cast (by rw [nfTTModeDims_def]; simp [h]) (k ⟨q.1 - 1, by omega⟩)

/-- Mode-0 coordinate of `nfMultiIdx r k`. -/
@[simp, grind =]
theorem nfMultiIdx_zero {m dθ pθ : ℕ} (r : Fin m) (k : Fin dθ → Fin pθ) :
    nfMultiIdx r k 0 = Fin.cast (nfTTModeDims_zero m dθ pθ).symm r := by
  ext; simp [nfMultiIdx]

/-- Mode-`a.succ` coordinate of `nfMultiIdx r k`. -/
@[simp, grind =]
theorem nfMultiIdx_succ {m dθ pθ : ℕ} (r : Fin m) (k : Fin dθ → Fin pθ) (a : Fin dθ) :
    nfMultiIdx r k a.succ = Fin.cast (nfTTModeDims_succ m dθ pθ a).symm (k a) := by
  ext; simp [nfMultiIdx]

/-- Near-field $(d_\theta + 1)$-way kernel coefficient tensor $\boldsymbol{\mathcal{A}}_b$
(`main_draft.tex`, line 669) with entries
$\kappa(\mathbf{x}_{\sigma, i}, \mathbf{x}_{\tau, j}; \vec{\eta}_{\vec{k}}^{(B_\theta)})$
indexed by column-major flattening $\overline{ij}$ and $\vec{k} \in [p_\theta]^{d_\theta}$. -/
noncomputable def nfTensor {d dθ n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin dθ) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Ttree : ClusterTree.Tree (Fin n) Node)
    (Bθ : ClusterTree.Box dθ) (pθ : ℕ) (hpθ : 0 < pθ) (σ τ : Node)
    (idx : (q : Fin (dθ + 1)) →
      Fin (nfTTModeDims ((Ttree.indexSet τ).card * (Ttree.indexSet σ).card) dθ pθ q)) : ℝ :=
  κ (clusterPoints X Ttree σ (finProdFinEquiv.symm
      (Fin.cast (nfTTModeDims_zero _ dθ pθ) (idx 0))).2)
    (clusterPoints X Ttree τ (finProdFinEquiv.symm
      (Fin.cast (nfTTModeDims_zero _ dθ pθ) (idx 0))).1)
    (boxChebNode Bθ pθ hpθ fun a ↦ Fin.cast (nfTTModeDims_succ _ dθ pθ a) (idx a.succ))

/-- Definitional expansion of `nfTensor`. -/
theorem nfTensor_def {d dθ n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin dθ) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Ttree : ClusterTree.Tree (Fin n) Node)
    (Bθ : ClusterTree.Box dθ) (pθ : ℕ) (hpθ : 0 < pθ) (σ τ : Node)
    (idx : (q : Fin (dθ + 1)) →
      Fin (nfTTModeDims ((Ttree.indexSet τ).card * (Ttree.indexSet σ).card) dθ pθ q)) :
    nfTensor κ X Ttree Bθ pθ hpθ σ τ idx =
      κ (clusterPoints X Ttree σ (finProdFinEquiv.symm
          (Fin.cast (nfTTModeDims_zero _ dθ pθ) (idx 0))).2)
        (clusterPoints X Ttree τ (finProdFinEquiv.symm
          (Fin.cast (nfTTModeDims_zero _ dθ pθ) (idx 0))).1)
        (boxChebNode Bθ pθ hpθ fun a ↦ Fin.cast (nfTTModeDims_succ _ dθ pθ a) (idx a.succ)) := by
  rfl

/-- Evaluation of `nfTensor` on `nfMultiIdx (finProdFinEquiv (j, i)) k`. -/
@[simp, grind =]
theorem nfTensor_nfMultiIdx {d dθ n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin dθ) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Ttree : ClusterTree.Tree (Fin n) Node)
    (Bθ : ClusterTree.Box dθ) (pθ : ℕ) (hpθ : 0 < pθ) (σ τ : Node)
    (i : Fin (Ttree.indexSet σ).card) (j : Fin (Ttree.indexSet τ).card) (k : Fin dθ → Fin pθ) :
    nfTensor κ X Ttree Bθ pθ hpθ σ τ (nfMultiIdx (finProdFinEquiv (j, i)) k) =
      κ (clusterPoints X Ttree σ i) (clusterPoints X Ttree τ j) (boxChebNode Bθ pθ hpθ k) := by
  rw [nfTensor_def]; simp

/-- Mode-$2, \dots, d_\theta + 1$ contraction of a near-field tensor `A` against the parametric
vectors $\vec{v}_1(\theta_1), \dots, \vec{v}_{d_\theta}(\theta_{d_\theta})$. -/
noncomputable def nfContractVec {m dθ pθ : ℕ}
    (A : ((q : Fin (dθ + 1)) → Fin (nfTTModeDims m dθ pθ q)) → ℝ)
    (Bθ : ClusterTree.Box dθ) (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ)) : Fin m → ℝ :=
  fun r ↦ ∑ k : Fin dθ → Fin pθ,
    A (nfMultiIdx r k) * ∏ a : Fin dθ, paramVec Bθ pθ hpθ a (θ a) (k a)

/-- Definitional expansion of `nfContractVec`. -/
theorem nfContractVec_def {m dθ pθ : ℕ}
    (A : ((q : Fin (dθ + 1)) → Fin (nfTTModeDims m dθ pθ q)) → ℝ)
    (Bθ : ClusterTree.Box dθ) (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ)) :
    nfContractVec A Bθ hpθ θ = fun r ↦ ∑ k : Fin dθ → Fin pθ,
      A (nfMultiIdx r k) * ∏ a : Fin dθ, paramVec Bθ pθ hpθ a (θ a) (k a) := by rfl

/-- Entrywise evaluation of `nfContractVec`. -/
@[simp, grind =]
theorem nfContractVec_apply {m dθ pθ : ℕ}
    (A : ((q : Fin (dθ + 1)) → Fin (nfTTModeDims m dθ pθ q)) → ℝ)
    (Bθ : ClusterTree.Box dθ) (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ)) (r : Fin m) :
    nfContractVec A Bθ hpθ θ r = ∑ k : Fin dθ → Fin pθ,
      A (nfMultiIdx r k) * ∏ a : Fin dθ, paramVec Bθ pθ hpθ a (θ a) (k a) := by rfl

/-- Uncompressed near-field parametric vector $\vec{a}_b(\vec{\theta}) \in
\mathbb{R}^{n_\sigma n_\tau}$ (`main_draft.tex`, line 672). -/
noncomputable def nfVec {d dθ n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin dθ) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Ttree : ClusterTree.Tree (Fin n) Node)
    (Bθ : ClusterTree.Box dθ) (pθ : ℕ) (hpθ : 0 < pθ) (σ τ : Node)
    (θ : EuclideanSpace ℝ (Fin dθ)) :
    Fin ((Ttree.indexSet τ).card * (Ttree.indexSet σ).card) → ℝ :=
  nfContractVec (nfTensor κ X Ttree Bθ pθ hpθ σ τ) Bθ hpθ θ

/-- Definitional expansion of `nfVec`. -/
theorem nfVec_def {d dθ n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin dθ) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Ttree : ClusterTree.Tree (Fin n) Node)
    (Bθ : ClusterTree.Box dθ) (pθ : ℕ) (hpθ : 0 < pθ) (σ τ : Node)
    (θ : EuclideanSpace ℝ (Fin dθ)) :
    nfVec κ X Ttree Bθ pθ hpθ σ τ θ =
      nfContractVec (nfTensor κ X Ttree Bθ pθ hpθ σ τ) Bθ hpθ θ := by rfl

/-- Exact near-field interpolation identity (`\label{eqn:fin_nf_approx_1}`, lines 675–679):
reshaping $\vec{a}_b(\vec{\theta})$ into an $n_\sigma \times n_\tau$ matrix reproduces
$\psi(\mathbf{x}_{\sigma, i}, \mathbf{x}_{\tau, j}; \vec{\theta})$ entrywise. -/
theorem reshapeVec_nfVec_eq_psiInterp {d dθ n : ℕ} {Node : Type*} [Fintype Node]
    [DecidableEq Node]
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin dθ) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Ttree : ClusterTree.Tree (Fin n) Node)
    (Bθ : ClusterTree.Box dθ) (pθ : ℕ) (hpθ : 0 < pθ) (σ τ : Node)
    (θ : EuclideanSpace ℝ (Fin dθ))
    (i : Fin (Ttree.indexSet σ).card) (j : Fin (Ttree.indexSet τ).card) :
    Matrix.reshapeVec (m := (Ttree.indexSet σ).card) (n := (Ttree.indexSet τ).card)
        (nfVec κ X Ttree Bθ pθ hpθ σ τ θ) i j =
      psiInterp κ Bθ pθ hpθ (clusterPoints X Ttree σ i) (clusterPoints X Ttree τ j) θ := by
  rw [Matrix.reshapeVec_apply, nfVec_def, nfContractVec_apply, psiInterp_def]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [nfTensor_nfMultiIdx, prod_paramVec_eq_boxLagrangePoly]

/-- First unfolded core matrix $\mathrm{reshape}(\mathcal{G}_{b, 1}, [m, r_{b, 1}])$ of a
near-field TT decomposition (`main_draft.tex`, line 689). -/
def nfTTFirstMat {m dθ pθ : ℕ} {ranks : Fin (dθ + 2) → ℕ} [NeZero (ranks 0)]
    (Tnf : TensorTrain.TTDecomposition (dθ + 1) (nfTTModeDims m dθ pθ) ranks ℝ) :
    Matrix (Fin m) (Fin (ranks ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ dθ)⟩)) ℝ :=
  (coreUnfold2 (Tnf.cores ⟨0, Nat.zero_lt_succ dθ⟩)).submatrix
    (fun r ↦ finProdFinEquiv (Fin.cast (by rw [nfTTModeDims_def]; simp) r,
      ⟨0, Fin.castSucc_zero (n := dθ + 1) ▸ NeZero.pos (ranks 0)⟩)) id

/-- Definitional expansion of `nfTTFirstMat`. -/
theorem nfTTFirstMat_def {m dθ pθ : ℕ} {ranks : Fin (dθ + 2) → ℕ} [NeZero (ranks 0)]
    (Tnf : TensorTrain.TTDecomposition (dθ + 1) (nfTTModeDims m dθ pθ) ranks ℝ) :
    nfTTFirstMat Tnf = (coreUnfold2 (Tnf.cores ⟨0, Nat.zero_lt_succ dθ⟩)).submatrix
      (fun r ↦ finProdFinEquiv (Fin.cast (by rw [nfTTModeDims_def]; simp) r,
        ⟨0, Fin.castSucc_zero (n := dθ + 1) ▸ NeZero.pos (ranks 0)⟩)) id := by rfl

/-- Entrywise evaluation of `nfTTFirstMat`. -/
@[simp, grind =]
theorem nfTTFirstMat_apply {m dθ pθ : ℕ} {ranks : Fin (dθ + 2) → ℕ} [NeZero (ranks 0)]
    (Tnf : TensorTrain.TTDecomposition (dθ + 1) (nfTTModeDims m dθ pθ) ranks ℝ)
    (r : Fin m) (β : Fin (ranks ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ dθ)⟩)) :
    nfTTFirstMat Tnf r β =
      Tnf.cores 0 ⟨0, NeZero.pos (ranks 0)⟩ (Fin.cast (nfTTModeDims_zero m dθ pθ).symm r) β := by
  rw [nfTTFirstMat_def, Matrix.submatrix_apply, id_eq, coreUnfold2_apply_finProd]; rfl

/-- Single parameter-core mode-2 contraction $\mathcal{G}_{b, k+1} \times_2 \vec{v}_k(\theta_k)$
for a near-field TT decomposition. -/
noncomputable def nfTTParamCoreMat {m dθ pθ : ℕ} {ranks : Fin (dθ + 2) → ℕ}
    (Tnf : TensorTrain.TTDecomposition (dθ + 1) (nfTTModeDims m dθ pθ) ranks ℝ)
    (Bθ : ClusterTree.Box dθ) (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ)) (k : Fin dθ) :
    Matrix (Fin (ranks ⟨k.1 + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le k.2.le)⟩))
      (Fin (ranks ⟨k.1 + 1 + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le k.2)⟩)) ℝ :=
  coreMode2Contract (Tnf.cores k.succ)
    (fun s ↦ paramVec Bθ pθ hpθ k (θ k) (Fin.cast (nfTTModeDims_succ m dθ pθ k) s))

/-- Definitional expansion of `nfTTParamCoreMat`. -/
theorem nfTTParamCoreMat_def {m dθ pθ : ℕ} {ranks : Fin (dθ + 2) → ℕ}
    (Tnf : TensorTrain.TTDecomposition (dθ + 1) (nfTTModeDims m dθ pθ) ranks ℝ)
    (Bθ : ClusterTree.Box dθ) (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ)) (k : Fin dθ) :
    nfTTParamCoreMat Tnf Bθ hpθ θ k = coreMode2Contract (Tnf.cores k.succ)
      (fun s ↦ paramVec Bθ pθ hpθ k (θ k) (Fin.cast (nfTTModeDims_succ m dθ pθ k) s)) := by rfl

/-- Inductive prefix product $\prod_{i=1}^{k} (\mathcal{G}_{b, i+1} \times_2 \vec{v}_i(\theta_i))$
for the near-field TT parametric chain (`main_draft.tex`, lines 691–694). -/
noncomputable def nfTTParamPrefix {m dθ pθ : ℕ} {ranks : Fin (dθ + 2) → ℕ}
    (Tnf : TensorTrain.TTDecomposition (dθ + 1) (nfTTModeDims m dθ pθ) ranks ℝ)
    (Bθ : ClusterTree.Box dθ) (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ)) :
    (k : ℕ) → (hk : k ≤ dθ) →
      Matrix (Fin (ranks ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ dθ)⟩))
        (Fin (ranks ⟨k + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le hk)⟩)) ℝ
  | 0, _ => 1
  | k + 1, hk =>
      nfTTParamPrefix Tnf Bθ hpθ θ k (Nat.le_of_succ_le hk) *
        nfTTParamCoreMat Tnf Bθ hpθ θ ⟨k, hk⟩

/-- Base case `k = 0` of `nfTTParamPrefix`. -/
@[simp, grind =]
theorem nfTTParamPrefix_zero {m dθ pθ : ℕ} {ranks : Fin (dθ + 2) → ℕ}
    (Tnf : TensorTrain.TTDecomposition (dθ + 1) (nfTTModeDims m dθ pθ) ranks ℝ)
    (Bθ : ClusterTree.Box dθ) (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ)) (h0 : 0 ≤ dθ) :
    nfTTParamPrefix Tnf Bθ hpθ θ 0 h0 = 1 := by rfl

/-- Step equation `k + 1` of `nfTTParamPrefix`. -/
@[simp, grind =]
theorem nfTTParamPrefix_succ {m dθ pθ : ℕ} {ranks : Fin (dθ + 2) → ℕ}
    (Tnf : TensorTrain.TTDecomposition (dθ + 1) (nfTTModeDims m dθ pθ) ranks ℝ)
    (Bθ : ClusterTree.Box dθ) (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ))
    (k : ℕ) (hk : k + 1 ≤ dθ) :
    nfTTParamPrefix Tnf Bθ hpθ θ (k + 1) hk =
      nfTTParamPrefix Tnf Bθ hpθ θ k (Nat.le_of_succ_le hk) *
        nfTTParamCoreMat Tnf Bθ hpθ θ ⟨k, hk⟩ := by rfl

/-- Compressed near-field TT vector $\widehat{\vec{a}}_b(\vec{\theta}) \in
\mathbb{R}^{n_\sigma n_\tau}$ (`main_draft.tex`, lines 687–695). -/
noncomputable def nfTTVec {m dθ pθ : ℕ} {ranks : Fin (dθ + 2) → ℕ}
    [NeZero (ranks 0)] [NeZero (ranks (Fin.last (dθ + 1)))]
    (Tnf : TensorTrain.TTDecomposition (dθ + 1) (nfTTModeDims m dθ pθ) ranks ℝ)
    (Bθ : ClusterTree.Box dθ) (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ)) : Fin m → ℝ :=
  fun r ↦ (nfTTFirstMat Tnf * nfTTParamPrefix Tnf Bθ hpθ θ dθ le_rfl) r
    ⟨0, NeZero.pos (ranks (Fin.last (dθ + 1)))⟩

/-- Definitional expansion of `nfTTVec`. -/
theorem nfTTVec_def {m dθ pθ : ℕ} {ranks : Fin (dθ + 2) → ℕ}
    [NeZero (ranks 0)] [NeZero (ranks (Fin.last (dθ + 1)))]
    (Tnf : TensorTrain.TTDecomposition (dθ + 1) (nfTTModeDims m dθ pθ) ranks ℝ)
    (Bθ : ClusterTree.Box dθ) (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ)) :
    nfTTVec Tnf Bθ hpθ θ =
      fun r ↦ (nfTTFirstMat Tnf * nfTTParamPrefix Tnf Bθ hpθ θ dθ le_rfl) r
        ⟨0, NeZero.pos (ranks (Fin.last (dθ + 1)))⟩ := by rfl

/-- Near-field block matrix $\mathbf{D}_b(\vec{\theta}) =
\mathrm{reshape}(\widehat{\vec{a}}_b(\vec{\theta}), [n_\sigma, n_\tau])$
(`main_draft.tex`, equations `eqn:fin_nf_approx_2` and lines 698–700). -/
noncomputable def nfBlockMat {nσ nτ dθ pθ : ℕ} {ranks : Fin (dθ + 2) → ℕ}
    [NeZero (ranks 0)] [NeZero (ranks (Fin.last (dθ + 1)))]
    (Tnf : TensorTrain.TTDecomposition (dθ + 1) (nfTTModeDims (nτ * nσ) dθ pθ) ranks ℝ)
    (Bθ : ClusterTree.Box dθ) (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ)) :
    Matrix (Fin nσ) (Fin nτ) ℝ :=
  Matrix.reshapeVec (m := nσ) (n := nτ) (nfTTVec Tnf Bθ hpθ θ)

/-- Definitional expansion of `nfBlockMat`. -/
theorem nfBlockMat_def {nσ nτ dθ pθ : ℕ} {ranks : Fin (dθ + 2) → ℕ}
    [NeZero (ranks 0)] [NeZero (ranks (Fin.last (dθ + 1)))]
    (Tnf : TensorTrain.TTDecomposition (dθ + 1) (nfTTModeDims (nτ * nσ) dθ pθ) ranks ℝ)
    (Bθ : ClusterTree.Box dθ) (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ)) :
    nfBlockMat Tnf Bθ hpθ θ =
      Matrix.reshapeVec (m := nσ) (n := nτ) (nfTTVec Tnf Bθ hpθ θ) := by rfl

private def nfParamSliceChain {m dθ pθ : ℕ} {ranks : Fin (dθ + 2) → ℕ}
    (Tnf : TensorTrain.TTDecomposition (dθ + 1) (nfTTModeDims m dθ pθ) ranks ℝ) :
    (k : ℕ) → (hk : k ≤ dθ) → (Fin k → Fin pθ) →
      Matrix (Fin (ranks ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ dθ)⟩))
        (Fin (ranks ⟨k + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le hk)⟩)) ℝ
  | 0, _, _ => 1
  | k + 1, hk, kv =>
      nfParamSliceChain Tnf k (Nat.le_of_succ_le hk) (fun a ↦ kv a.castSucc) *
        Tnf.slice ⟨k + 1, Nat.lt_succ_of_le hk⟩
          (Fin.cast (nfTTModeDims_succ m dθ pθ ⟨k, hk⟩).symm (kv (Fin.last k)))

private lemma nf_prefixMat_succ_eq {m dθ pθ : ℕ} {ranks : Fin (dθ + 2) → ℕ}
    (Tnf : TensorTrain.TTDecomposition (dθ + 1) (nfTTModeDims m dθ pθ) ranks ℝ)
    (r : Fin m) (kv : Fin dθ → Fin pθ) (k : ℕ) (hk : k ≤ dθ) :
    Tnf.prefixMat (k + 1) (Nat.succ_le_succ hk) (nfMultiIdx r kv) =
      Tnf.prefixMat 1 (Nat.succ_le_succ (Nat.zero_le dθ)) (nfMultiIdx r kv) *
        nfParamSliceChain Tnf k hk (fun a ↦ kv ⟨a.1, lt_of_lt_of_le a.2 hk⟩) := by
  induction k with
  | zero => rw [nfParamSliceChain, Matrix.mul_one]
  | succ k ih =>
      rw [TensorTrain.TTDecomposition.prefixMat_succ, ih (Nat.le_of_succ_le hk),
        nfParamSliceChain, Matrix.mul_assoc]; congr 1

private lemma nfTTParamPrefix_eq_sum {m dθ pθ : ℕ} {ranks : Fin (dθ + 2) → ℕ}
    (Tnf : TensorTrain.TTDecomposition (dθ + 1) (nfTTModeDims m dθ pθ) ranks ℝ)
    (Bθ : ClusterTree.Box dθ) (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ))
    (k : ℕ) (hk : k ≤ dθ) :
    nfTTParamPrefix Tnf Bθ hpθ θ k hk =
      ∑ kv : Fin k → Fin pθ,
        (∏ a : Fin k, paramVec Bθ pθ hpθ ⟨a.1, lt_of_lt_of_le a.2 hk⟩
          (θ ⟨a.1, lt_of_lt_of_le a.2 hk⟩) (kv a)) • nfParamSliceChain Tnf k hk kv := by
  induction k with
  | zero => rw [nfTTParamPrefix_zero, Fintype.sum_unique, Fin.prod_univ_zero, one_smul]; rfl
  | succ k ih =>
      rw [nfTTParamPrefix_succ, ih (Nat.le_of_succ_le hk), nfTTParamCoreMat_def,
        nf_coreMode2Contract_eq_sum_slice Tnf (⟨k, hk⟩ : Fin dθ).succ
          (nfTTModeDims_succ m dθ pθ ⟨k, hk⟩) (paramVec Bθ pθ hpθ ⟨k, hk⟩ (θ ⟨k, hk⟩)),
        Matrix.sum_mul]
      simp_rw [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [← Fintype.sum_prod_type', Fintype.sum_equiv (nfFinSnocEquiv k pθ)]
      intro p; congr 1 <;> simp [nfFinSnocEquiv, Fin.prod_univ_castSucc, nfParamSliceChain]

/-- Exact near-field TT evaluation identity: `nfTTVec Tnf Bθ hpθ θ` agrees with contracting
`Tnf.eval` against the parametric vectors `paramVec` (`main_draft.tex`, lines 687–695). -/
theorem nfTTVec_eq_contract_eval {m dθ pθ : ℕ} {ranks : Fin (dθ + 2) → ℕ}
    [NeZero (ranks 0)] [NeZero (ranks (Fin.last (dθ + 1)))]
    (Tnf : TensorTrain.TTDecomposition (dθ + 1) (nfTTModeDims m dθ pθ) ranks ℝ)
    (Bθ : ClusterTree.Box dθ) (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ)) (r : Fin m) :
    nfTTVec Tnf Bθ hpθ θ r = nfContractVec Tnf.eval Bθ hpθ θ r := by
  rw [nfTTVec_def]; dsimp only
  rw [Matrix.mul_apply, nfTTParamPrefix_eq_sum Tnf Bθ hpθ θ dθ le_rfl, nfContractVec_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun kv _ ↦ ?_
  have hfirst : ∀ β, nfTTFirstMat Tnf r β =
      Tnf.prefixMat 1 (Nat.succ_le_succ (Nat.zero_le dθ)) (nfMultiIdx r kv)
        ⟨0, NeZero.pos (ranks 0)⟩ β := fun β ↦ by
    rw [nfTTFirstMat_apply, TensorTrain.TTDecomposition.prefixMat_succ,
      TensorTrain.TTDecomposition.prefixMat_zero, Matrix.one_mul,
      TensorTrain.TTDecomposition.slice_apply]
    exact congrArg (fun s ↦ Tnf.cores 0 ⟨0, NeZero.pos (ranks 0)⟩ s β)
      (by ext; simp [nfMultiIdx]; rfl)
  have heval : Tnf.eval (nfMultiIdx r kv) =
      (Tnf.prefixMat 1 (Nat.succ_le_succ (Nat.zero_le dθ)) (nfMultiIdx r kv) *
        nfParamSliceChain Tnf dθ le_rfl kv)
        ⟨0, NeZero.pos (ranks 0)⟩ ⟨0, NeZero.pos (ranks (Fin.last (dθ + 1)))⟩ := by
    rw [TensorTrain.TTDecomposition.eval_def, ← nf_prefixMat_succ_eq Tnf r kv dθ le_rfl]
  simp_rw [hfirst]; rw [heval, Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun β _ ↦ by ring

/-- Exact near-field TT block matrix identity (`\label{eqn:fin_nf_approx_2}`, lines 698–700):
whenever `Tnf.eval = nfTensor κ X Ttree Bθ pθ hpθ σ τ`, `nfBlockMat Tnf Bθ hpθ θ` recovers
the parameter-interpolated near-field matrix $\psi(\mathbf{x}_{\sigma, i}, \mathbf{x}_{\tau, j};
\vec{\theta})$ entrywise. -/
theorem nfBlockMat_eq_psiInterp {d dθ n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin dθ) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Ttree : ClusterTree.Tree (Fin n) Node)
    (Bθ : ClusterTree.Box dθ) (pθ : ℕ) (hpθ : 0 < pθ) (σ τ : Node)
    {ranks : Fin (dθ + 2) → ℕ} [NeZero (ranks 0)] [NeZero (ranks (Fin.last (dθ + 1)))]
    (Tnf : TensorTrain.TTDecomposition (dθ + 1)
      (nfTTModeDims ((Ttree.indexSet τ).card * (Ttree.indexSet σ).card) dθ pθ) ranks ℝ)
    (hT : Tnf.eval = nfTensor κ X Ttree Bθ pθ hpθ σ τ)
    (θ : EuclideanSpace ℝ (Fin dθ))
    (i : Fin (Ttree.indexSet σ).card) (j : Fin (Ttree.indexSet τ).card) :
    nfBlockMat Tnf Bθ hpθ θ i j =
      psiInterp κ Bθ pθ hpθ (clusterPoints X Ttree σ i) (clusterPoints X Ttree τ j) θ := by
  rw [nfBlockMat_def, Matrix.reshapeVec_apply, nfTTVec_eq_contract_eval, hT]
  exact reshapeVec_nfVec_eq_psiInterp κ X Ttree Bθ pθ hpθ σ τ θ i j

end Papers.arxiv_2511_03109
