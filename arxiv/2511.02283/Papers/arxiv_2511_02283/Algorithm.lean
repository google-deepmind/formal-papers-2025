module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zichong Ou, Dandan Wang, Zixuan Liu, and
Jie Lu, "Distributed Nonconvex Optimization with Double Privacy Protection and Exact
Convergence", arXiv:2511.02283 (v1), https://arxiv.org/abs/2511.02283. Original paper copyright
(c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2511_02283.WeightMatrixG

/-!
# Two-Tier DPP² Algorithm, Variable Transformation, and Consensus Auxiliaries

First-tier dual variable transformation, noiseless primal-dual
equivalence (Eqs. (11)–(14), `single-column_SupplementaryMaterial.tex:300-306`), two-tier
privacy-preserving algorithm $\mathrm{DPP}^2$ (unamended and with generalized dual stepsize $\tau$),
node-local Kronecker form, exact $\eta^k$-invariant reduction to `(x, q)` (Eqs. (20)–(21),
`single-column_SupplementaryMaterial.tex:401-404`), consensus-gradient auxiliaries, optimality gap
$\hat{W}$, and one-step smoothness bounds from Ou, Wang, Liu, and Lu (`arXiv:2511.02283v1`),
formalized under standard Lean axioms.

## Main declarations

- **First-tier variable transformation and noiseless equivalence**: `isConsensusLaplacian_sqrt`,
  `mul_pinvQ_sqrt`, `dualTransformQ`, `dualTransformD`, `rho_L_dualTransformD_eq_dualTransformQ`,
  `eta_dualTransformQ_add_one_sub_eta_dualTransformD`, `primalDualParadigmState`,
  `dpp2State_noiseless_eq_primalDualParadigmState`.
- **Two-tier $\mathrm{DPP}^2$ and $\eta^k$-invariance**: `dpp2MsgY`, `dpp2MsgZ`, `dpp2NextX`,
  `dpp2GenNextD`, `dpp2NextD`, `dpp2GenNextQ`, `dpp2NextQ`, Kronecker slice lemmas, `dpp2State`,
  `dpp2GenState`, `dpp2ReducedState`, `dpp2State_proj_eq_dpp2ReducedState`,
  `dpp2State_fst_indep_eta`, `dpp2GenState_proj_eq_dpp2ReducedState`.
- **Consensus auxiliaries and optimality gap**: `gradAvgAtConsensus`, `dualGradVarS`,
  `optimalityGapW`, `optimalityGapW_eq_quadFormNormSq_add`, `projJ_dpp2ReducedState_sub`,
  `norm_gradAvgAtConsensus_sub_grad_sq_le`, `norm_projJ_gradAvgAtConsensus_sub_sq_le`,
  `norm_gradAvgAtConsensus_dpp2ReducedState_sub_sq_le`.

## Source correspondence

From `single-column_SupplementaryMaterial.tex`
(`arXiv:2511.02283v1`), proved under standard Lean axioms:
- Section III-A, Eqs. (10)–(14) (`single-column_SupplementaryMaterial.tex:295-306`):
  `dualTransformQ`, `dualTransformD`, `eta_dualTransformQ_add_one_sub_eta_dualTransformD`,
  `primalDualParadigmState`, `dpp2State_noiseless_eq_primalDualParadigmState`.
- Section III-B–D, Eqs. (16)–(19) (`single-column_SupplementaryMaterial.tex:340-346`),
  and Section IV, Eqs. (20)–(21) (`single-column_SupplementaryMaterial.tex:401-404`): `dpp2MsgY`,
  `dpp2MsgZ`, `dpp2NextX`, `dpp2NextD`, `dpp2NextQ`, `dpp2State`, `dpp2GenState`,
  `dpp2ReducedState`, `dpp2State_proj_eq_dpp2ReducedState`, `dpp2State_fst_indep_eta`,
  `dpp2GenState_proj_eq_dpp2ReducedState`.
- Section IV, Eq. (22) and Eq. (31) (`single-column_SupplementaryMaterial.tex:407-414, 475`),
  Appendix A, Eqs. (42)–(45) (`single-column_SupplementaryMaterial.tex:686-702`), and Appendix C,
  Eq. (57) (`single-column_SupplementaryMaterial.tex:839`): `gradAvgAtConsensus`, `dualGradVarS`,
  `optimalityGapW`, `optimalityGapW_eq_quadFormNormSq_add`, `projJ_dpp2ReducedState_sub`,
  `norm_gradAvgAtConsensus_dpp2ReducedState_sub_sq_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_02283

open InnerProductSpace Set
open scoped Kronecker Matrix MatrixOrder RealInnerProductSpace

private lemma euclidean_sum_coord {ι κ : Type*} (s : Finset ι) (u : ι → EuclideanSpace ℝ κ)
    (t : κ) : (∑ i ∈ s, u i) t = ∑ i ∈ s, u i t := by
  change (WithLp.linearEquiv 2 ℝ (κ → ℝ) (∑ i ∈ s, u i)) t = _
  rw [map_sum, Finset.sum_apply]; rfl

/-! ### 1. First-Tier Dual Variable Transformation -/

section VariableTransformation

variable {N d : ℕ}

/-- The matrix square root $\mathbf{L}^{1/2}$ of a consensus Laplacian is itself a consensus
Laplacian. -/
theorem isConsensusLaplacian_sqrt {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ}
    (hL : IsConsensusLaplacian L) : IsConsensusLaplacian (CFC.sqrt L) :=
  isConsensusLaplacian_iff.mpr
    ⟨Matrix.LE.le.posSemidef (CFC.sqrt_nonneg L),
      Submodule.ext fun _ ↦ LinearMap.mem_ker.trans hL.sqrt_toEuclideanLin_eq_zero_iff⟩

/-- Identity $\mathbf{L}(\mathbf{L}^{1/2})^\dagger = \mathbf{L}^{1/2}$ on a nonempty network. -/
theorem mul_pinvQ_sqrt [NeZero N] {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ}
    (hL : IsConsensusLaplacian L) : L * pinvQ (CFC.sqrt L) = CFC.sqrt L := by
  have hsqrt := isConsensusLaplacian_sqrt hL
  calc L * pinvQ (CFC.sqrt L)
      = (CFC.sqrt L * CFC.sqrt L) * pinvQ (CFC.sqrt L) := by
          rw [CFC.sqrt_mul_sqrt_self L hL.posSemidef.nonneg]
    _ = CFC.sqrt L * (CFC.sqrt L * pinvQ (CFC.sqrt L)) := Matrix.mul_assoc _ _ _
    _ = CFC.sqrt L * projK N d := by rw [hsqrt.mul_pinvQ_self]
    _ = CFC.sqrt L := hsqrt.mul_projK

/-- First-tier transformed dual variable $\mathbf{q} = \mathbf{L}^{1/2}\mathbf{v}$. -/
def dualTransformQ (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin N × Fin d)) : EuclideanSpace ℝ (Fin N × Fin d) :=
  (CFC.sqrt L).toEuclideanLin v

@[grind =] theorem dualTransformQ_def (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin N × Fin d)) :
    dualTransformQ L v = (CFC.sqrt L).toEuclideanLin v := by rfl

/-- First-tier transformed dual variable $\mathbf{d} = \frac{1}{\rho}(\mathbf{L}^{1/2})^\dagger
\mathbf{v}$. -/
def dualTransformD (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ : ℝ)
    (v : EuclideanSpace ℝ (Fin N × Fin d)) : EuclideanSpace ℝ (Fin N × Fin d) :=
  ρ⁻¹ • (pinvQ (CFC.sqrt L)).toEuclideanLin v

@[grind =] theorem dualTransformD_def (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ : ℝ)
    (v : EuclideanSpace ℝ (Fin N × Fin d)) :
    dualTransformD L ρ v = ρ⁻¹ • (pinvQ (CFC.sqrt L)).toEuclideanLin v := by rfl

/-- Coupling $\rho \mathbf{L}\mathbf{d} = \mathbf{q}$ for the variable transformation of
Section III-A when $\rho \ne 0$. -/
theorem rho_L_dualTransformD_eq_dualTransformQ [NeZero N]
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L) {ρ : ℝ}
    (hρ : ρ ≠ 0) (v : EuclideanSpace ℝ (Fin N × Fin d)) :
    ρ • L.toEuclideanLin (dualTransformD L ρ v) = dualTransformQ L v := by
  rw [dualTransformD_def, dualTransformQ_def, map_smul, smul_smul, mul_inv_cancel₀ hρ, one_smul,
    ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, mul_pinvQ_sqrt hL]

/-- Exact substitution $\eta_k \mathbf{q} + \rho \mathbf{L}(1 - \eta_k)\mathbf{d} =
\mathbf{L}^{1/2}\mathbf{v}$ from Section III-A for every mixing weight $\eta_k \in \mathbb{R}$. -/
theorem eta_dualTransformQ_add_one_sub_eta_dualTransformD [NeZero N]
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L) {ρ : ℝ}
    (hρ : ρ ≠ 0) (η_k : ℝ) (v : EuclideanSpace ℝ (Fin N × Fin d)) :
    η_k • dualTransformQ L v + ρ • L.toEuclideanLin ((1 - η_k) • dualTransformD L ρ v) =
      (CFC.sqrt L).toEuclideanLin v := by
  rw [map_smul, smul_comm ρ (1 - η_k), rho_L_dualTransformD_eq_dualTransformQ hL hρ,
    ← add_smul, add_sub_cancel, one_smul, dualTransformQ_def]

/-- Noiseless primal-dual paradigm trajectory $(\mathbf{x}^k, \mathbf{v}^k)$ initialized at
$(\mathbf{x}_0, 0)$ under $\mathbf{G} = \alpha \mathbf{I}_{N d} - \beta \mathbf{L}$. -/
def primalDualParadigmState (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d)
  | 0 => (x₀, 0)
  | k + 1 =>
    let s := primalDualParadigmState f L ρ α β x₀ k
    (s.1 - (weightMatrixG L α β).toEuclideanLin
        (gradient (stackedObjective f) s.1 + (CFC.sqrt L).toEuclideanLin s.2 +
          ρ • L.toEuclideanLin s.1),
     dualAscentStep L ρ s.2 s.1)

@[simp, grind =] theorem primalDualParadigmState_zero (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) :
    primalDualParadigmState f L ρ α β x₀ 0 = (x₀, 0) := by rfl

@[grind =] theorem primalDualParadigmState_succ (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (k : ℕ) :
    primalDualParadigmState f L ρ α β x₀ (k + 1) =
      let s := primalDualParadigmState f L ρ α β x₀ k
      (s.1 - (weightMatrixG L α β).toEuclideanLin
          (gradient (stackedObjective f) s.1 + (CFC.sqrt L).toEuclideanLin s.2 +
            ρ • L.toEuclideanLin s.1),
       dualAscentStep L ρ s.2 s.1) := by rfl

end VariableTransformation

/-! ### 3. Two-Tier $\mathrm{DPP}^2$ Algorithm, Node-Local Form, and Exact $\eta^k$-Invariance -/

section DPP2Algorithm

variable {N d : ℕ}

section StepMapsAndLocalForm

variable (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
  (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ)

/-- First-round message $\mathbf{y}_k = \mathbf{x}_k + (1 - \eta_k)\mathbf{d}_k + \mathbf{w}_k$. -/
def dpp2MsgY (η_k : ℝ) (x d_var w : EuclideanSpace ℝ (Fin N × Fin d)) :
    EuclideanSpace ℝ (Fin N × Fin d) := x + (1 - η_k) • d_var + w
@[grind =] theorem dpp2MsgY_def (η_k : ℝ) (x d_var w : EuclideanSpace ℝ (Fin N × Fin d)) :
    dpp2MsgY η_k x d_var w = x + (1 - η_k) • d_var + w := by rfl
@[simp, grind =] theorem dpp2MsgY_apply (η_k : ℝ) (x d_var w : EuclideanSpace ℝ (Fin N × Fin d))
    (p : Fin N × Fin d) : dpp2MsgY η_k x d_var w p = x p + (1 - η_k) * d_var p + w p := by rfl

/-- Second-round message $\mathbf{z}_k = \nabla \tilde{f}(\mathbf{x}_k) + \eta_k \mathbf{q}_k +
\rho \mathbf{L}\mathbf{y}_k + \mathbf{e}_k$. -/
def dpp2MsgZ (ρ η_k : ℝ) (x q y e : EuclideanSpace ℝ (Fin N × Fin d)) :
    EuclideanSpace ℝ (Fin N × Fin d) :=
  gradient (stackedObjective f) x + η_k • q + ρ • L.toEuclideanLin y + e
@[grind =] theorem dpp2MsgZ_def (ρ η_k : ℝ) (x q y e : EuclideanSpace ℝ (Fin N × Fin d)) :
    dpp2MsgZ f L ρ η_k x q y e =
      gradient (stackedObjective f) x + η_k • q + ρ • L.toEuclideanLin y + e := by rfl
@[simp, grind =] theorem dpp2MsgZ_apply (ρ η_k : ℝ) (x q y e : EuclideanSpace ℝ (Fin N × Fin d))
    (p : Fin N × Fin d) :
    dpp2MsgZ f L ρ η_k x q y e p =
      gradient (stackedObjective f) x p + η_k * q p + ρ * L.toEuclideanLin y p + e p := by rfl

/-- Primal update $\mathbf{x}_{k+1} = \mathbf{x}_k + \mathbf{w}_k - \alpha (\mathbf{z}_k -
\mathbf{e}_k) + \beta \mathbf{L}\mathbf{z}_k$. -/
def dpp2NextX (α β : ℝ) (x w z e : EuclideanSpace ℝ (Fin N × Fin d)) :
    EuclideanSpace ℝ (Fin N × Fin d) := x + w - α • (z - e) + β • L.toEuclideanLin z
@[grind =] theorem dpp2NextX_def (α β : ℝ) (x w z e : EuclideanSpace ℝ (Fin N × Fin d)) :
    dpp2NextX L α β x w z e = x + w - α • (z - e) + β • L.toEuclideanLin z := by rfl
@[simp, grind =] theorem dpp2NextX_apply (α β : ℝ) (x w z e : EuclideanSpace ℝ (Fin N × Fin d))
    (p : Fin N × Fin d) :
    dpp2NextX L α β x w z e p = x p + w p - α * (z p - e p) + β * L.toEuclideanLin z p := by rfl

/-- Rewrite of `dpp2NextX` via $\mathbf{G}$: $\mathbf{x}_{k+1} = \mathbf{x}_k + \mathbf{w}_k -
\mathbf{G}(\mathbf{z}_k - \mathbf{e}_k) + \beta \mathbf{L}\mathbf{e}_k$. -/
theorem dpp2NextX_eq_sub_weightMatrixG (α β : ℝ) (x w z e : EuclideanSpace ℝ (Fin N × Fin d)) :
    dpp2NextX L α β x w z e =
      x + w - (weightMatrixG L α β).toEuclideanLin (z - e) + β • L.toEuclideanLin e := by
  rw [dpp2NextX_def, weightMatrixG_toEuclideanLin_apply, map_sub, smul_sub, smul_sub]; abel

/-- Generalized dual $\mathbf{d}$-variable update with decoupled dual stepsize $\tau$. -/
def dpp2GenNextD (ρ τ η_k : ℝ) (d_var y : EuclideanSpace ℝ (Fin N × Fin d)) :
    EuclideanSpace ℝ (Fin N × Fin d) := (1 - (τ / ρ) * (1 - η_k)) • d_var + (τ / ρ) • y
@[grind =] theorem dpp2GenNextD_def (ρ τ η_k : ℝ) (d_var y : EuclideanSpace ℝ (Fin N × Fin d)) :
    dpp2GenNextD ρ τ η_k d_var y = (1 - (τ / ρ) * (1 - η_k)) • d_var + (τ / ρ) • y := by rfl
@[simp, grind =] theorem dpp2GenNextD_apply (ρ τ η_k : ℝ)
    (d_var y : EuclideanSpace ℝ (Fin N × Fin d)) (p : Fin N × Fin d) :
    dpp2GenNextD ρ τ η_k d_var y p = (1 - (τ / ρ) * (1 - η_k)) * d_var p + (τ / ρ) * y p := by rfl

/-- Standard $\mathrm{DPP}^2$ dual $\mathbf{d}$-update $\mathbf{d}_{k+1} = \eta_k \mathbf{d}_k +
\mathbf{y}_k$. -/
def dpp2NextD (η_k : ℝ) (d_var y : EuclideanSpace ℝ (Fin N × Fin d)) :
    EuclideanSpace ℝ (Fin N × Fin d) := η_k • d_var + y
@[grind =] theorem dpp2NextD_def (η_k : ℝ) (d_var y : EuclideanSpace ℝ (Fin N × Fin d)) :
    dpp2NextD η_k d_var y = η_k • d_var + y := by rfl
@[simp, grind =] theorem dpp2NextD_apply (η_k : ℝ) (d_var y : EuclideanSpace ℝ (Fin N × Fin d))
    (p : Fin N × Fin d) : dpp2NextD η_k d_var y p = η_k * d_var p + y p := by rfl

/-- Generalized dual $\mathbf{q}$-variable update with decoupled dual stepsize $\tau$. -/
def dpp2GenNextQ (ρ τ η_k : ℝ) (q y : EuclideanSpace ℝ (Fin N × Fin d)) :
    EuclideanSpace ℝ (Fin N × Fin d) :=
  (1 - (τ / ρ) * (1 - η_k)) • q + τ • L.toEuclideanLin y
@[grind =] theorem dpp2GenNextQ_def (ρ τ η_k : ℝ) (q y : EuclideanSpace ℝ (Fin N × Fin d)) :
    dpp2GenNextQ L ρ τ η_k q y = (1 - (τ / ρ) * (1 - η_k)) • q + τ • L.toEuclideanLin y := by rfl
@[simp, grind =] theorem dpp2GenNextQ_apply (ρ τ η_k : ℝ)
    (q y : EuclideanSpace ℝ (Fin N × Fin d)) (p : Fin N × Fin d) :
    dpp2GenNextQ L ρ τ η_k q y p =
      (1 - (τ / ρ) * (1 - η_k)) * q p + τ * L.toEuclideanLin y p := by rfl

/-- Standard $\mathrm{DPP}^2$ dual $\mathbf{q}$-update $\mathbf{q}_{k+1} = \eta_k \mathbf{q}_k +
\rho \mathbf{L}\mathbf{y}_k$. -/
def dpp2NextQ (ρ η_k : ℝ) (q y : EuclideanSpace ℝ (Fin N × Fin d)) :
    EuclideanSpace ℝ (Fin N × Fin d) := η_k • q + ρ • L.toEuclideanLin y
@[grind =] theorem dpp2NextQ_def (ρ η_k : ℝ) (q y : EuclideanSpace ℝ (Fin N × Fin d)) :
    dpp2NextQ L ρ η_k q y = η_k • q + ρ • L.toEuclideanLin y := by rfl
@[simp, grind =] theorem dpp2NextQ_apply (ρ η_k : ℝ) (q y : EuclideanSpace ℝ (Fin N × Fin d))
    (p : Fin N × Fin d) :
    dpp2NextQ L ρ η_k q y p = η_k * q p + ρ * L.toEuclideanLin y p := by rfl

/-- At $\tau = \rho \ne 0$, `dpp2GenNextD` reduces to `dpp2NextD`. -/
theorem dpp2GenNextD_self {ρ : ℝ} (hρ : ρ ≠ 0) (η_k : ℝ)
    (d_var y : EuclideanSpace ℝ (Fin N × Fin d)) :
    dpp2GenNextD ρ ρ η_k d_var y = dpp2NextD η_k d_var y := by
  rw [dpp2GenNextD_def, dpp2NextD_def, div_self hρ, one_mul, sub_sub_cancel, one_smul]

/-- At $\tau = \rho \ne 0$, `dpp2GenNextQ` reduces to `dpp2NextQ`. -/
theorem dpp2GenNextQ_self {ρ : ℝ} (hρ : ρ ≠ 0) (η_k : ℝ)
    (q y : EuclideanSpace ℝ (Fin N × Fin d)) :
    dpp2GenNextQ L ρ ρ η_k q y = dpp2NextQ L ρ η_k q y := by
  rw [dpp2GenNextQ_def, dpp2NextQ_def, div_self hρ, one_mul, sub_sub_cancel]

end StepMapsAndLocalForm

/-! #### Node-Local Distributed Formulas for Kronecker Laplacians -/

/-- Node slice of $(\mathbf{P} \otimes \mathbf{I}_d)\mathbf{u}$. -/
@[simp, grind =] theorem nodeSlice_kronecker_one_toEuclideanLin (P : Matrix (Fin N) (Fin N) ℝ)
    (u : EuclideanSpace ℝ (Fin N × Fin d)) (i : Fin N) :
    nodeSlice ((P ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin u) i =
      ∑ j : Fin N, P i j • nodeSlice u j := by
  ext t; rw [nodeSlice_apply, euclidean_sum_coord]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, nodeSlice_apply]

/-- Node-local update for $\mathbf{y}_k$. -/
@[simp, grind =] theorem nodeSlice_dpp2MsgY (η_k : ℝ)
    (x d_var w : EuclideanSpace ℝ (Fin N × Fin d)) (i : Fin N) :
    nodeSlice (dpp2MsgY η_k x d_var w) i =
      nodeSlice x i + (1 - η_k) • nodeSlice d_var i + nodeSlice w i := by
  rw [dpp2MsgY_def, nodeSlice_add, nodeSlice_add, nodeSlice_smul]

/-- Node-local update for $\mathbf{z}_k$ under $\mathbf{L} = \mathbf{P} \otimes \mathbf{I}_d$. -/
theorem nodeSlice_dpp2MsgZ_kronecker {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (P : Matrix (Fin N) (Fin N) ℝ) (ρ η_k : ℝ) {x : EuclideanSpace ℝ (Fin N × Fin d)}
    (hd : ∀ j : Fin N, DifferentiableAt ℝ (f j) (nodeSlice x j))
    (q y e : EuclideanSpace ℝ (Fin N × Fin d)) (i : Fin N) :
    nodeSlice (dpp2MsgZ f (P ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) ρ η_k x q y e) i =
      gradient (f i) (nodeSlice x i) + η_k • nodeSlice q i +
        ρ • ∑ j : Fin N, P i j • nodeSlice y j + nodeSlice e i := by
  rw [dpp2MsgZ_def, nodeSlice_add, nodeSlice_add, nodeSlice_add,
    nodeSlice_gradient_stackedObjective hd i, nodeSlice_smul, nodeSlice_smul,
    nodeSlice_kronecker_one_toEuclideanLin]

/-- Node-local primal update for $\mathbf{x}_{k+1}$ under $\mathbf{L} = \mathbf{P} \otimes
\mathbf{I}_d$. -/
@[simp, grind =] theorem nodeSlice_dpp2NextX_kronecker (P : Matrix (Fin N) (Fin N) ℝ) (α β : ℝ)
    (x w z e : EuclideanSpace ℝ (Fin N × Fin d)) (i : Fin N) :
    nodeSlice (dpp2NextX (P ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) α β x w z e) i =
      nodeSlice x i + nodeSlice w i - α • (nodeSlice z i - nodeSlice e i) +
        β • ∑ j : Fin N, P i j • nodeSlice z j := by
  rw [dpp2NextX_def, nodeSlice_add, nodeSlice_sub, nodeSlice_add, nodeSlice_smul, nodeSlice_sub,
    nodeSlice_smul, nodeSlice_kronecker_one_toEuclideanLin]

/-- Node-local dual update for $\mathbf{d}_{k+1}$. -/
@[simp, grind =] theorem nodeSlice_dpp2NextD (η_k : ℝ)
    (d_var y : EuclideanSpace ℝ (Fin N × Fin d)) (i : Fin N) :
    nodeSlice (dpp2NextD η_k d_var y) i = η_k • nodeSlice d_var i + nodeSlice y i := by
  rw [dpp2NextD_def, nodeSlice_add, nodeSlice_smul]

/-- Node-local dual update for $\mathbf{q}_{k+1}$ under $\mathbf{L} = \mathbf{P} \otimes
\mathbf{I}_d$. -/
@[simp, grind =] theorem nodeSlice_dpp2NextQ_kronecker (P : Matrix (Fin N) (Fin N) ℝ) (ρ η_k : ℝ)
    (q y : EuclideanSpace ℝ (Fin N × Fin d)) (i : Fin N) :
    nodeSlice (dpp2NextQ (P ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) ρ η_k q y) i =
      η_k • nodeSlice q i + ρ • ∑ j : Fin N, P i j • nodeSlice y j := by
  rw [dpp2NextQ_def, nodeSlice_add, nodeSlice_smul, nodeSlice_smul,
    nodeSlice_kronecker_one_toEuclideanLin]

/-! #### Full and Reduced Iterative Trajectories and $\eta^k$-Invariance -/

section TrajectoryDefs

variable (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
  (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ)

/-- Full two-tier $\mathrm{DPP}^2$ trajectory $(\mathbf{x}^k, \mathbf{d}^k, \mathbf{q}^k)$ from
$(\mathbf{x}_0, 0, 0)$. -/
def dpp2State (ρ α β : ℝ) (η : ℕ → ℝ) (w e : ℕ → EuclideanSpace ℝ (Fin N × Fin d))
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d) ×
      EuclideanSpace ℝ (Fin N × Fin d)
  | 0 => (x₀, 0, 0)
  | k + 1 =>
    let s := dpp2State ρ α β η w e x₀ k
    let y := dpp2MsgY (η k) s.1 s.2.1 (w k)
    let z := dpp2MsgZ f L ρ (η k) s.1 s.2.2 y (e k)
    (dpp2NextX L α β s.1 (w k) z (e k), dpp2NextD (η k) s.2.1 y, dpp2NextQ L ρ (η k) s.2.2 y)

/-- Generalized two-tier $\mathrm{DPP}^2$ trajectory with decoupled dual stepsize $\tau$. -/
def dpp2GenState (ρ τ α β : ℝ) (η : ℕ → ℝ) (w e : ℕ → EuclideanSpace ℝ (Fin N × Fin d))
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d) ×
      EuclideanSpace ℝ (Fin N × Fin d)
  | 0 => (x₀, 0, 0)
  | k + 1 =>
    let s := dpp2GenState ρ τ α β η w e x₀ k
    let y := dpp2MsgY (η k) s.1 s.2.1 (w k)
    let z := dpp2MsgZ f L ρ (η k) s.1 s.2.2 y (e k)
    (dpp2NextX L α β s.1 (w k) z (e k), dpp2GenNextD ρ τ (η k) s.2.1 y,
      dpp2GenNextQ L ρ τ (η k) s.2.2 y)

/-- Reduced $\eta$-free primal-dual recursion $(\mathbf{x}^k, \mathbf{q}^k)$ from
$(\mathbf{x}_0, 0)$. -/
def dpp2ReducedState (ρ τ α β : ℝ) (w e : ℕ → EuclideanSpace ℝ (Fin N × Fin d))
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d)
  | 0 => (x₀, 0)
  | k + 1 =>
    let s := dpp2ReducedState ρ τ α β w e x₀ k
    (s.1 + w k - (weightMatrixG L α β).toEuclideanLin
        (gradient (stackedObjective f) s.1 + s.2 + ρ • L.toEuclideanLin (s.1 + w k)) +
      β • L.toEuclideanLin (e k),
     s.2 + τ • L.toEuclideanLin (s.1 + w k))

section TrajectoryAPI

variable (ρ τ α β : ℝ) (η : ℕ → ℝ) (w e : ℕ → EuclideanSpace ℝ (Fin N × Fin d))
  (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (k : ℕ)

@[simp, grind =] theorem dpp2State_zero : dpp2State f L ρ α β η w e x₀ 0 = (x₀, 0, 0) := by rfl
@[grind =] theorem dpp2State_succ :
    dpp2State f L ρ α β η w e x₀ (k + 1) =
      let s := dpp2State f L ρ α β η w e x₀ k; let y := dpp2MsgY (η k) s.1 s.2.1 (w k)
      let z := dpp2MsgZ f L ρ (η k) s.1 s.2.2 y (e k)
      (dpp2NextX L α β s.1 (w k) z (e k), dpp2NextD (η k) s.2.1 y,
        dpp2NextQ L ρ (η k) s.2.2 y) := by rfl
@[simp, grind =] theorem dpp2GenState_zero :
    dpp2GenState f L ρ τ α β η w e x₀ 0 = (x₀, 0, 0) := by rfl
@[grind =] theorem dpp2GenState_succ :
    dpp2GenState f L ρ τ α β η w e x₀ (k + 1) =
      let s := dpp2GenState f L ρ τ α β η w e x₀ k; let y := dpp2MsgY (η k) s.1 s.2.1 (w k)
      let z := dpp2MsgZ f L ρ (η k) s.1 s.2.2 y (e k)
      (dpp2NextX L α β s.1 (w k) z (e k), dpp2GenNextD ρ τ (η k) s.2.1 y,
        dpp2GenNextQ L ρ τ (η k) s.2.2 y) := by rfl
@[simp, grind =] theorem dpp2ReducedState_zero :
    dpp2ReducedState f L ρ τ α β w e x₀ 0 = (x₀, 0) := by rfl
@[grind =] theorem dpp2ReducedState_succ :
    dpp2ReducedState f L ρ τ α β w e x₀ (k + 1) =
      let s := dpp2ReducedState f L ρ τ α β w e x₀ k
      (s.1 + w k - (weightMatrixG L α β).toEuclideanLin
          (gradient (stackedObjective f) s.1 + s.2 + ρ • L.toEuclideanLin (s.1 + w k)) +
        β • L.toEuclideanLin (e k), s.2 + τ • L.toEuclideanLin (s.1 + w k)) := by rfl
@[grind =] theorem dpp2ReducedState_succ_fst :
    (dpp2ReducedState f L ρ τ α β w e x₀ (k + 1)).1 =
      (dpp2ReducedState f L ρ τ α β w e x₀ k).1 + w k -
        (weightMatrixG L α β).toEuclideanLin
          (gradient (stackedObjective f) (dpp2ReducedState f L ρ τ α β w e x₀ k).1 +
            (dpp2ReducedState f L ρ τ α β w e x₀ k).2 +
            ρ • L.toEuclideanLin ((dpp2ReducedState f L ρ τ α β w e x₀ k).1 + w k)) +
        β • L.toEuclideanLin (e k) := by rfl
@[grind =] theorem dpp2ReducedState_succ_snd :
    (dpp2ReducedState f L ρ τ α β w e x₀ (k + 1)).2 =
      (dpp2ReducedState f L ρ τ α β w e x₀ k).2 +
        τ • L.toEuclideanLin ((dpp2ReducedState f L ρ τ α β w e x₀ k).1 + w k) := by rfl

end TrajectoryAPI

end TrajectoryDefs

private lemma eta_cancel_smul (η_k ρ : ℝ) (u v : EuclideanSpace ℝ (Fin N × Fin d)) :
    η_k • (ρ • u) + (ρ • v + ρ • ((1 - η_k) • u)) = ρ • u + ρ • v := by
  have h1 : η_k • (ρ • u) + ρ • ((1 - η_k) • u) = ρ • u := by
    rw [smul_smul, smul_smul, ← add_smul]; congr 1; ring
  calc η_k • (ρ • u) + (ρ • v + ρ • ((1 - η_k) • u))
      = (η_k • (ρ • u) + ρ • ((1 - η_k) • u)) + ρ • v := by abel
    _ = ρ • u + ρ • v := by rw [h1]

private lemma dual_msgZ_sub_e_eq {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {ρ η_k : ℝ}
    {x d_var q w_k e_k : EuclideanSpace ℝ (Fin N × Fin d)}
    (hq : q = ρ • L.toEuclideanLin d_var) :
    dpp2MsgZ f L ρ η_k x q (dpp2MsgY η_k x d_var w_k) e_k - e_k =
      gradient (stackedObjective f) x + q + ρ • L.toEuclideanLin (x + w_k) := by
  rw [dpp2MsgZ_def, dpp2MsgY_def, add_sub_cancel_right]
  have hy : x + (1 - η_k) • d_var + w_k = (x + w_k) + (1 - η_k) • d_var := by abel
  rw [hy, map_add, map_smul, smul_add, hq, add_assoc (gradient (stackedObjective f) x),
    eta_cancel_smul η_k ρ, ← add_assoc]

section TrajectoryEquivalence

variable (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
  (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ)

/-- At $\tau = \rho \ne 0$, `dpp2GenState` coincides with `dpp2State` at every iteration. -/
theorem dpp2GenState_self {ρ : ℝ} (hρ : ρ ≠ 0) (α β : ℝ) (η : ℕ → ℝ)
    (w e : ℕ → EuclideanSpace ℝ (Fin N × Fin d)) (x₀ : EuclideanSpace ℝ (Fin N × Fin d))
    (k : ℕ) : dpp2GenState f L ρ ρ α β η w e x₀ k = dpp2State f L ρ α β η w e x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [dpp2GenState_succ, dpp2State_succ]; dsimp only
    rw [ih, dpp2GenNextD_self hρ, dpp2GenNextQ_self L hρ]

/-- Dual coupling invariant $\mathbf{q}^k = \rho \mathbf{L}\mathbf{d}^k$ along `dpp2State`. -/
theorem dpp2State_q_eq_rho_L_d (ρ α β : ℝ) (η : ℕ → ℝ)
    (w e : ℕ → EuclideanSpace ℝ (Fin N × Fin d)) (x₀ : EuclideanSpace ℝ (Fin N × Fin d))
    (k : ℕ) :
    (dpp2State f L ρ α β η w e x₀ k).2.2 =
      ρ • L.toEuclideanLin (dpp2State f L ρ α β η w e x₀ k).2.1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [dpp2State_succ]; dsimp only
    rw [dpp2NextQ_def, dpp2NextD_def, ih, map_add, map_smul, smul_add, smul_comm (η k) ρ]

/-- Dual coupling invariant $\mathbf{q}^k = \rho \mathbf{L}\mathbf{d}^k$ along `dpp2GenState`
when $\rho \ne 0$. -/
theorem dpp2GenState_q_eq_rho_L_d {ρ : ℝ} (hρ : ρ ≠ 0) (τ α β : ℝ) (η : ℕ → ℝ)
    (w e : ℕ → EuclideanSpace ℝ (Fin N × Fin d)) (x₀ : EuclideanSpace ℝ (Fin N × Fin d))
    (k : ℕ) :
    (dpp2GenState f L ρ τ α β η w e x₀ k).2.2 =
      ρ • L.toEuclideanLin (dpp2GenState f L ρ τ α β η w e x₀ k).2.1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [dpp2GenState_succ]; dsimp only
    rw [dpp2GenNextQ_def, dpp2GenNextD_def, ih, map_add, map_smul, map_smul, smul_add,
      smul_comm _ ρ, smul_smul ρ (τ / ρ), mul_div_cancel₀ τ hρ]

/-- Exact equivalence between $(\mathbf{x}^k, \mathbf{q}^k)$ of `dpp2State` and `dpp2ReducedState`
(with $\tau = \rho$). -/
theorem dpp2State_proj_eq_dpp2ReducedState (ρ α β : ℝ) (η : ℕ → ℝ)
    (w e : ℕ → EuclideanSpace ℝ (Fin N × Fin d)) (x₀ : EuclideanSpace ℝ (Fin N × Fin d))
    (k : ℕ) :
    ((dpp2State f L ρ α β η w e x₀ k).1, (dpp2State f L ρ α β η w e x₀ k).2.2) =
      dpp2ReducedState f L ρ ρ α β w e x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hfst := congrArg Prod.fst ih; have hsnd := congrArg Prod.snd ih; dsimp only at hfst hsnd
    have hqd := dpp2State_q_eq_rho_L_d f L ρ α β η w e x₀ k
    rw [dpp2State_succ, dpp2ReducedState_succ]; dsimp only
    refine Prod.ext (by rw [dpp2NextX_eq_sub_weightMatrixG, dual_msgZ_sub_e_eq hqd, hfst, hsnd]) ?_
    dsimp only; set s_k := dpp2State f L ρ α β η w e x₀ k
    have hy : s_k.1 + (1 - η k) • s_k.2.1 + w k = (s_k.1 + w k) + (1 - η k) • s_k.2.1 := by abel
    rw [dpp2NextQ_def, dpp2MsgY_def, hy, map_add, map_smul, smul_add, hqd,
      eta_cancel_smul (η k) ρ, ← hqd, hfst, hsnd]

/-- Exact $\eta^k$-invariance of the primal trajectory $\mathbf{x}^k$ of `dpp2State`. -/
theorem dpp2State_fst_indep_eta (ρ α β : ℝ) (η₁ η₂ : ℕ → ℝ)
    (w e : ℕ → EuclideanSpace ℝ (Fin N × Fin d)) (x₀ : EuclideanSpace ℝ (Fin N × Fin d))
    (k : ℕ) :
    (dpp2State f L ρ α β η₁ w e x₀ k).1 = (dpp2State f L ρ α β η₂ w e x₀ k).1 :=
  (congrArg Prod.fst (dpp2State_proj_eq_dpp2ReducedState f L ρ α β η₁ w e x₀ k)).trans
    (congrArg Prod.fst (dpp2State_proj_eq_dpp2ReducedState f L ρ α β η₂ w e x₀ k)).symm

/-- Exact equivalence between $(\mathbf{x}^k, \mathbf{q}^k)$ of `dpp2GenState` and
`dpp2ReducedState` for any decoupled dual stepsize $\tau$ when $\rho \ne 0$. -/
theorem dpp2GenState_proj_eq_dpp2ReducedState {ρ : ℝ} (hρ : ρ ≠ 0) (τ α β : ℝ) (η : ℕ → ℝ)
    (w e : ℕ → EuclideanSpace ℝ (Fin N × Fin d)) (x₀ : EuclideanSpace ℝ (Fin N × Fin d))
    (k : ℕ) :
    ((dpp2GenState f L ρ τ α β η w e x₀ k).1, (dpp2GenState f L ρ τ α β η w e x₀ k).2.2) =
      dpp2ReducedState f L ρ τ α β w e x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hfst := congrArg Prod.fst ih; have hsnd := congrArg Prod.snd ih; dsimp only at hfst hsnd
    have hqd := dpp2GenState_q_eq_rho_L_d f L hρ τ α β η w e x₀ k
    rw [dpp2GenState_succ, dpp2ReducedState_succ]; dsimp only
    refine Prod.ext (by rw [dpp2NextX_eq_sub_weightMatrixG, dual_msgZ_sub_e_eq hqd, hfst, hsnd]) ?_
    dsimp only; set s_k := dpp2GenState f L ρ τ α β η w e x₀ k
    have hy : s_k.1 + (1 - η k) • s_k.2.1 + w k = (s_k.1 + w k) + (1 - η k) • s_k.2.1 := by abel
    have hτd : τ • L.toEuclideanLin ((1 - η k) • s_k.2.1) = ((τ / ρ) * (1 - η k)) • s_k.2.2 := by
      rw [hqd, map_smul, smul_smul, smul_smul]; congr 1; field_simp [hρ]
    have h1 : (1 - (τ / ρ) * (1 - η k)) • s_k.2.2 + ((τ / ρ) * (1 - η k)) • s_k.2.2 = s_k.2.2 := by
      rw [← add_smul, sub_add_cancel, one_smul]
    rw [dpp2GenNextQ_def, dpp2MsgY_def, hy, map_add, smul_add, hτd,
      show (1 - (τ / ρ) * (1 - η k)) • s_k.2.2 +
          (τ • L.toEuclideanLin (s_k.1 + w k) + ((τ / ρ) * (1 - η k)) • s_k.2.2) =
        ((1 - (τ / ρ) * (1 - η k)) • s_k.2.2 + ((τ / ρ) * (1 - η k)) • s_k.2.2) +
          τ • L.toEuclideanLin (s_k.1 + w k) by abel,
      h1, hfst, hsnd]

end TrajectoryEquivalence

section DualSubspaceInvariants

variable {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L)
  (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (ρ τ α β : ℝ) (η : ℕ → ℝ)
  (w e : ℕ → EuclideanSpace ℝ (Fin N × Fin d)) (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (k : ℕ)
include hL

/-- Orthogonality invariant $\mathbf{J}\mathbf{q}^k = 0$ along `dpp2ReducedState`. -/
@[simp, grind =] theorem projJ_dpp2ReducedState_snd :
    (projJ N d).toEuclideanLin (dpp2ReducedState f L ρ τ α β w e x₀ k).2 = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [dpp2ReducedState_succ_snd, map_add, ih, zero_add, map_smul, ← LinearMap.comp_apply,
      ← Matrix.toLpLin_mul_same, hL.projJ_mul, map_zero, LinearMap.zero_apply, smul_zero]
/-- Fixed-point invariant $\mathbf{K}\mathbf{q}^k = \mathbf{q}^k$ along `dpp2ReducedState`. -/
@[simp, grind =] theorem projK_dpp2ReducedState_snd :
    (projK N d).toEuclideanLin (dpp2ReducedState f L ρ τ α β w e x₀ k).2 =
      (dpp2ReducedState f L ρ τ α β w e x₀ k).2 := by
  rw [projK_toEuclideanLin_eq_sub, projJ_dpp2ReducedState_snd hL, sub_zero]
/-- Orthogonality invariant $\mathbf{J}\mathbf{q}^k = 0$ along `dpp2State`. -/
@[simp, grind =] theorem projJ_dpp2State_q :
    (projJ N d).toEuclideanLin (dpp2State f L ρ α β η w e x₀ k).2.2 = 0 := by
  have hsnd := congrArg Prod.snd (dpp2State_proj_eq_dpp2ReducedState f L ρ α β η w e x₀ k)
  dsimp only at hsnd; rw [hsnd, projJ_dpp2ReducedState_snd hL]
/-- Fixed-point invariant $\mathbf{K}\mathbf{q}^k = \mathbf{q}^k$ along `dpp2State`. -/
@[simp, grind =] theorem projK_dpp2State_q :
    (projK N d).toEuclideanLin (dpp2State f L ρ α β η w e x₀ k).2.2 =
      (dpp2State f L ρ α β η w e x₀ k).2.2 := by
  rw [projK_toEuclideanLin_eq_sub, projJ_dpp2State_q hL, sub_zero]

end DualSubspaceInvariants

end DPP2Algorithm

/-! ### 4. Consensus-Gradient Auxiliaries, Optimality Gap, and One-Step Bounds -/

section ConsensusAuxiliaries

variable {N d : ℕ}

section AuxDefs

variable (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
  (x q : EuclideanSpace ℝ (Fin N × Fin d)) (p : Fin N × Fin d)

/-- Evaluating $\tilde{f}$ on $\mathbf{J}\mathbf{x}$ equals the global objective $f(\bar{x})$. -/
@[grind =] theorem stackedObjective_projJ :
    stackedObjective f ((projJ N d).toEuclideanLin x) = globalObjective f (consensusAvg x) := by
  rw [projJ_toEuclideanLin_apply, stackedObjective_replicateVec]
/-- Stacked gradient at consensus: $\mathbf{g}_a(\mathbf{x}) =
\nabla \tilde{f}(\mathbf{J}\mathbf{x})$. -/
def gradAvgAtConsensus : EuclideanSpace ℝ (Fin N × Fin d) :=
  gradient (stackedObjective f) ((projJ N d).toEuclideanLin x)
@[grind =] theorem gradAvgAtConsensus_def :
    gradAvgAtConsensus f x = gradient (stackedObjective f) ((projJ N d).toEuclideanLin x) := by rfl
@[simp, grind =] theorem gradAvgAtConsensus_apply :
    gradAvgAtConsensus f x p =
      gradient (stackedObjective f) ((projJ N d).toEuclideanLin x) p := by rfl
/-- Shifted dual-gradient state $\mathbf{s} = \mathbf{q} + \mathbf{g}_a(\mathbf{x})$. -/
def dualGradVarS : EuclideanSpace ℝ (Fin N × Fin d) := q + gradAvgAtConsensus f x
@[grind =] theorem dualGradVarS_def : dualGradVarS f x q = q + gradAvgAtConsensus f x := by rfl
@[simp, grind =] theorem dualGradVarS_apply :
    dualGradVarS f x q p = q p + gradAvgAtConsensus f x p := by rfl
/-- Optimality gap $\hat{W}(\mathbf{x}) = \|\mathbf{x} - \mathbf{J}\mathbf{x}\|^2 +
\frac{1}{N} \|\sum_{i=1}^N \nabla f_i(x_i)\|^2$. -/
def optimalityGapW : ℝ :=
  ‖x - (projJ N d).toEuclideanLin x‖ ^ 2 +
    (N : ℝ)⁻¹ * ‖∑ i : Fin N, gradient (f i) (nodeSlice x i)‖ ^ 2
theorem optimalityGapW_def : optimalityGapW f = fun x ↦
    ‖x - (projJ N d).toEuclideanLin x‖ ^ 2 +
      (N : ℝ)⁻¹ * ‖∑ i : Fin N, gradient (f i) (nodeSlice x i)‖ ^ 2 := by rfl
@[simp, grind =] theorem optimalityGapW_apply : optimalityGapW f x =
    ‖x - (projJ N d).toEuclideanLin x‖ ^ 2 +
      (N : ℝ)⁻¹ * ‖∑ i : Fin N, gradient (f i) (nodeSlice x i)‖ ^ 2 := by rfl
/-- Nonnegativity of `optimalityGapW`. -/
theorem optimalityGapW_nonneg : 0 ≤ optimalityGapW f x :=
  add_nonneg (sq_nonneg _) (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (sq_nonneg _))

end AuxDefs

/-- Consensus projection $\mathbf{J}\nabla \tilde{f}(\mathbf{J}\mathbf{x}) =
\frac{1}{N}(\mathbf{1}_N \otimes \nabla f(\bar{x}))$. -/
theorem projJ_gradAvgAtConsensus {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin N × Fin d)}
    (hd : ∀ i : Fin N, DifferentiableAt ℝ (f i) (consensusAvg x)) :
    (projJ N d).toEuclideanLin (gradAvgAtConsensus f x) =
      (N : ℝ)⁻¹ • replicateVec N (gradient (globalObjective f) (consensusAvg x)) := by
  have hd_rep : ∀ i, DifferentiableAt ℝ (f i) (nodeSlice ((projJ N d).toEuclideanLin x) i) :=
    fun i ↦ by rw [projJ_toEuclideanLin_apply, nodeSlice_replicateVec]; exact hd i
  rw [gradAvgAtConsensus_def, gradient_stackedObjective hd_rep, projJ_toEuclideanLin_apply,
    consensusAvg_def, gradient_globalObjective hd, ← replicateVec_smul]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [nodeSlice_stackVec, projJ_toEuclideanLin_apply, nodeSlice_replicateVec]
/-- Squared norm $\|\mathbf{J} \nabla \tilde{f}(\mathbf{J}\mathbf{x})\|^2 =
\frac{1}{N} \|\nabla f(\bar{x})\|^2$. -/
theorem norm_projJ_gradAvgAtConsensus_sq [NeZero N] {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin N × Fin d)}
    (hd : ∀ i : Fin N, DifferentiableAt ℝ (f i) (consensusAvg x)) :
    ‖(projJ N d).toEuclideanLin (gradAvgAtConsensus f x)‖ ^ 2 =
      (N : ℝ)⁻¹ * ‖gradient (globalObjective f) (consensusAvg x)‖ ^ 2 := by
  rw [gradAvgAtConsensus_def, projJ_toEuclideanLin_apply x,
    norm_projJ_gradient_stackedObjective_replicateVec_sq hd]
/-- Equivalent form $\hat{W}(\mathbf{x}) = \|\mathbf{x}\|_{\mathbf{K}}^2 +
\|\mathbf{J}\nabla \tilde{f}(\mathbf{x})\|^2$. -/
theorem optimalityGapW_eq_quadFormNormSq_add [NeZero N]
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin N × Fin d)}
    (hd : ∀ i : Fin N, DifferentiableAt ℝ (f i) (nodeSlice x i)) :
    optimalityGapW f x = quadFormNormSq (projK N d) x +
      ‖(projJ N d).toEuclideanLin (gradient (stackedObjective f) x)‖ ^ 2 := by
  rw [optimalityGapW_apply, quadFormNormSq_projK_eq_norm_sub_sq,
    norm_projJ_gradient_stackedObjective_sq hd]

/-- One-step consensus-projection difference along `dpp2ReducedState`. -/
theorem projJ_dpp2ReducedState_sub {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ}
    (hL : IsConsensusLaplacian L) (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ τ α β : ℝ) (w e : ℕ → EuclideanSpace ℝ (Fin N × Fin d))
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (k : ℕ) :
    (projJ N d).toEuclideanLin ((dpp2ReducedState f L ρ τ α β w e x₀ (k + 1)).1 -
        (dpp2ReducedState f L ρ τ α β w e x₀ k).1) =
      -α • (projJ N d).toEuclideanLin
          (gradient (stackedObjective f) (dpp2ReducedState f L ρ τ α β w e x₀ k).1) +
        (projJ N d).toEuclideanLin (w k) := by
  set x_k := (dpp2ReducedState f L ρ τ α β w e x₀ k).1
  set q_k := (dpp2ReducedState f L ρ τ α β w e x₀ k).2
  have hsub : (dpp2ReducedState f L ρ τ α β w e x₀ (k + 1)).1 - x_k =
      w k - (weightMatrixG L α β).toEuclideanLin
          (gradient (stackedObjective f) x_k + q_k + ρ • L.toEuclideanLin (x_k + w k)) +
        β • L.toEuclideanLin (e k) := by rw [dpp2ReducedState_succ_fst]; abel
  have hJG : ∀ u, (projJ N d).toEuclideanLin ((weightMatrixG L α β).toEuclideanLin u) =
      α • (projJ N d).toEuclideanLin u := fun u ↦ by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, projJ_mul_weightMatrixG hL,
      map_smul (Matrix.toLpLin 2 2), LinearMap.smul_apply]
  have hJL : ∀ u, (projJ N d).toEuclideanLin (L.toEuclideanLin u) = 0 := fun u ↦ by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hL.projJ_mul, map_zero,
      LinearMap.zero_apply]
  have hJq : (projJ N d).toEuclideanLin q_k = 0 :=
    projJ_dpp2ReducedState_snd hL f ρ τ α β w e x₀ k
  rw [hsub, map_add, map_sub, hJG, map_add, map_add, hJq, add_zero, map_smul, hJL, smul_zero,
    add_zero, map_smul, hJL, smul_zero, add_zero, neg_smul]; abel

section SmoothAuxBounds

variable [NeZero N] {M : Fin N → ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
  (hf : IsSmoothLocalObjectives M f)
include hf

/-- Smoothness bound $\|\nabla \tilde{f}(\mathbf{J}\mathbf{x}) - \nabla \tilde{f}(\mathbf{x})\|^2
\le \bar{M}^2 \|\mathbf{x}\|_{\mathbf{K}}^2$. -/
theorem norm_gradAvgAtConsensus_sub_grad_sq_le (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    ‖gradAvgAtConsensus f x - gradient (stackedObjective f) x‖ ^ 2 ≤
      (maxSmoothness M) ^ 2 * quadFormNormSq (projK N d) x := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _)
    ((hasLipschitzGrad_stackedObjective hf).lipschitz ((projJ N d).toEuclideanLin x) x) 2
  rw [mul_pow, norm_sub_rev ((projJ N d).toEuclideanLin x) x,
    ← quadFormNormSq_projK_eq_norm_sub_sq] at hsq
  rwa [gradAvgAtConsensus_def]
/-- Consensus-projected smoothness bound $\|\mathbf{J}(\nabla \tilde{f}(\mathbf{J}\mathbf{x}) -
\nabla \tilde{f}(\mathbf{x}))\|^2 \le \bar{M}^2 \|\mathbf{x}\|_{\mathbf{K}}^2$. -/
theorem norm_projJ_gradAvgAtConsensus_sub_sq_le (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    ‖(projJ N d).toEuclideanLin (gradAvgAtConsensus f x - gradient (stackedObjective f) x)‖ ^ 2 ≤
      (maxSmoothness M) ^ 2 * quadFormNormSq (projK N d) x :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_projJ_le _) 2).trans
    (norm_gradAvgAtConsensus_sub_grad_sq_le hf x)
/-- One-step squared-norm bound on $\mathbf{g}_a(\mathbf{x}^{k+1}) - \mathbf{g}_a(\mathbf{x}^k)$
along `dpp2ReducedState`. -/
theorem norm_gradAvgAtConsensus_dpp2ReducedState_sub_sq_le
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L) (ρ τ α β : ℝ)
    (w e : ℕ → EuclideanSpace ℝ (Fin N × Fin d)) (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (k : ℕ) :
    ‖gradAvgAtConsensus f (dpp2ReducedState f L ρ τ α β w e x₀ (k + 1)).1 -
        gradAvgAtConsensus f (dpp2ReducedState f L ρ τ α β w e x₀ k).1‖ ^ 2 ≤
      2 * (maxSmoothness M) ^ 2 *
        (α ^ 2 * ‖(projJ N d).toEuclideanLin
            (gradient (stackedObjective f) (dpp2ReducedState f L ρ τ α β w e x₀ k).1)‖ ^ 2 +
          ‖w k‖ ^ 2) := by
  set x_k := (dpp2ReducedState f L ρ τ α β w e x₀ k).1
  set x_next := (dpp2ReducedState f L ρ τ α β w e x₀ (k + 1)).1
  have hsq : ‖gradAvgAtConsensus f x_next - gradAvgAtConsensus f x_k‖ ^ 2 ≤
      (maxSmoothness M) ^ 2 * ‖(projJ N d).toEuclideanLin (x_next - x_k)‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) ((hasLipschitzGrad_stackedObjective hf).lipschitz
      ((projJ N d).toEuclideanLin x_next) ((projJ N d).toEuclideanLin x_k)) 2
    rw [← map_sub, mul_pow] at h1; rwa [gradAvgAtConsensus_def, gradAvgAtConsensus_def]
  set u := -α • (projJ N d).toEuclideanLin (gradient (stackedObjective f) x_k)
  set v := (projJ N d).toEuclideanLin (w k)
  have hpara : ‖u + v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    have hnn := sq_nonneg ‖u - v‖; rw [norm_sub_sq_real] at hnn; rw [norm_add_sq_real]; linarith
  have hu : ‖u‖ ^ 2 =
      α ^ 2 * ‖(projJ N d).toEuclideanLin (gradient (stackedObjective f) x_k)‖ ^ 2 := by
    simp [u, norm_smul, mul_pow]
  have hv : ‖v‖ ^ 2 ≤ ‖w k‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_projJ_le (w k)) 2
  have hstep : ‖(projJ N d).toEuclideanLin (x_next - x_k)‖ ^ 2 ≤
      2 * (α ^ 2 * ‖(projJ N d).toEuclideanLin (gradient (stackedObjective f) x_k)‖ ^ 2 +
        ‖w k‖ ^ 2) := by rw [projJ_dpp2ReducedState_sub hL]; linarith
  exact hsq.trans (by have := sq_nonneg (maxSmoothness M); nlinarith)

end SmoothAuxBounds

end ConsensusAuxiliaries


/-- Equivalence between the noiseless first-tier $\mathrm{DPP}^2$ trajectory and the primal-dual
paradigm trajectory $(\mathbf{x}^k, \mathbf{L}^{1/2}\mathbf{v}^k)$ for any mixing sequence $\eta$.
-/
theorem dpp2State_noiseless_eq_primalDualParadigmState
    {N d : ℕ} {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L)
    (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (k : ℕ) :
    ((dpp2State f L ρ α β η 0 0 x₀ k).1, (dpp2State f L ρ α β η 0 0 x₀ k).2.2) =
      ((primalDualParadigmState f L ρ α β x₀ k).1,
       dualTransformQ L (primalDualParadigmState f L ρ α β x₀ k).2) := by
  rw [dpp2State_proj_eq_dpp2ReducedState]
  induction k with
  | zero => simp [dualTransformQ_def]
  | succ k ih =>
    have hfst := congrArg Prod.fst ih
    have hsnd := congrArg Prod.snd ih
    dsimp only at hfst hsnd
    rw [dpp2ReducedState_succ, primalDualParadigmState_succ]
    dsimp only
    refine Prod.ext ?_ ?_
    · simp only [Pi.zero_apply, add_zero, map_zero, smul_zero, hfst, hsnd, dualTransformQ_def]
    · simp only [Pi.zero_apply, add_zero, dualAscentStep_def, dualTransformQ_def, map_add,
        map_smul, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
        CFC.sqrt_mul_sqrt_self L hL.posSemidef.nonneg, hfst, hsnd]

end Papers.arxiv_2511_02283

end
