module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bao Nguyen, Binh Nguyen, Duy Nguyen, Viet
   Anh Nguyen, "Distributional Surgery for Language Model Activations", arXiv:2501.15758 (v2),
   https://arxiv.org/abs/2501.15758v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Transformer Architecture, Single-Layer Invariance, and Affine Headwise Interventions

This module formalizes the transformer residual-stream activation recursion, the headwise
concatenation geometry, the single-layer pre-intervention invariance property, and the affine
headwise intervention map with its Euclidean shift magnitude identity from
`arXiv:2501.15758v2`. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_15758.headConcatEquiv`, `headConcatEquiv_apply`,
  `headConcatEquiv_symm_apply`: linear isometry equivalence identifying the `L²` product of `H`
  head spaces `EuclideanSpace ℝ ιd` with the concatenated activation space
  `EuclideanSpace ℝ (ιH × ιd)`.
* `Papers.arxiv_2501_15758.norm_headConcatEquiv_sq`,
  `norm_sq_eq_sum_headConcatEquiv_symm`, `norm_headConcatEquiv_sub_sq`: squared `L²` norm
  decompositions across attention heads.
* `Papers.arxiv_2501_15758.transformerMidActivation`, `transformerMidActivation_def`,
  `transformerNextActivation`, `transformerNextActivation_def`: single-layer attention residual
  update and feed-forward residual update.
* `Papers.arxiv_2501_15758.transformerOrbit`, `transformerOrbit_zero`, `transformerOrbit_succ`:
  recursive forward pass generating layerwise activations.
* `Papers.arxiv_2501_15758.intervenedTransformerOrbit`, `intervenedTransformerOrbit_zero`,
  `intervenedTransformerOrbit_succ`, `intervenedTransformerOrbit_eq_of_le`,
  `intervenedTransformerOrbit_succ_at`: forward pass under a single-layer intervention at `ℓ₀`,
  showing invariance at all layers `k ≤ ℓ₀`.
* `Papers.arxiv_2501_15758.affineHeadIntervention`, `affineHeadIntervention_def`,
  `affineHeadIntervention_one_zero`, `continuous_affineHeadIntervention`,
  `measurable_affineHeadIntervention`, `norm_affineHeadIntervention_sub`,
  `norm_headConcatEquiv_affineHeadIntervention_sub_sq`: affine headwise intervention
  `a ↦ G a + g`, its regularity, and its shift magnitude identities.
* `Papers.arxiv_2501_15758.llama2_architecture_check`: dimension and invariance sanity check
  for Llama-2 parameters (`L = 32`, `H = 32`, `d = 128`, total layer width `4096`).

## Source correspondence

* Section 1 (`Problem Statement`, display `(1)`): `headConcatEquiv`, `transformerMidActivation`,
  `transformerNextActivation`, `transformerOrbit`, and `llama2_architecture_check`.
* Section 1.1 (`Related Works`, single-layer vs. multi-layer activation shift):
  `intervenedTransformerOrbit` and `intervenedTransformerOrbit_eq_of_le`.
* Section 3 (affine headwise intervention map and shift magnitude identity):
  `affineHeadIntervention`, `continuous_affineHeadIntervention`,
  `measurable_affineHeadIntervention`, and `norm_affineHeadIntervention_sub`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_15758

section HeadConcat

/-- Linear isometry equivalence concatenating a family of `H` headwise Euclidean vectors in
`EuclideanSpace ℝ ιd` into a single vector in `EuclideanSpace ℝ (ιH × ιd)`. -/
noncomputable def headConcatEquiv {ιH ιd : Type*} [Fintype ιH] [Fintype ιd] :
    (PiLp 2 fun _ : ιH ↦ EuclideanSpace ℝ ιd) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ιH × ιd) where
  toFun x := WithLp.toLp 2 fun p : ιH × ιd ↦ x p.1 p.2
  invFun y := WithLp.toLp 2 fun h ↦ WithLp.toLp 2 fun j ↦ y (h, j)
  left_inv x := by
    ext h j
    rfl
  right_inv y := by
    ext p
    rfl
  map_add' x₁ x₂ := by
    ext p
    rfl
  map_smul' c x := by
    ext p
    rfl
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      PiLp.norm_sq_eq_of_L2 (fun _ : ιH × ιd ↦ ℝ),
      PiLp.norm_sq_eq_of_L2 (fun _ : ιH ↦ EuclideanSpace ℝ ιd)]
    simp_rw [PiLp.norm_sq_eq_of_L2 (fun _ : ιd ↦ ℝ)]
    exact Fintype.sum_prod_type fun p : ιH × ιd ↦ ‖x p.1 p.2‖ ^ 2

/-- Coordinate formula for `headConcatEquiv`: evaluating on a family of head activations produces
the concatenated vector `(h, j) ↦ x h j`. -/
@[simp, grind =]
theorem headConcatEquiv_apply {ιH ιd : Type*} [Fintype ιH] [Fintype ιd]
    (x : PiLp 2 fun _ : ιH ↦ EuclideanSpace ℝ ιd) :
    headConcatEquiv x = WithLp.toLp 2 fun p : ιH × ιd ↦ x p.1 p.2 :=
  rfl

/-- Inverse formula for `headConcatEquiv`: slicing a concatenated activation `y` yields the head
activation `j ↦ y (h, j)` for each head `h`. -/
@[simp, grind =]
theorem headConcatEquiv_symm_apply {ιH ιd : Type*} [Fintype ιH] [Fintype ιd]
    (y : EuclideanSpace ℝ (ιH × ιd)) :
    headConcatEquiv.symm y = WithLp.toLp 2 fun h ↦ WithLp.toLp 2 fun j ↦ y (h, j) :=
  rfl

/-- The squared Euclidean norm of a concatenated activation equals the sum of squared Euclidean
norms across all attention heads. -/
theorem norm_headConcatEquiv_sq {ιH ιd : Type*} [Fintype ιH] [Fintype ιd]
    (x : PiLp 2 fun _ : ιH ↦ EuclideanSpace ℝ ιd) :
    ‖headConcatEquiv x‖ ^ 2 = ∑ h : ιH, ‖x h‖ ^ 2 := by
  rw [LinearIsometryEquiv.norm_map, PiLp.norm_sq_eq_of_L2]

/-- The squared Euclidean norm of a concatenated vector `y` decomposes as the sum of the squared
norms of its head slices `headConcatEquiv.symm y h`. -/
theorem norm_sq_eq_sum_headConcatEquiv_symm {ιH ιd : Type*} [Fintype ιH] [Fintype ιd]
    (y : EuclideanSpace ℝ (ιH × ιd)) :
    ‖y‖ ^ 2 = ∑ h : ιH, ‖headConcatEquiv.symm y h‖ ^ 2 := by
  rw [← (headConcatEquiv (ιH := ιH) (ιd := ιd)).symm.norm_map y, PiLp.norm_sq_eq_of_L2]

/-- The squared distance between two concatenated activations equals the sum of the squared
headwise differences. -/
theorem norm_headConcatEquiv_sub_sq {ιH ιd : Type*} [Fintype ιH] [Fintype ιd]
    (x y : PiLp 2 fun _ : ιH ↦ EuclideanSpace ℝ ιd) :
    ‖headConcatEquiv x - headConcatEquiv y‖ ^ 2 = ∑ h : ιH, ‖x h - y h‖ ^ 2 := by
  rw [← map_sub, norm_headConcatEquiv_sq]
  rfl

end HeadConcat

section TransformerRecursion

/-- Intermediate multi-head attention residual activation
`a + ∑ h, Q h (att (P h a))` for a single transformer layer. -/
noncomputable def transformerMidActivation {ιH ιd : Type*}
    [Fintype ιH] [DecidableEq ιH] [Fintype ιd] [DecidableEq ιd]
    (P : ιH → Matrix ιd (ιH × ιd) ℝ) (Q : ιH → Matrix (ιH × ιd) ιd ℝ)
    (att : EuclideanSpace ℝ ιd → EuclideanSpace ℝ ιd)
    (a : EuclideanSpace ℝ (ιH × ιd)) :
    EuclideanSpace ℝ (ιH × ιd) :=
  a + ∑ h : ιH, (Q h).toEuclideanLin (att ((P h).toEuclideanLin a))

/-- Definitional unfolding lemma for `transformerMidActivation`. -/
theorem transformerMidActivation_def {ιH ιd : Type*}
    [Fintype ιH] [DecidableEq ιH] [Fintype ιd] [DecidableEq ιd]
    (P : ιH → Matrix ιd (ιH × ιd) ℝ) (Q : ιH → Matrix (ιH × ιd) ιd ℝ)
    (att : EuclideanSpace ℝ ιd → EuclideanSpace ℝ ιd)
    (a : EuclideanSpace ℝ (ιH × ιd)) :
    transformerMidActivation P Q att a =
      a + ∑ h : ιH, (Q h).toEuclideanLin (att ((P h).toEuclideanLin a)) :=
  rfl

/-- Next-layer transformer activation `mid + ffn mid`, where `mid` is the intermediate
multi-head attention residual activation `transformerMidActivation P Q att a`. -/
noncomputable def transformerNextActivation {ιH ιd : Type*}
    [Fintype ιH] [DecidableEq ιH] [Fintype ιd] [DecidableEq ιd]
    (P : ιH → Matrix ιd (ιH × ιd) ℝ) (Q : ιH → Matrix (ιH × ιd) ιd ℝ)
    (att : EuclideanSpace ℝ ιd → EuclideanSpace ℝ ιd)
    (ffn : EuclideanSpace ℝ (ιH × ιd) → EuclideanSpace ℝ (ιH × ιd))
    (a : EuclideanSpace ℝ (ιH × ιd)) :
    EuclideanSpace ℝ (ιH × ιd) :=
  let mid := transformerMidActivation P Q att a
  mid + ffn mid

/-- Definitional unfolding lemma for `transformerNextActivation`. -/
theorem transformerNextActivation_def {ιH ιd : Type*}
    [Fintype ιH] [DecidableEq ιH] [Fintype ιd] [DecidableEq ιd]
    (P : ιH → Matrix ιd (ιH × ιd) ℝ) (Q : ιH → Matrix (ιH × ιd) ιd ℝ)
    (att : EuclideanSpace ℝ ιd → EuclideanSpace ℝ ιd)
    (ffn : EuclideanSpace ℝ (ιH × ιd) → EuclideanSpace ℝ (ιH × ιd))
    (a : EuclideanSpace ℝ (ιH × ιd)) :
    transformerNextActivation P Q att ffn a =
      transformerMidActivation P Q att a + ffn (transformerMidActivation P Q att a) :=
  rfl

/-- Un-intervened transformer forward pass across layers `0, 1, ...` starting from initial
activation `a₀`, iterating `transformerNextActivation`. -/
noncomputable def transformerOrbit {ιH ιd : Type*}
    [Fintype ιH] [DecidableEq ιH] [Fintype ιd] [DecidableEq ιd]
    (P : ℕ → ιH → Matrix ιd (ιH × ιd) ℝ)
    (Q : ℕ → ιH → Matrix (ιH × ιd) ιd ℝ)
    (att : ℕ → EuclideanSpace ℝ ιd → EuclideanSpace ℝ ιd)
    (ffn : ℕ → EuclideanSpace ℝ (ιH × ιd) → EuclideanSpace ℝ (ιH × ιd))
    (a₀ : EuclideanSpace ℝ (ιH × ιd)) :
    ℕ → EuclideanSpace ℝ (ιH × ιd)
  | 0 => a₀
  | k + 1 =>
    transformerNextActivation (P k) (Q k) (att k) (ffn k)
      (transformerOrbit P Q att ffn a₀ k)

/-- Base case of `transformerOrbit` at layer `0`. -/
@[simp]
theorem transformerOrbit_zero {ιH ιd : Type*}
    [Fintype ιH] [DecidableEq ιH] [Fintype ιd] [DecidableEq ιd]
    (P : ℕ → ιH → Matrix ιd (ιH × ιd) ℝ)
    (Q : ℕ → ιH → Matrix (ιH × ιd) ιd ℝ)
    (att : ℕ → EuclideanSpace ℝ ιd → EuclideanSpace ℝ ιd)
    (ffn : ℕ → EuclideanSpace ℝ (ιH × ιd) → EuclideanSpace ℝ (ιH × ιd))
    (a₀ : EuclideanSpace ℝ (ιH × ιd)) :
    transformerOrbit P Q att ffn a₀ 0 = a₀ :=
  rfl

/-- Recursive step of `transformerOrbit` from layer `k` to layer `k + 1`. -/
@[simp]
theorem transformerOrbit_succ {ιH ιd : Type*}
    [Fintype ιH] [DecidableEq ιH] [Fintype ιd] [DecidableEq ιd]
    (P : ℕ → ιH → Matrix ιd (ιH × ιd) ℝ)
    (Q : ℕ → ιH → Matrix (ιH × ιd) ιd ℝ)
    (att : ℕ → EuclideanSpace ℝ ιd → EuclideanSpace ℝ ιd)
    (ffn : ℕ → EuclideanSpace ℝ (ιH × ιd) → EuclideanSpace ℝ (ιH × ιd))
    (a₀ : EuclideanSpace ℝ (ιH × ιd)) (k : ℕ) :
    transformerOrbit P Q att ffn a₀ (k + 1) =
      transformerNextActivation (P k) (Q k) (att k) (ffn k)
        (transformerOrbit P Q att ffn a₀ k) :=
  rfl

/-- Transformer forward pass with a single-layer intervention `edit` applied to the activation
entering layer `ℓ₀`. -/
noncomputable def intervenedTransformerOrbit {ιH ιd : Type*}
    [Fintype ιH] [DecidableEq ιH] [Fintype ιd] [DecidableEq ιd]
    (P : ℕ → ιH → Matrix ιd (ιH × ιd) ℝ)
    (Q : ℕ → ιH → Matrix (ιH × ιd) ιd ℝ)
    (att : ℕ → EuclideanSpace ℝ ιd → EuclideanSpace ℝ ιd)
    (ffn : ℕ → EuclideanSpace ℝ (ιH × ιd) → EuclideanSpace ℝ (ιH × ιd))
    (a₀ : EuclideanSpace ℝ (ιH × ιd))
    (ℓ₀ : ℕ)
    (edit : EuclideanSpace ℝ (ιH × ιd) → EuclideanSpace ℝ (ιH × ιd)) :
    ℕ → EuclideanSpace ℝ (ιH × ιd)
  | 0 => a₀
  | k + 1 =>
    let aₖ := intervenedTransformerOrbit P Q att ffn a₀ ℓ₀ edit k
    let aₖ' := if k = ℓ₀ then edit aₖ else aₖ
    transformerNextActivation (P k) (Q k) (att k) (ffn k) aₖ'

/-- Base case of `intervenedTransformerOrbit` at layer `0`. -/
@[simp]
theorem intervenedTransformerOrbit_zero {ιH ιd : Type*}
    [Fintype ιH] [DecidableEq ιH] [Fintype ιd] [DecidableEq ιd]
    (P : ℕ → ιH → Matrix ιd (ιH × ιd) ℝ)
    (Q : ℕ → ιH → Matrix (ιH × ιd) ιd ℝ)
    (att : ℕ → EuclideanSpace ℝ ιd → EuclideanSpace ℝ ιd)
    (ffn : ℕ → EuclideanSpace ℝ (ιH × ιd) → EuclideanSpace ℝ (ιH × ιd))
    (a₀ : EuclideanSpace ℝ (ιH × ιd)) (ℓ₀ : ℕ)
    (edit : EuclideanSpace ℝ (ιH × ιd) → EuclideanSpace ℝ (ιH × ιd)) :
    intervenedTransformerOrbit P Q att ffn a₀ ℓ₀ edit 0 = a₀ :=
  rfl

/-- Recursive step of `intervenedTransformerOrbit` from layer `k` to layer `k + 1`. -/
@[simp]
theorem intervenedTransformerOrbit_succ {ιH ιd : Type*}
    [Fintype ιH] [DecidableEq ιH] [Fintype ιd] [DecidableEq ιd]
    (P : ℕ → ιH → Matrix ιd (ιH × ιd) ℝ)
    (Q : ℕ → ιH → Matrix (ιH × ιd) ιd ℝ)
    (att : ℕ → EuclideanSpace ℝ ιd → EuclideanSpace ℝ ιd)
    (ffn : ℕ → EuclideanSpace ℝ (ιH × ιd) → EuclideanSpace ℝ (ιH × ιd))
    (a₀ : EuclideanSpace ℝ (ιH × ιd)) (ℓ₀ : ℕ)
    (edit : EuclideanSpace ℝ (ιH × ιd) → EuclideanSpace ℝ (ιH × ιd)) (k : ℕ) :
    intervenedTransformerOrbit P Q att ffn a₀ ℓ₀ edit (k + 1) =
      transformerNextActivation (P k) (Q k) (att k) (ffn k)
        (if k = ℓ₀ then edit (intervenedTransformerOrbit P Q att ffn a₀ ℓ₀ edit k)
        else intervenedTransformerOrbit P Q att ffn a₀ ℓ₀ edit k) :=
  rfl

/-- Single-layer intervention invariance: applying an edit only at layer `ℓ₀` leaves all
activations at layers `k ≤ ℓ₀` identical to the un-intervened forward pass, so detectors and
interventions at layer `ℓ₀` observe unshifted inputs. -/
theorem intervenedTransformerOrbit_eq_of_le {ιH ιd : Type*}
    [Fintype ιH] [DecidableEq ιH] [Fintype ιd] [DecidableEq ιd]
    (P : ℕ → ιH → Matrix ιd (ιH × ιd) ℝ)
    (Q : ℕ → ιH → Matrix (ιH × ιd) ιd ℝ)
    (att : ℕ → EuclideanSpace ℝ ιd → EuclideanSpace ℝ ιd)
    (ffn : ℕ → EuclideanSpace ℝ (ιH × ιd) → EuclideanSpace ℝ (ιH × ιd))
    (a₀ : EuclideanSpace ℝ (ιH × ιd)) (ℓ₀ : ℕ)
    (edit : EuclideanSpace ℝ (ιH × ιd) → EuclideanSpace ℝ (ιH × ιd)) :
    ∀ k ≤ ℓ₀,
      intervenedTransformerOrbit P Q att ffn a₀ ℓ₀ edit k =
        transformerOrbit P Q att ffn a₀ k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk_le : k ≤ ℓ₀ := Nat.le_of_succ_le hk
    have hk_ne : k ≠ ℓ₀ := Nat.ne_of_lt hk
    rw [intervenedTransformerOrbit_succ, transformerOrbit_succ, ih hk_le,
      ite_eq_right_iff.mpr fun h ↦ absurd h hk_ne]

/-- At layer `ℓ₀ + 1`, the intervened forward pass applies layer `ℓ₀` to the edited unshifted
activation `edit (transformerOrbit P Q att ffn a₀ ℓ₀)`. -/
theorem intervenedTransformerOrbit_succ_at {ιH ιd : Type*}
    [Fintype ιH] [DecidableEq ιH] [Fintype ιd] [DecidableEq ιd]
    (P : ℕ → ιH → Matrix ιd (ιH × ιd) ℝ)
    (Q : ℕ → ιH → Matrix (ιH × ιd) ιd ℝ)
    (att : ℕ → EuclideanSpace ℝ ιd → EuclideanSpace ℝ ιd)
    (ffn : ℕ → EuclideanSpace ℝ (ιH × ιd) → EuclideanSpace ℝ (ιH × ιd))
    (a₀ : EuclideanSpace ℝ (ιH × ιd)) (ℓ₀ : ℕ)
    (edit : EuclideanSpace ℝ (ιH × ιd) → EuclideanSpace ℝ (ιH × ιd)) :
    intervenedTransformerOrbit P Q att ffn a₀ ℓ₀ edit (ℓ₀ + 1) =
      transformerNextActivation (P ℓ₀) (Q ℓ₀) (att ℓ₀) (ffn ℓ₀)
        (edit (transformerOrbit P Q att ffn a₀ ℓ₀)) := by
  rw [intervenedTransformerOrbit_succ,
    intervenedTransformerOrbit_eq_of_le P Q att ffn a₀ ℓ₀ edit ℓ₀ le_rfl,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

end TransformerRecursion

section AffineHeadIntervention

/-- Affine headwise intervention map `a ↦ G a + g` on `EuclideanSpace ℝ ιd`. -/
noncomputable def affineHeadIntervention {ιd : Type*} [Fintype ιd] [DecidableEq ιd]
    (G : Matrix ιd ιd ℝ) (g a : EuclideanSpace ℝ ιd) : EuclideanSpace ℝ ιd :=
  G.toEuclideanLin a + g

/-- Definitional unfolding lemma for `affineHeadIntervention`. -/
theorem affineHeadIntervention_def {ιd : Type*} [Fintype ιd] [DecidableEq ιd]
    (G : Matrix ιd ιd ℝ) (g a : EuclideanSpace ℝ ιd) :
    affineHeadIntervention G g a = G.toEuclideanLin a + g :=
  rfl

/-- The identity matrix and zero shift act as the identity intervention on head activations. -/
@[simp, grind =]
theorem affineHeadIntervention_one_zero {ιd : Type*} [Fintype ιd] [DecidableEq ιd]
    (a : EuclideanSpace ℝ ιd) :
    affineHeadIntervention (1 : Matrix ιd ιd ℝ) 0 a = a := by
  rw [affineHeadIntervention_def, add_zero, ← Matrix.toEuclideanCLM_apply, map_one,
    one_apply_eq_self]

/-- An affine headwise intervention `a ↦ G a + g` is continuous on `EuclideanSpace ℝ ιd`. -/
@[fun_prop]
theorem continuous_affineHeadIntervention {ιd : Type*} [Fintype ιd] [DecidableEq ιd]
    (G : Matrix ιd ιd ℝ) (g : EuclideanSpace ℝ ιd) :
    Continuous (affineHeadIntervention G g) := by
  have h : affineHeadIntervention G g = fun a ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) G a + g := by
    ext a
    simp [affineHeadIntervention_def]
  rw [h]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) G).continuous.add continuous_const

/-- An affine headwise intervention `a ↦ G a + g` is Borel measurable on `EuclideanSpace ℝ ιd`. -/
@[fun_prop]
theorem measurable_affineHeadIntervention {ιd : Type*} [Fintype ιd] [DecidableEq ιd]
    (G : Matrix ιd ιd ℝ) (g : EuclideanSpace ℝ ιd) :
    Measurable (affineHeadIntervention G g) :=
  (continuous_affineHeadIntervention G g).measurable

/-- Headwise shift magnitude identity: the Euclidean distance moved by an affine headwise
intervention at `a` equals `‖(G - 1) a + g‖`. -/
theorem norm_affineHeadIntervention_sub {ιd : Type*} [Fintype ιd] [DecidableEq ιd]
    (G : Matrix ιd ιd ℝ) (g a : EuclideanSpace ℝ ιd) :
    ‖affineHeadIntervention G g a - a‖ = ‖(G - 1).toEuclideanLin a + g‖ := by
  have hlin : (G - 1).toEuclideanLin a = G.toEuclideanLin a - a := by
    rw [map_sub, LinearMap.sub_apply, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ) 1 a, map_one,
      one_apply_eq_self]
  rw [affineHeadIntervention_def, hlin, sub_add_eq_add_sub]

/-- Concatenated squared shift magnitude under per-head affine interventions `G h`, `g h`. -/
theorem norm_headConcatEquiv_affineHeadIntervention_sub_sq {ιH ιd : Type*}
    [Fintype ιH] [Fintype ιd] [DecidableEq ιd]
    (G : ιH → Matrix ιd ιd ℝ) (g : ιH → EuclideanSpace ℝ ιd)
    (x : PiLp 2 fun _ : ιH ↦ EuclideanSpace ℝ ιd) :
    ‖headConcatEquiv (WithLp.toLp 2 fun h ↦ affineHeadIntervention (G h) (g h) (x h)) -
        headConcatEquiv x‖ ^ 2 =
      ∑ h : ιH, ‖(G h - 1).toEuclideanLin (x h) + g h‖ ^ 2 := by
  rw [norm_headConcatEquiv_sub_sq]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  dsimp only [PiLp.toLp_apply]
  rw [norm_affineHeadIntervention_sub]

end AffineHeadIntervention

section Benchmark

/-- Concrete Llama-2 architecture check (`L = 32` layers, `H = 32` heads, head dimension
`d = 128`): the concatenated index space has cardinality `4096`, the headwise `PiLp 2` product
has `ℝ`-dimension `4096`, and a single-layer intervention at any layer `ℓ₀ : Fin 32` preserves
activations at all layers `k ≤ ℓ₀`. -/
theorem llama2_architecture_check
    (P : ℕ → Fin 32 → Matrix (Fin 128) (Fin 32 × Fin 128) ℝ)
    (Q : ℕ → Fin 32 → Matrix (Fin 32 × Fin 128) (Fin 128) ℝ)
    (att : ℕ → EuclideanSpace ℝ (Fin 128) → EuclideanSpace ℝ (Fin 128))
    (ffn : ℕ → EuclideanSpace ℝ (Fin 32 × Fin 128) → EuclideanSpace ℝ (Fin 32 × Fin 128))
    (a₀ : EuclideanSpace ℝ (Fin 32 × Fin 128)) (ℓ₀ : Fin 32)
    (edit : EuclideanSpace ℝ (Fin 32 × Fin 128) → EuclideanSpace ℝ (Fin 32 × Fin 128)) :
    Fintype.card (Fin 32 × Fin 128) = 4096 ∧
      Module.finrank ℝ (PiLp 2 fun _ : Fin 32 ↦ EuclideanSpace ℝ (Fin 128)) = 4096 ∧
        ∀ k ≤ (ℓ₀ : ℕ),
          intervenedTransformerOrbit P Q att ffn a₀ ℓ₀ edit k =
            transformerOrbit P Q att ffn a₀ k := by
  refine ⟨by norm_num, ?_, intervenedTransformerOrbit_eq_of_le P Q att ffn a₀ ℓ₀ edit⟩
  rw [(headConcatEquiv (ιH := Fin 32) (ιd := Fin 128)).toLinearEquiv.finrank_eq,
    finrank_euclideanSpace]
  norm_num

end Benchmark

end Papers.arxiv_2501_15758
