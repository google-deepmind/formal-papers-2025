module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keishi Sando, Hideitsu Hino, "Complex
   non-backtracking matrix for directed graphs", arXiv:2507.12503 (v2),
   https://arxiv.org/abs/2507.12503, DOI: https://doi.org/10.1093/comnet/cnaf012. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12503.Cycles
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Hermitian Adjacency, Complex Non-Backtracking Matrices, and Edge-to-Vertex In/Out-Vectors

Matrix representations of directed graphs — standard adjacency $A$ (re-exported via canonical
`Digraph.adjMatrix`), Hermitian adjacency $A_\alpha$, standard non-backtracking $B$, dart weights
$\Lambda$, complex non-backtracking $B_\alpha = B\Lambda$, directional decompositions
$\overleftrightarrow{A}, \overrightarrow{A}, \overleftarrow{A}$ and
$\overleftrightarrow{B}, \overrightarrow{B}, \overleftarrow{B}$ — together with the
edge-to-vertex operators $g_\alpha^{\mathrm{in}}$ and $g_\alpha^{\mathrm{out}}$ under standard Lean
axioms.

## Main declarations

- **Adjacency matrices**: `Digraph.adjMatrix` (from
  `PaperLib.Combinatorics.Digraph.ExpanderMixing`), `hermitianAdjMatrix`,
  `isHermitian_hermitianAdjMatrix`, `biAdjMatrix`, `strictOutAdjMatrix`, `strictInAdjMatrix`,
  `hermitianAdjMatrix_eq_decomp`.
- **Non-backtracking and complex non-backtracking matrices**: `nonBacktrackingMatrix`,
  `nonBacktrackingMatrix_symm_eq_transpose`, `dartWeight`, `dartWeightMatrix`,
  `complexNonBacktrackingMatrix`, `complexNonBacktrackingMatrix_eq_mul`,
  `biNonBacktrackingMatrix`, `strictOutNonBacktrackingMatrix`, `strictInNonBacktrackingMatrix`,
  `complexNonBacktrackingMatrix_eq_decomp`.
- **Edge-to-vertex in/out-vectors**: `inVector`, `outVector`, `inVectorLinearMap`,
  `outVectorLinearMap`.

## Source correspondence

- Keishi Sando and Hideitsu Hino, *Complex non-backtracking matrix for directed graphs*,
  `arXiv:2507.12503v2`, `main.tex`
  (Section 2.1, Eqs. (1)–(4), lines 191–244, 258–273).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_12503

open Finset Function
open scoped Matrix

/-! ### 1. Directed, Directional, and Hermitian Adjacency Matrices -/

section AdjacencyMatrices
variable {V : Type*}

/-- Hermitian adjacency matrix $A_\alpha \in \mathbb{C}^{V \times V}$ of `G` with unit weight `1`
on bidirectional edges, `α` on strict outgoing edges, and `star α` on strict incoming edges. -/
noncomputable def hermitianAdjMatrix (G : Digraph V) (α : ℂ) : Matrix V V ℂ := by
  classical exact Matrix.of fun u v ↦
    if BiAdj G u v then 1 else if StrictOutAdj G u v then α
    else if StrictInAdj G u v then star α else 0

lemma hermitianAdjMatrix_def (G : Digraph V) [DecidableRel G.Adj] (α : ℂ) :
    hermitianAdjMatrix G α = Matrix.of fun u v ↦
      if BiAdj G u v then 1 else if StrictOutAdj G u v then α
      else if StrictInAdj G u v then star α else 0 := by
  unfold hermitianAdjMatrix; convert rfl

/-- Entry formula for `hermitianAdjMatrix G α`. -/
theorem hermitianAdjMatrix_apply (G : Digraph V) [DecidableRel G.Adj] (α : ℂ) (u v : V) :
    hermitianAdjMatrix G α u v = if BiAdj G u v then 1 else if StrictOutAdj G u v then α
      else if StrictInAdj G u v then star α else 0 := by
  rw [hermitianAdjMatrix_def, Matrix.of_apply]

@[simp, grind =] theorem hermitianAdjMatrix_apply_of_biAdj {G : Digraph V} {u v : V} (α : ℂ)
    (h : BiAdj G u v) : hermitianAdjMatrix G α u v = 1 := by
  classical simp [hermitianAdjMatrix, h]

@[simp, grind =] theorem hermitianAdjMatrix_apply_of_strictOutAdj {G : Digraph V} {u v : V}
    (α : ℂ) (h : StrictOutAdj G u v) : hermitianAdjMatrix G α u v = α := by
  classical simp [hermitianAdjMatrix, h.not_biAdj, h]

@[simp, grind =] theorem hermitianAdjMatrix_apply_of_strictInAdj {G : Digraph V} {u v : V}
    (α : ℂ) (h : StrictInAdj G u v) : hermitianAdjMatrix G α u v = star α := by
  classical simp [hermitianAdjMatrix, h.not_biAdj, h.not_strictOutAdj, h]

/-- Vanishing of `hermitianAdjMatrix G α u v` when neither `(u, v)` nor `(v, u)` is an arc. -/
theorem hermitianAdjMatrix_apply_of_not_adj {G : Digraph V} {u v : V} (α : ℂ)
    (huv : ¬ G.Adj u v) (hvu : ¬ G.Adj v u) : hermitianAdjMatrix G α u v = 0 := by
  classical simp [hermitianAdjMatrix_apply, biAdj_iff, strictOutAdj_iff, strictInAdj_iff, huv, hvu]

/-- Conjugate-transpose symmetry `(hermitianAdjMatrix G α).IsHermitian` for every `α : ℂ`. -/
theorem isHermitian_hermitianAdjMatrix (G : Digraph V) (α : ℂ) :
    (hermitianAdjMatrix G α).IsHermitian := by
  classical
  ext u v; by_cases huv : G.Adj u v <;> by_cases hvu : G.Adj v u <;>
    simp [Matrix.conjTranspose_apply, hermitianAdjMatrix_apply, biAdj_iff, strictOutAdj_iff,
      strictInAdj_iff, huv, hvu]

/-- Bidirectional indicator matrix $\overleftrightarrow{A}$ over `S`. -/
noncomputable def biAdjMatrix (G : Digraph V) (S : Type*) [Zero S] [One S] : Matrix V V S := by
  classical exact Matrix.of fun u v ↦ if BiAdj G u v then 1 else 0

lemma biAdjMatrix_def (G : Digraph V) [DecidableRel G.Adj] (S : Type*) [Zero S] [One S] :
    biAdjMatrix G S = Matrix.of fun u v ↦ if BiAdj G u v then 1 else 0 := by
  unfold biAdjMatrix; convert rfl

/-- Entry formula for `biAdjMatrix G S`. -/
theorem biAdjMatrix_apply (G : Digraph V) [DecidableRel G.Adj] (S : Type*) [Zero S] [One S]
    (u v : V) : biAdjMatrix G S u v = if BiAdj G u v then 1 else 0 := by
  rw [biAdjMatrix_def, Matrix.of_apply]

/-- Strict outgoing indicator matrix $\overrightarrow{A}$ over `S`. -/
noncomputable def strictOutAdjMatrix (G : Digraph V) (S : Type*) [Zero S] [One S] :
    Matrix V V S := by
  classical exact Matrix.of fun u v ↦ if StrictOutAdj G u v then 1 else 0

lemma strictOutAdjMatrix_def (G : Digraph V) [DecidableRel G.Adj] (S : Type*) [Zero S] [One S] :
    strictOutAdjMatrix G S = Matrix.of fun u v ↦ if StrictOutAdj G u v then 1 else 0 := by
  unfold strictOutAdjMatrix; convert rfl

/-- Entry formula for `strictOutAdjMatrix G S`. -/
theorem strictOutAdjMatrix_apply (G : Digraph V) [DecidableRel G.Adj] (S : Type*) [Zero S] [One S]
    (u v : V) : strictOutAdjMatrix G S u v = if StrictOutAdj G u v then 1 else 0 := by
  rw [strictOutAdjMatrix_def, Matrix.of_apply]

/-- Strict incoming indicator matrix $\overleftarrow{A}$ over `S`. -/
noncomputable def strictInAdjMatrix (G : Digraph V) (S : Type*) [Zero S] [One S] :
    Matrix V V S := by
  classical exact Matrix.of fun u v ↦ if StrictInAdj G u v then 1 else 0

lemma strictInAdjMatrix_def (G : Digraph V) [DecidableRel G.Adj] (S : Type*) [Zero S] [One S] :
    strictInAdjMatrix G S = Matrix.of fun u v ↦ if StrictInAdj G u v then 1 else 0 := by
  unfold strictInAdjMatrix; convert rfl

/-- Entry formula for `strictInAdjMatrix G S`. -/
theorem strictInAdjMatrix_apply (G : Digraph V) [DecidableRel G.Adj] (S : Type*) [Zero S] [One S]
    (u v : V) : strictInAdjMatrix G S u v = if StrictInAdj G u v then 1 else 0 := by
  rw [strictInAdjMatrix_def, Matrix.of_apply]

/-- Ring-homomorphism compatibility of `biAdjMatrix`. -/
theorem map_biAdjMatrix {S T : Type*} [Semiring S] [Semiring T] (G : Digraph V) (f : S →+* T) :
    (biAdjMatrix G S).map f = biAdjMatrix G T := by
  ext; classical simp [biAdjMatrix, apply_ite f]

/-- Ring-homomorphism compatibility of `strictOutAdjMatrix`. -/
theorem map_strictOutAdjMatrix {S T : Type*} [Semiring S] [Semiring T] (G : Digraph V)
    (f : S →+* T) : (strictOutAdjMatrix G S).map f = strictOutAdjMatrix G T := by
  ext; classical simp [strictOutAdjMatrix, apply_ite f]

/-- Ring-homomorphism compatibility of `strictInAdjMatrix`. -/
theorem map_strictInAdjMatrix {S T : Type*} [Semiring S] [Semiring T] (G : Digraph V)
    (f : S →+* T) : (strictInAdjMatrix G S).map f = strictInAdjMatrix G T := by
  ext; classical simp [strictInAdjMatrix, apply_ite f]

/-- Decomposition $A_\alpha = \overleftrightarrow{A} + \alpha \overrightarrow{A} +
\bar{\alpha} \overleftarrow{A}$. -/
theorem hermitianAdjMatrix_eq_decomp (G : Digraph V) (α : ℂ) :
    hermitianAdjMatrix G α =
      biAdjMatrix G ℂ + α • strictOutAdjMatrix G ℂ + star α • strictInAdjMatrix G ℂ := by
  classical
  ext u v; by_cases huv : G.Adj u v <;> by_cases hvu : G.Adj v u <;>
    simp [hermitianAdjMatrix_apply, biAdjMatrix_apply, strictOutAdjMatrix_apply,
      strictInAdjMatrix_apply, biAdj_iff, strictOutAdj_iff, strictInAdj_iff, huv, hvu]

end AdjacencyMatrices

/-! ### 2. Non-Backtracking and Complex Non-Backtracking Matrices -/

section NonBacktrackingMatrix
variable {V : Type*}

private lemma dart_snd_eq_fst_and_symm_ne_iff {H : SimpleGraph V} (e f : H.Dart) :
    (e.snd = f.fst ∧ e.symm ≠ f) ↔ (e.snd = f.fst ∧ e.fst ≠ f.snd) := by
  refine and_congr_right fun hsnd ↦ not_congr ?_
  rw [SimpleGraph.Dart.ext_iff, Prod.ext_iff]; simp [hsnd]

/-- Standard non-backtracking (Hashimoto) matrix $B$ indexed by `H.Dart`. -/
noncomputable def nonBacktrackingMatrix (H : SimpleGraph V) (S : Type*) [Zero S] [One S] :
    Matrix H.Dart H.Dart S := by
  classical exact Matrix.of fun e f ↦ if e.snd = f.fst ∧ e.symm ≠ f then 1 else 0

lemma nonBacktrackingMatrix_def (H : SimpleGraph V) [DecidableEq V] (S : Type*) [Zero S] [One S] :
    nonBacktrackingMatrix H S =
      Matrix.of fun e f ↦ if e.snd = f.fst ∧ e.symm ≠ f then 1 else 0 := by
  ext; classical simp [nonBacktrackingMatrix]

/-- Entry formula for `nonBacktrackingMatrix H S`. -/
theorem nonBacktrackingMatrix_apply (H : SimpleGraph V) [DecidableEq V] (S : Type*) [Zero S]
    [One S] (e f : H.Dart) :
    nonBacktrackingMatrix H S e f = if e.snd = f.fst ∧ e.symm ≠ f then 1 else 0 := by
  rw [nonBacktrackingMatrix_def, Matrix.of_apply]

/-- Kronecker-delta vertex characterization
`(B)_{ef} = \delta_{t_e, i_f}(1 - \delta_{i_e, t_f})`. -/
theorem nonBacktrackingMatrix_apply_fst_snd (H : SimpleGraph V) [DecidableEq V] (S : Type*)
    [Zero S] [One S] (e f : H.Dart) :
    nonBacktrackingMatrix H S e f = if e.snd = f.fst ∧ e.fst ≠ f.snd then 1 else 0 := by
  rw [nonBacktrackingMatrix_apply]
  exact if_congr (dart_snd_eq_fst_and_symm_ne_iff e f) rfl rfl

/-- Dart-reversal symmetry `(B)_{e^{-1}, f^{-1}} = (B^\top)_{e, f}` of the non-backtracking
matrix. -/
theorem nonBacktrackingMatrix_symm_eq_transpose (H : SimpleGraph V) (S : Type*) [Zero S] [One S]
    (e f : H.Dart) :
    nonBacktrackingMatrix H S e.symm f.symm = (nonBacktrackingMatrix H S)ᵀ e f := by
  classical
  simp only [nonBacktrackingMatrix_apply_fst_snd, Matrix.transpose_apply]
  exact if_congr (and_congr eq_comm ne_comm) rfl rfl

/-- Ring-homomorphism compatibility of `nonBacktrackingMatrix`. -/
theorem map_nonBacktrackingMatrix {S T : Type*} [Semiring S] [Semiring T] (H : SimpleGraph V)
    (f : S →+* T) : (nonBacktrackingMatrix H S).map f = nonBacktrackingMatrix H T := by
  ext; classical simp [nonBacktrackingMatrix, apply_ite f]

end NonBacktrackingMatrix

section ComplexNonBacktrackingMatrix
variable {V : Type*}

/-- Complex edge-direction weight $\lambda_e \in \mathbb{C}$ taking value `1` on bidirectional
darts, `α` on strict outgoing darts, and `star α` on strict incoming darts. -/
noncomputable def dartWeight (G : Digraph V) (α : ℂ) (e : G.toSimpleGraphInclusive.Dart) : ℂ := by
  classical exact if BiAdj G e.fst e.snd then 1
    else if StrictOutAdj G e.fst e.snd then α
    else if StrictInAdj G e.fst e.snd then star α else 0

lemma dartWeight_def (G : Digraph V) [DecidableRel G.Adj] (α : ℂ)
    (e : G.toSimpleGraphInclusive.Dart) :
    dartWeight G α e = if BiAdj G e.fst e.snd then 1 else if StrictOutAdj G e.fst e.snd then α
      else if StrictInAdj G e.fst e.snd then star α else 0 := by
  unfold dartWeight; convert rfl

@[simp, grind =] theorem dartWeight_of_biAdj {G : Digraph V} (α : ℂ)
    {e : G.toSimpleGraphInclusive.Dart} (h : BiAdj G e.fst e.snd) : dartWeight G α e = 1 := by
  classical simp [dartWeight, h]

@[simp, grind =] theorem dartWeight_of_strictOutAdj {G : Digraph V} (α : ℂ)
    {e : G.toSimpleGraphInclusive.Dart} (h : StrictOutAdj G e.fst e.snd) :
    dartWeight G α e = α := by
  classical simp [dartWeight, h.not_biAdj, h]

@[simp, grind =] theorem dartWeight_of_strictInAdj {G : Digraph V} (α : ℂ)
    {e : G.toSimpleGraphInclusive.Dart} (h : StrictInAdj G e.fst e.snd) :
    dartWeight G α e = star α := by
  classical simp [dartWeight, h.not_biAdj, h.not_strictOutAdj, h]

@[simp, grind =] theorem dartWeight_symm (G : Digraph V) (α : ℂ)
    (e : G.toSimpleGraphInclusive.Dart) : dartWeight G α e.symm = star (dartWeight G α e) := by
  rcases dart_trichotomy G e with h | h | h
  · have h' : StrictInAdj G e.symm.fst e.symm.snd := strictInAdj_iff_strictOutAdj.mpr h
    rw [dartWeight_of_strictInAdj α h', dartWeight_of_strictOutAdj α h]
  · have h' : StrictOutAdj G e.symm.fst e.symm.snd := strictInAdj_iff_strictOutAdj.mp h
    rw [dartWeight_of_strictOutAdj α h', dartWeight_of_strictInAdj α h, star_star]
  · have h' : BiAdj G e.symm.fst e.symm.snd := h.symm
    rw [dartWeight_of_biAdj α h', dartWeight_of_biAdj α h, star_one]

/-- Connection `hermitianAdjMatrix G α e.fst e.snd = dartWeight G α e` along any dart `e`. -/
theorem hermitianAdjMatrix_dart_eq_dartWeight (G : Digraph V) (α : ℂ)
    (e : G.toSimpleGraphInclusive.Dart) :
    hermitianAdjMatrix G α e.fst e.snd = dartWeight G α e := by
  rcases dart_trichotomy G e with h | h | h <;> simp [h]

private lemma star_eq_inv_and_ne_zero_of_norm_eq_one {α : ℂ} (hα : ‖α‖ = 1) :
    star α = α⁻¹ ∧ α ≠ 0 := by
  have hm : α * star α = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hα]; norm_num
  exact ⟨(inv_eq_of_mul_eq_one_right hm).symm, fun h0 ↦ by simp [h0] at hα⟩

private lemma zpow_eq_pow_zmod_val {α : ℂ} {R : ℕ} [NeZero R] (hα : α ≠ 0) (hR : α ^ R = 1)
    (z : ℤ) : α ^ z = α ^ (z : ZMod R).val := by
  have hdvd : (R : ℤ) ∣ z - ((z : ZMod R).val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
  obtain ⟨q, hq⟩ := hdvd; have hz : z = ((z : ZMod R).val : ℤ) + (R : ℤ) * q := by linarith
  conv_lhs => rw [hz]
  rw [zpow_add₀ hα, zpow_natCast, zpow_mul, zpow_natCast, hR, one_zpow, mul_one]

/-- When `‖α‖ = 1`, the dart weight equals `α ^ dartRotation G e`. -/
theorem dartWeight_eq_zpow_dartRotation (G : Digraph V) {α : ℂ} (hα : ‖α‖ = 1)
    (e : G.toSimpleGraphInclusive.Dart) : dartWeight G α e = α ^ dartRotation G e := by
  obtain ⟨hstar, _⟩ := star_eq_inv_and_ne_zero_of_norm_eq_one hα; rw [dartRotation_def]
  rcases dart_trichotomy G e with h | h | h
  · rw [dartWeight_of_strictOutAdj α h, stepRotation_of_strictOutAdj h, zpow_one]
  · rw [dartWeight_of_strictInAdj α h, stepRotation_of_strictInAdj h, zpow_neg_one, hstar]
  · rw [dartWeight_of_biAdj α h, stepRotation_of_biAdj h, zpow_zero]

/-- Unit-modulus pairing identity `dartWeight G α e * dartWeight G α e.symm = 1`. -/
theorem dartWeight_mul_symm (G : Digraph V) {α : ℂ} (hα : ‖α‖ = 1)
    (e : G.toSimpleGraphInclusive.Dart) : dartWeight G α e * dartWeight G α e.symm = 1 := by
  obtain ⟨_, hne⟩ := star_eq_inv_and_ne_zero_of_norm_eq_one hα
  rw [dartWeight_eq_zpow_dartRotation G hα e, dartWeight_eq_zpow_dartRotation G hα e.symm,
    dartRotation_symm, ← zpow_add₀ hne, add_neg_cancel, zpow_zero]

/-- Modular exponent form `dartWeight G α e = α ^ (dartRotation G e : ZMod R).val` when `‖α‖ = 1`
and `α ^ R = 1`. -/
theorem dartWeight_eq_pow_zmod_val (G : Digraph V) (R : ℕ) [NeZero R] {α : ℂ} (hα : ‖α‖ = 1)
    (hR : α ^ R = 1) (e : G.toSimpleGraphInclusive.Dart) :
    dartWeight G α e = α ^ (dartRotation G e : ZMod R).val := by
  obtain ⟨_, hne⟩ := star_eq_inv_and_ne_zero_of_norm_eq_one hα
  rw [dartWeight_eq_zpow_dartRotation G hα e, zpow_eq_pow_zmod_val hne hR]

/-- Product of dart weights along a mixed walk `W` equals `α ^ walkIntRotation G W`. -/
theorem prod_dartWeight_darts_eq_zpow (G : Digraph V) {α : ℂ} (hα : ‖α‖ = 1) {u v : V}
    (W : G.toSimpleGraphInclusive.Walk u v) :
    (W.darts.map (dartWeight G α)).prod = α ^ walkIntRotation G W := by
  obtain ⟨_, hne⟩ := star_eq_inv_and_ne_zero_of_norm_eq_one hα
  induction W with
  | nil => simp
  | cons _ _ ih =>
    simp [ih, dartWeight_eq_zpow_dartRotation G hα, dartRotation_def, zpow_add₀ hne]

/-- Product of dart weights along `W` equals `α ^ (walkRotation G R W).val` when `‖α‖ = 1` and
`α ^ R = 1`. -/
theorem prod_dartWeight_darts_eq_pow_walkRotation (G : Digraph V) (R : ℕ) [NeZero R] {α : ℂ}
    (hα : ‖α‖ = 1) (hR : α ^ R = 1) {u v : V} (W : G.toSimpleGraphInclusive.Walk u v) :
    (W.darts.map (dartWeight G α)).prod = α ^ (walkRotation G R W).val := by
  obtain ⟨_, hne⟩ := star_eq_inv_and_ne_zero_of_norm_eq_one hα
  rw [prod_dartWeight_darts_eq_zpow G hα W, walkRotation_def, zpow_eq_pow_zmod_val hne hR]

/-- Modular exponent shift `α ^ (r + s).val = α ^ r.val * α ^ s.val` when `α ^ R = 1`. -/
theorem pow_zmod_val_add {R : ℕ} [NeZero R] {α : ℂ} (hR : α ^ R = 1) (r s : ZMod R) :
    α ^ (r + s).val = α ^ r.val * α ^ s.val := by
  rw [ZMod.val_add]
  have hmod : (r.val + s.val) % R + R * ((r.val + s.val) / R) = r.val + s.val :=
    Nat.mod_add_div _ _
  calc α ^ ((r.val + s.val) % R)
      = α ^ ((r.val + s.val) % R) * (α ^ R) ^ ((r.val + s.val) / R) := by rw [hR, one_pow, mul_one]
    _ = α ^ ((r.val + s.val) % R + R * ((r.val + s.val) / R)) := by rw [← pow_mul, ← pow_add]
    _ = α ^ r.val * α ^ s.val := by rw [hmod, pow_add]

/-- Modular exponent shift `α ^ (r + 1).val = α * α ^ r.val` when `‖α‖ = 1` and `α ^ R = 1`. -/
theorem pow_zmod_val_add_one {R : ℕ} [NeZero R] {α : ℂ} (hα : ‖α‖ = 1) (hR : α ^ R = 1)
    (r : ZMod R) : α ^ (r + 1).val = α * α ^ r.val := by
  obtain ⟨_, hne⟩ := star_eq_inv_and_ne_zero_of_norm_eq_one hα
  have h1 : α ^ (1 : ZMod R).val = α := by
    have hz := zpow_eq_pow_zmod_val hne hR 1
    simpa using hz.symm
  rw [pow_zmod_val_add hR, h1, mul_comm]

/-- Modular exponent shift `α ^ (r - 1).val = star α * α ^ r.val` when `‖α‖ = 1` and `α ^ R = 1`. -/
theorem pow_zmod_val_sub_one {R : ℕ} [NeZero R] {α : ℂ} (hα : ‖α‖ = 1) (hR : α ^ R = 1)
    (r : ZMod R) : α ^ (r - 1).val = star α * α ^ r.val := by
  obtain ⟨hstar, hne⟩ := star_eq_inv_and_ne_zero_of_norm_eq_one hα
  have hm1 : α ^ (-1 : ZMod R).val = star α := by
    have hz := zpow_eq_pow_zmod_val hne hR (-1)
    rw [zpow_neg_one, ← hstar] at hz; simpa using hz.symm
  rw [sub_eq_add_neg, pow_zmod_val_add hR, hm1, mul_comm]

/-- Diagonal dart-weight matrix $\Lambda = \mathrm{diag}(\lambda_e)$. -/
noncomputable def dartWeightMatrix (G : Digraph V) (α : ℂ) :
    Matrix G.toSimpleGraphInclusive.Dart G.toSimpleGraphInclusive.Dart ℂ := by
  classical exact Matrix.diagonal (dartWeight G α)

lemma dartWeightMatrix_def (G : Digraph V) [DecidableEq V] (α : ℂ) :
    dartWeightMatrix G α = Matrix.diagonal (dartWeight G α) := by
  ext; classical simp [dartWeightMatrix, Matrix.diagonal]

/-- Entry formula for `dartWeightMatrix G α`. -/
theorem dartWeightMatrix_apply (G : Digraph V) [DecidableEq V] (α : ℂ)
    (e f : G.toSimpleGraphInclusive.Dart) :
    dartWeightMatrix G α e f = if e = f then dartWeight G α e else 0 := by
  rw [dartWeightMatrix_def, Matrix.diagonal_apply]

@[simp, grind =] theorem dartWeightMatrix_apply_self (G : Digraph V) (α : ℂ)
    (e : G.toSimpleGraphInclusive.Dart) : dartWeightMatrix G α e e = dartWeight G α e := by
  classical simp [dartWeightMatrix]

/-- Complex non-backtracking matrix $B_\alpha = B \Lambda$. -/
noncomputable def complexNonBacktrackingMatrix (G : Digraph V) (α : ℂ) :
    Matrix G.toSimpleGraphInclusive.Dart G.toSimpleGraphInclusive.Dart ℂ :=
  Matrix.of fun e f ↦ nonBacktrackingMatrix G.toSimpleGraphInclusive ℂ e f * dartWeight G α f

lemma complexNonBacktrackingMatrix_def (G : Digraph V) (α : ℂ) :
    complexNonBacktrackingMatrix G α = Matrix.of fun e f ↦
      nonBacktrackingMatrix G.toSimpleGraphInclusive ℂ e f * dartWeight G α f := by rfl

@[simp, grind =] theorem complexNonBacktrackingMatrix_apply (G : Digraph V) (α : ℂ)
    (e f : G.toSimpleGraphInclusive.Dart) : complexNonBacktrackingMatrix G α e f =
      nonBacktrackingMatrix G.toSimpleGraphInclusive ℂ e f * dartWeight G α f := by rfl

/-- Factorization $B_\alpha = B \Lambda$ as a matrix product. -/
theorem complexNonBacktrackingMatrix_eq_mul (G : Digraph V)
    [Fintype G.toSimpleGraphInclusive.Dart] (α : ℂ) :
    complexNonBacktrackingMatrix G α =
      nonBacktrackingMatrix G.toSimpleGraphInclusive ℂ * dartWeightMatrix G α := by
  classical
  ext e f; rw [complexNonBacktrackingMatrix_apply, Matrix.mul_apply,
    Finset.sum_eq_single f (fun d _ hdf ↦ by simp [dartWeightMatrix_apply, hdf])
      (fun hf ↦ (hf (mem_univ f)).elim), dartWeightMatrix_apply_self]

/-- Bidirectional non-backtracking matrix $\overleftrightarrow{B}$ over `S`. -/
noncomputable def biNonBacktrackingMatrix (G : Digraph V) (S : Type*) [Zero S] [One S] :
    Matrix G.toSimpleGraphInclusive.Dart G.toSimpleGraphInclusive.Dart S := by
  classical exact Matrix.of fun e f ↦
    if BiAdj G f.fst f.snd then nonBacktrackingMatrix G.toSimpleGraphInclusive S e f else 0

lemma biNonBacktrackingMatrix_def (G : Digraph V) [DecidableRel G.Adj] (S : Type*) [Zero S]
    [One S] : biNonBacktrackingMatrix G S = Matrix.of fun e f ↦
      if BiAdj G f.fst f.snd then nonBacktrackingMatrix G.toSimpleGraphInclusive S e f else 0 := by
  ext; classical simp [biNonBacktrackingMatrix]

/-- Entry formula for `biNonBacktrackingMatrix G S`. -/
theorem biNonBacktrackingMatrix_apply (G : Digraph V) [DecidableRel G.Adj] (S : Type*) [Zero S]
    [One S] (e f : G.toSimpleGraphInclusive.Dart) : biNonBacktrackingMatrix G S e f =
      if BiAdj G f.fst f.snd then nonBacktrackingMatrix G.toSimpleGraphInclusive S e f else 0 := by
  rw [biNonBacktrackingMatrix_def, Matrix.of_apply]

/-- Strict outgoing non-backtracking matrix $\overrightarrow{B}$ over `S`. -/
noncomputable def strictOutNonBacktrackingMatrix (G : Digraph V) (S : Type*) [Zero S] [One S] :
    Matrix G.toSimpleGraphInclusive.Dart G.toSimpleGraphInclusive.Dart S := by
  classical exact Matrix.of fun e f ↦
    if StrictOutAdj G f.fst f.snd then nonBacktrackingMatrix G.toSimpleGraphInclusive S e f else 0

lemma strictOutNonBacktrackingMatrix_def (G : Digraph V) [DecidableRel G.Adj] (S : Type*) [Zero S]
    [One S] : strictOutNonBacktrackingMatrix G S = Matrix.of fun e f ↦
      if StrictOutAdj G f.fst f.snd then
        nonBacktrackingMatrix G.toSimpleGraphInclusive S e f else 0 := by
  ext; classical simp [strictOutNonBacktrackingMatrix]

/-- Entry formula for `strictOutNonBacktrackingMatrix G S`. -/
theorem strictOutNonBacktrackingMatrix_apply (G : Digraph V) [DecidableRel G.Adj] (S : Type*)
    [Zero S] [One S] (e f : G.toSimpleGraphInclusive.Dart) :
    strictOutNonBacktrackingMatrix G S e f = if StrictOutAdj G f.fst f.snd then
      nonBacktrackingMatrix G.toSimpleGraphInclusive S e f else 0 := by
  rw [strictOutNonBacktrackingMatrix_def, Matrix.of_apply]

/-- Strict incoming non-backtracking matrix $\overleftarrow{B}$ over `S`. -/
noncomputable def strictInNonBacktrackingMatrix (G : Digraph V) (S : Type*) [Zero S] [One S] :
    Matrix G.toSimpleGraphInclusive.Dart G.toSimpleGraphInclusive.Dart S := by
  classical exact Matrix.of fun e f ↦
    if StrictInAdj G f.fst f.snd then nonBacktrackingMatrix G.toSimpleGraphInclusive S e f else 0

lemma strictInNonBacktrackingMatrix_def (G : Digraph V) [DecidableRel G.Adj] (S : Type*) [Zero S]
    [One S] : strictInNonBacktrackingMatrix G S = Matrix.of fun e f ↦
      if StrictInAdj G f.fst f.snd then
        nonBacktrackingMatrix G.toSimpleGraphInclusive S e f else 0 := by
  unfold strictInNonBacktrackingMatrix; convert rfl

/-- Entry formula for `strictInNonBacktrackingMatrix G S`. -/
theorem strictInNonBacktrackingMatrix_apply (G : Digraph V) [DecidableRel G.Adj] (S : Type*)
    [Zero S] [One S] (e f : G.toSimpleGraphInclusive.Dart) :
    strictInNonBacktrackingMatrix G S e f = if StrictInAdj G f.fst f.snd then
      nonBacktrackingMatrix G.toSimpleGraphInclusive S e f else 0 := by
  rw [strictInNonBacktrackingMatrix_def, Matrix.of_apply]

/-- Ring-homomorphism compatibility of `biNonBacktrackingMatrix`. -/
theorem map_biNonBacktrackingMatrix {S T : Type*} [Semiring S] [Semiring T] (G : Digraph V)
    (φ : S →+* T) : (biNonBacktrackingMatrix G S).map φ = biNonBacktrackingMatrix G T := by
  classical ext; simp [biNonBacktrackingMatrix_apply, apply_ite φ,
    ← map_nonBacktrackingMatrix G.toSimpleGraphInclusive φ]

/-- Ring-homomorphism compatibility of `strictOutNonBacktrackingMatrix`. -/
theorem map_strictOutNonBacktrackingMatrix {S T : Type*} [Semiring S] [Semiring T] (G : Digraph V)
    (φ : S →+* T) :
    (strictOutNonBacktrackingMatrix G S).map φ = strictOutNonBacktrackingMatrix G T := by
  classical ext; simp [strictOutNonBacktrackingMatrix_apply, apply_ite φ,
    ← map_nonBacktrackingMatrix G.toSimpleGraphInclusive φ]

/-- Ring-homomorphism compatibility of `strictInNonBacktrackingMatrix`. -/
theorem map_strictInNonBacktrackingMatrix {S T : Type*} [Semiring S] [Semiring T] (G : Digraph V)
    (φ : S →+* T) :
    (strictInNonBacktrackingMatrix G S).map φ = strictInNonBacktrackingMatrix G T := by
  classical ext; simp [strictInNonBacktrackingMatrix_apply, apply_ite φ,
    ← map_nonBacktrackingMatrix G.toSimpleGraphInclusive φ]

/-- Decomposition $B_\alpha = \overleftrightarrow{B} + \alpha \overrightarrow{B} +
\bar{\alpha} \overleftarrow{B}$. -/
theorem complexNonBacktrackingMatrix_eq_decomp (G : Digraph V) (α : ℂ) :
    complexNonBacktrackingMatrix G α =
      biNonBacktrackingMatrix G ℂ + α • strictOutNonBacktrackingMatrix G ℂ +
        star α • strictInNonBacktrackingMatrix G ℂ := by
  classical
  ext e f
  simp only [complexNonBacktrackingMatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    biNonBacktrackingMatrix_apply, strictOutNonBacktrackingMatrix_apply,
    strictInNonBacktrackingMatrix_apply]
  rcases dart_trichotomy G f with hout | hin | hbi
  · simp [hout, hout.not_biAdj, hout.not_strictInAdj, mul_comm]
  · simp [hin, hin.not_biAdj, hin.not_strictOutAdj, mul_comm]
  · simp [hbi, hbi.not_strictOutAdj, hbi.not_strictInAdj]

end ComplexNonBacktrackingMatrix

/-! ### 3. Edge-to-Vertex In-Vectors and Out-Vectors -/

section InOutVectors
variable {V : Type*} [Fintype V] (G : Digraph V)

private lemma sum_mixedNeighborFinset_eq_sum_filter [DecidableRel G.toSimpleGraphInclusive.Adj]
    (u : V) (φ : V → ℂ) (h0 : ∀ v, ¬ G.toSimpleGraphInclusive.Adj u v → φ v = 0) :
    (∑ v ∈ mixedNeighborFinset G u, φ v) =
      ∑ v ∈ univ.filter (G.toSimpleGraphInclusive.Adj u), φ v := by
  have h1 : (∑ v ∈ mixedNeighborFinset G u, φ v) = ∑ v : V, φ v :=
    Finset.sum_subset (subset_univ _) fun v _ hv ↦ h0 v fun hadj ↦ hv <| by
      rw [mem_mixedNeighborFinset]
      rcases ((toSimpleGraphInclusive_adj_iff_trichotomy G u v).mp hadj).2 with h | h | h
      exacts [.inr (.inr h), .inr (.inl h), .inl h]
  have h2 : (∑ v ∈ univ.filter (G.toSimpleGraphInclusive.Adj u), φ v) = ∑ v : V, φ v :=
    Finset.sum_subset (subset_univ _) fun v _ hv ↦
      h0 v fun hadj ↦ hv (mem_filter.mpr ⟨mem_univ v, hadj⟩)
  exact h1.trans h2.symm

/-- Vertex in-vector $g_\alpha^{\mathrm{in}} \in \mathbb{C}^V$ summing incoming dart entries
$g_{\overrightarrow{vu}}$ over `v ∈ mixedNeighborFinset G u`. -/
noncomputable def inVector (g : G.toSimpleGraphInclusive.Dart → ℂ) (u : V) : ℂ := by
  classical exact ∑ v ∈ mixedNeighborFinset G u,
    if h : G.toSimpleGraphInclusive.Adj v u then g ⟨(v, u), h⟩ else 0

lemma inVector_def [DecidableRel G.toSimpleGraphInclusive.Adj]
    (g : G.toSimpleGraphInclusive.Dart → ℂ) (u : V) :
    inVector G g u = ∑ v ∈ mixedNeighborFinset G u,
      if h : G.toSimpleGraphInclusive.Adj v u then g ⟨(v, u), h⟩ else 0 := by
  unfold inVector; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl

/-- Dart-sum representation `(inVector G g) u = ∑_{e : e.snd = u} g e`. -/
theorem inVector_eq_sum_darts [DecidableEq V] [DecidableRel G.toSimpleGraphInclusive.Adj]
    (g : G.toSimpleGraphInclusive.Dart → ℂ) (u : V) :
    inVector G g u =
      ∑ e ∈ univ.filter (fun e : G.toSimpleGraphInclusive.Dart ↦ e.snd = u), g e := by
  rw [inVector_def, sum_mixedNeighborFinset_eq_sum_filter G u _
    (fun v hna ↦ by split_ifs with h; exacts [(hna h.symm).elim, rfl])]
  exact Finset.sum_bij (fun v hv ↦ ⟨(v, u), (mem_filter.mp hv).2.symm⟩) (fun _ _ ↦ by simp)
    (fun _ _ _ _ h ↦ congrArg (fun d : G.toSimpleGraphInclusive.Dart ↦ d.fst) h)
    (fun e he ↦ ⟨e.fst, mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp he).2 ▸ e.adj).symm⟩,
      by ext <;> simp [(mem_filter.mp he).2]⟩)
    (fun v hv ↦ by split_ifs with h; exacts [rfl, (h (mem_filter.mp hv).2.symm).elim])

@[simp] theorem inVector_zero : inVector G 0 = 0 := by
  classical ext u; simp [inVector_eq_sum_darts]

@[simp] theorem inVector_add (g₁ g₂ : G.toSimpleGraphInclusive.Dart → ℂ) :
    inVector G (g₁ + g₂) = inVector G g₁ + inVector G g₂ := by
  classical ext u; simp [inVector_eq_sum_darts, Finset.sum_add_distrib]

@[simp] theorem inVector_smul (c : ℂ) (g : G.toSimpleGraphInclusive.Dart → ℂ) :
    inVector G (c • g) = c • inVector G g := by
  classical ext u; simp [inVector_eq_sum_darts, Finset.mul_sum]

/-- `inVector G` bundled as a `ℂ`-linear map `(Dart → ℂ) →ₗ[ℂ] (V → ℂ)`. -/
noncomputable def inVectorLinearMap :
    (G.toSimpleGraphInclusive.Dart → ℂ) →ₗ[ℂ] (V → ℂ) where
  toFun := inVector G
  map_add' := inVector_add G
  map_smul' := inVector_smul G

@[simp] theorem inVectorLinearMap_apply (g : G.toSimpleGraphInclusive.Dart → ℂ) :
    inVectorLinearMap G g = inVector G g := by rfl

/-- Vertex out-vector $g_\alpha^{\mathrm{out}} \in \mathbb{C}^V$ combining outgoing dart entries
with weights `1`, `α`, and `star α` across bidirectional, strict-out, and strict-in neighbors. -/
noncomputable def outVector (α : ℂ) (g : G.toSimpleGraphInclusive.Dart → ℂ) (u : V) : ℂ := by
  classical exact
    ((∑ v ∈ biNeighborFinset G u,
        if h : G.toSimpleGraphInclusive.Adj u v then g ⟨(u, v), h⟩ else 0) +
      α * (∑ v ∈ strictOutNeighborFinset G u,
        if h : G.toSimpleGraphInclusive.Adj u v then g ⟨(u, v), h⟩ else 0) +
      star α * (∑ v ∈ strictInNeighborFinset G u,
        if h : G.toSimpleGraphInclusive.Adj u v then g ⟨(u, v), h⟩ else 0))

lemma outVector_def [DecidableRel G.toSimpleGraphInclusive.Adj] (α : ℂ)
    (g : G.toSimpleGraphInclusive.Dart → ℂ) (u : V) :
    outVector G α g u =
      (∑ v ∈ biNeighborFinset G u,
        if h : G.toSimpleGraphInclusive.Adj u v then g ⟨(u, v), h⟩ else 0) +
      α * (∑ v ∈ strictOutNeighborFinset G u,
        if h : G.toSimpleGraphInclusive.Adj u v then g ⟨(u, v), h⟩ else 0) +
      star α * (∑ v ∈ strictInNeighborFinset G u,
        if h : G.toSimpleGraphInclusive.Adj u v then g ⟨(u, v), h⟩ else 0) := by
  unfold outVector
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ (congrArg (α * ·) ?_)) (congrArg (star α * ·) ?_)
    <;> exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl

/-- Dart-sum representation `(outVector G α g) u = ∑_{e : e.fst = u} dartWeight G α e * g e`. -/
theorem outVector_eq_sum_darts [DecidableEq V] [DecidableRel G.toSimpleGraphInclusive.Adj] (α : ℂ)
    (g : G.toSimpleGraphInclusive.Dart → ℂ) (u : V) :
    outVector G α g u =
      ∑ e ∈ univ.filter (fun e : G.toSimpleGraphInclusive.Dart ↦ e.fst = u),
        dartWeight G α e * g e := by
  rw [outVector_def]
  let f : V → ℂ := fun v ↦ if h : G.toSimpleGraphInclusive.Adj u v then
    dartWeight G α ⟨(u, v), h⟩ * g ⟨(u, v), h⟩ else 0
  have hw : ∀ (s : Finset V) (c : ℂ),
      (∀ v ∈ s, ∀ h : G.toSimpleGraphInclusive.Adj u v, dartWeight G α ⟨(u, v), h⟩ = c) →
      c * (∑ v ∈ s, if h : G.toSimpleGraphInclusive.Adj u v then g ⟨(u, v), h⟩ else 0) =
        ∑ v ∈ s, f v := fun s c hc ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v hv ↦ ?_
    dsimp only [f]; split_ifs with h; exacts [by rw [hc v hv h], mul_zero c]
  have hbi := (one_mul _).symm.trans (hw (biNeighborFinset G u) 1 fun v hv h ↦
    dartWeight_of_biAdj α (e := ⟨(u, v), h⟩) (mem_biNeighborFinset.mp hv))
  have hout := hw (strictOutNeighborFinset G u) α fun v hv h ↦
    dartWeight_of_strictOutAdj α (e := ⟨(u, v), h⟩) (mem_strictOutNeighborFinset.mp hv)
  have hin := hw (strictInNeighborFinset G u) (star α) fun v hv h ↦
    dartWeight_of_strictInAdj α (e := ⟨(u, v), h⟩) (mem_strictInNeighborFinset.mp hv)
  have hdisj := Finset.disjoint_union_left.mpr
    ⟨disjoint_biNeighborFinset_strictOutNeighborFinset G u,
      disjoint_strictInNeighborFinset_strictOutNeighborFinset G u⟩
  have hcomb : (biNeighborFinset G u).sum f + (strictOutNeighborFinset G u).sum f +
      (strictInNeighborFinset G u).sum f = (mixedNeighborFinset G u).sum f := by
    rw [mixedNeighborFinset_def, Finset.sum_union hdisj,
      Finset.sum_union (disjoint_biNeighborFinset_strictInNeighborFinset G u)]; ring
  rw [hbi, hout, hin, hcomb, sum_mixedNeighborFinset_eq_sum_filter G u f
    (fun _ _ ↦ by dsimp only [f]; split_ifs; rfl)]
  exact Finset.sum_bij (fun v hv ↦ ⟨(u, v), (mem_filter.mp hv).2⟩) (fun _ _ ↦ by simp)
    (fun _ _ _ _ h ↦ congrArg (fun d : G.toSimpleGraphInclusive.Dart ↦ d.snd) h)
    (fun e he ↦ ⟨e.snd, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2 ▸ e.adj⟩,
      by ext <;> simp [(mem_filter.mp he).2]⟩)
    (fun v hv ↦ by dsimp only [f]; split_ifs with h; exacts [rfl, (h (mem_filter.mp hv).2).elim])

@[simp] theorem outVector_zero (α : ℂ) : outVector G α 0 = 0 := by
  classical ext u; simp [outVector_eq_sum_darts]

@[simp] theorem outVector_add (α : ℂ) (g₁ g₂ : G.toSimpleGraphInclusive.Dart → ℂ) :
    outVector G α (g₁ + g₂) = outVector G α g₁ + outVector G α g₂ := by
  classical ext u; simp [outVector_eq_sum_darts, mul_add, Finset.sum_add_distrib]

@[simp] theorem outVector_smul (α c : ℂ) (g : G.toSimpleGraphInclusive.Dart → ℂ) :
    outVector G α (c • g) = c • outVector G α g := by
  classical ext u; simp [outVector_eq_sum_darts, mul_left_comm, Finset.mul_sum]

/-- `outVector G α` bundled as a `ℂ`-linear map `(Dart → ℂ) →ₗ[ℂ] (V → ℂ)`. -/
noncomputable def outVectorLinearMap (α : ℂ) :
    (G.toSimpleGraphInclusive.Dart → ℂ) →ₗ[ℂ] (V → ℂ) where
  toFun := outVector G α
  map_add' := outVector_add G α
  map_smul' := outVector_smul G α

@[simp] theorem outVectorLinearMap_apply (α : ℂ) (g : G.toSimpleGraphInclusive.Dart → ℂ) :
    outVectorLinearMap G α g = outVector G α g := by rfl

end InOutVectors

end Papers.arxiv_2507_12503
