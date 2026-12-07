module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Lorenz, Marc Christian Zimmermann,
   "Diameter and Girth of Representation Graphs of Quadratic Forms", arXiv:2503.01721v1,
   https://arxiv.org/abs/2503.01721. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import PaperLib.GroupTheory.Geometric.CayleyComponents
public import PaperLib.LinearAlgebra.QuadraticForm.Round
public import TauCeti.LinearAlgebra.QuadraticForm.Hyperbolic
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Representation

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Foundations of Representation Graphs of Quadratic Forms

This module establishes the characteristic-free quadratic-form and Cayley-graph foundations for
Nico Lorenz and Marc Christian Zimmermann, *Diameter and Girth of Representation Graphs of Quadratic
Forms* (`arXiv:2503.01721v1`, Section 2):

1. **Binary forms, hyperbolic planes, and algebraic non-degeneracy**:
   the binary quadratic form `[a, b]` (`binaryQuadForm`), the characteristic-free hyperbolic plane
   `ℍ = [0, 0]` (`hyperbolicPlane₂`) together with its isometries to `QuadraticForm.dualProd` and
   (when `2` is invertible) `TauCeti.hyperbolicPlane`, and algebraic non-degeneracy
   `IsNondegeneratePolar` (`rad(b_q) = {0}`), including its equivalence with `q.Nondegenerate` in
   characteristic not `2`.
2. **Characteristic-free orthogonal splitting and Witt transitivity**:
   orthogonal complement decomposition `isCompl_orthogonal_of_nondegeneratePolar_restrict` and
   `isometryEquivProdOrthogonal`, hyperbolic-pair construction around any nonzero isotropic vector
   (`exists_hyperbolicPair`), and Corollary 2.4 (`exists_orthogonalGroup_apply_eq`: transitivity of
   `TauCeti.QuadraticMap.orthogonalGroup q` on `{v ≠ 0 | q v = a}`) in arbitrary characteristic.
3. **Value sets, represented sets, similarity factors, and representation graphs**:
   `valueSet` (`V_{q, a}`), `unitRepSet` (`D(q)`), `nonzeroRepSet` (`D̃(q)`), roundness and
   similarity factors on the canonical `QuadraticMap.similarityFactorGroup` and
   `QuadraticMap.IsRound` carriers, the representation graph `repGraph q a`
   (`SimpleGraph.addCayley (valueSet q a)`), connected-component index formula (Lemma 2.6),
   isometry invariance (`repGraphIsoOfIsometryEquiv`), affine isometry group actions
   (`affineIsoRepGraph`), and similarity-factor graph isomorphisms
   (`nonempty_repGraphIso_of_similarity`).

## Main declarations

* `binaryQuadForm`, `hyperbolicPlane₂`, `isometryEquivHyperbolicPlane₂DualProd`,
  `equivalent_hyperbolicPlane₂_dualProd`, `equivalent_hyperbolicPlane₂_tauCeti`: binary forms
  `[a, b]` and the hyperbolic plane `ℍ = [0, 0]`.
* `IsNondegeneratePolar`, `isNondegeneratePolar_iff_nondegenerate`,
  `isCompl_orthogonal_of_nondegeneratePolar_restrict`, `isometryEquivProdOrthogonal`,
  `exists_hyperbolicPair`, `exists_orthogonalGroup_apply_eq`: non-degeneracy `rad(b_q) = {0}`,
  orthogonal splitting, and Witt transitivity across all characteristics.
* `valueSet`, `unitRepSet`, `nonzeroRepSet`, `mem_similarityFactorGroup_hyperbolicPlane₂`,
  `isRound_hyperbolicPlane₂`: value sets, represented sets, and hyperbolic-plane roundness on
  canonical `QuadraticMap.similarityFactorGroup` / `QuadraticMap.IsRound`.
* `repGraph`, `natCard_connectedComponent_repGraph`, `connected_repGraph_iff_closure_eq_top`,
  `repGraphIsoOfIsometryEquiv`, `affineIsoRepGraph`, `nonempty_repGraphIso_of_similarity`:
  representation graphs, connected-component count, and isometry/similarity automorphisms.

## Source correspondence

Corresponds to `main.tex` (Section 2, `arXiv:2503.01721v1`):
* Section 2.1 (Theorem 2.1 setup, Corollary 2.4):
  `binaryQuadForm`, `hyperbolicPlane₂`, `IsNondegeneratePolar`,
  `exists_orthogonalGroup_apply_eq`, `unitRepSet`, `nonzeroRepSet`,
  `mem_similarityFactorGroup_hyperbolicPlane₂`, `isRound_hyperbolicPlane₂`.
* Section 2.2 (Definition 2.5, Lemma 2.6, affine and similarity isomorphisms):
  `repGraph`, `natCard_connectedComponent_repGraph`, `connected_repGraph_iff_closure_eq_top`,
  `repGraphIsoOfIsometryEquiv`, `affineIsoRepGraph`, `nonempty_repGraphIso_of_similarity`.

## Formalization Notes

None.
-/

public section

open QuadraticMap QuadraticForm SimpleGraph

namespace Papers.arxiv_2503_01721

/-! ### 1. Binary Quadratic Forms, Hyperbolic Planes, and Algebraic Non-Degeneracy -/

section BinaryAndHyperbolic

variable {F : Type*} [Field F]

/-- The binary quadratic form `[a, b]` on `Fin 2 → F` given by
`(x, y) ↦ a * x ^ 2 + x * y + b * y ^ 2`. -/
@[expose, nolint defsWithUnderscore]
def binaryQuadForm (a b : F) : QuadraticForm F (Fin 2 → F) :=
  weightedSumSquares F ![a, b] +
    QuadraticMap.linMulLin (LinearMap.proj (0 : Fin 2)) (LinearMap.proj (1 : Fin 2))

/-- Definitional unfolding of `binaryQuadForm`. -/
lemma binaryQuadForm_def (a b : F) :
    binaryQuadForm a b =
      weightedSumSquares F ![a, b] +
        QuadraticMap.linMulLin (LinearMap.proj (0 : Fin 2)) (LinearMap.proj (1 : Fin 2)) := rfl

@[simp, grind =]
theorem binaryQuadForm_apply (a b : F) (x : Fin 2 → F) :
    binaryQuadForm a b x = a * x 0 ^ 2 + x 0 * x 1 + b * x 1 ^ 2 := by
  simp only [binaryQuadForm_def, add_apply, weightedSumSquares_apply,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
    QuadraticMap.linMulLin_apply, LinearMap.proj_apply]
  ring

@[simp, grind =]
theorem polar_binaryQuadForm (a b : F) (x y : Fin 2 → F) :
    QuadraticMap.polar (binaryQuadForm a b) x y =
      2 * a * x 0 * y 0 + (x 0 * y 1 + x 1 * y 0) + 2 * b * x 1 * y 1 := by
  simp only [QuadraticMap.polar, binaryQuadForm_apply, Pi.add_apply]
  ring

end BinaryAndHyperbolic

/-- The hyperbolic plane `ℍ = [0, 0]` on `Fin 2 → F`, given by `(x, y) ↦ x * y` in all
characteristics. -/
@[expose, nolint defsWithUnderscore]
def hyperbolicPlane₂ (F : Type*) [Field F] : QuadraticForm F (Fin 2 → F) :=
  binaryQuadForm 0 0

/-- Definitional unfolding of `hyperbolicPlane₂`. -/
lemma hyperbolicPlane₂_def (F : Type*) [Field F] :
    hyperbolicPlane₂ F = binaryQuadForm 0 0 := rfl

section HyperbolicApplied

variable {F : Type*} [Field F]

@[simp, grind =]
theorem hyperbolicPlane₂_apply (x : Fin 2 → F) :
    hyperbolicPlane₂ F x = x 0 * x 1 := by
  simp [hyperbolicPlane₂_def]

@[simp, grind =]
theorem polar_hyperbolicPlane₂ (x y : Fin 2 → F) :
    QuadraticMap.polar (hyperbolicPlane₂ F) x y = x 0 * y 1 + x 1 * y 0 := by
  simp [hyperbolicPlane₂_def]

end HyperbolicApplied

/-- In arbitrary characteristic, `hyperbolicPlane₂ F` is isometric to
`QuadraticForm.dualProd F F`. -/
@[nolint defsWithUnderscore]
def isometryEquivHyperbolicPlane₂DualProd (F : Type*) [Field F] :
    (hyperbolicPlane₂ F).IsometryEquiv (QuadraticForm.dualProd F F) where
  toLinearEquiv :=
    { toFun := fun x ↦ (LinearMap.smulRight (1 : F →ₗ[F] F) (x 0), x 1)
      invFun := fun p ↦ ![p.1 1, p.2]
      map_add' := fun x y ↦ by ext <;> simp
      map_smul' := fun r x ↦ by ext <;> simp
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp
      right_inv := fun p ↦ Prod.ext (LinearMap.ext fun x ↦ by
        simp only [LinearMap.smulRight_apply, smul_eq_mul]
        calc x * p.1 1 = p.1 (x • 1) := by rw [map_smul, smul_eq_mul, mul_comm]
          _ = p.1 x := by rw [smul_eq_mul, mul_one]) rfl }
  map_app' x := by simp [QuadraticForm.dualProd_apply, mul_comm]

/-- `hyperbolicPlane₂ F` is equivalent to `QuadraticForm.dualProd F F`. -/
theorem equivalent_hyperbolicPlane₂_dualProd (F : Type*) [Field F] :
    (hyperbolicPlane₂ F).Equivalent (QuadraticForm.dualProd F F) :=
  ⟨isometryEquivHyperbolicPlane₂DualProd F⟩

/-- When `2` is invertible in `F`, `hyperbolicPlane₂ F` is equivalent to
`TauCeti.hyperbolicPlane F`. -/
theorem equivalent_hyperbolicPlane₂_tauCeti (F : Type*) [Field F] [Invertible (2 : F)] :
    (hyperbolicPlane₂ F).Equivalent (TauCeti.hyperbolicPlane F) :=
  (equivalent_hyperbolicPlane₂_dualProd F).trans (TauCeti.equivalent_hyperbolicPlane_dualProd).symm

section NondegeneratePolar

variable {F : Type*} [Field F]

/-- Non-degeneracy of a quadratic form in the sense of the paper (`rad(b_q) = {0}`), holding in
arbitrary characteristic including `char(F) = 2`. -/
@[expose, nolint defsWithUnderscore]
def IsNondegeneratePolar {V : Type*} [AddCommGroup V] [Module F V]
    (q : QuadraticForm F V) : Prop :=
  q.polarBilin.Nondegenerate

/-- Definitional unfolding of `IsNondegeneratePolar`. -/
lemma isNondegeneratePolar_def {V : Type*} [AddCommGroup V] [Module F V]
    (q : QuadraticForm F V) :
    IsNondegeneratePolar q = q.polarBilin.Nondegenerate := rfl

@[simp, grind =]
theorem isNondegeneratePolar_iff {V : Type*} [AddCommGroup V] [Module F V]
    {q : QuadraticForm F V} :
    IsNondegeneratePolar q ↔ ∀ x : V, (∀ y : V, QuadraticMap.polar q x y = 0) → x = 0 := by
  simp only [isNondegeneratePolar_def, LinearMap.Nondegenerate, LinearMap.SeparatingLeft,
    LinearMap.SeparatingRight, QuadraticMap.polarBilin_apply_apply]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun y hy ↦ h y fun x ↦ ?_⟩⟩
  rw [QuadraticMap.polar_comm]
  exact hy x

/-- When `2` is invertible, `IsNondegeneratePolar q` coincides with `q.Nondegenerate`. -/
theorem isNondegeneratePolar_iff_nondegenerate {V : Type*} [AddCommGroup V] [Module F V]
    [Invertible (2 : F)] {q : QuadraticForm F V} :
    IsNondegeneratePolar q ↔ q.Nondegenerate :=
  QuadraticMap.nondegenerate_polar_iff

/-- `binaryQuadForm a b` is polar-nondegenerate whenever `4 * a * b ≠ 1`. -/
theorem isNondegeneratePolar_binaryQuadForm {a b : F} (h : 4 * a * b ≠ 1) :
    IsNondegeneratePolar (binaryQuadForm a b) := by
  rw [isNondegeneratePolar_iff]
  intro x hx
  have h0 := hx ![1, 0]
  have h1 := hx ![0, 1]
  simp only [polar_binaryQuadForm, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
    add_zero, zero_add] at h0 h1
  have hx0 : (4 * a * b - 1) * x 0 = 0 := by linear_combination 2 * b * h0 - h1
  have hx1 : (4 * a * b - 1) * x 1 = 0 := by linear_combination 2 * a * h1 - h0
  have hne : 4 * a * b - 1 ≠ 0 := sub_ne_zero.mpr h
  ext i
  fin_cases i
  · exact (mul_eq_zero.mp hx0).resolve_left hne
  · exact (mul_eq_zero.mp hx1).resolve_left hne

end NondegeneratePolar

/-- The hyperbolic plane `ℍ = [0, 0]` is polar-nondegenerate in every characteristic. -/
theorem isNondegeneratePolar_hyperbolicPlane₂ (F : Type*) [Field F] :
    IsNondegeneratePolar (hyperbolicPlane₂ F) :=
  isNondegeneratePolar_binaryQuadForm (by norm_num)

section NondegeneratePolarTransport

variable {F : Type*} [Field F]

/-- Transport of `IsNondegeneratePolar` along a quadratic-form equivalence. -/
theorem Equivalent.isNondegeneratePolar_iff {V W : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {q₁ : QuadraticForm F V} {q₂ : QuadraticForm F W}
    (heq : q₁.Equivalent q₂) :
    IsNondegeneratePolar q₁ ↔ IsNondegeneratePolar q₂ := by
  obtain ⟨e⟩ := heq
  rw [Papers.arxiv_2503_01721.isNondegeneratePolar_iff,
    Papers.arxiv_2503_01721.isNondegeneratePolar_iff]
  constructor
  · intro h x hx
    apply e.symm.injective
    rw [map_zero]
    refine h (e.symm x) fun y ↦ ?_
    have hpol := hx (e y)
    have hmap : QuadraticMap.polar q₂ (e (e.symm x)) (e y) =
        QuadraticMap.polar q₁ (e.symm x) y := by
      simp only [QuadraticMap.polar, ← map_add, e.map_app]
    rw [e.apply_symm_apply] at hmap
    rwa [hmap] at hpol
  · intro h x hx
    apply e.injective
    rw [map_zero]
    refine h (e x) fun y ↦ ?_
    have hpol := hx (e.symm y)
    have hmap : QuadraticMap.polar q₁ x (e.symm y) =
        QuadraticMap.polar q₂ (e x) (e (e.symm y)) := by
      simp only [QuadraticMap.polar, ← map_add, e.map_app]
    rw [hmap, e.apply_symm_apply] at hpol
    exact hpol

end NondegeneratePolarTransport

/-! ### 2. Characteristic-Free Orthogonal Splitting and Witt Transitivity -/

section OrthogonalSplittingAndTransitivity

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- In arbitrary characteristic, if `q.restrict W` is polar-nondegenerate on a finite-dimensional
space `V`, then `W` and its polar orthogonal complement
`LinearMap.BilinForm.orthogonal q.polarBilin W` are complementary submodules. -/
theorem isCompl_orthogonal_of_nondegeneratePolar_restrict [FiniteDimensional F V]
    {q : QuadraticForm F V} {W : Submodule F V}
    (hW : IsNondegeneratePolar (q.restrict W)) :
    IsCompl W (LinearMap.BilinForm.orthogonal q.polarBilin W) := by
  set P := LinearMap.BilinForm.orthogonal q.polarBilin W
  have hdisj : Disjoint W P := by
    rw [Submodule.disjoint_def]
    intro x hxW hxP
    rw [isNondegeneratePolar_iff] at hW
    have hsub : (⟨x, hxW⟩ : W) = 0 := hW ⟨x, hxW⟩ fun y ↦ by
      have hy := hxP y.1 y.2
      simp only [QuadraticMap.polarBilin_apply_apply] at hy
      rw [QuadraticMap.polar_comm] at hy
      exact hy
    exact congrArg Subtype.val hsub
  refine ⟨hdisj, ?_⟩
  rw [codisjoint_iff]
  let φ : V →ₗ[F] Module.Dual F W :=
    { toFun := fun v ↦
        { toFun := fun w ↦ q.polarBilin v w.1
          map_add' := fun w₁ w₂ ↦ by simp
          map_smul' := fun c w ↦ by simp }
      map_add' := fun v₁ v₂ ↦ by ext w; simp
      map_smul' := fun c v ↦ by ext w; simp }
  have hker : LinearMap.ker φ = P := by
    ext v
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply, P,
      LinearMap.BilinForm.mem_orthogonal_iff]
    refine ⟨fun h w hw ↦ ?_, fun h w ↦ ?_⟩
    · have h0 := h ⟨w, hw⟩
      dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk] at h0
      simp only [QuadraticMap.polarBilin_apply_apply] at h0 ⊢
      rw [QuadraticMap.polar_comm]
      exact h0
    · dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [QuadraticMap.polarBilin_apply_apply]
      rw [QuadraticMap.polar_comm]
      exact h w.1 w.2
  have hdim_le : Module.finrank F V ≤ Module.finrank F W + Module.finrank F P := by
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    rw [hker] at hrk
    have hrng : Module.finrank F (LinearMap.range φ) ≤ Module.finrank F (Module.Dual F W) :=
      Submodule.finrank_le _
    rw [Subspace.dual_finrank_eq] at hrng
    omega
  have hsup_dim := Submodule.finrank_sup_add_finrank_inf_eq W P
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hsup_dim
  exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (hsup_dim ▸ hdim_le))

/-- In arbitrary characteristic, if `q.restrict W` is polar-nondegenerate on finite-dimensional `V`,
then `q` is isometric to `(q.restrict W).prod (q.restrict P)` where `P` is the polar orthogonal
complement of `W`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def isometryEquivProdOrthogonal [FiniteDimensional F V]
    (q : QuadraticForm F V) (W : Submodule F V)
    (hW : IsNondegeneratePolar (q.restrict W)) :
    ((q.restrict W).prod (q.restrict (LinearMap.BilinForm.orthogonal q.polarBilin W))).IsometryEquiv
      q :=
  IsometryEquiv.prodRestrictOrthogonal q W (isCompl_orthogonal_of_nondegeneratePolar_restrict hW)

/-- Every nonzero isotropic vector `v` in a polar-nondegenerate quadratic space extends to a
hyperbolic pair `(v, w)` with `q v = 0`, `q w = 0`, and `polar q v w = 1` in arbitrary
characteristic. -/
theorem exists_hyperbolicPair {q : QuadraticForm F V} (hq : IsNondegeneratePolar q) {v : V}
    (hv0 : v ≠ 0) (hvq : q v = 0) :
    ∃ w : V, q w = 0 ∧ QuadraticMap.polar q v w = 1 := by
  rw [isNondegeneratePolar_iff] at hq
  have hex : ∃ y : V, QuadraticMap.polar q v y ≠ 0 := by
    by_contra! hall
    exact hv0 (hq v hall)
  obtain ⟨y, hy⟩ := hex
  set c := (QuadraticMap.polar q v y)⁻¹
  set y' := c • y
  have hy' : QuadraticMap.polar q v y' = 1 := by
    simp [y', c, QuadraticMap.polar_smul_right, smul_eq_mul, inv_mul_cancel₀ hy]
  refine ⟨y' - q y' • v, ?_, ?_⟩
  · rw [sub_eq_add_neg, QuadraticMap.map_add (⇑q), QuadraticMap.map_neg, q.map_smul (q y') v, hvq,
      smul_zero, add_zero, QuadraticMap.polar_neg_right, QuadraticMap.polar_smul_right,
      QuadraticMap.polar_comm q y' v, hy']
    simp [smul_eq_mul]
  · simp only [sub_eq_add_neg, QuadraticMap.polar_add_right, QuadraticMap.polar_neg_right,
      QuadraticMap.polar_smul_right, QuadraticMap.polar_self, hvq, smul_zero, neg_zero, add_zero]
    exact hy'

/-- A hyperbolic pair `(v, w)` spans a `2`-dimensional subspace on which `q` is isometric to
`hyperbolicPlane₂ F` (in arbitrary characteristic). -/
@[nolint defsWithUnderscore]
def isometryEquivHyperbolicPlane₂OfPair {q : QuadraticForm F V} {v w : V} (hv : q v = 0)
    (hw : q w = 0) (hvw : QuadraticMap.polar q v w = 1) :
    (hyperbolicPlane₂ F).IsometryEquiv (q.restrict (Submodule.span F ({v, w} : Set V))) where
  toLinearEquiv :=
    { toFun := fun x ↦ ⟨x 0 • v + x 1 • w,
        Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))⟩
      invFun := fun z ↦ ![QuadraticMap.polar q z.1 w, QuadraticMap.polar q v z.1]
      map_add' := fun x y ↦ by
        ext
        simp only [Pi.add_apply, add_smul, Submodule.coe_add]
        module
      map_smul' := fun r x ↦ by
        ext
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Submodule.coe_smul]
        module
      left_inv := fun x ↦ by
        ext i
        fin_cases i
        · simp [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
            QuadraticMap.polar_self, hw, hvw]
        · simp [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
            QuadraticMap.polar_self, hv, hvw]
      right_inv := fun z ↦ by
        rcases Submodule.mem_span_pair.mp z.2 with ⟨a, b, hz⟩
        ext
        have ha : QuadraticMap.polar q z.1 w = a := by
          rw [← hz, QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
            QuadraticMap.polar_smul_left, QuadraticMap.polar_self, hw, hvw]
          simp
        have hb : QuadraticMap.polar q v z.1 = b := by
          rw [← hz, QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
            QuadraticMap.polar_smul_right, QuadraticMap.polar_self, hv, hvw]
          simp
        simp [ha, hb, hz] }
  map_app' x := by
    simp only [QuadraticMap.restrict_apply, QuadraticMap.map_add (⇑q), q.map_smul, hv, hw,
      smul_zero, zero_add, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, hvw,
      hyperbolicPlane₂_apply]
    simp only [smul_eq_mul, mul_one]
    ring

@[simp]
private lemma isometryEquivHyperbolicPlane₂OfPair_apply {q : QuadraticForm F V} {v w : V}
    (hv : q v = 0) (hw : q w = 0) (hvw : QuadraticMap.polar q v w = 1) (x : Fin 2 → F) :
    (isometryEquivHyperbolicPlane₂OfPair hv hw hvw x : V) = x 0 • v + x 1 • w := rfl

private noncomputable def reflectionIso (q : QuadraticForm F V) {u : V} (hu : q u ≠ 0) :
    TauCeti.QuadraticMap.orthogonalGroup q :=
  let _ : Invertible (q u) := invertibleOfNonzero hu
  TauCeti.QuadraticMap.reflectionOrthogonal q u

private lemma reflectionIso_apply (q : QuadraticForm F V) {u : V} (hu : q u ≠ 0) (x : V) :
    (reflectionIso q hu : V ≃ₗ[F] V) x = x - (QuadraticMap.polar q u x / q u) • u := by
  let _ : Invertible (q u) := invertibleOfNonzero hu
  simp only [reflectionIso, TauCeti.QuadraticMap.coe_reflectionOrthogonal]
  rw [TauCeti.QuadraticMap.reflection_apply_eq_sub_div]

private lemma map_reflectionIso (q : QuadraticForm F V) {u : V} (hu : q u ≠ 0) (x : V) :
    q ((reflectionIso q hu : V ≃ₗ[F] V) x) = q x :=
  TauCeti.QuadraticMap.map_app_of_mem_orthogonalGroup (reflectionIso q hu).2 x

private lemma reflectionIso_sub_self_of_map_eq {q : QuadraticForm F V} {v w : V}
    (hvw : q v = q w) (hne : q (v - w) ≠ 0) :
    (reflectionIso q hne : V ≃ₗ[F] V) v = w := by
  rw [reflectionIso_apply]
  have hpol : QuadraticMap.polar q (v - w) v = q (v - w) := by
    rw [sub_eq_add_neg, QuadraticMap.map_add (⇑q), QuadraticMap.map_neg, hvw,
      QuadraticMap.polar_add_left, QuadraticMap.polar_neg_left, QuadraticMap.polar_neg_right,
      QuadraticMap.polar_self, QuadraticMap.polar_comm q v w, nsmul_eq_mul, hvw]
    simp only [Nat.cast_ofNat]
    ring
  rw [hpol, div_self hne, one_smul, sub_sub_cancel]

private lemma exists_orthogonalGroup_apply_eq_of_anisotropic
    {q : QuadraticForm F V} (hq : IsNondegeneratePolar q) {v w : V} (hvw : q v = q w)
    (hvq : q v ≠ 0) :
    ∃ σ ∈ TauCeti.QuadraticMap.orthogonalGroup q, σ v = w := by
  by_cases hdiff : q (v - w) ≠ 0
  · refine ⟨reflectionIso q hdiff, SetLike.coe_mem _, reflectionIso_sub_self_of_map_eq hvw hdiff⟩
  · push Not at hdiff
    by_cases heq : v = w
    · subst heq; exact ⟨1, one_mem _, rfl⟩
    · by_cases h2 : (2 : F) ≠ 0
      · have hsum : q (v + w) ≠ 0 := by
          have hpar : q (v + w) + q (v - w) = 2 * (q v + q w) := by
            rw [sub_eq_add_neg, QuadraticMap.map_add (⇑q), QuadraticMap.map_add (⇑q),
              QuadraticMap.map_neg, QuadraticMap.polar_neg_right]
            ring
          rw [hdiff, add_zero, hvw] at hpar
          intro h0
          rw [h0] at hpar
          have h4 : (2 : F) * (2 * q w) = 0 := by linear_combination -hpar
          rcases mul_eq_zero.mp h4 with h2' | h2qw
          · exact h2 h2'
          · rcases mul_eq_zero.mp h2qw with h2' | hqw
            · exact h2 h2'
            · exact hvq (hvw.trans hqw)
        let r₁ := reflectionIso q hsum
        let r₂ := reflectionIso q (hvw ▸ hvq)
        refine ⟨r₂ * r₁, mul_mem (SetLike.coe_mem _) (SetLike.coe_mem _), ?_⟩
        change (r₂ : V ≃ₗ[F] V) ((r₁ : V ≃ₗ[F] V) v) = w
        have hr1 : (r₁ : V ≃ₗ[F] V) v = -w := by
          rw [reflectionIso_apply]
          have hpol : QuadraticMap.polar q (v + w) v = q (v + w) := by
            rw [QuadraticMap.map_add (⇑q), hvw, QuadraticMap.polar_add_left,
              QuadraticMap.polar_self, QuadraticMap.polar_comm q v w, nsmul_eq_mul, hvw]
            simp only [Nat.cast_ofNat]
            ring
          rw [hpol, div_self hsum, one_smul]
          abel
        rw [hr1, reflectionIso_apply]
        rw [QuadraticMap.polar_neg_right, QuadraticMap.polar_self, nsmul_eq_mul,
          Nat.cast_ofNat, neg_div, mul_div_cancel_right₀ _ (hvw ▸ hvq), neg_smul, sub_neg_eq_add]
        module
      · push Not at h2
        have hchar2 : ∀ x : F, x + x = 0 := fun x ↦ by
          have : (2 : F) * x = 0 := by rw [h2, zero_mul]
          linear_combination this
        have hneg_eq : ∀ x : F, -x = x := fun x ↦ neg_eq_iff_add_eq_zero.mpr (hchar2 x)
        have hpol_vw : QuadraticMap.polar q v w = 0 := by
          have h1 : q (v - w) = q v + q w + QuadraticMap.polar q v w := by
            rw [sub_eq_add_neg, QuadraticMap.map_add (⇑q), QuadraticMap.map_neg,
              QuadraticMap.polar_neg_right, hneg_eq]
          rw [hdiff, hvw, hchar2 (q w), zero_add] at h1
          exact h1.symm
        set z := v - w
        have hz0 : z ≠ 0 := sub_ne_zero.mpr heq
        have hzv : QuadraticMap.polar q z v = 0 := by
          rw [show z = v - w from rfl, sub_eq_add_neg, QuadraticMap.polar_add_left,
            QuadraticMap.polar_neg_left, QuadraticMap.polar_self, QuadraticMap.polar_comm q w v,
            hpol_vw, nsmul_eq_mul, Nat.cast_ofNat, h2, zero_mul]
          simp
        rw [isNondegeneratePolar_iff] at hq
        have hexy : ∃ y : V, QuadraticMap.polar q z y = 0 ∧ QuadraticMap.polar q y v ≠ 0 := by
          by_contra! hall
          obtain ⟨y₀, hy₀⟩ : ∃ y₀ : V, QuadraticMap.polar q z y₀ ≠ 0 := by
            by_contra! hzero
            exact hz0 (hq z hzero)
          have hlin : QuadraticMap.polar q z y₀ • v - QuadraticMap.polar q v y₀ • z = 0 := by
            refine hq _ fun x ↦ ?_
            have horth : QuadraticMap.polar q z
                (QuadraticMap.polar q z y₀ • x - QuadraticMap.polar q z x • y₀) = 0 := by
              rw [sub_eq_add_neg, QuadraticMap.polar_add_right, QuadraticMap.polar_neg_right,
                QuadraticMap.polar_smul_right, QuadraticMap.polar_smul_right]
              simp only [smul_eq_mul]
              ring
            have hvorth := hall _ horth
            rw [QuadraticMap.polar_comm, sub_eq_add_neg, QuadraticMap.polar_add_right,
              QuadraticMap.polar_neg_right, QuadraticMap.polar_smul_right,
              QuadraticMap.polar_smul_right] at hvorth
            rw [sub_eq_add_neg, QuadraticMap.polar_add_left, QuadraticMap.polar_neg_left,
              QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_left]
            simp only [smul_eq_mul] at hvorth ⊢
            linear_combination hvorth
          have hv_eq : v = (QuadraticMap.polar q v y₀ / QuadraticMap.polar q z y₀) • z := by
            have h1 : QuadraticMap.polar q z y₀ • v = QuadraticMap.polar q v y₀ • z :=
              sub_eq_zero.mp hlin
            calc v = (QuadraticMap.polar q z y₀)⁻¹ • (QuadraticMap.polar q z y₀ • v) :=
                  (inv_smul_smul₀ hy₀ v).symm
              _ = (QuadraticMap.polar q z y₀)⁻¹ • (QuadraticMap.polar q v y₀ • z) := by rw [h1]
              _ = (QuadraticMap.polar q v y₀ / QuadraticMap.polar q z y₀) • z := by
                  rw [smul_smul, div_eq_inv_mul, mul_comm]
          apply hvq
          rw [hv_eq, q.map_smul, hdiff, smul_zero]
        obtain ⟨y₀, hzy₀, hyv₀⟩ := hexy
        set y := (QuadraticMap.polar q y₀ v)⁻¹ • y₀
        have hzy : QuadraticMap.polar q z y = 0 := by
          simp [y, QuadraticMap.polar_smul_right, hzy₀]
        have hyv : QuadraticMap.polar q y v = 1 := by
          simp [y, QuadraticMap.polar_smul_left, smul_eq_mul, inv_mul_cancel₀ hyv₀]
        let γ : V →ₗ[F] F :=
          q.polarBilin y - q y • q.polarBilin z
        let T : V →ₗ[F] V :=
          LinearMap.id + γ.smulRight z - (q.polarBilin z).smulRight y
        have hT_apply : ∀ x : V, T x =
            x + (QuadraticMap.polar q y x - q y * QuadraticMap.polar q z x) • z -
              QuadraticMap.polar q z x • y := fun _ ↦ rfl
        have hzz : QuadraticMap.polar q z z = 0 := by
          rw [QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat, h2, zero_mul]
        have hyy : QuadraticMap.polar q y y = 0 := by
          rw [QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat, h2, zero_mul]
        have hzT : ∀ x : V, QuadraticMap.polar q z (T x) = QuadraticMap.polar q z x := by
          intro x
          rw [hT_apply, sub_eq_add_neg, QuadraticMap.polar_add_right, QuadraticMap.polar_add_right,
            QuadraticMap.polar_neg_right, QuadraticMap.polar_smul_right,
            QuadraticMap.polar_smul_right, hzz, hzy]
          simp
        have hyT : ∀ x : V, QuadraticMap.polar q y (T x) = QuadraticMap.polar q y x := by
          intro x
          rw [hT_apply, sub_eq_add_neg, QuadraticMap.polar_add_right, QuadraticMap.polar_add_right,
            QuadraticMap.polar_neg_right, QuadraticMap.polar_smul_right,
            QuadraticMap.polar_smul_right, QuadraticMap.polar_comm q y z, hzy, hyy]
          simp
        have hT_inv : Function.Involutive T := by
          intro x
          rw [hT_apply (T x), hzT x, hyT x, hT_apply x]
          set a := (QuadraticMap.polar q y x - q y * QuadraticMap.polar q z x) • z
          set b := QuadraticMap.polar q z x • y
          have ha2 : a + a = 0 := by
            rw [← two_smul F a, h2, zero_smul]
          have hb2 : b + b = 0 := by
            rw [← two_smul F b, h2, zero_smul]
          calc x + a - b + a - b = (x + (a + a)) - (b + b) := by module
            _ = x := by rw [ha2, hb2]; module
        let σ_iso : q.IsometryEquiv q :=
          { toLinearEquiv := LinearEquiv.ofInvolutive T hT_inv
            map_app' := fun x ↦ by
              change q (T x) = q x
              rw [hT_apply, sub_eq_add_neg, QuadraticMap.map_add (⇑q), QuadraticMap.map_add (⇑q),
                QuadraticMap.map_neg,
                q.map_smul (QuadraticMap.polar q y x - q y * QuadraticMap.polar q z x) z,
                q.map_smul (QuadraticMap.polar q z x) y, hdiff, smul_zero, add_zero,
                QuadraticMap.polar_neg_right, QuadraticMap.polar_add_left,
                QuadraticMap.polar_comm q x
                  ((QuadraticMap.polar q y x - q y * QuadraticMap.polar q z x) • z),
                QuadraticMap.polar_comm q x (QuadraticMap.polar q z x • y)]
              simp only [QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
                hzy, smul_eq_mul]
              ring }
        let σ := (TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv q).symm σ_iso
        refine ⟨(σ : V ≃ₗ[F] V), σ.2, ?_⟩
        change (((TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv q).symm σ_iso :
          V ≃ₗ[F] V) : V → V) v = w
        rw [TauCeti.QuadraticMap.coe_orthogonalGroupEquivIsometryEquiv_symm]
        change T v = w
        rw [hT_apply, hzv, hyv]
        simp only [mul_zero, sub_zero, one_smul, zero_smul]
        have hv2 : v + v = 0 := by rw [← two_smul F v, h2, zero_smul]
        calc v + z = (v + v) - w := by rw [show z = v - w from rfl]; module
          _ = -w := by rw [hv2, zero_sub]
          _ = w := neg_eq_iff_add_eq_zero.mpr (by rw [← two_smul F w, h2, zero_smul])

private noncomputable def extendSubmoduleIsometry [FiniteDimensional F V]
    (q : QuadraticForm F V) (W : Submodule F V) (hW : IsNondegeneratePolar (q.restrict W))
    (φ : (q.restrict W).IsometryEquiv (q.restrict W)) :
    TauCeti.QuadraticMap.orthogonalGroup q :=
  let P := LinearMap.BilinForm.orthogonal q.polarBilin W
  let d := isometryEquivProdOrthogonal q W hW
  (TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv q).symm
    (d.symm.trans ((φ.prod (QuadraticMap.IsometryEquiv.refl (q.restrict P))).trans d))

private lemma extendSubmoduleIsometry_apply_mem [FiniteDimensional F V]
    (q : QuadraticForm F V) (W : Submodule F V) (hW : IsNondegeneratePolar (q.restrict W))
    (φ : (q.restrict W).IsometryEquiv (q.restrict W)) {x : V} (hx : x ∈ W) :
    (extendSubmoduleIsometry q W hW φ : V ≃ₗ[F] V) x = (φ ⟨x, hx⟩ : V) := by
  let P := LinearMap.BilinForm.orthogonal q.polarBilin W
  let d := isometryEquivProdOrthogonal q W hW
  change (((TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv q).symm
    (d.symm.trans ((φ.prod (QuadraticMap.IsometryEquiv.refl (q.restrict P))).trans d)) :
      V ≃ₗ[F] V) : V → V) x = _
  rw [TauCeti.QuadraticMap.coe_orthogonalGroupEquivIsometryEquiv_symm]
  have hd_left : d.symm x = (⟨x, hx⟩, (0 : P)) := by
    apply d.injective
    calc (d (d.symm x) : V) = x := d.apply_symm_apply x
      _ = (d (⟨x, hx⟩, (0 : P)) : V) := by simp [d, isometryEquivProdOrthogonal]
  change d (φ (d.symm x).1, (d.symm x).2) = (φ ⟨x, hx⟩ : V)
  rw [hd_left]
  simp [d, isometryEquivProdOrthogonal]

private def scaleHyperbolicPlane₂ (c : Fˣ) :
    (hyperbolicPlane₂ F).IsometryEquiv (hyperbolicPlane₂ F) where
  toLinearEquiv :=
    { toFun := fun z ↦ ![(c : F) * z 0, (c : F)⁻¹ * z 1]
      invFun := fun z ↦ ![(c : F)⁻¹ * z 0, (c : F) * z 1]
      map_add' := fun z₁ z₂ ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun r z ↦ by ext i; fin_cases i <;> simp [mul_left_comm]
      left_inv := fun z ↦ by ext i; fin_cases i <;> simp
      right_inv := fun z ↦ by ext i; fin_cases i <;> simp }
  map_app' z := by
    simp only [hyperbolicPlane₂_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc ((c : F) * z 0) * ((c : F)⁻¹ * z 1) =
          ((c : F) * (c : F)⁻¹) * (z 0 * z 1) := by ring
      _ = z 0 * z 1 := by rw [mul_inv_cancel₀ c.ne_zero, one_mul]

@[simp]
private lemma scaleHyperbolicPlane₂_apply (c : Fˣ) (z : Fin 2 → F) :
    scaleHyperbolicPlane₂ c z = ![(c : F) * z 0, (c : F)⁻¹ * z 1] := rfl

private noncomputable def scaleHyperbolicPairIso [FiniteDimensional F V]
    (q : QuadraticForm F V) {x y : V} (hx : q x = 0) (hy : q y = 0)
    (hxy : QuadraticMap.polar q x y = 1) (c : Fˣ) :
    TauCeti.QuadraticMap.orthogonalGroup q :=
  let W := Submodule.span F ({x, y} : Set V)
  let e := isometryEquivHyperbolicPlane₂OfPair (q := q) hx hy hxy
  have hW : IsNondegeneratePolar (q.restrict W) :=
    (Equivalent.isNondegeneratePolar_iff ⟨e⟩).mp (isNondegeneratePolar_hyperbolicPlane₂ F)
  extendSubmoduleIsometry q W hW (e.symm.trans ((scaleHyperbolicPlane₂ c).trans e))

private lemma scaleHyperbolicPairIso_apply_left [FiniteDimensional F V]
    (q : QuadraticForm F V) {x y : V} (hx : q x = 0) (hy : q y = 0)
    (hxy : QuadraticMap.polar q x y = 1) (c : Fˣ) :
    (scaleHyperbolicPairIso q hx hy hxy c : V ≃ₗ[F] V) x = (c : F) • x := by
  have hx_mem : x ∈ Submodule.span F ({x, y} : Set V) := Submodule.subset_span (by simp)
  rw [scaleHyperbolicPairIso, extendSubmoduleIsometry_apply_mem _ _ _ _ hx_mem]
  have hx_eq : (⟨x, hx_mem⟩ : Submodule.span F ({x, y} : Set V)) =
      isometryEquivHyperbolicPlane₂OfPair (q := q) hx hy hxy ![1, 0] :=
    Subtype.ext (by simp)
  rw [hx_eq, QuadraticMap.IsometryEquiv.trans_apply, QuadraticMap.IsometryEquiv.trans_apply,
    QuadraticMap.IsometryEquiv.symm_apply_apply]
  simp

private lemma scaleHyperbolicPairIso_apply_right [FiniteDimensional F V]
    (q : QuadraticForm F V) {x y : V} (hx : q x = 0) (hy : q y = 0)
    (hxy : QuadraticMap.polar q x y = 1) (c : Fˣ) :
    (scaleHyperbolicPairIso q hx hy hxy c : V ≃ₗ[F] V) y = (c : F)⁻¹ • y := by
  have hy_mem : y ∈ Submodule.span F ({x, y} : Set V) := Submodule.subset_span (by simp)
  rw [scaleHyperbolicPairIso, extendSubmoduleIsometry_apply_mem _ _ _ _ hy_mem]
  have hy_eq : (⟨y, hy_mem⟩ : Submodule.span F ({x, y} : Set V)) =
      isometryEquivHyperbolicPlane₂OfPair (q := q) hx hy hxy ![0, 1] :=
    Subtype.ext (by simp)
  rw [hy_eq, QuadraticMap.IsometryEquiv.trans_apply, QuadraticMap.IsometryEquiv.trans_apply,
    QuadraticMap.IsometryEquiv.symm_apply_apply]
  simp

private theorem exists_orthogonalGroup_apply_eq_of_hyperbolic_pair [FiniteDimensional F V]
    {q : QuadraticForm F V} {v w : V} (hv : q v = 0) (hw : q w = 0)
    (hvw : QuadraticMap.polar q v w = 1) :
    ∃ σ ∈ TauCeti.QuadraticMap.orthogonalGroup q, σ v = w := by
  let W := Submodule.span F ({v, w} : Set V)
  let e := isometryEquivHyperbolicPlane₂OfPair (q := q) hv hw hvw
  have hW : IsNondegeneratePolar (q.restrict W) :=
    (Equivalent.isNondegeneratePolar_iff ⟨e⟩).mp (isNondegeneratePolar_hyperbolicPlane₂ F)
  let swapH : (hyperbolicPlane₂ F).IsometryEquiv (hyperbolicPlane₂ F) :=
    { toLinearEquiv :=
        { toFun := fun x ↦ ![x 1, x 0]
          invFun := fun x ↦ ![x 1, x 0]
          map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
          map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp
          left_inv := fun x ↦ by ext i; fin_cases i <;> simp
          right_inv := fun x ↦ by ext i; fin_cases i <;> simp }
      map_app' := fun x ↦ by simp [mul_comm] }
  let σ := extendSubmoduleIsometry q W hW (e.symm.trans (swapH.trans e))
  refine ⟨(σ : V ≃ₗ[F] V), σ.2, ?_⟩
  have hv_mem : v ∈ W := Submodule.subset_span (by simp)
  have hw_mem : w ∈ W := Submodule.subset_span (by simp)
  have hv_eq : (⟨v, hv_mem⟩ : W) = e ![1, 0] := Subtype.ext (by simp [e])
  have hw_eq : (⟨w, hw_mem⟩ : W) = e ![0, 1] := Subtype.ext (by simp [e])
  rw [extendSubmoduleIsometry_apply_mem _ _ _ _ hv_mem]
  have hswap : (e.symm.trans (swapH.trans e)) ⟨v, hv_mem⟩ = ⟨w, hw_mem⟩ := by
    rw [hv_eq, hw_eq]
    simp only [QuadraticMap.IsometryEquiv.trans_apply, QuadraticMap.IsometryEquiv.symm_apply_apply]
    congr 1
  exact congrArg Subtype.val hswap

/-- **Witt Transitivity (Corollary 2.4)**: if `q` is polar-nondegenerate on a finite-dimensional
vector space `V` over a field `F` (of arbitrary characteristic) and `v, w ∈ V \ {0}` satisfy
`q v = q w`, then there exists an orthogonal automorphism `σ ∈ O(q)` with `σ v = w`. -/
theorem exists_orthogonalGroup_apply_eq [FiniteDimensional F V]
    {q : QuadraticForm F V} (hq : IsNondegeneratePolar q) {v w : V}
    (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hvw : q v = q w) :
    ∃ σ ∈ TauCeti.QuadraticMap.orthogonalGroup q, σ v = w := by
  by_cases hvq : q v = 0
  · have hwq : q w = 0 := hvw.symm.trans hvq
    by_cases hpol : QuadraticMap.polar q v w ≠ 0
    · set c := (QuadraticMap.polar q v w)⁻¹
      have hc : c ≠ 0 := inv_ne_zero hpol
      have hcwq : q (c • w) = 0 := by rw [q.map_smul, hwq, smul_zero]
      have hpair : QuadraticMap.polar q v (c • w) = 1 := by
        rw [QuadraticMap.polar_smul_right, smul_eq_mul, inv_mul_cancel₀ hpol]
      obtain ⟨σ₁, hσ₁, h1⟩ := exists_orthogonalGroup_apply_eq_of_hyperbolic_pair hvq hcwq hpair
      have hw_pair : QuadraticMap.polar q w (c • v) = 1 := by
        rw [QuadraticMap.polar_smul_right, QuadraticMap.polar_comm, smul_eq_mul,
          inv_mul_cancel₀ hpol]
      have hcvq : q (c • v) = 0 := by rw [q.map_smul, hvq, smul_zero]
      let u := Units.mk0 c hc
      let σ₂ := scaleHyperbolicPairIso q hwq hcvq hw_pair u⁻¹
      refine ⟨(σ₂ : V ≃ₗ[F] V) * σ₁, mul_mem σ₂.2 hσ₁, ?_⟩
      change (σ₂ : V ≃ₗ[F] V) (σ₁ v) = w
      rw [h1, map_smul, scaleHyperbolicPairIso_apply_left, smul_smul,
        Units.val_inv_eq_inv_val]
      simp only [Units.val_mk0, u, mul_inv_cancel₀ hc, one_smul]
    · push Not at hpol
      obtain ⟨v', hv', hvv'⟩ := exists_hyperbolicPair hq hv0 hvq
      obtain ⟨w', hw', hww'⟩ := exists_hyperbolicPair hq hw0 hwq
      by_cases hvw' : QuadraticMap.polar q v w' ≠ 0
      · set c₁ := (QuadraticMap.polar q v w')⁻¹
        have hc₁ : c₁ ≠ 0 := inv_ne_zero hvw'
        have hcw'q : q (c₁ • w') = 0 := by rw [q.map_smul, hw', smul_zero]
        have hpair1 : QuadraticMap.polar q v (c₁ • w') = 1 := by
          rw [QuadraticMap.polar_smul_right, smul_eq_mul, inv_mul_cancel₀ hvw']
        obtain ⟨σ₁, hσ₁, h1⟩ := exists_orthogonalGroup_apply_eq_of_hyperbolic_pair hvq hcw'q hpair1
        have hcwq : q (c₁⁻¹ • w) = 0 := by rw [q.map_smul, hwq, smul_zero]
        have hpair2 : QuadraticMap.polar q (c₁ • w') (c₁⁻¹ • w) = 1 := by
          rw [QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, QuadraticMap.polar_comm]
          simp only [smul_eq_mul]
          calc c₁ * (c₁⁻¹ * QuadraticMap.polar q w w') =
                (c₁ * c₁⁻¹) * 1 := by rw [← mul_assoc, hww']
            _ = 1 := by rw [mul_inv_cancel₀ hc₁, one_mul]
        obtain ⟨σ₂, hσ₂, h2⟩ := exists_orthogonalGroup_apply_eq_of_hyperbolic_pair hcw'q hcwq hpair2
        let u := Units.mk0 c₁⁻¹ (inv_ne_zero hc₁)
        let σ₃ := scaleHyperbolicPairIso q hcw'q hcwq hpair2 u
        refine ⟨(σ₃ : V ≃ₗ[F] V) * (σ₂ * σ₁), mul_mem σ₃.2 (mul_mem hσ₂ hσ₁), ?_⟩
        change (σ₃ : V ≃ₗ[F] V) (σ₂ (σ₁ v)) = w
        rw [h1, h2, scaleHyperbolicPairIso_apply_right]
        simp only [u, Units.val_mk0, inv_inv]
        exact smul_inv_smul₀ hc₁ w
      · push Not at hvw'
        by_cases hwv' : QuadraticMap.polar q w v' ≠ 0
        · set c₁ := QuadraticMap.polar q w v'
          have hc₁ : c₁ ≠ 0 := hwv'
          have hcv'q : q (c₁⁻¹ • v') = 0 := by rw [q.map_smul, hv', smul_zero]
          have hpair2 : QuadraticMap.polar q (c₁⁻¹ • v') w = 1 := by
            rw [QuadraticMap.polar_smul_left, QuadraticMap.polar_comm q v' w, smul_eq_mul,
              inv_mul_cancel₀ hc₁]
          obtain ⟨σ₁, hσ₁, h1⟩ := exists_orthogonalGroup_apply_eq_of_hyperbolic_pair hvq hv' hvv'
          obtain ⟨σ₂, hσ₂, h2⟩ :=
            exists_orthogonalGroup_apply_eq_of_hyperbolic_pair hcv'q hwq hpair2
          let u := Units.mk0 c₁ hc₁
          let σ₃ := scaleHyperbolicPairIso q hvq hv' hvv' u
          refine ⟨σ₂ * ((σ₃ : V ≃ₗ[F] V) * σ₁), mul_mem hσ₂ (mul_mem σ₃.2 hσ₁), ?_⟩
          change σ₂ ((σ₃ : V ≃ₗ[F] V) (σ₁ v)) = w
          rw [h1, scaleHyperbolicPairIso_apply_right]
          exact h2
        · push Not at hwv'
          set α := QuadraticMap.polar q v' w'
          set u := v' + w' - α • v
          have huq : q u = 0 := by
            rw [show u = v' + w' - α • v from rfl, sub_eq_add_neg, QuadraticMap.map_add (⇑q),
              QuadraticMap.map_add (⇑q), QuadraticMap.map_neg, q.map_smul, hv', hw', hvq, smul_zero,
              zero_add, zero_add, QuadraticMap.polar_neg_right, QuadraticMap.polar_smul_right,
              QuadraticMap.polar_add_left, QuadraticMap.polar_comm q v' v, hvv',
              QuadraticMap.polar_comm q w' v, hvw', add_zero]
            simp [α, smul_eq_mul]
          have hvu : QuadraticMap.polar q v u = 1 := by
            rw [show u = v' + w' - α • v from rfl, sub_eq_add_neg, QuadraticMap.polar_add_right,
              QuadraticMap.polar_add_right, QuadraticMap.polar_neg_right,
              QuadraticMap.polar_smul_right, QuadraticMap.polar_self, hvq, hvv', hvw']
            simp
          have hwu : QuadraticMap.polar q w u = 1 := by
            rw [show u = v' + w' - α • v from rfl, sub_eq_add_neg, QuadraticMap.polar_add_right,
              QuadraticMap.polar_add_right, QuadraticMap.polar_neg_right,
              QuadraticMap.polar_smul_right, QuadraticMap.polar_comm q w v, hpol, hwv', hww']
            simp
          obtain ⟨σ₁, hσ₁, h1⟩ := exists_orthogonalGroup_apply_eq_of_hyperbolic_pair hvq huq hvu
          obtain ⟨σ₂, hσ₂, h2⟩ := exists_orthogonalGroup_apply_eq_of_hyperbolic_pair hwq huq hwu
          refine ⟨σ₂.symm * σ₁, mul_mem (inv_mem hσ₂) hσ₁, ?_⟩
          change σ₂.symm (σ₁ v) = w
          rw [h1, ← h2]
          exact σ₂.symm_apply_apply w
  · exact exists_orthogonalGroup_apply_eq_of_anisotropic hq hvw hvq

/-! ### 3. Value Sets, Represented Sets, Similarity Factors, and Representation Graphs -/

/-- The value set `V_{q, a} = {x ∈ V | q x = a}` of vectors representing `a : F`. -/
@[expose, nolint defsWithUnderscore] def valueSet (q : QuadraticForm F V) (a : F) : Set V :=
  {x : V | q x = a}

/-- Definitional unfolding of `valueSet`. -/
lemma valueSet_def (q : QuadraticForm F V) (a : F) :
    valueSet q a = {x : V | q x = a} := rfl

@[simp, grind =]
theorem mem_valueSet {q : QuadraticForm F V} {a : F} {x : V} :
    x ∈ valueSet q a ↔ q x = a := Iff.rfl

/-- `valueSet q a` is closed under negation since `q (-x) = q x`. -/
theorem neg_mem_valueSet {q : QuadraticForm F V} {a : F} {x : V} (hx : x ∈ valueSet q a) :
    -x ∈ valueSet q a := by
  simpa using hx

open scoped Pointwise in
@[simp]
theorem neg_valueSet (q : QuadraticForm F V) (a : F) :
    -valueSet q a = valueSet q a := by
  ext x
  simp

/-- The set `D(q) = {q(v) ∈ Fˣ | v ∈ V}` of nonzero elements represented by `q`. -/
@[expose, nolint defsWithUnderscore] def unitRepSet (q : QuadraticForm F V) : Set F :=
  {a : F | a ≠ 0 ∧ q.Represents a}

/-- Definitional unfolding of `unitRepSet`. -/
lemma unitRepSet_def (q : QuadraticForm F V) :
    unitRepSet q = {a : F | a ≠ 0 ∧ q.Represents a} := rfl

@[simp, grind =]
theorem mem_unitRepSet {q : QuadraticForm F V} {a : F} :
    a ∈ unitRepSet q ↔ a ≠ 0 ∧ ∃ v : V, q v = a :=
  and_congr_right' (QuadraticMap.represents_iff q a)

/-- The extended represented set `D̃(q) = {q(v) | v ∈ V \ {0}}`, equal to `D(q)` if `q` is
anisotropic and `D(q) ∪ {0}` if `q` is isotropic. -/
@[expose, nolint defsWithUnderscore] def nonzeroRepSet (q : QuadraticForm F V) : Set F :=
  {a : F | ∃ v : V, v ≠ 0 ∧ q v = a}

/-- Definitional unfolding of `nonzeroRepSet`. -/
lemma nonzeroRepSet_def (q : QuadraticForm F V) :
    nonzeroRepSet q = {a : F | ∃ v : V, v ≠ 0 ∧ q v = a} := rfl

@[simp, grind =]
theorem mem_nonzeroRepSet {q : QuadraticForm F V} {a : F} :
    a ∈ nonzeroRepSet q ↔ ∃ v : V, v ≠ 0 ∧ q v = a := Iff.rfl

/-- For anisotropic `q`, `D̃(q) = D(q)`. -/
theorem nonzeroRepSet_eq_unitRepSet_of_anisotropic {q : QuadraticForm F V} (hq : q.Anisotropic) :
    nonzeroRepSet q = unitRepSet q := by
  ext a
  simp only [mem_nonzeroRepSet, mem_unitRepSet]
  refine ⟨fun ⟨v, hv0, hva⟩ ↦ ⟨fun ha0 ↦ hv0 (hq v (hva.trans ha0)), v, hva⟩, ?_⟩
  rintro ⟨ha0, v, hva⟩
  exact ⟨v, fun hv0 ↦ ha0 (hva ▸ hv0 ▸ map_zero q), hva⟩

/-- For isotropic `q`, `D̃(q) = insert 0 (D(q))`. -/
theorem nonzeroRepSet_eq_insert_zero_of_not_anisotropic {q : QuadraticForm F V}
    (hq : ¬ q.Anisotropic) :
    nonzeroRepSet q = insert 0 (unitRepSet q) := by
  ext a
  simp only [mem_nonzeroRepSet, Set.mem_insert_iff, mem_unitRepSet]
  constructor
  · rintro ⟨v, hv0, rfl⟩
    by_cases hqv : q v = 0
    · exact Or.inl hqv
    · exact Or.inr ⟨hqv, v, rfl⟩
  · rintro (rfl | ⟨ha0, v, hva⟩)
    · rw [QuadraticMap.not_anisotropic_iff_exists] at hq
      exact hq
    · exact ⟨v, fun hv0 ↦ ha0 (hva ▸ hv0 ▸ map_zero q), hva⟩

end OrthogonalSplittingAndTransitivity

/-- Every unit `u ∈ Fˣ` belongs to the canonical similarity factor group
`QuadraticMap.similarityFactorGroup (hyperbolicPlane₂ F)` in arbitrary characteristic via
`(x, y) ↦ (u * x, y)`. -/
theorem mem_similarityFactorGroup_hyperbolicPlane₂ (F : Type*) [Field F] (u : Fˣ) :
    u ∈ (hyperbolicPlane₂ F).similarityFactorGroup := by
  rw [QuadraticMap.mem_similarityFactorGroup_iff]
  refine ⟨{
    toLinearEquiv :=
      { toFun := fun x ↦ ![(u : F) * x 0, x 1]
        invFun := fun x ↦ ![(u : F)⁻¹ * x 0, x 1]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]
        map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp [mul_left_comm]
        left_inv := fun x ↦ by ext i; fin_cases i <;> simp
        right_inv := fun x ↦ by ext i; fin_cases i <;> simp }
    map_app' := fun x ↦ by
      simp only [hyperbolicPlane₂_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_apply,
        smul_eq_mul]
      ring }⟩

/-- The hyperbolic plane `ℍ = [0, 0]` is round in arbitrary characteristic:
`D(ℍ) = G(ℍ) = Fˣ`. -/
theorem isRound_hyperbolicPlane₂ (F : Type*) [Field F] :
    (hyperbolicPlane₂ F).IsRound := by
  rw [QuadraticMap.isRound_iff]
  intro u
  refine ⟨fun _ ↦ ?_, fun _ ↦ (QuadraticMap.mem_similarityFactorGroup_iff).mp
    (mem_similarityFactorGroup_hyperbolicPlane₂ F u)⟩
  rw [QuadraticMap.mem_unitValueSet, QuadraticMap.represents_iff]
  exact ⟨![(u : F), 1], by simp⟩

section RepGraphDefs

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The representation graph `G_{q, a}` on vertex set `V`, where distinct vertices `x ≠ y` are
adjacent iff `q (x - y) = a` (Definition 2.5). -/
@[expose, nolint defsWithUnderscore] def repGraph (q : QuadraticForm F V) (a : F) : SimpleGraph V :=
  SimpleGraph.addCayley (valueSet q a)

/-- Definitional unfolding of `repGraph`. -/
lemma repGraph_def (q : QuadraticForm F V) (a : F) :
    repGraph q a = SimpleGraph.addCayley (valueSet q a) := rfl

@[simp, grind =]
theorem repGraph_adj {q : QuadraticForm F V} {a : F} {x y : V} :
    (repGraph q a).Adj x y ↔ x ≠ y ∧ q (x - y) = a := by
  rw [repGraph_def, SimpleGraph.addCayley_adj]
  refine and_congr_right' ?_
  simp only [mem_valueSet, neg_add_eq_sub]
  refine ⟨fun h ↦ h.elim (fun h1 ↦ by rw [← neg_sub, QuadraticMap.map_neg]; exact h1) id,
    fun h ↦ Or.inr h⟩

/-- **Lemma 2.6 (`lem:cayley:connected`)**: the number of connected components of `G_{q, a}` equals
the subgroup index `[V : ⟨V_{q, a}⟩]`. -/
theorem natCard_connectedComponent_repGraph (q : QuadraticForm F V) (a : F) :
    Nat.card (repGraph q a).ConnectedComponent =
      (AddSubgroup.closure (valueSet q a)).index :=
  SimpleGraph.natCard_connectedComponent_addCayley (valueSet q a)

/-- **Lemma 2.6 (`lem:cayley:connected`, connectedness criterion)**: `G_{q, a}` is connected iff
`V_{q, a}` generates `V` as an additive group. -/
theorem connected_repGraph_iff_closure_eq_top (q : QuadraticForm F V) (a : F) :
    (repGraph q a).Connected ↔ AddSubgroup.closure (valueSet q a) = ⊤ :=
  SimpleGraph.connected_addCayley_iff_closure_eq_top (valueSet q a)

/-- An isometry `e : q₁.IsometryEquiv q₂` induces a graph isomorphism `G_{q₁, a} ≃g G_{q₂, a}`. -/
@[expose, nolint defsWithUnderscore]
def repGraphIsoOfIsometryEquiv {W : Type*} [AddCommGroup W] [Module F W]
    {q₁ : QuadraticForm F V} {q₂ : QuadraticForm F W} (e : q₁.IsometryEquiv q₂) (a : F) :
    repGraph q₁ a ≃g repGraph q₂ a :=
  SimpleGraph.addCayleyIsoOfImageEq e.toLinearEquiv.toAddEquiv <| by
    ext y
    simp only [Set.mem_image, mem_valueSet]
    refine ⟨?_, fun hy ↦ ⟨e.symm y, by rw [e.symm.map_app]; exact hy, e.apply_symm_apply y⟩⟩
    rintro ⟨x, hx, rfl⟩
    change q₂ (e x) = a
    rw [e.map_app]
    exact hx

/-- Equivalent quadratic forms induce isomorphic representation graphs. -/
theorem nonempty_repGraphIso_of_equivalent {W : Type*} [AddCommGroup W] [Module F W]
    {q₁ : QuadraticForm F V} {q₂ : QuadraticForm F W} (heq : q₁.Equivalent q₂) (a : F) :
    Nonempty (repGraph q₁ a ≃g repGraph q₂ a) :=
  let ⟨e⟩ := heq
  ⟨repGraphIsoOfIsometryEquiv e a⟩

/-- An affine isometry `x ↦ σ x + v` with `σ ∈ O(q)` and `v : V` acts as a graph automorphism of
`G_{q, a}`. -/
@[expose, nolint defsWithUnderscore] def affineIsoRepGraph (q : QuadraticForm F V) (a : F) (v : V)
    (σ : TauCeti.QuadraticMap.orthogonalGroup q) :
    repGraph q a ≃g repGraph q a :=
  (repGraphIsoOfIsometryEquiv
    ⟨(σ : V ≃ₗ[F] V), fun x ↦ TauCeti.QuadraticMap.map_app_of_mem_orthogonalGroup σ.2 x⟩ a).trans
    (SimpleGraph.addCayleyAddLeftIso (valueSet q a) v)

@[simp, grind =]
theorem affineIsoRepGraph_apply (q : QuadraticForm F V) (a : F) (v : V)
    (σ : TauCeti.QuadraticMap.orthogonalGroup q) (x : V) :
    affineIsoRepGraph q a v σ x = v + (σ : V ≃ₗ[F] V) x := rfl

/-- If `u ∈ q.similarityFactorGroup`, then `G_{q, a} ≃g G_{q, u * a}`. -/
theorem nonempty_repGraphIso_of_similarity {q : QuadraticForm F V} {u : Fˣ}
    (hu : u ∈ q.similarityFactorGroup) (a : F) :
    Nonempty (repGraph q a ≃g repGraph q ((u : F) * a)) := by
  obtain ⟨e⟩ := QuadraticMap.mem_similarityFactorGroup_iff.mp hu
  refine ⟨SimpleGraph.addCayleyIsoOfImageEq e.toLinearEquiv.toAddEquiv ?_⟩
  ext y
  simp only [Set.mem_image, mem_valueSet]
  refine ⟨?_, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
  · rintro ⟨x, hx, rfl⟩
    have h := e.map_app x
    change q (e x) = (u : F) * q x at h
    change q (e x) = (u : F) * a
    rw [h, hx]
  · have h := e.map_app (e.symm y)
    rw [e.apply_symm_apply] at h
    change q y = (u : F) * q (e.symm y) at h
    calc q (e.symm y) = (u : F)⁻¹ * ((u : F) * q (e.symm y)) := by
          rw [← mul_assoc, inv_mul_cancel₀ u.ne_zero, one_mul]
      _ = (u : F)⁻¹ * q y := by rw [← h]
      _ = a := by rw [hy, ← mul_assoc, inv_mul_cancel₀ u.ne_zero, one_mul]

end RepGraphDefs

end Papers.arxiv_2503_01721

end
