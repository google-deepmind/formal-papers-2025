module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliusz Banecki, "Homotopy properties of
   regular mappings into real retract rational varieties", arXiv:2505.11203 (arXiv:2505.11203v1),
   https://arxiv.org/abs/2505.11203, DOI: https://doi.org/10.1112/blms.70335. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.RetractRational.RegularMap
public import TauCeti.AlgebraicTopology.Sphere.CubeQuotient

/-!
# Pointed Real-Algebraic Unit Sphere and Algebraic Homotopy Classes

Topological and real-algebraic bridge (proved under standard Lean axioms) between
`HomotopyGroup (Fin n) Y y₀` and pointed continuous or regular maps out of the real algebraic unit
sphere `TauCeti.unitSphereLocus n ⊆ Fin (n + 1) → ℝ` based at `e = (1, 0, …, 0)`:

1. **Pointed unit sphere model**: `Papers.arxiv_2505_11203.unitSphereNorthPole`,
   `Papers.arxiv_2505_11203.unitSphereLocusHomeomorphSphere`,
   `Papers.arxiv_2505_11203.toUnitSphereMap`,
   `Papers.arxiv_2505_11203.genLoopEquivUnitSphereMap`,
   `Papers.arxiv_2505_11203.genLoop_homotopic_iff_toUnitSphereMap_homotopicRel`,
   `Papers.arxiv_2505_11203.mk_eq_one_iff_nullhomotopic_toUnitSphereMap`.
2. **Algebraic homotopy classes and reflection inverses**:
   `Papers.arxiv_2505_11203.algebraicHomotopyClassSet`,
   `Papers.arxiv_2505_11203.sphereHyperplaneSym`, exact compatibility with
   `GenLoop.symmAt 0`, and `Papers.arxiv_2505_11203.inv_mem_algebraicHomotopyClassSet`.

## Main declarations

- `Papers.arxiv_2505_11203.unitSphereNorthPole`,
  `Papers.arxiv_2505_11203.unitSphereLocusHomeomorphSphere`,
  `Papers.arxiv_2505_11203.homotopicRel_comp_homeomorph_iff`,
  `Papers.arxiv_2505_11203.toUnitSphereMap`,
  `Papers.arxiv_2505_11203.genLoopEquivUnitSphereMap`,
  `Papers.arxiv_2505_11203.genLoop_homotopic_iff_toUnitSphereMap_homotopicRel`,
  `Papers.arxiv_2505_11203.mk_eq_one_iff_nullhomotopic_toUnitSphereMap`
- `Papers.arxiv_2505_11203.algebraicHomotopyClassSet`,
  `Papers.arxiv_2505_11203.mem_algebraicHomotopyClassSet_iff`,
  `Papers.arxiv_2505_11203.one_mem_algebraicHomotopyClassSet`,
  `Papers.arxiv_2505_11203.sphereHyperplaneSym`,
  `Papers.arxiv_2505_11203.isRegularMap_sphereHyperplaneSym`,
  `Papers.arxiv_2505_11203.sphereHyperplaneSym_northPole`,
  `Papers.arxiv_2505_11203.toUnitSphereMap_symmAt_zero`,
  `Papers.arxiv_2505_11203.inv_mem_algebraicHomotopyClassSet`

## Source correspondence

Structured against Juliusz Banecki, *Homotopy properties of regular mappings into real retract
rational varieties*, `arXiv:2505.11203v1` (`v1.1.tex`):
- Section 1 (line 124, $\mathbb{S}^n$, $e = (1, 0, \dots, 0)$, $\pi_n^{\mathrm{alg}}(Y, y_0)$):
  `Papers.arxiv_2505_11203.unitSphereNorthPole`,
  `Papers.arxiv_2505_11203.unitSphereLocusHomeomorphSphere`,
  `Papers.arxiv_2505_11203.toUnitSphereMap`,
  `Papers.arxiv_2505_11203.genLoopEquivUnitSphereMap`,
  `Papers.arxiv_2505_11203.genLoop_homotopic_iff_toUnitSphereMap_homotopicRel`,
  `Papers.arxiv_2505_11203.algebraicHomotopyClassSet`,
  `Papers.arxiv_2505_11203.mem_algebraicHomotopyClassSet_iff`,
  `Papers.arxiv_2505_11203.one_mem_algebraicHomotopyClassSet`.
- Section 3 (line 272, hyperplane-symmetry inverse):
  `Papers.arxiv_2505_11203.sphereHyperplaneSym`,
  `Papers.arxiv_2505_11203.isRegularMap_sphereHyperplaneSym`,
  `Papers.arxiv_2505_11203.sphereHyperplaneSym_northPole`,
  `Papers.arxiv_2505_11203.inv_mem_algebraicHomotopyClassSet`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_11203

open MvPolynomial Metric Set Topology Topology.Homotopy
open scoped unitInterval

/-! ### 1. Pointed real-algebraic unit sphere and spherical homotopy equivalence -/

section PointedUnitSphere

/-- The north pole $e = (1, 0, \dots, 0)$ as a point of `TauCeti.unitSphereLocus n`. -/
def unitSphereNorthPole (n : ℕ) : TauCeti.unitSphereLocus n :=
  ⟨TauCeti.northPoleVec n, TauCeti.northPoleVec_mem_unitSphereLocus n⟩

/-- Definitional equality for `unitSphereNorthPole`. -/
theorem unitSphereNorthPole_def (n : ℕ) :
    unitSphereNorthPole n =
      ⟨TauCeti.northPoleVec n, TauCeti.northPoleVec_mem_unitSphereLocus n⟩ := by rfl

/-- The underlying coordinate vector of `unitSphereNorthPole n` is `TauCeti.northPoleVec n`. -/
@[simp, grind =]
theorem coe_unitSphereNorthPole (n : ℕ) :
    (unitSphereNorthPole n : Fin (n + 1) → ℝ) = TauCeti.northPoleVec n := by rfl

/-- The $0$-th coordinate of `unitSphereNorthPole n` is $1$. -/
theorem unitSphereNorthPole_zero (n : ℕ) : (unitSphereNorthPole n : Fin (n + 1) → ℝ) 0 = 1 := by
  rw [coe_unitSphereNorthPole, TauCeti.northPoleVec_zero]

/-- Every successor coordinate of `unitSphereNorthPole n` is $0$. -/
theorem unitSphereNorthPole_succ (n : ℕ) (j : Fin n) :
    (unitSphereNorthPole n : Fin (n + 1) → ℝ) j.succ = 0 := by
  rw [coe_unitSphereNorthPole, TauCeti.northPoleVec_succ]

/-- Explicit pointed homeomorphism from `TauCeti.unitSphereLocus n` to the $L^2$ unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1`, swapping coordinates `0` and `Fin.last n`
so that `unitSphereNorthPole n` maps to `TauCeti.sphereNorthPole n`. -/
def unitSphereLocusHomeomorphSphere (n : ℕ) :
    TauCeti.unitSphereLocus n ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 where
  toFun x :=
    ⟨WithLp.toLp 2 (x.1 ∘ Equiv.swap (0 : Fin (n + 1)) (Fin.last n)), by
      rw [TauCeti.mem_sphere_toLp_iff_mem_unitSphereLocus, TauCeti.mem_unitSphereLocus_iff]
      simpa [Function.comp_apply] using
        (Equiv.sum_comp (Equiv.swap (0 : Fin (n + 1)) (Fin.last n)) (fun k ↦ x.1 k ^ 2)).trans
          (TauCeti.mem_unitSphereLocus_iff.mp x.2)⟩
  invFun y :=
    ⟨y.1.ofLp ∘ Equiv.swap (0 : Fin (n + 1)) (Fin.last n), by
      have hy : y.1.ofLp ∈ TauCeti.unitSphereLocus n :=
        TauCeti.mem_sphere_toLp_iff_mem_unitSphereLocus.mp (by simp)
      rw [TauCeti.mem_unitSphereLocus_iff] at hy ⊢
      simpa [Function.comp_apply] using
        (Equiv.sum_comp (Equiv.swap (0 : Fin (n + 1)) (Fin.last n)) (fun k ↦ y.1.ofLp k ^ 2)).trans
          hy⟩
  left_inv x := by apply Subtype.ext; funext k; simp [Function.comp_apply]
  right_inv y := by apply Subtype.ext; ext k; simp [Function.comp_apply]
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) ↦ ℝ)).comp ?_) _
    exact continuous_pi fun k ↦
      (continuous_apply (Equiv.swap (0 : Fin (n + 1)) (Fin.last n) k)).comp continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk
    (continuous_pi fun k ↦ (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ)
      (Equiv.swap (0 : Fin (n + 1)) (Fin.last n) k)).comp continuous_subtype_val) _

/-- Definitional formula for the underlying `EuclideanSpace` vector of
`unitSphereLocusHomeomorphSphere n x`. -/
theorem unitSphereLocusHomeomorphSphere_def (n : ℕ) (x : TauCeti.unitSphereLocus n) :
    (unitSphereLocusHomeomorphSphere n x : EuclideanSpace ℝ (Fin (n + 1))) =
      WithLp.toLp 2 (x.1 ∘ Equiv.swap (0 : Fin (n + 1)) (Fin.last n)) := by rfl

/-- Coordinate evaluation of `unitSphereLocusHomeomorphSphere n`. -/
@[simp, grind =]
theorem unitSphereLocusHomeomorphSphere_apply_coord (n : ℕ) (x : TauCeti.unitSphereLocus n)
    (k : Fin (n + 1)) :
    (unitSphereLocusHomeomorphSphere n x : EuclideanSpace ℝ (Fin (n + 1))) k =
      x.1 (Equiv.swap (0 : Fin (n + 1)) (Fin.last n) k) := by rfl

/-- Coordinate evaluation of the inverse of `unitSphereLocusHomeomorphSphere n`. -/
@[simp, grind =]
theorem unitSphereLocusHomeomorphSphere_symm_apply_coord (n : ℕ)
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (k : Fin (n + 1)) :
    ((unitSphereLocusHomeomorphSphere n).symm y : Fin (n + 1) → ℝ) k =
      (y : EuclideanSpace ℝ (Fin (n + 1))) (Equiv.swap (0 : Fin (n + 1)) (Fin.last n) k) := by rfl

/-- `unitSphereLocusHomeomorphSphere n` sends `unitSphereNorthPole n` to
`TauCeti.sphereNorthPole n`. -/
@[simp, grind =]
theorem unitSphereLocusHomeomorphSphere_northPole (n : ℕ) :
    unitSphereLocusHomeomorphSphere n (unitSphereNorthPole n) = TauCeti.sphereNorthPole n := by
  apply Subtype.ext; ext k
  rw [unitSphereLocusHomeomorphSphere_apply_coord, coe_unitSphereNorthPole,
    TauCeti.coe_sphereNorthPole, PiLp.single_apply]
  by_cases hk : k = Fin.last n
  · subst hk; simp
  · rw [ite_eq_right (fun h ↦ absurd h hk)]
    have hne : Equiv.swap (0 : Fin (n + 1)) (Fin.last n) k ≠ 0 := fun h0 ↦
      hk (by simpa using congrArg (Equiv.swap (0 : Fin (n + 1)) (Fin.last n)) h0)
    obtain ⟨j, hj⟩ := Fin.eq_succ_of_ne_zero hne
    rw [hj, TauCeti.northPoleVec_succ]

/-- The inverse of `unitSphereLocusHomeomorphSphere n` sends `TauCeti.sphereNorthPole n` to
`unitSphereNorthPole n`. -/
@[simp, grind =]
theorem unitSphereLocusHomeomorphSphere_symm_sphereNorthPole (n : ℕ) :
    (unitSphereLocusHomeomorphSphere n).symm (TauCeti.sphereNorthPole n) =
      unitSphereNorthPole n :=
  (unitSphereLocusHomeomorphSphere n).symm_apply_eq.mpr
    (unitSphereLocusHomeomorphSphere_northPole n).symm

/-- Pointed homotopy relative to `{b₀}` is preserved and reflected under precomposition with a
pointed homeomorphism `e : A ≃ₜ B` sending `a₀` to `b₀`. -/
theorem homotopicRel_comp_homeomorph_iff {A B X : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace X] (e : A ≃ₜ B) {a₀ : A} {b₀ : B} (he : e a₀ = b₀)
    {f g : C(B, X)} :
    f.HomotopicRel g {b₀} ↔
      (f.comp ⟨e, e.continuous⟩).HomotopicRel (g.comp ⟨e, e.continuous⟩) {a₀} := by
  let eM : C(A, B) := ⟨e, e.continuous⟩; let eS : C(B, A) := ⟨e.symm, e.symm.continuous⟩
  have hpre : eM ⁻¹' {b₀} = {a₀} := by
    ext a; simp only [mem_preimage, mem_singleton_iff, ContinuousMap.coe_mk, eM]
    exact ⟨fun h ↦ e.injective (h.trans he.symm), fun h ↦ h ▸ he⟩
  have hpreS : eS ⁻¹' {a₀} = {b₀} := by
    ext b; simp only [mem_preimage, mem_singleton_iff, ContinuousMap.coe_mk, eS]
    exact ⟨fun h ↦ by simpa [he] using congrArg e h, fun h ↦ by simp [h, ← he]⟩
  constructor
  · intro h; simpa [hpre] using h.precomp eM
  · intro h
    have h' := h.precomp eS
    have hf : (f.comp eM).comp eS = f := by ext b; exact congrArg f (e.apply_symm_apply b)
    have hg : (g.comp eM).comp eS = g := by ext b; exact congrArg g (e.apply_symm_apply b)
    rw [hpreS, hf, hg] at h'; exact h'

variable {n : ℕ} [NeZero n] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X}
  {y₀ : Y}

/-- The pointed continuous map `TauCeti.unitSphereLocus n → X` associated to a generalized loop
`p : Ω^ (Fin n) X x₀`, obtained by pulling back `GenLoop.toSphere p` along
`unitSphereLocusHomeomorphSphere n`. -/
def toUnitSphereMap (p : Ω^ (Fin n) X x₀) : C(TauCeti.unitSphereLocus n, X) :=
  (GenLoop.toSphere p).comp
    ⟨unitSphereLocusHomeomorphSphere n, (unitSphereLocusHomeomorphSphere n).continuous⟩

/-- Definitional formula for `toUnitSphereMap`. -/
theorem toUnitSphereMap_def (p : Ω^ (Fin n) X x₀) :
    toUnitSphereMap p =
      (GenLoop.toSphere p).comp
        ⟨unitSphereLocusHomeomorphSphere n, (unitSphereLocusHomeomorphSphere n).continuous⟩ := by
  rfl

/-- Pointwise evaluation of `toUnitSphereMap`. -/
@[grind =]
theorem toUnitSphereMap_apply (p : Ω^ (Fin n) X x₀) (x : TauCeti.unitSphereLocus n) :
    toUnitSphereMap p x = GenLoop.toSphere p (unitSphereLocusHomeomorphSphere n x) := by rfl

/-- `toUnitSphereMap p` sends `unitSphereNorthPole n` to the basepoint `x₀`. -/
@[simp, grind =]
theorem toUnitSphereMap_northPole (p : Ω^ (Fin n) X x₀) :
    toUnitSphereMap p (unitSphereNorthPole n) = x₀ := by
  rw [toUnitSphereMap_apply, unitSphereLocusHomeomorphSphere_northPole,
    GenLoop.toSphere_sphereNorthPole]

/-- The constant generalized loop maps to the constant map on `TauCeti.unitSphereLocus n`. -/
@[simp]
theorem toUnitSphereMap_const :
    toUnitSphereMap (GenLoop.const : Ω^ (Fin n) X x₀) = ContinuousMap.const _ x₀ := by
  ext x; rw [toUnitSphereMap_apply, GenLoop.toSphere_const]; rfl

/-- Naturality of `toUnitSphereMap` under based continuous maps. -/
@[simp]
theorem toUnitSphereMap_map (φ : C(X, Y)) (hφ : φ x₀ = y₀) (p : Ω^ (Fin n) X x₀) :
    toUnitSphereMap (GenLoop.map φ hφ p) = φ.comp (toUnitSphereMap p) := by
  ext x; rw [toUnitSphereMap_apply, GenLoop.toSphere_map]; rfl

variable (n X x₀) in
/-- Bijection between generalized loops `Ω^ (Fin n) X x₀` and pointed continuous maps
`(TauCeti.unitSphereLocus n, unitSphereNorthPole n) → (X, x₀)`. -/
def genLoopEquivUnitSphereMap :
    Ω^ (Fin n) X x₀ ≃
      {f : C(TauCeti.unitSphereLocus n, X) // f (unitSphereNorthPole n) = x₀} where
  toFun p := ⟨toUnitSphereMap p, toUnitSphereMap_northPole p⟩
  invFun f :=
    (GenLoop.sphereEquiv n X x₀).symm
      ⟨f.1.comp ⟨(unitSphereLocusHomeomorphSphere n).symm,
        (unitSphereLocusHomeomorphSphere n).symm.continuous⟩, by simp [f.2]⟩
  left_inv p := by
    apply (GenLoop.sphereEquiv n X x₀).injective
    apply Subtype.ext; ext s; simp [toUnitSphereMap_apply]
  right_inv f := by
    apply Subtype.ext; ext x
    rw [toUnitSphereMap_apply, ← GenLoop.coe_sphereEquiv_apply, Equiv.apply_symm_apply]
    exact congrArg f.1 ((unitSphereLocusHomeomorphSphere n).symm_apply_apply x)

/-- Definitional formula for `genLoopEquivUnitSphereMap`. -/
theorem genLoopEquivUnitSphereMap_def (p : Ω^ (Fin n) X x₀) :
    genLoopEquivUnitSphereMap n X x₀ p = ⟨toUnitSphereMap p, toUnitSphereMap_northPole p⟩ := by rfl

/-- The underlying continuous map of `genLoopEquivUnitSphereMap n X x₀ p` is
`toUnitSphereMap p`. -/
@[simp, grind =]
theorem coe_genLoopEquivUnitSphereMap_apply (p : Ω^ (Fin n) X x₀) :
    (genLoopEquivUnitSphereMap n X x₀ p).1 = toUnitSphereMap p := by rfl

/-- Evaluating `toUnitSphereMap` on the inverse of `genLoopEquivUnitSphereMap` recovers the
pointed continuous map. -/
@[simp, grind =]
theorem toUnitSphereMap_genLoopEquivUnitSphereMap_symm
    (f : {f : C(TauCeti.unitSphereLocus n, X) // f (unitSphereNorthPole n) = x₀}) :
    toUnitSphereMap ((genLoopEquivUnitSphereMap n X x₀).symm f) = f.1 :=
  congrArg Subtype.val ((genLoopEquivUnitSphereMap n X x₀).apply_symm_apply f)

/-- Pointwise evaluation of `(genLoopEquivUnitSphereMap n X x₀).symm f` on `I^(Fin n)`. -/
@[simp]
theorem genLoopEquivUnitSphereMap_symm_apply
    (f : {f : C(TauCeti.unitSphereLocus n, X) // f (unitSphereNorthPole n) = x₀}) (z : I^(Fin n)) :
    (genLoopEquivUnitSphereMap n X x₀).symm f z =
      f.1 ((unitSphereLocusHomeomorphSphere n).symm (TauCeti.cubeToSphere n z)) :=
  GenLoop.sphereEquiv_symm_apply_apply _ z

/-- Two generalized loops in `Ω^ (Fin n) X x₀` are homotopic relative to the cube boundary iff
their pointed unit-sphere maps are homotopic relative to `{unitSphereNorthPole n}`. -/
theorem genLoop_homotopic_iff_toUnitSphereMap_homotopicRel {p q : Ω^ (Fin n) X x₀} :
    GenLoop.Homotopic p q ↔
      (toUnitSphereMap p).HomotopicRel (toUnitSphereMap q) {unitSphereNorthPole n} := by
  rw [GenLoop.homotopic_iff_toSphere,
    homotopicRel_comp_homeomorph_iff (unitSphereLocusHomeomorphSphere n)
      (unitSphereLocusHomeomorphSphere_northPole n)]
  rfl

/-- A homotopy class `⟦p⟧ : HomotopyGroup (Fin n) X x₀` is trivial iff `toUnitSphereMap p` is
freely null-homotopic. -/
theorem mk_eq_one_iff_nullhomotopic_toUnitSphereMap (p : Ω^ (Fin n) X x₀) :
    (⟦p⟧ : HomotopyGroup (Fin n) X x₀) = (1 : HomotopyGroup (Fin n) X x₀) ↔
      (toUnitSphereMap p).Nullhomotopic := by
  rw [HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere]
  let eM : C(TauCeti.unitSphereLocus n, Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    ⟨unitSphereLocusHomeomorphSphere n, (unitSphereLocusHomeomorphSphere n).continuous⟩
  let eS : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, TauCeti.unitSphereLocus n) :=
    ⟨(unitSphereLocusHomeomorphSphere n).symm, (unitSphereLocusHomeomorphSphere n).symm.continuous⟩
  refine ⟨fun h ↦ h.comp_left eM, fun h ↦ ?_⟩
  have hcomp := h.comp_left eS
  have hEq : (toUnitSphereMap p).comp eS = GenLoop.toSphere p := by
    ext s; simp [toUnitSphereMap_apply, eS]
  rw [hEq] at hcomp; exact hcomp

end PointedUnitSphere

/-! ### 2. Algebraic homotopy classes and hyperplane-reflection inverses -/

section AlgebraicHomotopyClasses

/-- The set $\pi_n^{\mathrm{alg}}(Y, y_0)$ of algebraic homotopy classes in
`HomotopyGroup (Fin n) Y y₀`, consisting of classes represented under
`genLoopEquivUnitSphereMap` by a regular map `f : TauCeti.unitSphereLocus n → Y` sending
`unitSphereNorthPole n` to `y₀`. -/
def algebraicHomotopyClassSet (n : ℕ) [NeZero n] {ι : Type*} (Y : Set (ι → ℝ)) (y₀ : Y) :
    Set (HomotopyGroup (Fin n) Y y₀) :=
  {α | ∃ (f : TauCeti.unitSphereLocus n → Y) (hf : IsRegularMap f)
    (hf₀ : f (unitSphereNorthPole n) = y₀),
    (⟦(genLoopEquivUnitSphereMap n Y y₀).symm ⟨⟨f, hf.continuous⟩, hf₀⟩⟧ :
      HomotopyGroup (Fin n) Y y₀) = α}

/-- Definitional equality for `algebraicHomotopyClassSet`. -/
theorem algebraicHomotopyClassSet_def (n : ℕ) [NeZero n] {ι : Type*} (Y : Set (ι → ℝ)) (y₀ : Y) :
    algebraicHomotopyClassSet n Y y₀ =
      {α | ∃ (f : TauCeti.unitSphereLocus n → Y) (hf : IsRegularMap f)
        (hf₀ : f (unitSphereNorthPole n) = y₀),
        (⟦(genLoopEquivUnitSphereMap n Y y₀).symm ⟨⟨f, hf.continuous⟩, hf₀⟩⟧ :
          HomotopyGroup (Fin n) Y y₀) = α} := by rfl

/-- Membership characterization for `algebraicHomotopyClassSet`. -/
@[simp, grind =]
theorem mem_algebraicHomotopyClassSet_iff {n : ℕ} [NeZero n] {ι : Type*} {Y : Set (ι → ℝ)}
    {y₀ : Y} {α : HomotopyGroup (Fin n) Y y₀} :
    α ∈ algebraicHomotopyClassSet n Y y₀ ↔
      ∃ (f : TauCeti.unitSphereLocus n → Y) (hf : IsRegularMap f)
        (hf₀ : f (unitSphereNorthPole n) = y₀),
        (⟦(genLoopEquivUnitSphereMap n Y y₀).symm ⟨⟨f, hf.continuous⟩, hf₀⟩⟧ :
          HomotopyGroup (Fin n) Y y₀) = α := Iff.rfl

/-- Generalized-loop characterization of membership in `algebraicHomotopyClassSet`. -/
theorem mem_algebraicHomotopyClassSet_iff_exists_genLoop {n : ℕ} [NeZero n] {ι : Type*}
    {Y : Set (ι → ℝ)} {y₀ : Y} {α : HomotopyGroup (Fin n) Y y₀} :
    α ∈ algebraicHomotopyClassSet n Y y₀ ↔
      ∃ p : Ω^ (Fin n) Y y₀,
        (⟦p⟧ : HomotopyGroup (Fin n) Y y₀) = α ∧ IsRegularMap (toUnitSphereMap p) := by
  constructor
  · rintro ⟨f, hf, hf₀, rfl⟩
    exact ⟨(genLoopEquivUnitSphereMap n Y y₀).symm ⟨⟨f, hf.continuous⟩, hf₀⟩, rfl, by
      simpa [toUnitSphereMap_genLoopEquivUnitSphereMap_symm] using hf⟩
  · rintro ⟨p, rfl, hp⟩
    refine ⟨toUnitSphereMap p, hp, toUnitSphereMap_northPole p, ?_⟩
    exact congrArg Quotient.mk' ((genLoopEquivUnitSphereMap n Y y₀).symm_apply_apply p)

/-- A quotient class `⟦p⟧` belongs to `algebraicHomotopyClassSet n Y y₀` iff `toUnitSphereMap p` is
homotopic relative to `{unitSphereNorthPole n}` to a regular map. -/
theorem mk_mem_algebraicHomotopyClassSet_iff {n : ℕ} [NeZero n] {ι : Type*} {Y : Set (ι → ℝ)}
    {y₀ : Y} (p : Ω^ (Fin n) Y y₀) :
    (⟦p⟧ : HomotopyGroup (Fin n) Y y₀) ∈ algebraicHomotopyClassSet n Y y₀ ↔
      ∃ (f : TauCeti.unitSphereLocus n → Y) (hf : IsRegularMap f),
        f (unitSphereNorthPole n) = y₀ ∧
          (⟨f, hf.continuous⟩ : C(TauCeti.unitSphereLocus n, Y)).HomotopicRel
            (toUnitSphereMap p) {unitSphereNorthPole n} := by
  let α : HomotopyGroup (Fin n) Y y₀ := ⟦p⟧
  change α ∈ algebraicHomotopyClassSet n Y y₀ ↔ _
  rw [mem_algebraicHomotopyClassSet_iff]
  constructor
  · rintro ⟨f, hf, hf₀, hq⟩
    have hhom : GenLoop.Homotopic
        ((genLoopEquivUnitSphereMap n Y y₀).symm ⟨⟨f, hf.continuous⟩, hf₀⟩) p := Quotient.exact hq
    rw [genLoop_homotopic_iff_toUnitSphereMap_homotopicRel,
      toUnitSphereMap_genLoopEquivUnitSphereMap_symm] at hhom
    exact ⟨f, hf, hf₀, hhom⟩
  · rintro ⟨f, hf, hf₀, hhom⟩
    refine ⟨f, hf, hf₀, Quotient.sound ?_⟩
    change GenLoop.Homotopic
      ((genLoopEquivUnitSphereMap n Y y₀).symm ⟨⟨f, hf.continuous⟩, hf₀⟩) p
    rwa [genLoop_homotopic_iff_toUnitSphereMap_homotopicRel,
      toUnitSphereMap_genLoopEquivUnitSphereMap_symm]

/-- The identity element `1 : HomotopyGroup (Fin n) Y y₀` is an algebraic homotopy class,
represented by the constant regular map at `y₀`. -/
theorem one_mem_algebraicHomotopyClassSet (n : ℕ) [NeZero n] {ι : Type*} (Y : Set (ι → ℝ))
    (y₀ : Y) : (1 : HomotopyGroup (Fin n) Y y₀) ∈ algebraicHomotopyClassSet n Y y₀ := by
  rw [mem_algebraicHomotopyClassSet_iff_exists_genLoop]
  exact ⟨GenLoop.const, rfl, by rw [toUnitSphereMap_const]; exact IsRegularMap.const y₀⟩

/-- Reflection of `TauCeti.unitSphereLocus n` across the hyperplane $x_n = 0$, negating the last
coordinate `Fin.last n` (and fixing `unitSphereNorthPole n` whenever `n ≠ 0`). -/
def sphereHyperplaneSym (n : ℕ) :
    TauCeti.unitSphereLocus n → TauCeti.unitSphereLocus n :=
  fun x ↦
    ⟨fun k ↦ if k = Fin.last n then -x.1 (Fin.last n) else x.1 k, by
      rw [TauCeti.mem_unitSphereLocus_iff, ← TauCeti.mem_unitSphereLocus_iff.mp x.2]
      exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k = Fin.last n <;> simp [hk]⟩

/-- Definitional equality for `sphereHyperplaneSym`. -/
theorem sphereHyperplaneSym_def (n : ℕ) (x : TauCeti.unitSphereLocus n) :
    sphereHyperplaneSym n x =
      ⟨fun k ↦ if k = Fin.last n then -x.1 (Fin.last n) else x.1 k, by
        rw [TauCeti.mem_unitSphereLocus_iff, ← TauCeti.mem_unitSphereLocus_iff.mp x.2]
        exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k = Fin.last n <;> simp [hk]⟩ := by
  rfl

/-- Coordinate evaluation of `sphereHyperplaneSym n`. -/
@[simp, grind =]
theorem sphereHyperplaneSym_apply_coord (n : ℕ) (x : TauCeti.unitSphereLocus n)
    (k : Fin (n + 1)) :
    (sphereHyperplaneSym n x : Fin (n + 1) → ℝ) k =
      if k = Fin.last n then -x.1 (Fin.last n) else x.1 k := by rfl

/-- `sphereHyperplaneSym n` fixes `unitSphereNorthPole n` when `n ≠ 0`. -/
@[simp, grind =]
theorem sphereHyperplaneSym_northPole (n : ℕ) [NeZero n] :
    sphereHyperplaneSym n (unitSphereNorthPole n) = unitSphereNorthPole n := by
  apply Subtype.ext; funext k; rw [sphereHyperplaneSym_apply_coord]
  by_cases hk : k = Fin.last n
  · subst hk
    have hne : Fin.last n ≠ (0 : Fin (n + 1)) := fun h0 ↦
      NeZero.ne n (by simpa using congrArg Fin.val h0)
    obtain ⟨j, hj⟩ := Fin.eq_succ_of_ne_zero hne
    simp [hj]
  · simp [hk]

/-- `sphereHyperplaneSym n` is an involution. -/
@[simp]
theorem sphereHyperplaneSym_involutive (n : ℕ) (x : TauCeti.unitSphereLocus n) :
    sphereHyperplaneSym n (sphereHyperplaneSym n x) = x := by
  apply Subtype.ext; funext k; by_cases hk : k = Fin.last n <;> simp [hk]

/-- `sphereHyperplaneSym n` is a regular map. -/
theorem isRegularMap_sphereHyperplaneSym (n : ℕ) :
    IsRegularMap (sphereHyperplaneSym n) := fun k ↦ by
  by_cases hk : k = Fin.last n
  · subst hk; exact (IsRegularFunction.coord (Fin.last n)).neg.congr fun x ↦ by simp
  · exact (IsRegularFunction.coord k).congr fun x ↦ by simp [hk]

private def cubeReflect0 {n : ℕ} [NeZero n] (z : I^(Fin n)) : I^(Fin n) :=
  fun j ↦ if j = 0 then unitInterval.symm (z 0) else z j

private def piReflect0 {n : ℕ} [NeZero n] (v : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ if j = 0 then -v 0 else v j

private def eucReflect0 {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (piReflect0 x.ofLp)

private lemma piReflect0_involutive {n : ℕ} [NeZero n] (v : Fin n → ℝ) :
    piReflect0 (piReflect0 v) = v := funext fun j ↦ by by_cases hj : j = 0 <;> simp [piReflect0, hj]

private lemma piReflect0_smul {n : ℕ} [NeZero n] (c : ℝ) (v : Fin n → ℝ) :
    piReflect0 (c • v) = c • piReflect0 v :=
  funext fun j ↦ by by_cases hj : j = 0 <;> simp [piReflect0, hj]

private lemma norm_piReflect0 {n : ℕ} [NeZero n] (v : Fin n → ℝ) : ‖piReflect0 v‖ = ‖v‖ := by
  have hle : ∀ w : Fin n → ℝ, ‖piReflect0 w‖ ≤ ‖w‖ := fun w ↦
    (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun j ↦ by
      by_cases hj : j = 0
      · subst hj; simpa [piReflect0] using norm_le_pi_norm w 0
      · simpa [piReflect0, hj] using norm_le_pi_norm w j
  exact le_antisymm (hle v) (by simpa [piReflect0_involutive] using hle (piReflect0 v))

private lemma norm_eucReflect0 {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    ‖eucReflect0 x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
    by_cases hj : j = 0 <;> simp [eucReflect0, piReflect0, hj]

private lemma gauge_piReflect0 {n : ℕ} [NeZero n] {s : Set (Fin n → ℝ)}
    (hs : ∀ u, piReflect0 u ∈ s ↔ u ∈ s) (w : Fin n → ℝ) :
    gauge s (piReflect0 w) = gauge s w := by
  rw [gauge_def, gauge_def]; congr 1; ext r
  simp only [mem_ofPred_eq, Set.mem_smul_set]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨u, hu, heq⟩
    exact ⟨piReflect0 u, (hs u).2 hu,
      (piReflect0_smul r u).symm.trans ((congrArg piReflect0 heq).trans (piReflect0_involutive w))⟩
  · rintro ⟨u, hu, heq⟩
    exact ⟨piReflect0 u, (hs u).2 hu, (piReflect0_smul r u).symm.trans (congrArg piReflect0 heq)⟩

private lemma unitBallHomeomorph_eucReflect0 {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    (EuclideanSpace.equiv (Fin n) ℝ).unitBallHomeomorph (eucReflect0 x) =
      piReflect0 ((EuclideanSpace.equiv (Fin n) ℝ).unitBallHomeomorph x) := by
  let L := EuclideanSpace.equiv (Fin n) ℝ
  have hL : ∀ y : EuclideanSpace ℝ (Fin n), L (eucReflect0 y) = piReflect0 (L y) := fun _ ↦ rfl
  have hs₁ : ∀ u, piReflect0 u ∈ L '' closedBall 0 1 ↔ u ∈ L '' closedBall 0 1 := fun u ↦ by
    constructor
    · rintro ⟨y, hy, hyu⟩
      exact ⟨eucReflect0 y,
        mem_closedBall_zero_iff.2 (by rw [norm_eucReflect0]; exact mem_closedBall_zero_iff.1 hy),
        by rw [hL, hyu, piReflect0_involutive]⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨eucReflect0 y,
        mem_closedBall_zero_iff.2 (by rw [norm_eucReflect0]; exact mem_closedBall_zero_iff.1 hy),
        (hL y).symm⟩
  have hs₂ : ∀ u, piReflect0 u ∈ closedBall (0 : Fin n → ℝ) 1 ↔
      u ∈ closedBall (0 : Fin n → ℝ) 1 := fun u ↦ by simp [norm_piReflect0]
  rw [ContinuousLinearEquiv.unitBallHomeomorph_apply,
    ContinuousLinearEquiv.unitBallHomeomorph_apply, hL, gaugeRescale_def, gaugeRescale_def,
    gauge_piReflect0 hs₁, gauge_piReflect0 hs₂, piReflect0_smul]

private lemma diskHomeomorphCube_symm_cubeReflect0 {n : ℕ} [NeZero n] (z : I^(Fin n)) :
    (((TauCeti.diskHomeomorphCube.{0} n).symm (cubeReflect0 z) :
        ULift.{0} (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
        EuclideanSpace ℝ (Fin n)) =
      eucReflect0 (((TauCeti.diskHomeomorphCube.{0} n).symm z :
        ULift.{0} (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
        EuclideanSpace ℝ (Fin n)) := by
  set d : TopCat.disk.{0} n := (TauCeti.diskHomeomorphCube.{0} n).symm z
  let d' : TopCat.disk.{0} n := ULift.up ⟨eucReflect0 d.down.1,
    mem_closedBall_zero_iff.2 (by rw [norm_eucReflect0]; exact mem_closedBall_zero_iff.1 d.down.2)⟩
  suffices hEq : (TauCeti.diskHomeomorphCube.{0} n).symm (cubeReflect0 z) = d' by
    exact congrArg (fun u : TopCat.disk.{0} n ↦ (u.down : EuclideanSpace ℝ (Fin n))) hEq
  rw [Homeomorph.symm_apply_eq]
  apply (TauCeti.cubeHomeomorphClosedBall (Fin n)).injective; apply Subtype.ext; funext j
  have hL : (TauCeti.cubeHomeomorphClosedBall (Fin n) (TauCeti.diskHomeomorphCube.{0} n d') :
      Fin n → ℝ) = (TauCeti.diskHomeomorphClosedBall.{0} n d' : Fin n → ℝ) := by
    rw [TauCeti.diskHomeomorphCube_apply, Homeomorph.apply_symm_apply]
  have hR : (TauCeti.cubeHomeomorphClosedBall (Fin n) (cubeReflect0 z) : Fin n → ℝ) =
      piReflect0 (TauCeti.cubeHomeomorphClosedBall (Fin n) z : Fin n → ℝ) := funext fun i ↦ by
    rw [TauCeti.coe_cubeHomeomorphClosedBall_apply]
    by_cases hi : i = 0
    · subst hi
      simp only [cubeReflect0, ↓reduceIte, unitInterval.coe_symm_eq, piReflect0,
        TauCeti.coe_cubeHomeomorphClosedBall_apply]; ring
    · simp [cubeReflect0, piReflect0, hi]
  have hz : (TauCeti.cubeHomeomorphClosedBall (Fin n) z : Fin n → ℝ) =
      (TauCeti.diskHomeomorphClosedBall.{0} n d : Fin n → ℝ) := by
    rw [← (TauCeti.diskHomeomorphCube.{0} n).apply_symm_apply z, TauCeti.diskHomeomorphCube_apply,
      Homeomorph.apply_symm_apply]
  have hcomb : (TauCeti.diskHomeomorphClosedBall.{0} n d' : Fin n → ℝ) =
      piReflect0 (TauCeti.diskHomeomorphClosedBall.{0} n d : Fin n → ℝ) := by
    rw [TauCeti.coe_diskHomeomorphClosedBall_apply, TauCeti.coe_diskHomeomorphClosedBall_apply]
    exact unitBallHomeomorph_eucReflect0 d.down.1
  exact congrFun (hR.trans (by rw [hz, ← hcomb, ← hL])) j

private lemma symm_cubeToSphere_cubeReflect0 {n : ℕ} [NeZero n] (z : I^(Fin n)) :
    (unitSphereLocusHomeomorphSphere n).symm (TauCeti.cubeToSphere n (cubeReflect0 z)) =
      sphereHyperplaneSym n
        ((unitSphereLocusHomeomorphSphere n).symm (TauCeti.cubeToSphere n z)) := by
  apply Subtype.ext; funext k
  rw [unitSphereLocusHomeomorphSphere_symm_apply_coord, sphereHyperplaneSym_apply_coord,
    unitSphereLocusHomeomorphSphere_symm_apply_coord,
    unitSphereLocusHomeomorphSphere_symm_apply_coord]
  set x := ((TauCeti.diskHomeomorphCube.{0} n).symm z).down
  set x' := ((TauCeti.diskHomeomorphCube.{0} n).symm (cubeReflect0 z)).down
  have hx' : (x' : EuclideanSpace ℝ (Fin n)) = eucReflect0 x :=
    diskHomeomorphCube_symm_cubeReflect0 z
  have hnorm : ‖(x' : EuclideanSpace ℝ (Fin n))‖ = ‖(x : EuclideanSpace ℝ (Fin n))‖ := by
    rw [hx', norm_eucReflect0]
  have h0cast : (0 : Fin n).castSucc = (0 : Fin (n + 1)) := Fin.ext (by simp)
  by_cases hk : k = Fin.last n
  · subst hk
    simp only [Equiv.swap_apply_right, ↓reduceIte, TauCeti.cubeToSphere_apply, ← h0cast]
    rw [TauCeti.closedBallToSphere_apply_castSucc, TauCeti.closedBallToSphere_apply_castSucc,
      hnorm, hx']
    change 2 * √(1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) * piReflect0 x.1.ofLp 0 =
      -(2 * √(1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) * x.1 0)
    simp only [piReflect0, ↓reduceIte]
    change 2 * √(1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) * -(x.1 0) = _; ring
  · rw [ite_eq_right (fun h ↦ absurd h hk)]
    set m : Fin (n + 1) := Equiv.swap (0 : Fin (n + 1)) (Fin.last n) k
    have hm0 : m ≠ 0 := fun h0 ↦
      hk (by simpa [m] using congrArg (Equiv.swap (0 : Fin (n + 1)) (Fin.last n)) h0)
    change (TauCeti.cubeToSphere n (cubeReflect0 z) : EuclideanSpace ℝ (Fin (n + 1))) m =
      (TauCeti.cubeToSphere n z : EuclideanSpace ℝ (Fin (n + 1))) m
    rw [TauCeti.cubeToSphere_apply, TauCeti.cubeToSphere_apply]
    revert hm0
    refine Fin.lastCases ?_ (fun i hi ↦ ?_) m
    · intro _
      rw [TauCeti.closedBallToSphere_apply_last, TauCeti.closedBallToSphere_apply_last, hnorm]
    · have hi0 : i ≠ 0 := fun h ↦ hi (by rw [h, h0cast])
      rw [TauCeti.closedBallToSphere_apply_castSucc, TauCeti.closedBallToSphere_apply_castSucc,
        hnorm, hx']
      change 2 * √(1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) * piReflect0 x.1.ofLp i =
        2 * √(1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) * x.1 i
      simp only [piReflect0, ite_eq_right (fun h ↦ absurd h hi0)]

/-- Reversing the $0$-th cube coordinate of a generalized loop `p` corresponds on
`TauCeti.unitSphereLocus n` to precomposing `toUnitSphereMap p` with `sphereHyperplaneSym n`. -/
theorem toUnitSphereMap_symmAt_zero {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X] {x₀ : X}
    (p : Ω^ (Fin n) X x₀) :
    toUnitSphereMap (GenLoop.symmAt (0 : Fin n) p) =
      (toUnitSphereMap p).comp
        ⟨sphereHyperplaneSym n, (isRegularMap_sphereHyperplaneSym n).continuous⟩ := by
  ext u
  obtain ⟨z, hz⟩ := TauCeti.cubeToSphere_surjective n (unitSphereLocusHomeomorphSphere n u)
  have hu : u = (unitSphereLocusHomeomorphSphere n).symm (TauCeti.cubeToSphere n z) := by
    rw [hz, Homeomorph.symm_apply_apply]
  rw [toUnitSphereMap_apply, ← hz, GenLoop.toSphere_cubeToSphere]
  change p (cubeReflect0 z) = toUnitSphereMap p (sphereHyperplaneSym n u)
  rw [← GenLoop.toSphere_cubeToSphere p (cubeReflect0 z), toUnitSphereMap_apply, hu,
    ← symm_cubeToSphere_cubeReflect0 z, Homeomorph.apply_symm_apply]

/-- For every `n ≥ 1`, `algebraicHomotopyClassSet n Y y₀` is closed under group inverses in
`HomotopyGroup (Fin n) Y y₀`. -/
theorem inv_mem_algebraicHomotopyClassSet {n : ℕ} [NeZero n] {ι : Type*} {Y : Set (ι → ℝ)}
    {y₀ : Y} {α : HomotopyGroup (Fin n) Y y₀} (hα : α ∈ algebraicHomotopyClassSet n Y y₀) :
    α⁻¹ ∈ algebraicHomotopyClassSet n Y y₀ := by
  rw [mem_algebraicHomotopyClassSet_iff_exists_genLoop] at hα ⊢
  obtain ⟨p, rfl, hp⟩ := hα
  refine ⟨GenLoop.symmAt (0 : Fin n) p, (HomotopyGroup.inv_spec (i := (0 : Fin n))).symm, ?_⟩
  rw [toUnitSphereMap_symmAt_zero]
  exact hp.comp (isRegularMap_sphereHyperplaneSym n)

end AlgebraicHomotopyClasses

end Papers.arxiv_2505_11203
