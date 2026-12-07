module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anwar Al Ghabra, Benjamin Piché, Vasilisa
   Shramchenko, "Triangular isomonodromic solutions to a Fuchsian system from superelliptic
   curves", arXiv:2507.10692 (v3), https://arxiv.org/abs/2507.10692. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.RiemannSurfaceIntegral
public import PaperLib.Analysis.Complex.SuperellipticCurve
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Papers.arxiv_2507_10692.PartitionMatrix

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Geometry.Manifold.Complex.Chart
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Fuchsian Systems, Schlesinger Equations, and Superelliptic Solutions (`arXiv:2507.10692v3`)

Formalization of the matrix Fuchsian system, the Schlesinger equations, meromorphic differentials
`Ω_i^{(j)}(a)` on compact superelliptic Riemann surfaces, canonical holomorphic deformation of
affine `1`-cycles, and upper-triangular Schlesinger solutions from Anwar Al Ghabra, Benjamin
Piché, and Vasilisa Shramchenko, *Triangular isomonodromic solutions to a Fuchsian system from
superelliptic curves*, `arXiv:2507.10692v3`.

## Source correspondence

* Section 1, Eq. `\label{fuchsyst1}`: `IsFuchsianSolution`, `IsFundamentalFuchsianSolution`.
* Section 2 (`\label{sect_setup}`), Eqs. `\label{Schlesinger}`, `\label{introSchle}`,
  `\label{diffmero}`: `IsSchlesingerSolution`, `omegaDiff`.
* Section 2, Theorem 1 (`\label{thmDGS}`), Eqs. `\label{condetoile}`, `\label{bi}`:
  `schlesingerMatrix`, `schlesingerMatrix_diag_sub_succ`, `commutator_schlesingerMatrix`,
  `deformClosedCurve`, `deformComplexCycle`, `deformBall`,
  `schlesingerMatrix_isSchlesingerSolution`.
* Section 2, Remark on `B^{(\infty)}`: `sum_schlesingerMatrix_offDiag_eq_zero`,
  `neg_sum_schlesingerMatrix_eq_diagonal`.
-/

public section

namespace Papers.arxiv_2507_10692

open Complex Filter IsManifold MeasureTheory Metric RiemannSurface Set Topology
open TauCeti.RiemannSurface (OneForm)
open scoped BigOperators Interval Manifold
private lemma oneForm_smul_apply {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (f : X → ℂ) (ω : OneForm X) (x : X) : (f • ω) x = f x • ω x := rfl

/-! ### Fuchsian and Schlesinger systems -/

section Fuchsian
variable {N p : ℕ} (a : Fin N → ℂ) (B : Fin N → Matrix (Fin p) (Fin p) ℂ)
  (U : Set ℂ) (Φ : ℂ → Matrix (Fin p) (Fin p) ℂ)

/-- A matrix function `Φ : ℂ → Matrix (Fin p) (Fin p) ℂ` solves the Fuchsian system
`dΦ/dz = (∑ i, (z - a_i)⁻¹ • B_i) * Φ` on `U` (Eq. `\label{fuchsyst1}`). -/
def IsFuchsianSolution : Prop := ∀ z ∈ U, ∀ k l : Fin p,
  HasDerivAt (fun w ↦ Φ w k l) (((∑ i : Fin N, (z - a i)⁻¹ • B i) * Φ z) k l) z
theorem isFuchsianSolution_def : IsFuchsianSolution a B U Φ = (∀ z ∈ U, ∀ k l : Fin p,
    HasDerivAt (fun w ↦ Φ w k l) (((∑ i : Fin N, (z - a i)⁻¹ • B i) * Φ z) k l) z) := by rfl
theorem isFuchsianSolution_iff : IsFuchsianSolution a B U Φ ↔ ∀ z ∈ U, ∀ k l : Fin p,
    HasDerivAt (fun w ↦ Φ w k l) (((∑ i : Fin N, (z - a i)⁻¹ • B i) * Φ z) k l) z := by rfl

/-- A fundamental solution to the Fuchsian system (Eq. `\label{fuchsyst1}`): a solution `Φ` on `U`
that is invertible at every point of `U`. -/
def IsFundamentalFuchsianSolution : Prop := IsFuchsianSolution a B U Φ ∧ ∀ z ∈ U, IsUnit (Φ z)
theorem isFundamentalFuchsianSolution_def : IsFundamentalFuchsianSolution a B U Φ =
    (IsFuchsianSolution a B U Φ ∧ ∀ z ∈ U, IsUnit (Φ z)) := by rfl
@[simp] theorem isFundamentalFuchsianSolution_iff : IsFundamentalFuchsianSolution a B U Φ ↔
    IsFuchsianSolution a B U Φ ∧ ∀ z ∈ U, IsUnit (Φ z) := by rfl

end Fuchsian

section Schlesinger
variable {N p : ℕ} (D : Set (Fin N → ℂ)) (B : (Fin N → ℂ) → Fin N → Matrix (Fin p) (Fin p) ℂ)

/-- A family of `p × p` matrices `B a i` on `D ⊆ ℂ^N` solves the Schlesinger system
(Eqs. `\label{Schlesinger}`, `\label{introSchle}`). -/
def IsSchlesingerSolution : Prop := ∀ a ∈ D, ∀ i : Fin N, ∀ k l : Fin p,
  (∀ j : Fin N, j ≠ i → HasDerivAt (fun t ↦ B (Function.update a j t) i k l)
    ((a i - a j)⁻¹ * ((B a i * B a j - B a j * B a i) k l)) (a j)) ∧
  HasDerivAt (fun t ↦ B (Function.update a i t) i k l)
    (-∑ j ∈ Finset.univ.erase i, (a i - a j)⁻¹ * ((B a i * B a j - B a j * B a i) k l)) (a i)
theorem isSchlesingerSolution_def : IsSchlesingerSolution D B =
    (∀ a ∈ D, ∀ i : Fin N, ∀ k l : Fin p,
      (∀ j : Fin N, j ≠ i → HasDerivAt (fun t ↦ B (Function.update a j t) i k l)
        ((a i - a j)⁻¹ * ((B a i * B a j - B a j * B a i) k l)) (a j)) ∧
      HasDerivAt (fun t ↦ B (Function.update a i t) i k l)
        (-∑ j ∈ Finset.univ.erase i,
          (a i - a j)⁻¹ * ((B a i * B a j - B a j * B a i) k l)) (a i)) := by rfl
theorem isSchlesingerSolution_iff : IsSchlesingerSolution D B ↔
    ∀ a ∈ D, ∀ i : Fin N, ∀ k l : Fin p,
      (∀ j : Fin N, j ≠ i → HasDerivAt (fun t ↦ B (Function.update a j t) i k l)
        ((a i - a j)⁻¹ * ((B a i * B a j - B a j * B a i) k l)) (a j)) ∧
      HasDerivAt (fun t ↦ B (Function.update a i t) i k l)
        (-∑ j ∈ Finset.univ.erase i,
          (a i - a j)⁻¹ * ((B a i * B a j - B a j * B a i) k l)) (a i) := by rfl

end Schlesinger

/-! ### Meromorphic differentials and superelliptic Schlesinger matrices -/

section OmegaDef
variable {m N : ℕ} {a : Fin N → ℂ} (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
  (j : ℕ) (n : ℤ) (i : Fin N)

/-- The meromorphic `1`-form `Ω_i^{(j)}(a) = w^{jn} dζ / (ζ - a_i)` on the compact superelliptic
Riemann surface `SuperellipticSurface hm hN ha` (Eq. `\label{diffmero}`). -/
noncomputable def omegaDiff : OneForm (SuperellipticSurface hm hN ha) :=
  (fun P : SuperellipticSurface hm hN ha ↦ wFun P ^ ((j : ℤ) * n) / (zeta P - a i)) •
    mvfderiv 𝓘(ℂ) (zeta : SuperellipticSurface hm hN ha → ℂ)
theorem omegaDiff_def : omegaDiff hm hN ha j n i =
    (fun P : SuperellipticSurface hm hN ha ↦ wFun P ^ ((j : ℤ) * n) / (zeta P - a i)) •
      mvfderiv 𝓘(ℂ) (zeta : SuperellipticSurface hm hN ha → ℂ) := by rfl
@[simp] theorem omegaDiff_apply (P : SuperellipticSurface hm hN ha) :
    omegaDiff hm hN ha j n i P = (wFun P ^ ((j : ℤ) * n) / (zeta P - a i)) • mvfderiv 𝓘(ℂ) zeta P :=
  by rfl

end OmegaDef
private lemma holomorphicAt_smul_of_eventually_mdifferentiableAt {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] {f : X → ℂ} {ω : OneForm X} {x : X}
    (hf : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) (hω : ω.HolomorphicAt x) :
    (f • ω).HolomorphicAt x := by
  rw [OneForm.holomorphicAt_def, OneForm.coeff_smul]
  exact (TauCeti.analyticAt_comp_chartAt_symm hf).mul ((OneForm.holomorphicAt_def ω x).mp hω)

section AffineHolomorphic
variable {m N : ℕ} {a : Fin N → ℂ} {hm : 0 < m} {hN : 0 < N} {ha : Function.Injective a}

/-- `dζ` is holomorphic at every affine point of `SuperellipticSurface hm hN ha`. -/
theorem holomorphicAt_mvfderiv_zeta_affineIncl (q : affineSuperelliptic m a) :
    OneForm.HolomorphicAt (mvfderiv 𝓘(ℂ) (zeta : SuperellipticSurface hm hN ha → ℂ))
      (affineIncl hm hN ha q) := by
  refine OneForm.holomorphicAt_mvfderiv ?_
  filter_upwards [(isOpenEmbedding_affineIncl hm hN ha).isOpen_range.mem_nhds ⟨q, rfl⟩] with y hy
  obtain ⟨q', rfl⟩ := hy; exact mdifferentiableAt_zeta_affineIncl q'
private lemma mdifferentiableAt_wFun_zpow_affineIncl (q : affineSuperelliptic m a) (k : ℤ) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun P : SuperellipticSurface hm hN ha ↦ wFun P ^ k)
      (affineIncl hm hN ha q) :=
  ((differentiableAt_zpow.mpr (Or.inl (wFun_ne_zero_affineIncl q))).mdifferentiableAt).comp
    (affineIncl hm hN ha q) (mdifferentiableAt_wFun_affineIncl q)
private lemma mdifferentiableAt_inv_zeta_sub_affineIncl (q : affineSuperelliptic m a) (i : Fin N) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun P : SuperellipticSurface hm hN ha ↦ (zeta P - a i)⁻¹)
      (affineIncl hm hN ha q) :=
  (((differentiableAt_id.sub (differentiableAt_const (a i))).inv
    (sub_ne_zero.mpr (zeta_ne_a_affineIncl q i))).mdifferentiableAt).comp (affineIncl hm hN ha q)
    (mdifferentiableAt_zeta_affineIncl q)
private lemma mdifferentiableAt_wFun_zpow_div_sub_affineIncl (q : affineSuperelliptic m a)
    (k : ℤ) (i : Fin N) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun P : SuperellipticSurface hm hN ha ↦ wFun P ^ k / (zeta P - a i))
      (affineIncl hm hN ha q) := by
  convert (mdifferentiableAt_wFun_zpow_affineIncl (hm := hm) (hN := hN) (ha := ha) q k).mul
    (mdifferentiableAt_inv_zeta_sub_affineIncl (hm := hm) (hN := hN) (ha := ha) q i) using 1
  ext P; exact div_eq_mul_inv _ _

/-- `omegaDiff hm hN ha j n i` is holomorphic at every affine point. -/
theorem holomorphicAt_omegaDiff_affineIncl (j : ℕ) (n : ℤ) (i : Fin N)
    (q : affineSuperelliptic m a) :
    (omegaDiff hm hN ha j n i).HolomorphicAt (affineIncl hm hN ha q) := by
  rw [omegaDiff_def]
  refine holomorphicAt_smul_of_eventually_mdifferentiableAt ?_
    (holomorphicAt_mvfderiv_zeta_affineIncl q)
  filter_upwards [(isOpenEmbedding_affineIncl hm hN ha).isOpen_range.mem_nhds ⟨q, rfl⟩] with y hy
  obtain ⟨q', rfl⟩ := hy; exact mdifferentiableAt_wFun_zpow_div_sub_affineIncl q' ((j : ℤ) * n) i

end AffineHolomorphic

section SchlesingerMatrix
variable {m N : ℕ} {a : Fin N → ℂ} (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
  (p : ℕ) (θ : Fin N → ℂ) (n : ℤ) (γ : ℕ → ComplexCycle (SuperellipticSurface hm hN ha))

/-- The upper-triangular `p × p` Schlesinger matrix `B^{(i)}` associated to exponents
`exponent θ n m k i` and `1`-cycles `γ` (Eqs. `\label{condetoile}`, `\label{bi}`). -/
noncomputable def schlesingerMatrix (i : Fin N) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun k l : Fin p ↦
    if (k : ℕ) < (l : ℕ) then
      ComplexCycle.integral (omegaDiff hm hN ha ((l : ℕ) - (k : ℕ)) n i) (γ ((l : ℕ) - (k : ℕ)))
    else if k = l then exponent θ n m k i else 0
theorem schlesingerMatrix_def (i : Fin N) :
    schlesingerMatrix hm hN ha p θ n γ i = Matrix.of fun k l : Fin p ↦
      if (k : ℕ) < (l : ℕ) then
        ComplexCycle.integral (omegaDiff hm hN ha ((l : ℕ) - (k : ℕ)) n i) (γ ((l : ℕ) - (k : ℕ)))
      else if k = l then exponent θ n m k i else 0 := by rfl
theorem schlesingerMatrix_apply (i : Fin N) (k l : Fin p) :
    schlesingerMatrix hm hN ha p θ n γ i k l =
      if (k : ℕ) < (l : ℕ) then
        ComplexCycle.integral (omegaDiff hm hN ha ((l : ℕ) - (k : ℕ)) n i) (γ ((l : ℕ) - (k : ℕ)))
      else if k = l then exponent θ n m k i else 0 := by rfl
@[simp] theorem schlesingerMatrix_apply_of_lt (i : Fin N) {k l : Fin p} (h : l < k) :
    schlesingerMatrix hm hN ha p θ n γ i k l = 0 := by
  rw [schlesingerMatrix_apply]; simp [not_lt.mpr (Fin.lt_def.mp h).le, ne_of_gt h]
@[simp] theorem schlesingerMatrix_apply_diag (i : Fin N) {k l : Fin p} (h : k = l) :
    schlesingerMatrix hm hN ha p θ n γ i k l = exponent θ n m k i := by
  subst h; simp [schlesingerMatrix_apply]
@[simp] theorem schlesingerMatrix_apply_of_gt (i : Fin N) {k l : Fin p} (h : k < l) :
    schlesingerMatrix hm hN ha p θ n γ i k l =
      ComplexCycle.integral (omegaDiff hm hN ha ((l : ℕ) - (k : ℕ)) n i)
        (γ ((l : ℕ) - (k : ℕ))) := by
  rw [schlesingerMatrix_apply]; simp [Fin.lt_def.mp h]

/-- Difference of any two diagonal entries of `schlesingerMatrix`. -/
theorem schlesingerMatrix_diag_sub (i : Fin N) (k l : Fin p) :
    schlesingerMatrix hm hN ha p θ n γ i k k - schlesingerMatrix hm hN ha p θ n γ i l l =
      (((l : ℕ) : ℂ) - ((k : ℕ) : ℂ)) * (n : ℂ) / (m : ℂ) := by
  simpa using exponent_sub_succ θ n m k l i

/-- Adjacent diagonal entries of `schlesingerMatrix` differ by `n / m`
(Eq. `\label{condetoile}`). -/
theorem schlesingerMatrix_diag_sub_succ (i : Fin N) (k : Fin p) (hk : (k : ℕ) + 1 < p) :
    schlesingerMatrix hm hN ha p θ n γ i k k -
        schlesingerMatrix hm hN ha p θ n γ i ⟨(k : ℕ) + 1, hk⟩ ⟨(k : ℕ) + 1, hk⟩ =
      (n : ℂ) / (m : ℂ) := by
  rw [schlesingerMatrix_diag_sub]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_left, one_mul]

end SchlesingerMatrix

/-- Commutator formula for upper-triangular matrices with arithmetic-progression diagonal entries
and Toeplitz strictly upper-triangular entries. -/
theorem commutator_upperTriangular_toeplitz {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℂ) (δ : ℂ)
    (hA_ut : ∀ k l : Fin p, l < k → A k l = 0) (hB_ut : ∀ k l : Fin p, l < k → B k l = 0)
    (hA_diag : ∀ k l : Fin p, A k k - A l l = (((l : ℕ) : ℂ) - ((k : ℕ) : ℂ)) * δ)
    (hB_diag : ∀ k l : Fin p, B k k - B l l = (((l : ℕ) : ℂ) - ((k : ℕ) : ℂ)) * δ)
    (hA_toep : ∀ k₁ l₁ k₂ l₂ : Fin p, k₁ < l₁ → k₂ < l₂ →
      (l₁ : ℕ) - (k₁ : ℕ) = (l₂ : ℕ) - (k₂ : ℕ) → A k₁ l₁ = A k₂ l₂)
    (hB_toep : ∀ k₁ l₁ k₂ l₂ : Fin p, k₁ < l₁ → k₂ < l₂ →
      (l₁ : ℕ) - (k₁ : ℕ) = (l₂ : ℕ) - (k₂ : ℕ) → B k₁ l₁ = B k₂ l₂) (k l : Fin p) :
    (A * B - B * A) k l =
      if k < l then -((((l : ℕ) : ℂ) - ((k : ℕ) : ℂ)) * δ) * (A k l - B k l) else 0 := by
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · simp only [hkl, ↓reduceIte]
    let S := Finset.univ.filter (fun r : Fin p ↦ k < r ∧ r < l)
    have hsplit (X Y : Matrix (Fin p) (Fin p) ℂ) (hX : ∀ u v, v < u → X u v = 0)
        (hY : ∀ u v, v < u → Y u v = 0) :
        ∑ r : Fin p, X k r * Y r l = X k k * Y k l + X k l * Y l l + ∑ r ∈ S, X k r * Y r l := by
      rw [← Finset.sum_subset (Finset.subset_univ ({k, l} ∪ S))]
      · rw [Finset.sum_union (Finset.disjoint_left.mpr fun r hr hS ↦ by
            have := (Finset.mem_filter.mp hS).2
            rcases Finset.mem_insert.mp hr with rfl | hrl
            · exact lt_irrefl _ this.1
            · rw [Finset.mem_singleton.mp hrl] at this; exact lt_irrefl _ this.2),
          Finset.sum_pair (ne_of_lt hkl)]
      · intro r _ hr
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
          Finset.mem_univ, true_and, not_or, not_and, not_lt, S] at hr
        rcases lt_or_gt_of_ne hr.1.1 with hrk | hkr
        · rw [hX k r hrk, zero_mul]
        · rw [hY r l (lt_of_le_of_ne (hr.2 hkr) (Ne.symm hr.1.2)), mul_zero]
    rw [hsplit A B hA_ut hB_ut, hsplit B A hB_ut hA_ut]
    let inv : ∀ r ∈ S, Fin p := fun r hr ↦
      ⟨(k : ℕ) + (l : ℕ) - (r : ℕ), by have := (Finset.mem_filter.mp hr).2; omega⟩
    have hinv_mem : ∀ r (hr : r ∈ S), inv r hr ∈ S := fun r hr ↦ by
      have := (Finset.mem_filter.mp hr).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp [inv]; omega),
        Fin.lt_def.mpr (by dsimp [inv]; omega)⟩
    have hinv_inv : ∀ r (hr : r ∈ S), inv (inv r hr) (hinv_mem r hr) = r := fun r hr ↦ by
      have := (Finset.mem_filter.mp hr).2; exact Fin.ext (by dsimp [inv]; omega)
    have hmid : ∑ r ∈ S, A k r * B r l = ∑ r ∈ S, B k r * A r l :=
      Finset.sum_bij' inv inv hinv_mem hinv_mem hinv_inv hinv_inv fun r hr ↦ by
        have h1 := (Finset.mem_filter.mp hr).2; have h2 := (Finset.mem_filter.mp (hinv_mem r hr)).2
        rw [hA_toep k r (inv r hr) l h1.1 h2.2 (by dsimp [inv]; omega),
          hB_toep r l k (inv r hr) h1.2 h2.1 (by dsimp [inv]; omega), mul_comm]
    rw [hmid]; linear_combination B k l * hA_diag k l - A k l * hB_diag k l
  · simp only [lt_irrefl, ↓reduceIte]
    have hdiag (X Y : Matrix (Fin p) (Fin p) ℂ) (hX : ∀ u v, v < u → X u v = 0)
        (hY : ∀ u v, v < u → Y u v = 0) : ∑ r : Fin p, X k r * Y r k = X k k * Y k k :=
      Finset.sum_eq_single k (fun r _ hrk ↦ (lt_or_gt_of_ne hrk).elim
        (fun h ↦ by rw [hX k r h, zero_mul]) (fun h ↦ by rw [hY r k h, mul_zero]))
        (fun hk ↦ absurd (Finset.mem_univ k) hk)
    rw [hdiag A B hA_ut hB_ut, hdiag B A hB_ut hA_ut]; ring
  · simp only [not_lt.mpr hlk.le, ↓reduceIte]
    have hzero (X Y : Matrix (Fin p) (Fin p) ℂ) (hX : ∀ u v, v < u → X u v = 0)
        (hY : ∀ u v, v < u → Y u v = 0) : ∑ r : Fin p, X k r * Y r l = 0 :=
      Finset.sum_eq_zero fun r _ ↦ (lt_or_ge r k).elim (fun h ↦ by rw [hX k r h, zero_mul])
        (fun h ↦ by rw [hY r l (lt_of_lt_of_le hlk h), mul_zero])
    rw [hzero A B hA_ut hB_ut, hzero B A hB_ut hA_ut, sub_self]

/-- Commutator formula for two Schlesinger matrices `B^{(i)}` and `B^{(j)}`. -/
theorem commutator_schlesingerMatrix {m N : ℕ} {a : Fin N → ℂ} (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) (p : ℕ) (θ : Fin N → ℂ) (n : ℤ)
    (γ : ℕ → ComplexCycle (SuperellipticSurface hm hN ha)) (i j : Fin N) (k l : Fin p) :
    (schlesingerMatrix hm hN ha p θ n γ i * schlesingerMatrix hm hN ha p θ n γ j -
        schlesingerMatrix hm hN ha p θ n γ j * schlesingerMatrix hm hN ha p θ n γ i) k l =
      if k < l then -((((l : ℕ) : ℂ) - ((k : ℕ) : ℂ)) * ((n : ℂ) / (m : ℂ))) *
        (schlesingerMatrix hm hN ha p θ n γ i k l - schlesingerMatrix hm hN ha p θ n γ j k l)
      else 0 :=
  commutator_upperTriangular_toeplitz _ _ ((n : ℂ) / (m : ℂ))
    (fun _ _ huv ↦ schlesingerMatrix_apply_of_lt hm hN ha p θ n γ i huv)
    (fun _ _ huv ↦ schlesingerMatrix_apply_of_lt hm hN ha p θ n γ j huv)
    (fun _ _ ↦ by rw [schlesingerMatrix_diag_sub]; ring)
    (fun _ _ ↦ by rw [schlesingerMatrix_diag_sub]; ring)
    (fun _ _ _ _ h₁ h₂ hd ↦ by simp [h₁, h₂, hd]) (fun _ _ _ _ h₁ h₂ hd ↦ by simp [h₁, h₂, hd]) k l

/-! ### Exact differential identities and `B^{(\infty)}` -/

section ExactIdentities
variable {m N : ℕ} {a : Fin N → ℂ} {hm : 0 < m} {hN : 0 < N} {ha : Function.Injective a}

/-- A closed contour lies in the affine unbranched locus of `SuperellipticSurface hm hN ha`. -/
def IsAffineCurve (γ : ClosedCurve (SuperellipticSurface hm hN ha)) : Prop :=
  γ.trace ⊆ Set.range (affineIncl hm hN ha)
theorem isAffineCurve_def (γ : ClosedCurve (SuperellipticSurface hm hN ha)) :
    IsAffineCurve γ = (γ.trace ⊆ Set.range (affineIncl hm hN ha)) := by rfl
@[simp] theorem isAffineCurve_iff (γ : ClosedCurve (SuperellipticSurface hm hN ha)) :
    IsAffineCurve γ ↔ γ.trace ⊆ Set.range (affineIncl hm hN ha) := by rfl

/-- A complex `1`-cycle lies in the affine unbranched locus of `SuperellipticSurface hm hN ha`. -/
def IsAffineCycle (Γ : ComplexCycle (SuperellipticSurface hm hN ha)) : Prop :=
  Γ.trace ⊆ Set.range (affineIncl hm hN ha)
theorem isAffineCycle_def (Γ : ComplexCycle (SuperellipticSurface hm hN ha)) :
    IsAffineCycle Γ = (Γ.trace ⊆ Set.range (affineIncl hm hN ha)) := by rfl
@[simp] theorem isAffineCycle_iff (Γ : ComplexCycle (SuperellipticSurface hm hN ha)) :
    IsAffineCycle Γ ↔ Γ.trace ⊆ Set.range (affineIncl hm hN ha) := by rfl
private lemma holomorphicAt_mvfderiv_zeta_of_affine
    {γ : ClosedCurve (SuperellipticSurface hm hN ha)} (hγ : IsAffineCurve γ) :
    ∀ x ∈ γ.trace,
      OneForm.HolomorphicAt (mvfderiv 𝓘(ℂ) (zeta : SuperellipticSurface hm hN ha → ℂ)) x :=
  fun _ hx ↦ by obtain ⟨q, rfl⟩ := hγ hx; exact holomorphicAt_mvfderiv_zeta_affineIncl q
private lemma isAffineCurve_of_mem_support {Γ : ComplexCycle (SuperellipticSurface hm hN ha)}
    (hΓ : IsAffineCycle Γ) {γ : ClosedCurve (SuperellipticSurface hm hN ha)}
    (hγ : γ ∈ Γ.support) : IsAffineCurve γ :=
  (isAffineCurve_iff γ).mpr fun _ hx ↦
    (isAffineCycle_iff Γ).mp hΓ (ComplexCycle.mem_trace_iff.mpr ⟨γ, hγ, hx⟩)
private lemma close_of_mem_support {a₀ : Fin N → ℂ}
    {Γ : ComplexCycle (SuperellipticSurface hm hN ha)}
    (hclose : ∀ x ∈ Γ.trace, ∀ k : Fin N, ‖a₀ k - a k‖ < ‖zeta x - a k‖)
    {γ : ClosedCurve (SuperellipticSurface hm hN ha)} (hγ : γ ∈ Γ.support) :
    ∀ x ∈ γ.trace, ∀ k : Fin N, ‖a₀ k - a k‖ < ‖zeta x - a k‖ :=
  fun _ hx ↦ hclose _ (ComplexCycle.mem_trace_iff.mpr ⟨γ, hγ, hx⟩)

/-- Differential identity `dw = (1 / m) * w * (∑ k, (ζ - a_k)⁻¹) dζ` at every affine point. -/
theorem mvfderiv_wFun_affineIncl (q : affineSuperelliptic m a) :
    mvfderiv 𝓘(ℂ) (wFun : SuperellipticSurface hm hN ha → ℂ) (affineIncl hm hN ha q) =
      ((1 / (m : ℂ)) * wFun (affineIncl hm hN ha q) *
        ∑ k : Fin N, (zeta (affineIncl hm hN ha q) - a k)⁻¹) •
        mvfderiv 𝓘(ℂ) (zeta : SuperellipticSurface hm hN ha → ℂ) (affineIncl hm hN ha q) := by
  let P := affineIncl hm hN ha q
  have hmv := Filter.EventuallyEq.mvfderiv_eq (I := 𝓘(ℂ)) (show
    (fun y : SuperellipticSurface hm hN ha ↦ wFun y ^ m) =ᶠ[𝓝 P]
      (fun y : SuperellipticSurface hm hN ha ↦ ∏ k : Fin N, (zeta y - a k)) by
    filter_upwards [(isOpenEmbedding_affineIncl hm hN ha).isOpen_range.mem_nhds ⟨q, rfl⟩] with y hy
    obtain ⟨q', rfl⟩ := hy; exact wFun_pow_m_affineIncl q')
  have hLHS : mvfderiv 𝓘(ℂ) (fun y : SuperellipticSurface hm hN ha ↦ wFun y ^ m) P =
      ((m : ℂ) * wFun P ^ (m - 1)) • mvfderiv 𝓘(ℂ) wFun P := by
    change mvfderiv 𝓘(ℂ) ((fun z : ℂ ↦ z ^ m) ∘ wFun) P = _
    rw [TauCeti.mvfderiv_scalar_comp (mdifferentiableAt_wFun_affineIncl q)
      (hasDerivAt_pow m (wFun P)).differentiableAt, (hasDerivAt_pow m (wFun P)).deriv]
  have hprod_d : HasDerivAt (fun z : ℂ ↦ ∏ k : Fin N, (z - a k))
      (∑ k : Fin N, ∏ r ∈ Finset.univ.erase k, (zeta P - a r)) (zeta P) := by
    simpa using HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin N)))
      (f := fun k (z : ℂ) ↦ z - a k) (f' := fun _ ↦ (1 : ℂ)) (x := zeta P)
      (fun k _ ↦ (hasDerivAt_id (zeta P)).sub_const (a k))
  have hprod_sum : (∑ k : Fin N, ∏ r ∈ Finset.univ.erase k, (zeta P - a r)) =
      wFun P ^ m * ∑ k : Fin N, (zeta P - a k)⁻¹ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hne : zeta P - a k ≠ 0 := sub_ne_zero.mpr (zeta_ne_a_affineIncl q k)
    have hmul : (zeta P - a k) * ∏ r ∈ Finset.univ.erase k, (zeta P - a r) = wFun P ^ m := by
      rw [Finset.mul_prod_erase Finset.univ (fun r ↦ zeta P - a r) (Finset.mem_univ k),
        wFun_pow_m_affineIncl q]
    rw [← hmul]; field_simp [hne]
  have hRHS : mvfderiv 𝓘(ℂ) (fun y : SuperellipticSurface hm hN ha ↦
      ∏ k : Fin N, (zeta y - a k)) P =
      (wFun P ^ m * ∑ k : Fin N, (zeta P - a k)⁻¹) • mvfderiv 𝓘(ℂ) zeta P := by
    change mvfderiv 𝓘(ℂ) ((fun z : ℂ ↦ ∏ k : Fin N, (z - a k)) ∘ zeta) P = _
    rw [TauCeti.mvfderiv_scalar_comp (mdifferentiableAt_zeta_affineIncl q) hprod_d.differentiableAt,
      hprod_d.deriv, hprod_sum]
  rw [hLHS, hRHS] at hmv
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hwm1 : wFun P ^ (m - 1) ≠ 0 := pow_ne_zero _ (wFun_ne_zero_affineIncl q)
  have hstep := congrArg (((m : ℂ) * wFun P ^ (m - 1))⁻¹ • ·) hmv
  simp only [smul_smul, inv_mul_cancel₀ (mul_ne_zero hm0 hwm1), one_smul] at hstep
  rw [hstep]; congr 1
  have hpow : wFun P ^ m = wFun P ^ (m - 1) * wFun P := by
    simpa [Nat.sub_add_cancel hm] using pow_succ (wFun P) (m - 1)
  rw [hpow]; field_simp [hm0, hwm1]; rfl

/-- Differential identity `d(w^k) = (k / m) * w^k * (∑ r, (ζ - a_r)⁻¹) dζ` at every affine point. -/
theorem mvfderiv_wFun_zpow_affineIncl (q : affineSuperelliptic m a) (k : ℤ) :
    mvfderiv 𝓘(ℂ) (fun y : SuperellipticSurface hm hN ha ↦ wFun y ^ k) (affineIncl hm hN ha q) =
      (((k : ℂ) / (m : ℂ)) * wFun (affineIncl hm hN ha q) ^ k *
        ∑ r : Fin N, (zeta (affineIncl hm hN ha q) - a r)⁻¹) •
        mvfderiv 𝓘(ℂ) (zeta : SuperellipticSurface hm hN ha → ℂ) (affineIncl hm hN ha q) := by
  let P := affineIncl hm hN ha q; have hw0 : wFun P ≠ 0 := wFun_ne_zero_affineIncl q
  change mvfderiv 𝓘(ℂ) ((fun z : ℂ ↦ z ^ k) ∘ wFun) P = _
  rw [TauCeti.mvfderiv_scalar_comp (mdifferentiableAt_wFun_affineIncl q)
      (differentiableAt_zpow.mpr (Or.inl hw0)),
    (hasDerivAt_zpow k (wFun P) (Or.inl hw0)).deriv, mvfderiv_wFun_affineIncl q, smul_smul]
  congr 1
  have hzp : wFun P ^ (k - 1) * wFun P = wFun P ^ k := by
    rw [zpow_sub_one₀ hw0, mul_assoc, inv_mul_cancel₀ hw0, mul_one]
  calc _ = ((k : ℂ) / (m : ℂ)) * (wFun P ^ (k - 1) * wFun P) * ∑ r : Fin N, (zeta P - a r)⁻¹ := by
        ring
    _ = _ := by rw [hzp]

/-- Differential identity for `d(w^k / (ζ - a_i))` at every affine point. -/
theorem mvfderiv_wFun_zpow_div_sub_affineIncl (q : affineSuperelliptic m a) (k : ℤ) (i : Fin N) :
    mvfderiv 𝓘(ℂ) (fun y : SuperellipticSurface hm hN ha ↦ wFun y ^ k / (zeta y - a i))
        (affineIncl hm hN ha q) =
      ((((k : ℂ) / (m : ℂ) - 1) * wFun (affineIncl hm hN ha q) ^ k /
          (zeta (affineIncl hm hN ha q) - a i) ^ 2) +
        ∑ r ∈ Finset.univ.erase i, ((k : ℂ) / (m : ℂ)) * wFun (affineIncl hm hN ha q) ^ k /
          ((zeta (affineIncl hm hN ha q) - a i) * (zeta (affineIncl hm hN ha q) - a r))) •
        mvfderiv 𝓘(ℂ) (zeta : SuperellipticSurface hm hN ha → ℂ) (affineIncl hm hN ha q) := by
  let P := affineIncl hm hN ha q
  have hne : zeta P - a i ≠ 0 := sub_ne_zero.mpr (zeta_ne_a_affineIncl q i)
  have hinv_d : HasDerivAt (fun z : ℂ ↦ (z - a i)⁻¹) (-((zeta P - a i) ^ 2)⁻¹) (zeta P) := by
    simpa [Pi.inv_def, neg_div, one_div] using ((hasDerivAt_id (zeta P)).sub_const (a i)).inv hne
  have hinv_mv : mvfderiv 𝓘(ℂ) (fun y : SuperellipticSurface hm hN ha ↦ (zeta y - a i)⁻¹) P =
      (-((zeta P - a i) ^ 2)⁻¹) • mvfderiv 𝓘(ℂ) zeta P := by
    change mvfderiv 𝓘(ℂ) ((fun z : ℂ ↦ (z - a i)⁻¹) ∘ zeta) P = _
    rw [TauCeti.mvfderiv_scalar_comp (mdifferentiableAt_zeta_affineIncl q) hinv_d.differentiableAt,
      hinv_d.deriv]
  rw [show (fun y : SuperellipticSurface hm hN ha ↦ wFun y ^ k / (zeta y - a i)) =
      (fun y ↦ wFun y ^ k) * (fun y ↦ (zeta y - a i)⁻¹) by ext; simp [div_eq_mul_inv],
    mvfderiv_mul (mdifferentiableAt_wFun_zpow_affineIncl q k)
      (mdifferentiableAt_inv_zeta_sub_affineIncl q i),
    mvfderiv_wFun_zpow_affineIncl q k, hinv_mv, smul_smul, smul_smul, ← add_smul]
  congr 1
  have hsum : ∑ r ∈ Finset.univ.erase i,
      (zeta P - a i)⁻¹ * (((k : ℂ) / (m : ℂ)) * wFun P ^ k * (zeta P - a r)⁻¹) =
      ∑ r ∈ Finset.univ.erase i,
        ((k : ℂ) / (m : ℂ)) * wFun P ^ k / ((zeta P - a i) * (zeta P - a r)) :=
    Finset.sum_congr rfl fun r _ ↦ by
      have hr : zeta P - a r ≠ 0 := sub_ne_zero.mpr (zeta_ne_a_affineIncl q r)
      field_simp [hne, hr]
  change wFun P ^ k * -((zeta P - a i) ^ 2)⁻¹ +
      (zeta P - a i)⁻¹ * ((k : ℂ) / (m : ℂ) * wFun P ^ k * ∑ r : Fin N, (zeta P - a r)⁻¹) =
    (((k : ℂ) / (m : ℂ) - 1) * wFun P ^ k / (zeta P - a i) ^ 2) +
      ∑ r ∈ Finset.univ.erase i,
        ((k : ℂ) / (m : ℂ)) * wFun P ^ k / ((zeta P - a i) * (zeta P - a r))
  rw [← Finset.add_sum_erase Finset.univ (fun r ↦ (zeta P - a r)⁻¹) (Finset.mem_univ i),
    mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, hsum, ← add_assoc]
  congr 1; field_simp [hne]; ring

/-- Exactness identity relating the double-pole integral `(1 - jn/m) ∮ w^{jn}/(ζ - a_i)^2 dζ` to
the sum of cross-pole differences over `r ≠ i`. -/
theorem integral_wFun_zpow_div_sub_sq_eq (Γ : ComplexCycle (SuperellipticSurface hm hN ha))
    (hΓ : IsAffineCycle Γ) (j : ℕ) (n : ℤ) (i : Fin N) :
    (1 - (((j : ℤ) * n : ℤ) : ℂ) / (m : ℂ)) * ComplexCycle.integral
        ((fun P : SuperellipticSurface hm hN ha ↦ wFun P ^ ((j : ℤ) * n) / (zeta P - a i) ^ 2) •
          mvfderiv 𝓘(ℂ) (zeta : SuperellipticSurface hm hN ha → ℂ)) Γ =
      -∑ r ∈ Finset.univ.erase i, -((((j : ℤ) * n : ℤ) : ℂ) / (m : ℂ)) * (a i - a r)⁻¹ *
        (ComplexCycle.integral (omegaDiff hm hN ha j n i) Γ -
          ComplexCycle.integral (omegaDiff hm hN ha j n r) Γ) := by
  let c : ℂ := (((j : ℤ) * n : ℤ) : ℂ) / (m : ℂ)
  let ωsq : OneForm (SuperellipticSurface hm hN ha) :=
    (fun P : SuperellipticSurface hm hN ha ↦ wFun P ^ ((j : ℤ) * n) / (zeta P - a i) ^ 2) •
      mvfderiv 𝓘(ℂ) (zeta : SuperellipticSurface hm hN ha → ℂ)
  have hexact : ComplexCycle.integral (mvfderiv 𝓘(ℂ) (fun P : SuperellipticSurface hm hN ha ↦
      wFun P ^ ((j : ℤ) * n) / (zeta P - a i))) Γ = 0 :=
    ComplexCycle.integral_mvfderiv_eq_zero_of_mdifferentiableOn Γ
      (isOpenEmbedding_affineIncl hm hN ha).isOpen_range hΓ fun _ ⟨q, hq⟩ ↦
      hq ▸ (mdifferentiableAt_wFun_zpow_div_sub_affineIncl q _ i).mdifferentiableWithinAt
  have hhol_sq : ∀ x ∈ Γ.trace, ωsq.HolomorphicAt x := fun _ hx ↦ by
    obtain ⟨q, rfl⟩ := hΓ hx
    refine holomorphicAt_smul_of_eventually_mdifferentiableAt ?_
      (holomorphicAt_mvfderiv_zeta_affineIncl q)
    filter_upwards [(isOpenEmbedding_affineIncl hm hN ha).isOpen_range.mem_nhds ⟨q, rfl⟩] with y hy
    obtain ⟨q', rfl⟩ := hy
    convert (mdifferentiableAt_wFun_zpow_affineIncl q' ((j : ℤ) * n)).mul
      (((((differentiableAt_id.sub (differentiableAt_const (a i))).pow 2).inv
        (pow_ne_zero 2 (sub_ne_zero.mpr (zeta_ne_a_affineIncl q' i)))).mdifferentiableAt).comp
        (affineIncl hm hN ha q') (mdifferentiableAt_zeta_affineIncl q')) using 1
    ext; exact div_eq_mul_inv _ _
  have hhol_ω (r : Fin N) : ∀ x ∈ Γ.trace, (omegaDiff hm hN ha j n r).HolomorphicAt x :=
    fun _ hx ↦ by obtain ⟨q, rfl⟩ := hΓ hx; exact holomorphicAt_omegaDiff_affineIncl j n r q
  have hcongr : ∀ x ∈ Γ.trace,
      mvfderiv 𝓘(ℂ) (fun P : SuperellipticSurface hm hN ha ↦
          wFun P ^ ((j : ℤ) * n) / (zeta P - a i)) x =
        ((c - 1) • ωsq + ∑ r ∈ Finset.univ.erase i,
          (c * (a i - a r)⁻¹) • (omegaDiff hm hN ha j n i - omegaDiff hm hN ha j n r)) x := by
    intro x hx; obtain ⟨q, rfl⟩ := hΓ hx; let P := affineIncl hm hN ha q
    rw [mvfderiv_wFun_zpow_div_sub_affineIncl q ((j : ℤ) * n) i]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, omegaDiff_apply,
      ωsq, oneForm_smul_apply]
    have hsum : ∑ r ∈ Finset.univ.erase i, (c * (a i - a r)⁻¹) •
        ((wFun P ^ ((j : ℤ) * n) / (zeta P - a i)) • mvfderiv 𝓘(ℂ) zeta P -
         (wFun P ^ ((j : ℤ) * n) / (zeta P - a r)) • mvfderiv 𝓘(ℂ) zeta P) =
        (∑ r ∈ Finset.univ.erase i,
          c * wFun P ^ ((j : ℤ) * n) / ((zeta P - a i) * (zeta P - a r))) •
          mvfderiv 𝓘(ℂ) zeta P := by
      rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hri : a i - a r ≠ 0 := sub_ne_zero.mpr (ha.ne (Finset.ne_of_mem_erase hr).symm)
      have hzi : zeta P - a i ≠ 0 := sub_ne_zero.mpr (zeta_ne_a_affineIncl q i)
      have hzr : zeta P - a r ≠ 0 := sub_ne_zero.mpr (zeta_ne_a_affineIncl q r)
      rw [← sub_smul, smul_smul]; congr 1; field_simp [hri, hzi, hzr]; ring
    rw [hsum, smul_smul, add_smul]; dsimp only [c]; congr 2; ring
  have hhol_term : ∀ r ∈ Finset.univ.erase i, ∀ x ∈ Γ.trace,
      ((c * (a i - a r)⁻¹) •
        (omegaDiff hm hN ha j n i - omegaDiff hm hN ha j n r)).HolomorphicAt x :=
    fun r _ x hx ↦ ((hhol_ω i x hx).sub (hhol_ω r x hx)).const_smul _
  rw [ComplexCycle.integral_congr hcongr,
    ComplexCycle.integral_add (fun x hx ↦ (hhol_sq x hx).const_smul _) (fun x hx ↦
      Finset.sum_induction _ (fun η : OneForm _ ↦ η.HolomorphicAt x) (fun _ _ h₁ h₂ ↦ h₁.add h₂)
        (OneForm.holomorphicAt_zero x) (fun r hr ↦ hhol_term r hr x hx)),
    ComplexCycle.integral_const_smul, ComplexCycle.integral_sum _ _ _ hhol_term] at hexact
  have hsum_eq : ∑ r ∈ Finset.univ.erase i, ComplexCycle.integral
      ((c * (a i - a r)⁻¹) • (omegaDiff hm hN ha j n i - omegaDiff hm hN ha j n r)) Γ =
      -∑ r ∈ Finset.univ.erase i, -c * (a i - a r)⁻¹ *
        (ComplexCycle.integral (omegaDiff hm hN ha j n i) Γ -
          ComplexCycle.integral (omegaDiff hm hN ha j n r) Γ) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [ComplexCycle.integral_const_smul, ComplexCycle.integral_sub (hhol_ω i) (hhol_ω r)]; ring
  rw [hsum_eq] at hexact; dsimp only [c, ωsq] at hexact ⊢; linear_combination -hexact

/-- The sum over `i : Fin N` of contour integrals of `Ω_i^{(j)}(a)` along an affine `1`-cycle
vanishes whenever `0 < j` and `n ≠ 0`. -/
theorem sum_integral_omegaDiff_eq_zero (Γ : ComplexCycle (SuperellipticSurface hm hN ha))
    (hΓ : IsAffineCycle Γ) {j : ℕ} (hj : 0 < j) {n : ℤ} (hn : n ≠ 0) :
    ∑ i : Fin N, ComplexCycle.integral (omegaDiff hm hN ha j n i) Γ = 0 := by
  have hexact : ComplexCycle.integral
      (mvfderiv 𝓘(ℂ) (fun P : SuperellipticSurface hm hN ha ↦ wFun P ^ ((j : ℤ) * n))) Γ = 0 :=
    ComplexCycle.integral_mvfderiv_eq_zero_of_mdifferentiableOn Γ
      (isOpenEmbedding_affineIncl hm hN ha).isOpen_range hΓ
      (fun _ ⟨q, hq⟩ ↦ hq ▸ (mdifferentiableAt_wFun_zpow_affineIncl q _).mdifferentiableWithinAt)
  have hcongr : ∀ x ∈ Γ.trace,
      mvfderiv 𝓘(ℂ) (fun P : SuperellipticSurface hm hN ha ↦ wFun P ^ ((j : ℤ) * n)) x =
        ((((((j : ℤ) * n : ℤ) : ℂ) / (m : ℂ))) • ∑ i : Fin N, omegaDiff hm hN ha j n i) x := by
    intro x hx; obtain ⟨q, rfl⟩ := hΓ hx
    rw [mvfderiv_wFun_zpow_affineIncl q ((j : ℤ) * n)]
    simp only [Pi.smul_apply, Finset.sum_apply, omegaDiff_apply, ← Finset.sum_smul, smul_smul,
      Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [ComplexCycle.integral_congr hcongr, ComplexCycle.integral_const_smul,
    ComplexCycle.integral_sum _ _ _ (fun i _ _ hx ↦ by
      obtain ⟨q, rfl⟩ := hΓ hx; exact holomorphicAt_omegaDiff_affineIncl j n i q)] at hexact
  exact (mul_eq_zero.mp hexact).resolve_left
    (div_ne_zero (Int.cast_ne_zero.mpr (mul_ne_zero (Int.natCast_ne_zero.mpr hj.ne') hn))
      (Nat.cast_ne_zero.mpr hm.ne'))

/-- Remark at Section 2: for `n ≠ 0` and affine cycles `γ`, the sum `∑ i, B^{(i)}` vanishes
strictly above the diagonal. -/
theorem sum_schlesingerMatrix_offDiag_eq_zero (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    (p : ℕ) (θ : Fin N → ℂ) {n : ℤ} (hn : n ≠ 0)
    (γ : ℕ → ComplexCycle (SuperellipticSurface hm hN ha))
    (hγ : ∀ d ∈ Finset.Icc 1 (p - 1), IsAffineCycle (γ d)) {k l : Fin p} (hkl : k < l) :
    ∑ i : Fin N, schlesingerMatrix hm hN ha p θ n γ i k l = 0 := by
  have hd_pos : 0 < (l : ℕ) - (k : ℕ) := Nat.sub_pos_of_lt (Fin.lt_def.mp hkl)
  simp only [schlesingerMatrix_apply_of_gt hm hN ha p θ n γ _ hkl]
  exact sum_integral_omegaDiff_eq_zero (γ ((l : ℕ) - (k : ℕ)))
    (hγ _ (Finset.mem_Icc.mpr ⟨hd_pos, by omega⟩)) hd_pos hn

/-- Remark at Section 2: `B^{(\infty)} := -∑ i, B^{(i)}` is the constant diagonal matrix with
diagonal entries `-∑ i, exponent θ n m k i`. -/
theorem neg_sum_schlesingerMatrix_eq_diagonal (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    (p : ℕ) (θ : Fin N → ℂ) {n : ℤ} (hn : n ≠ 0)
    (γ : ℕ → ComplexCycle (SuperellipticSurface hm hN ha))
    (hγ : ∀ d ∈ Finset.Icc 1 (p - 1), IsAffineCycle (γ d)) :
    -(∑ i : Fin N, schlesingerMatrix hm hN ha p θ n γ i) =
      Matrix.diagonal fun k ↦ -∑ i : Fin N, exponent θ n m k i := by
  ext k l; rw [Matrix.neg_apply, Matrix.sum_apply, Matrix.diagonal_apply]
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · simp [ne_of_lt hkl, sum_schlesingerMatrix_offDiag_eq_zero hm hN ha p θ hn γ hγ hkl]
  · simp
  · simp [ne_of_gt hlk,
      Finset.sum_eq_zero fun i _ ↦ schlesingerMatrix_apply_of_lt hm hN ha p θ n γ i hlk]

end ExactIdentities

/-! ### Canonical holomorphic deformation of affine contours and cycles -/

section Deformation
variable {m N : ℕ} {a₀ a : Fin N → ℂ}

/-- Multiplicative deformation factor `∏ k, exp ((1 / m) * log (1 - (a k - a₀ k) / (z - a₀ k)))`
transporting `w` from `SuperellipticSurface` at `a₀` to `SuperellipticSurface` at `a`. -/
noncomputable def deformFactor (m : ℕ) (a₀ a : Fin N → ℂ) (z : ℂ) : ℂ :=
  ∏ k : Fin N, Complex.exp ((1 / (m : ℂ)) * Complex.log (1 - (a k - a₀ k) / (z - a₀ k)))
theorem deformFactor_def (m : ℕ) (a₀ a : Fin N → ℂ) (z : ℂ) : deformFactor m a₀ a z =
    ∏ k : Fin N, Complex.exp ((1 / (m : ℂ)) * Complex.log (1 - (a k - a₀ k) / (z - a₀ k))) := by
  rfl
@[simp] theorem deformFactor_self (m : ℕ) (a₀ : Fin N → ℂ) (z : ℂ) :
    deformFactor m a₀ a₀ z = 1 := by simp [deformFactor_def]
theorem deformFactor_ne_zero (m : ℕ) (a₀ a : Fin N → ℂ) (z : ℂ) : deformFactor m a₀ a z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Complex.exp_ne_zero _
private lemma one_sub_div_mem_slitPlane {u v : ℂ} (h : ‖u‖ < ‖v‖) : 1 - u / v ∈ slitPlane := by
  rw [sub_eq_add_neg, ← neg_div]; exact TauCeti.one_add_div_mem_slitPlane (by rwa [norm_neg])
private lemma sub_ne_zero_of_norm_sub_lt {z u v : ℂ} (h : ‖v - u‖ < ‖z - u‖) : z - v ≠ 0 :=
  fun h0 ↦ lt_irrefl _ (sub_eq_zero.mp h0 ▸ h)
private lemma deformFactor_pow_m (hm : 0 < m) {z : ℂ}
    (h : ∀ k : Fin N, ‖a k - a₀ k‖ < ‖z - a₀ k‖) :
    deformFactor m a₀ a z ^ m = ∏ k : Fin N, ((z - a k) / (z - a₀ k)) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [deformFactor_def, ← Finset.prod_pow]; refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hslit := one_sub_div_mem_slitPlane (h k)
  have hne0 : z - a₀ k ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) (h k))
  rw [← Complex.exp_nat_mul, show (m : ℂ) * ((1 / (m : ℂ)) *
      Complex.log (1 - (a k - a₀ k) / (z - a₀ k))) =
      Complex.log (1 - (a k - a₀ k) / (z - a₀ k)) by field_simp [hm0],
    Complex.exp_log (slitPlane_ne_zero hslit)]
  field_simp [hne0]; ring
private lemma deformBase_mem {z : ℂ} (h : ∀ k : Fin N, ‖a k - a₀ k‖ < ‖z - a₀ k‖) :
    z ∈ superellipticBase a := by
  rw [mem_superellipticBase]; rintro ⟨k, hk⟩
  exact sub_ne_zero_of_norm_sub_lt (h k) (sub_eq_zero.mpr hk.symm)
private lemma deformAffine_mem {hm : 0 < m} {hN : 0 < N} {ha₀ : Function.Injective a₀}
    {P : SuperellipticSurface hm hN ha₀} (hP : P ∈ Set.range (affineIncl hm hN ha₀))
    (h : ∀ k : Fin N, ‖a k - a₀ k‖ < ‖zeta P - a₀ k‖) :
    (⟨zeta P, deformBase_mem h⟩, wFun P * deformFactor m a₀ a (zeta P)) ∈
      affineSuperelliptic m a := by
  obtain ⟨q, rfl⟩ := hP
  rw [mem_affineSuperelliptic, mul_pow, wFun_pow_m_affineIncl q, deformFactor_pow_m hm h,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ ↦
    mul_div_cancel₀ _ (sub_ne_zero.mpr (zeta_ne_a_affineIncl q k))
private noncomputable def deformPoint {hm : 0 < m} {hN : 0 < N} {ha₀ : Function.Injective a₀}
    (ha : Function.Injective a) (P : SuperellipticSurface hm hN ha₀)
    (hP : P ∈ Set.range (affineIncl hm hN ha₀))
    (h : ∀ k : Fin N, ‖a k - a₀ k‖ < ‖zeta P - a₀ k‖) : SuperellipticSurface hm hN ha :=
  affineIncl hm hN ha ⟨(⟨zeta P, deformBase_mem h⟩, wFun P * deformFactor m a₀ a (zeta P)),
    deformAffine_mem hP h⟩
private def deformOpen (hm : 0 < m) (hN : 0 < N) (ha₀ : Function.Injective a₀) (a : Fin N → ℂ) :
    Set (SuperellipticSurface hm hN ha₀) :=
  {P | P ∈ Set.range (affineIncl hm hN ha₀) ∧ ∀ k : Fin N, ‖a k - a₀ k‖ < ‖zeta P - a₀ k‖}
private lemma isOpen_deformOpen (hm : 0 < m) (hN : 0 < N) (ha₀ : Function.Injective a₀) :
    IsOpen (deformOpen hm hN ha₀ a) := by
  rw [isOpen_iff_mem_nhds]; rintro _ ⟨⟨q, rfl⟩, hP⟩
  filter_upwards [Filter.inter_mem ((isOpenEmbedding_affineIncl hm hN ha₀).isOpen_range.mem_nhds
    ⟨q, rfl⟩) (Filter.iInter_mem.mpr fun k ↦
      (((mdifferentiableAt_zeta_affineIncl q).continuousAt.sub continuousAt_const).norm
        |>.preimage_mem_nhds (isOpen_Ioi.mem_nhds (hP k))))] with y hy
  exact ⟨hy.1, fun k ↦ Set.mem_iInter.mp hy.2 k⟩
private noncomputable def deformMap (hm : 0 < m) (hN : 0 < N) (ha₀ : Function.Injective a₀)
    (ha : Function.Injective a) (P : SuperellipticSurface hm hN ha₀) :
    SuperellipticSurface hm hN ha := by
  classical
  exact if hP : P ∈ deformOpen hm hN ha₀ a then deformPoint ha P hP.1 hP.2
    else finiteBranchPt hm hN ha ⟨0, hN⟩
private lemma deformMap_eq_of_mem (hm : 0 < m) (hN : 0 < N) (ha₀ : Function.Injective a₀)
    (ha : Function.Injective a) {P : SuperellipticSurface hm hN ha₀}
    (hP : P ∈ deformOpen hm hN ha₀ a) :
    deformMap hm hN ha₀ ha P = deformPoint ha P hP.1 hP.2 := by
  classical simp only [deformMap, hP, ↓reduceDIte]
private lemma contMDiffOn_deformMap (hm : 0 < m) (hN : 0 < N) (ha₀ : Function.Injective a₀)
    (ha : Function.Injective a) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (deformMap hm hN ha₀ ha) (deformOpen hm hN ha₀ a) := by
  rintro P₀ ⟨⟨q₀, rfl⟩, hq₀⟩; refine ContMDiffAt.contMDiffWithinAt ?_
  have hP₀U : affineIncl hm hN ha₀ q₀ ∈ deformOpen hm hN ha₀ a := ⟨⟨q₀, rfl⟩, hq₀⟩
  have hcont_at : ContinuousAt (deformMap hm hN ha₀ ha) (affineIncl hm hN ha₀ q₀) := by
    let W : Set (affineSuperelliptic m a₀) := {q | ∀ k : Fin N, ‖a k - a₀ k‖ < ‖(q.1.1 : ℂ) - a₀ k‖}
    have hW_open : IsOpen W := by
      have hW_eq : W = ⋂ k : Fin N, {q : affineSuperelliptic m a₀ |
          ‖a k - a₀ k‖ < ‖(q.1.1 : ℂ) - a₀ k‖} := by ext; simp [W]
      rw [hW_eq]; exact isOpen_iInter_of_finite fun k ↦ isOpen_lt continuous_const
        (((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).sub
          continuous_const).norm)
    let zW : W → ℂ := fun q ↦ (q.1.1.1 : ℂ)
    have hzW : Continuous zW := continuous_subtype_val.comp
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
    let ψ : W → affineSuperelliptic m a := fun q ↦
      ⟨(⟨zW q, deformBase_mem q.2⟩, q.1.1.2 * deformFactor m a₀ a (zW q)), by
        simpa only [zeta_affineIncl, wFun_affineIncl] using deformAffine_mem (hm := hm) (hN := hN)
          (ha₀ := ha₀) (a := a) (P := affineIncl hm hN ha₀ q.1) ⟨q.1, rfl⟩
          (fun k ↦ by simpa only [zeta_affineIncl] using q.2 k)⟩
    have hψ_cont : Continuous ψ := Continuous.subtype_mk (Continuous.prodMk (hzW.subtype_mk _)
      ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).mul
        (continuous_finsetProd Finset.univ fun k _ ↦ Complex.continuous_exp.comp
          (continuous_const.mul (continuous_iff_continuousAt.mpr fun q ↦
            ContinuousAt.comp (g := Complex.log)
              (_root_.continuousAt_clog (one_sub_div_mem_slitPlane (q.2 k)))
              (continuousAt_const.sub (continuousAt_const.div (hzW.continuousAt.sub
                continuousAt_const) (norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _)
                (q.2 k)))))))))) _
    have ho := (isOpenEmbedding_affineIncl hm hN ha₀).comp hW_open.isOpenEmbedding_subtypeVal
    have hq₀W : q₀ ∈ W := fun k ↦ by simpa only [zeta_affineIncl] using hq₀ k
    have hcomp_eq : deformMap hm hN ha₀ ha ∘ (affineIncl hm hN ha₀ ∘ (Subtype.val : W → _)) =
        affineIncl hm hN ha ∘ ψ := by
      ext ⟨q, hq⟩
      have hmem : affineIncl hm hN ha₀ q ∈ deformOpen hm hN ha₀ a :=
        ⟨⟨q, rfl⟩, fun k ↦ by simpa only [zeta_affineIncl] using hq k⟩
      simp only [Function.comp_apply, deformMap_eq_of_mem hm hN ha₀ ha hmem, deformPoint, ψ, zW,
        zeta_affineIncl, wFun_affineIncl]
    rw [show affineIncl hm hN ha₀ q₀ = (affineIncl hm hN ha₀ ∘ Subtype.val) ⟨q₀, hq₀W⟩ from rfl,
      ← ho.continuousAt_iff, hcomp_eq]
    exact ((isOpenEmbedding_affineIncl hm hN ha).continuous.comp hψ_cont).continuousAt
  rw [contMDiffAt_iff]; refine ⟨hcont_at, ?_⟩
  let e₀ := chartAt ℂ (affineIncl hm hN ha₀ q₀)
  have hsrc : affineIncl hm hN ha₀ q₀ ∈ e₀.source := mem_chart_source ℂ _
  have htgt : e₀ (affineIncl hm hN ha₀ q₀) ∈ e₀.target := e₀.map_source hsrc
  have hev : (extChartAt 𝓘(ℝ, ℂ) (deformMap hm hN ha₀ ha (affineIncl hm hN ha₀ q₀)) ∘
      deformMap hm hN ha₀ ha ∘ (extChartAt 𝓘(ℝ, ℂ) (affineIncl hm hN ha₀ q₀)).symm) =ᶠ[
      𝓝 (extChartAt 𝓘(ℝ, ℂ) (affineIncl hm hN ha₀ q₀) (affineIncl hm hN ha₀ q₀))] id := by
    filter_upwards [Filter.inter_mem (e₀.open_target.mem_nhds htgt)
      ((e₀.continuousAt_symm htgt).preimage_mem_nhds
        (by rw [e₀.left_inv hsrc]; exact (isOpen_deformOpen hm hN ha₀).mem_nhds hP₀U))] with z hz
    obtain ⟨q', hq'⟩ := hz.2.1
    change chartAt ℂ (deformMap hm hN ha₀ ha (affineIncl hm hN ha₀ q₀))
      (deformMap hm hN ha₀ ha (e₀.symm z)) = z
    rw [deformMap_eq_of_mem hm hN ha₀ ha hP₀U, deformMap_eq_of_mem hm hN ha₀ ha hz.2]
    simp only [deformPoint, chartAt_affineIncl_eq, zeta_affineIncl]
    rw [← hq', ← chartAt_affineIncl_eq q₀ q', hq']; exact e₀.right_inv hz.1
  exact contDiffWithinAt_id.congr_of_eventuallyEq (nhdsWithin_le_nhds hev) hev.self_of_nhds

section DeformCurve
variable {hm : 0 < m} {hN : 0 < N} {ha₀ : Function.Injective a₀}
  (γ : ClosedCurve (SuperellipticSurface hm hN ha₀)) (hγ : IsAffineCurve γ)
  (ha : Function.Injective a)
  (hclose : ∀ x ∈ γ.trace, ∀ k : Fin N, ‖a k - a₀ k‖ < ‖zeta x - a₀ k‖)

/-- Canonical holomorphic deformation of an affine closed contour `γ` on
`SuperellipticSurface hm hN ha₀` to a closed contour on `SuperellipticSurface hm hN ha` when `a` is
sufficiently close to `a₀` along `γ.trace`. -/
noncomputable def deformClosedCurve : ClosedCurve (SuperellipticSurface hm hN ha) where
  toFun t :=
    let s := max γ.a (min t γ.b)
    have hs : s ∈ Set.Icc γ.a γ.b := ⟨le_max_left _ _, max_le γ.lt.le (min_le_right _ _)⟩
    deformPoint ha (γ s) ((isAffineCurve_iff γ).mp hγ (γ.apply_mem_trace hs))
      (hclose (γ s) (γ.apply_mem_trace hs))
  a := γ.a
  b := γ.b
  piecewiseC1 := by
    refine (γ.piecewiseC1.induction_on
      (P := fun u v ↦ Set.Icc u v ⊆ Set.Icc γ.a γ.b →
        TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, ℂ) 1 (deformMap hm hN ha₀ ha ∘ γ) u v)
      (fun u v huv hpiece hsub ↦ TauCeti.Manifold.IsPiecewiseContMDiffOn.of_contMDiffOn huv
        ((contMDiffOn_deformMap hm hN ha₀ ha).comp hpiece fun t ht ↦
          ⟨hγ (γ.apply_mem_trace (hsub ht)), hclose (γ t) (γ.apply_mem_trace (hsub ht))⟩))
      (fun u v w huv hvw ih₁ ih₂ hsub ↦
        (ih₁ ((Set.Icc_subset_Icc_right hvw.le).trans hsub)).trans
          (ih₂ ((Set.Icc_subset_Icc_left huv.le).trans hsub))) Set.Subset.rfl).congr fun t ht ↦ ?_
    have hs : max γ.a (min t γ.b) = t := by rw [min_eq_left ht.2, max_eq_right ht.1]
    have hU : γ t ∈ deformOpen hm hN ha₀ a :=
      ⟨hγ (γ.apply_mem_trace ht), hclose (γ t) (γ.apply_mem_trace ht)⟩
    simp only [Function.comp_apply, deformMap_eq_of_mem hm hN ha₀ ha hU, deformPoint, hs]
  closed := by
    have ha_c : max γ.a (min γ.a γ.b) = γ.a := by rw [min_eq_left γ.lt.le, max_self]
    have hb_c : max γ.a (min γ.b γ.b) = γ.b := by rw [min_self, max_eq_right γ.lt.le]
    simp only [deformPoint, ha_c, hb_c, γ.closed_apply]
@[simp] theorem deformClosedCurve_a : (deformClosedCurve γ hγ ha hclose).a = γ.a := by rfl
@[simp] theorem deformClosedCurve_b : (deformClosedCurve γ hγ ha hclose).b = γ.b := by rfl

/-- The deformed closed contour remains in the affine locus of `SuperellipticSurface hm hN ha`. -/
theorem deformClosedCurve_trace_subset : IsAffineCurve (deformClosedCurve γ hγ ha hclose) := by
  intro x hx; rw [ClosedCurve.mem_trace_iff] at hx; obtain ⟨t, _, rfl⟩ := hx; exact ⟨_, rfl⟩

/-- `zeta` is preserved pointwise along `deformClosedCurve` on `[γ.a, γ.b]`. -/
theorem zeta_deformClosedCurve {t : ℝ} (ht : t ∈ Set.Icc γ.a γ.b) :
    zeta (deformClosedCurve γ hγ ha hclose t) = zeta (γ t) := by
  have hs : max γ.a (min t γ.b) = t := by rw [min_eq_left ht.2, max_eq_right ht.1]
  unfold deformClosedCurve; simp only [deformPoint, zeta_affineIncl, hs]

/-- Exact radical formula for `wFun` along `deformClosedCurve` on `[γ.a, γ.b]`. -/
theorem wFun_deformClosedCurve {t : ℝ} (ht : t ∈ Set.Icc γ.a γ.b) :
    wFun (deformClosedCurve γ hγ ha hclose t) = wFun (γ t) * deformFactor m a₀ a (zeta (γ t)) := by
  have hs : max γ.a (min t γ.b) = t := by rw [min_eq_left ht.2, max_eq_right ht.1]
  unfold deformClosedCurve; simp only [deformPoint, wFun_affineIncl, hs]

end DeformCurve

/-- At `a = a₀`, `deformClosedCurve` agrees pointwise with `γ` on `[γ.a, γ.b]`. -/
theorem deformClosedCurve_self {hm : 0 < m} {hN : 0 < N} {ha₀ : Function.Injective a₀}
    (γ : ClosedCurve (SuperellipticSurface hm hN ha₀)) (hγ : IsAffineCurve γ)
    (hclose : ∀ x ∈ γ.trace, ∀ k : Fin N, ‖a₀ k - a₀ k‖ < ‖zeta x - a₀ k‖)
    {t : ℝ} (ht : t ∈ Set.Icc γ.a γ.b) : deformClosedCurve γ hγ ha₀ hclose t = γ t := by
  have hs : max γ.a (min t γ.b) = t := by rw [min_eq_left ht.2, max_eq_right ht.1]
  obtain ⟨q, hq⟩ := hγ (γ.apply_mem_trace ht)
  unfold deformClosedCurve
  simp only [deformPoint, hs, ← hq, zeta_affineIncl, wFun_affineIncl, deformFactor_self, mul_one]

/-- At `a = a₀`, contour integration along `deformClosedCurve` equals integration along `γ`. -/
theorem integral_deformClosedCurve_self {hm : 0 < m} {hN : 0 < N} {ha₀ : Function.Injective a₀}
    (γ : ClosedCurve (SuperellipticSurface hm hN ha₀)) (hγ : IsAffineCurve γ)
    (hclose : ∀ x ∈ γ.trace, ∀ k : Fin N, ‖a₀ k - a₀ k‖ < ‖zeta x - a₀ k‖)
    (ω : OneForm (SuperellipticSurface hm hN ha₀)) :
    (deformClosedCurve γ hγ ha₀ hclose).integral ω = γ.integral ω := by
  rw [ClosedCurve.integral_def, ClosedCurve.integral_def, deformClosedCurve_a, deformClosedCurve_b]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton γ.b)] with t htb ht_ioc
  rw [Set.uIoc_of_le γ.lt.le] at ht_ioc
  have ht_ioo : t ∈ Set.Ioo γ.a γ.b := ⟨ht_ioc.1, lt_of_le_of_ne ht_ioc.2 htb⟩
  have hev : (deformClosedCurve γ hγ ha₀ hclose : ℝ → SuperellipticSurface hm hN ha₀) =ᶠ[𝓝 t]
      (γ : ℝ → SuperellipticSurface hm hN ha₀) :=
    Filter.eventually_of_mem (Icc_mem_nhds ht_ioo.1 ht_ioo.2)
      (fun _ hs ↦ deformClosedCurve_self γ hγ hclose hs)
  rw [ClosedCurve.pullbackForm_def, ClosedCurve.pullbackForm_def,
    Filter.EventuallyEq.curveVelocity_eq (I := 𝓘(ℝ, ℂ)) hev]
  exact congrArg (fun P ↦ ω P ((tangentSpaceCastModel 𝓘(ℂ) P).symm
    (tangentSpaceCastModel 𝓘(ℝ, ℂ) P (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) γ t))))
    (deformClosedCurve_self γ hγ hclose (Set.Ioo_subset_Icc_self ht_ioo))
private lemma integral_deformClosedCurve_transfer {hm : 0 < m} {hN : 0 < N}
    {ha₀ : Function.Injective a₀} (γ : ClosedCurve (SuperellipticSurface hm hN ha₀))
    (hγ : IsAffineCurve γ) (ha : Function.Injective a)
    (hclose : ∀ x ∈ γ.trace, ∀ k : Fin N, ‖a k - a₀ k‖ < ‖zeta x - a₀ k‖) (f : ℂ → ℂ → ℂ)
    (hf : ContinuousOn (fun P : SuperellipticSurface hm hN ha ↦ f (zeta P) (wFun P))
      (deformClosedCurve γ hγ ha hclose).trace)
    (hf₀ : ContinuousOn (fun P : SuperellipticSurface hm hN ha₀ ↦
      f (zeta P) (wFun P * deformFactor m a₀ a (zeta P))) γ.trace) :
    (deformClosedCurve γ hγ ha hclose).integral
        ((fun P : SuperellipticSurface hm hN ha ↦ f (zeta P) (wFun P)) •
          mvfderiv 𝓘(ℂ) (zeta : SuperellipticSurface hm hN ha → ℂ)) =
      γ.integral ((fun P : SuperellipticSurface hm hN ha₀ ↦
        f (zeta P) (wFun P * deformFactor m a₀ a (zeta P))) •
        mvfderiv 𝓘(ℂ) (zeta : SuperellipticSurface hm hN ha₀ → ℂ)) := by
  let γa := deformClosedCurve γ hγ ha hclose
  let ωa : OneForm (SuperellipticSurface hm hN ha) :=
    (fun P : SuperellipticSurface hm hN ha ↦ f (zeta P) (wFun P)) •
      mvfderiv 𝓘(ℂ) (zeta : SuperellipticSurface hm hN ha → ℂ)
  let ω₀ : OneForm (SuperellipticSurface hm hN ha₀) :=
    (fun P : SuperellipticSurface hm hN ha₀ ↦ f (zeta P) (wFun P * deformFactor m a₀ a (zeta P))) •
      mvfderiv 𝓘(ℂ) (zeta : SuperellipticSurface hm hN ha₀ → ℂ)
  have hint_a : IntervalIntegrable (γa.pullbackForm ωa) volume γ.a γ.b := by
    simpa [γa] using γa.intervalIntegrable_pullbackForm_smul hf
      (holomorphicAt_mvfderiv_zeta_of_affine (deformClosedCurve_trace_subset γ hγ ha hclose))
  have hint_0 : IntervalIntegrable (γ.pullbackForm ω₀) volume γ.a γ.b :=
    γ.intervalIntegrable_pullbackForm_smul hf₀ (holomorphicAt_mvfderiv_zeta_of_affine hγ)
  rw [ClosedCurve.integral_def, ClosedCurve.integral_def, deformClosedCurve_a, deformClosedCurve_b]
  refine γ.piecewiseC1.induction_on (P := fun u v ↦ Set.Icc u v ⊆ Set.Icc γ.a γ.b →
      ∫ t in u..v, γa.pullbackForm ωa t = ∫ t in u..v, γ.pullbackForm ω₀ t)
    (fun u v huv hpiece hsub ↦ ?_) (fun u v w huv hvw ih₁ ih₂ hsub ↦ ?_) Set.Subset.rfl
  · refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton v)] with t htv ht_ioc
    rw [Set.uIoc_of_le huv.le] at ht_ioc
    have ht_ioo : t ∈ Set.Ioo u v := ⟨ht_ioc.1, lt_of_le_of_ne ht_ioc.2 htv⟩
    have ht_icc : t ∈ Set.Icc γ.a γ.b := hsub (Set.Ioo_subset_Icc_self ht_ioo)
    have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ t :=
      (hpiece.mdifferentiableOn one_ne_zero t (Set.Ioo_subset_Icc_self ht_ioo)).mdifferentiableAt
        (Icc_mem_nhds ht_ioo.1 ht_ioo.2)
    have hγa_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γa t :=
      ((((contMDiffOn_deformMap hm hN ha₀ ha).comp hpiece fun s hs ↦
        ⟨hγ (γ.apply_mem_trace (hsub hs)),
          hclose (γ s) (γ.apply_mem_trace (hsub hs))⟩).congr fun s hs ↦ by
        have hs_icc := hsub hs
        have hcl : max γ.a (min s γ.b) = s := by rw [min_eq_left hs_icc.2, max_eq_right hs_icc.1]
        have hUs : γ s ∈ deformOpen hm hN ha₀ a :=
          ⟨hγ (γ.apply_mem_trace hs_icc), hclose (γ s) (γ.apply_mem_trace hs_icc)⟩
        dsimp only [γa]; unfold deformClosedCurve
        simp only [Function.comp_apply, deformMap_eq_of_mem hm hN ha₀ ha hUs, deformPoint, hcl]
      ).mdifferentiableOn one_ne_zero t (Set.Ioo_subset_Icc_self ht_ioo)).mdifferentiableAt
        (Icc_mem_nhds ht_ioo.1 ht_ioo.2)
    obtain ⟨q₀, hq₀⟩ := hγ (γ.apply_mem_trace ht_icc)
    obtain ⟨q₁, hq₁⟩ := deformClosedCurve_trace_subset γ hγ ha hclose
      (γa.apply_mem_trace (by simpa [γa] using ht_icc))
    have hpb_z :
        γa.pullbackForm (mvfderiv 𝓘(ℂ) zeta) t = γ.pullbackForm (mvfderiv 𝓘(ℂ) zeta) t := by
      rw [γa.pullbackForm_mvfderiv hγa_md (hq₁ ▸ mdifferentiableAt_zeta_affineIncl q₁),
        γ.pullbackForm_mvfderiv hγ_md (hq₀ ▸ mdifferentiableAt_zeta_affineIncl q₀)]
      exact Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem
        (Filter.mem_of_superset (Icc_mem_nhds ht_ioo.1 ht_ioo.2) hsub)
        (fun _ hs ↦ zeta_deformClosedCurve γ hγ ha hclose hs))
    simp only [ωa, ω₀, ClosedCurve.pullbackForm_smul, hpb_z, γa,
      zeta_deformClosedCurve γ hγ ha hclose ht_icc, wFun_deformClosedCurve γ hγ ha hclose ht_icc]
  · have hsub₁ := (Set.Icc_subset_Icc_right hvw.le).trans hsub
    have hsub₂ := (Set.Icc_subset_Icc_left huv.le).trans hsub
    have hmono (x y : ℝ) (hxy : x < y) (hs : Set.Icc x y ⊆ Set.Icc γ.a γ.b) :
        Set.uIcc x y ⊆ Set.uIcc γ.a γ.b :=
      Set.uIcc_subset_uIcc (by simpa [Set.uIcc_of_le γ.lt.le] using hs ⟨le_rfl, hxy.le⟩)
        (by simpa [Set.uIcc_of_le γ.lt.le] using hs ⟨hxy.le, le_rfl⟩)
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint_a.mono_set (hmono u v huv hsub₁)) (hint_a.mono_set (hmono v w hvw hsub₂)),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hint_0.mono_set (hmono u v huv hsub₁)) (hint_0.mono_set (hmono v w hvw hsub₂)),
      ih₁ hsub₁, ih₂ hsub₂]

section DeformCycle
variable {hm : 0 < m} {hN : 0 < N} {ha₀ : Function.Injective a₀}
  (Γ : ComplexCycle (SuperellipticSurface hm hN ha₀)) (hΓ : IsAffineCycle Γ)
  (ha : Function.Injective a) (hclose : ∀ x ∈ Γ.trace, ∀ k : Fin N, ‖a k - a₀ k‖ < ‖zeta x - a₀ k‖)

/-- Canonical holomorphic deformation of an affine complex `1`-cycle `Γ` from
`SuperellipticSurface hm hN ha₀` to `SuperellipticSurface hm hN ha`. -/
noncomputable def deformComplexCycle : ComplexCycle (SuperellipticSurface hm hN ha) :=
  Γ.support.attach.sum fun ⟨γ, hγ⟩ ↦ Finsupp.single (deformClosedCurve γ
    (isAffineCurve_of_mem_support hΓ hγ) ha (close_of_mem_support hclose hγ)) (Γ γ)

/-- The deformed complex `1`-cycle remains in the affine locus of
`SuperellipticSurface hm hN ha`. -/
theorem deformComplexCycle_trace_subset : IsAffineCycle (deformComplexCycle Γ hΓ ha hclose) := by
  intro x hx
  have hsub := ComplexCycle.trace_sum_subset Γ.support.attach
    (fun γ : {γ // γ ∈ Γ.support} ↦ Finsupp.single (deformClosedCurve γ.1
      (isAffineCurve_of_mem_support hΓ γ.2) ha (close_of_mem_support hclose γ.2)) (Γ γ.1)) hx
  simp only [Set.mem_iUnion, exists_prop] at hsub; obtain ⟨⟨γ, _⟩, _, hxγ⟩ := hsub
  exact deformClosedCurve_trace_subset γ _ ha _ (ComplexCycle.trace_single_subset _ _ hxγ)

/-- Expansion of the integral over `deformComplexCycle` as a sum over `Γ.support`. -/
theorem integral_deformComplexCycle_eq_sum (ω : OneForm (SuperellipticSurface hm hN ha)) :
    ComplexCycle.integral ω (deformComplexCycle Γ hΓ ha hclose) =
      ∑ γ ∈ Γ.support.attach, Γ γ.1 * (deformClosedCurve γ.1
        ((isAffineCurve_iff γ.1).mpr fun _ hx ↦
          (isAffineCycle_iff Γ).mp hΓ (ComplexCycle.mem_trace_iff.mpr ⟨γ.1, γ.2, hx⟩)) ha
        (fun _ hx ↦ hclose _ (ComplexCycle.mem_trace_iff.mpr ⟨γ.1, γ.2, hx⟩))).integral ω := by
  rw [deformComplexCycle, map_sum]
  exact Finset.sum_congr rfl fun ⟨γ, _⟩ _ ↦ ComplexCycle.integral_single ω _ (Γ γ)

end DeformCycle

/-- At `a = a₀`, integrating any `1`-form over `deformComplexCycle` agrees with integrating over
`Γ`. -/
theorem integral_deformComplexCycle_self {hm : 0 < m} {hN : 0 < N} {ha₀ : Function.Injective a₀}
    (Γ : ComplexCycle (SuperellipticSurface hm hN ha₀)) (hΓ : IsAffineCycle Γ)
    (hclose : ∀ x ∈ Γ.trace, ∀ k : Fin N, ‖a₀ k - a₀ k‖ < ‖zeta x - a₀ k‖)
    (ω : OneForm (SuperellipticSurface hm hN ha₀)) :
    ComplexCycle.integral ω (deformComplexCycle Γ hΓ ha₀ hclose) = ComplexCycle.integral ω Γ := by
  rw [integral_deformComplexCycle_eq_sum, ComplexCycle.integral_eq_sum_support,
    ← Finset.sum_attach (s := Γ.support)]
  exact Finset.sum_congr rfl fun ⟨γ, _⟩ _ ↦ by rw [integral_deformClosedCurve_self]

end Deformation

/-! ### Differentiation of deformed integrals and Theorem 1 -/

section Theorem1
variable {m N : ℕ} {a₀ a : Fin N → ℂ}

section Deriv
variable {hm : 0 < m} {hN : 0 < N} {ha₀ : Function.Injective a₀}
private lemma update_mem_of_isOpen {D : Set (Fin N → ℂ)} (hD : IsOpen D) (haD : a ∈ D)
    (r : Fin N) : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Metric.closedBall (a r) ε, Function.update a r t ∈ D := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hD a haD
  refine ⟨δ / 2, half_pos hδ, fun t ht ↦
    hball (Metric.mem_ball.mpr ((dist_pi_lt_iff hδ).mpr fun k ↦ ?_))⟩
  rcases eq_or_ne k r with rfl | hkr
  · rw [Function.update_self]; exact lt_of_le_of_lt (Metric.mem_closedBall.mp ht) (half_lt_self hδ)
  · rw [Function.update_of_ne hkr, dist_self]; exact hδ
private lemma continuousOn_deformFactor_prod {S : Set (SuperellipticSurface hm hN ha₀)}
    (hS : S ⊆ Set.range (affineIncl hm hN ha₀)) {r : Fin N} {T : Set ℂ}
    (hclose : ∀ P ∈ S, ∀ t ∈ T, ∀ k : Fin N, ‖Function.update a r t k - a₀ k‖ < ‖zeta P - a₀ k‖) :
    ContinuousOn (fun q : SuperellipticSurface hm hN ha₀ × ℂ ↦
      deformFactor m a₀ (Function.update a r q.2) (zeta q.1)) (S ×ˢ T) := by
  have hzeta : ContinuousOn (fun q : SuperellipticSurface hm hN ha₀ × ℂ ↦ zeta q.1) (S ×ˢ T) :=
    (mdifferentiableOn_zeta_range_affineIncl.continuousOn.mono hS).comp
      continuousOn_fst (fun _ hq ↦ hq.1)
  refine continuousOn_finsetProd Finset.univ fun k _ ↦
    Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul fun q hq ↦ ?_)
  have hne : zeta q.1 - a₀ k ≠ 0 :=
    norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) (hclose q.1 hq.1 q.2 hq.2 k))
  have hupd : ContinuousOn (fun x : SuperellipticSurface hm hN ha₀ × ℂ ↦
      Function.update a r x.2 k) (S ×ˢ T) := by
    rcases eq_or_ne k r with rfl | hkr
    · simpa only [Function.update_self] using continuousOn_snd
    · simpa only [Function.update_of_ne hkr] using continuousOn_const
  exact ContinuousAt.comp_continuousWithinAt (g := Complex.log)
    (_root_.continuousAt_clog (one_sub_div_mem_slitPlane (hclose q.1 hq.1 q.2 hq.2 k)))
    (show ContinuousWithinAt (fun x : SuperellipticSurface hm hN ha₀ × ℂ ↦
        1 - (Function.update a r x.2 k - a₀ k) / (zeta x.1 - a₀ k)) (S ×ˢ T) q from
      continuousWithinAt_const.sub (((hupd q hq).sub continuousWithinAt_const).div
        ((hzeta q hq).sub continuousWithinAt_const) hne))
private lemma continuousOn_deform_integrand {S : Set (SuperellipticSurface hm hN ha₀)}
    (hS : S ⊆ Set.range (affineIncl hm hN ha₀))
    (hclose : ∀ P ∈ S, ∀ k : Fin N, ‖a k - a₀ k‖ < ‖zeta P - a₀ k‖) (k : ℤ) (i : Fin N) (e : ℕ) :
    ContinuousOn (fun P : SuperellipticSurface hm hN ha₀ ↦
      (wFun P * deformFactor m a₀ a (zeta P)) ^ k / (zeta P - a i) ^ e) S := by
  let r₀ : Fin N := ⟨0, hN⟩
  have hdf : ContinuousOn (fun P : SuperellipticSurface hm hN ha₀ ↦
      deformFactor m a₀ a (zeta P)) S := by
    have h := continuousOn_deformFactor_prod (a := a) hS (r := r₀) (T := {a r₀}) fun P hP t ht l ↦
      by rw [Set.mem_singleton_iff.mp ht, Function.update_eq_self]; exact hclose P hP l
    simpa only [Function.comp_def, id_eq, Function.update_eq_self] using
      h.comp (continuousOn_id.prodMk continuousOn_const) (fun P hP ↦ ⟨hP, rfl⟩)
  exact (((mdifferentiableOn_wFun_range_affineIncl.continuousOn.mono hS).mul hdf).zpow₀ _
    (fun P hP ↦ Or.inl (by
      obtain ⟨q₀, rfl⟩ := hS hP
      exact mul_ne_zero (wFun_ne_zero_affineIncl q₀) (deformFactor_ne_zero _ _ _ _)))).div
    (((mdifferentiableOn_zeta_range_affineIncl.continuousOn.mono hS).sub continuousOn_const).pow e)
    (fun P hP ↦ pow_ne_zero e (sub_ne_zero_of_norm_sub_lt (hclose P hP i)))
private lemma integral_deformClosedCurve_div_pow
    (γ : ClosedCurve (SuperellipticSurface hm hN ha₀)) (hγ : IsAffineCurve γ)
    (ha : Function.Injective a)
    (hclose : ∀ x ∈ γ.trace, ∀ k : Fin N, ‖a k - a₀ k‖ < ‖zeta x - a₀ k‖)
    (j : ℕ) (n : ℤ) (i : Fin N) (e : ℕ) :
    (deformClosedCurve γ hγ ha hclose).integral
        ((fun P : SuperellipticSurface hm hN ha ↦ wFun P ^ ((j : ℤ) * n) / (zeta P - a i) ^ e) •
          mvfderiv 𝓘(ℂ) (zeta : SuperellipticSurface hm hN ha → ℂ)) =
      γ.integral ((fun P : SuperellipticSurface hm hN ha₀ ↦
        (wFun P * deformFactor m a₀ a (zeta P)) ^ ((j : ℤ) * n) / (zeta P - a i) ^ e) •
        mvfderiv 𝓘(ℂ) (zeta : SuperellipticSurface hm hN ha₀ → ℂ)) := by
  have haff := deformClosedCurve_trace_subset γ hγ ha hclose
  refine integral_deformClosedCurve_transfer γ hγ ha hclose
    (fun z w ↦ w ^ ((j : ℤ) * n) / (z - a i) ^ e) ?_
    (continuousOn_deform_integrand hγ hclose ((j : ℤ) * n) i e)
  refine ((mdifferentiableOn_wFun_range_affineIncl.continuousOn.mono haff).zpow₀ _
    (fun P hP ↦ Or.inl ?_)).div
    (((mdifferentiableOn_zeta_range_affineIncl.continuousOn.mono haff).sub
      continuousOn_const).pow e)
    (fun P hP ↦ ?_)
  · obtain ⟨q₀, rfl⟩ := haff hP; exact wFun_ne_zero_affineIncl q₀
  · obtain ⟨q₀, rfl⟩ := haff hP
    exact pow_ne_zero e (sub_ne_zero.mpr (zeta_ne_a_affineIncl q₀ i))
private lemma integral_deformClosedCurve_omegaDiff
    (γ : ClosedCurve (SuperellipticSurface hm hN ha₀)) (hγ : IsAffineCurve γ)
    (ha : Function.Injective a)
    (hclose : ∀ x ∈ γ.trace, ∀ k : Fin N, ‖a k - a₀ k‖ < ‖zeta x - a₀ k‖)
    (j : ℕ) (n : ℤ) (i : Fin N) :
    (deformClosedCurve γ hγ ha hclose).integral (omegaDiff hm hN ha j n i) =
      γ.integral ((fun P : SuperellipticSurface hm hN ha₀ ↦
        (wFun P * deformFactor m a₀ a (zeta P)) ^ ((j : ℤ) * n) / (zeta P - a i)) •
        mvfderiv 𝓘(ℂ) (zeta : SuperellipticSurface hm hN ha₀ → ℂ)) := by
  simpa only [omegaDiff_def, pow_one] using
    integral_deformClosedCurve_div_pow γ hγ ha hclose j n i 1
private lemma hasDerivAt_integral_smul_mvfderiv_zeta
    (γ : ClosedCurve (SuperellipticSurface hm hN ha₀)) (hγ : IsAffineCurve γ)
    {z₀ : ℂ} {ε : ℝ} (hε : 0 < ε) {g g' : SuperellipticSurface hm hN ha₀ → ℂ → ℂ}
    (hg_cont : ∀ z ∈ Metric.ball z₀ ε, ContinuousOn (fun P ↦ g P z) γ.trace)
    (hg'_cont : ContinuousOn (fun q : SuperellipticSurface hm hN ha₀ × ℂ ↦ g' q.1 q.2)
      (γ.trace ×ˢ Metric.closedBall z₀ ε))
    (hdiff : ∀ P ∈ γ.trace, ∀ z ∈ Metric.ball z₀ ε, HasDerivAt (g P) (g' P z) z) :
    HasDerivAt (fun z ↦ γ.integral ((fun P : SuperellipticSurface hm hN ha₀ ↦ g P z) •
        mvfderiv 𝓘(ℂ) (zeta : SuperellipticSurface hm hN ha₀ → ℂ)))
      (γ.integral ((fun P : SuperellipticSurface hm hN ha₀ ↦ g' P z₀) •
        mvfderiv 𝓘(ℂ) (zeta : SuperellipticSurface hm hN ha₀ → ℂ))) z₀ := by
  obtain ⟨M, hM⟩ :=
    (γ.isCompact_trace.prod (isCompact_closedBall z₀ ε)).exists_bound_of_continuousOn hg'_cont
  have hdz := holomorphicAt_mvfderiv_zeta_of_affine hγ
  exact γ.hasDerivAt_integral_of_dominated
    (ω := fun z ↦ (fun P : SuperellipticSurface hm hN ha₀ ↦ g P z) •
      mvfderiv 𝓘(ℂ) (zeta : SuperellipticSurface hm hN ha₀ → ℂ))
    (ω' := fun z ↦ (fun P : SuperellipticSurface hm hN ha₀ ↦ g' P z) •
      mvfderiv 𝓘(ℂ) (zeta : SuperellipticSurface hm hN ha₀ → ℂ))
    (Metric.ball_mem_nhds z₀ hε)
    (fun z hz ↦ γ.intervalIntegrable_pullbackForm_smul (hg_cont z hz) hdz)
    ((γ.intervalIntegrable_pullbackForm hdz).norm.const_mul (max M 0))
    (fun t ht z hz ↦ by
      rw [ClosedCurve.pullbackForm_smul, norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((hM (γ t, z) ⟨γ.apply_mem_trace ht, Metric.ball_subset_closedBall hz⟩).trans
          (le_max_left M 0)) (norm_nonneg _))
    (fun t ht z hz ↦ by
      convert (hdiff (γ t) (γ.apply_mem_trace ht) z hz).mul_const
        (γ.pullbackForm (mvfderiv 𝓘(ℂ) zeta) t) using 1
      · ext; exact γ.pullbackForm_smul _ _ t
      · exact γ.pullbackForm_smul _ _ t)
private lemma hasDerivAt_deformW_zpow (P : SuperellipticSurface hm hN ha₀)
    (hP : P ∈ Set.range (affineIncl hm hN ha₀)) (r : Fin N) (t : ℂ) (k : ℤ)
    (ht : ‖t - a₀ r‖ < ‖zeta P - a₀ r‖) :
    HasDerivAt (fun u : ℂ ↦ (wFun P * deformFactor m a₀ (Function.update a r u) (zeta P)) ^ k)
      (-((k : ℂ) / (m : ℂ)) / (zeta P - t) *
        (wFun P * deformFactor m a₀ (Function.update a r t) (zeta P)) ^ k) t := by
  obtain ⟨q, rfl⟩ := hP; let P₀ := affineIncl hm hN ha₀ q
  let F : ℂ → ℂ := fun u ↦ wFun P₀ * deformFactor m a₀ (Function.update a r u) (zeta P₀)
  have hz0 : zeta P₀ - a₀ r ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) ht)
  have hzt : zeta P₀ - t ≠ 0 := sub_ne_zero_of_norm_sub_lt ht
  let C : ℂ := wFun P₀ * ∏ s ∈ Finset.univ.erase r,
    Complex.exp ((1 / (m : ℂ)) * Complex.log (1 - (a s - a₀ s) / (zeta P₀ - a₀ s)))
  have hfac (u : ℂ) : F u =
      C * Complex.exp ((1 / (m : ℂ)) * Complex.log (1 - (u - a₀ r) / (zeta P₀ - a₀ r))) := by
    dsimp only [F, C]
    rw [deformFactor_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
      Function.update_self, Finset.prod_congr rfl (fun s hs ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)])]; ring
  have hlog : HasDerivAt (fun u : ℂ ↦ Complex.log (1 - (u - a₀ r) / (zeta P₀ - a₀ r)))
      (-(zeta P₀ - t)⁻¹) t := by
    refine (((((hasDerivAt_id' t).sub_const (a₀ r)).div_const
      (zeta P₀ - a₀ r)).const_sub 1).clog (one_sub_div_mem_slitPlane ht)).congr_deriv ?_
    rw [show 1 - (t - a₀ r) / (zeta P₀ - a₀ r) = (zeta P₀ - t) / (zeta P₀ - a₀ r) by
      field_simp [hz0]; ring]
    field_simp [hz0, hzt]
  have hW : HasDerivAt F (-(1 / (m : ℂ)) * (zeta P₀ - t)⁻¹ * F t) t := by
    convert ((Complex.hasDerivAt_exp _).comp t (hlog.const_mul (1 / (m : ℂ)))).const_mul C using 1
    · ext u; exact hfac u
    · rw [hfac t]; ring
  have hW0 : F t ≠ 0 := mul_ne_zero (wFun_ne_zero_affineIncl q) (deformFactor_ne_zero _ _ _ _)
  have hcomp := (hasDerivAt_zpow k (F t) (Or.inl hW0)).comp t hW
  refine hcomp.congr_deriv ?_
  have hpow : F t ^ (k - 1) * F t = F t ^ k := by
    rw [zpow_sub_one₀ hW0, mul_assoc, inv_mul_cancel₀ hW0, mul_one]
  calc (k : ℂ) * F t ^ (k - 1) * (-(1 / (m : ℂ)) * (zeta P₀ - t)⁻¹ * F t)
      = -((k : ℂ) / (m : ℂ)) / (zeta P₀ - t) * (F t ^ (k - 1) * F t) := by ring
    _ = -((k : ℂ) / (m : ℂ)) / (zeta P₀ - t) * F t ^ k := by rw [hpow]
private noncomputable def deformClosedCurveVal (γ : ClosedCurve (SuperellipticSurface hm hN ha₀))
    (hγ : IsAffineCurve γ) {D : Set (Fin N → ℂ)} (hD_inj : ∀ b ∈ D, Function.Injective b)
    (hD_close : ∀ b ∈ D, ∀ x ∈ γ.trace, ∀ k : Fin N, ‖b k - a₀ k‖ < ‖zeta x - a₀ k‖)
    (j : ℕ) (n : ℤ) (i : Fin N) (b : Fin N → ℂ) : ℂ := by
  classical exact if hb : b ∈ D then
    (ClosedCurve.integral (omegaDiff hm hN (hD_inj b hb) j n i)
      (deformClosedCurve γ hγ (hD_inj b hb) (hD_close b hb))) else 0
private lemma hasDerivAt_deformClosedCurve_aux (γ : ClosedCurve (SuperellipticSurface hm hN ha₀))
    (hγ : IsAffineCurve γ) {D : Set (Fin N → ℂ)} (hD : IsOpen D) (haD : a ∈ D)
    (hD_inj : ∀ b ∈ D, Function.Injective b)
    (hD_close : ∀ b ∈ D, ∀ x ∈ γ.trace, ∀ k : Fin N, ‖b k - a₀ k‖ < ‖zeta x - a₀ k‖)
    {j : ℕ} {n : ℤ} {i r : Fin N} (g' : SuperellipticSurface hm hN ha₀ → ℂ → ℂ)
    (hg' : ∀ {ε : ℝ},
      (∀ P ∈ γ.trace, ∀ t ∈ Metric.closedBall (a r) ε, ∀ k : Fin N,
        ‖Function.update a r t k - a₀ k‖ < ‖zeta P - a₀ k‖) →
      ContinuousOn (fun q : SuperellipticSurface hm hN ha₀ × ℂ ↦
          (wFun q.1 * deformFactor m a₀ (Function.update a r q.2) (zeta q.1)) ^ ((j : ℤ) * n))
        (γ.trace ×ˢ Metric.closedBall (a r) ε) →
      ContinuousOn (fun q : SuperellipticSurface hm hN ha₀ × ℂ ↦ zeta q.1)
        (γ.trace ×ˢ Metric.closedBall (a r) ε) →
      ContinuousOn (fun q : SuperellipticSurface hm hN ha₀ × ℂ ↦ g' q.1 q.2)
        (γ.trace ×ˢ Metric.closedBall (a r) ε) ∧
      ∀ P ∈ γ.trace, ∀ z ∈ Metric.ball (a r) ε,
        HasDerivAt (fun t ↦ (wFun P * deformFactor m a₀ (Function.update a r t) (zeta P)) ^
          ((j : ℤ) * n) / (zeta P - Function.update a r t i)) (g' P z) z) :
    HasDerivAt (fun t ↦ deformClosedCurveVal γ hγ hD_inj hD_close j n i (Function.update a r t))
      (γ.integral ((fun P : SuperellipticSurface hm hN ha₀ ↦ g' P (a r)) •
        mvfderiv 𝓘(ℂ) (zeta : SuperellipticSurface hm hN ha₀ → ℂ))) (a r) := by
  obtain ⟨ε, hε, hupd⟩ := update_mem_of_isOpen hD haD r
  have hcb : ∀ P ∈ γ.trace, ∀ t ∈ Metric.closedBall (a r) ε, ∀ k : Fin N,
      ‖Function.update a r t k - a₀ k‖ < ‖zeta P - a₀ k‖ :=
    fun P hP t ht k ↦ hD_close _ (hupd t ht) P hP k
  have hWk : ContinuousOn (fun q : SuperellipticSurface hm hN ha₀ × ℂ ↦
      (wFun q.1 * deformFactor m a₀ (Function.update a r q.2) (zeta q.1)) ^ ((j : ℤ) * n))
      (γ.trace ×ˢ Metric.closedBall (a r) ε) := by
    have hw_fst : ContinuousOn (fun q : SuperellipticSurface hm hN ha₀ × ℂ ↦ wFun q.1)
        (γ.trace ×ˢ Metric.closedBall (a r) ε) :=
      (mdifferentiableOn_wFun_range_affineIncl.continuousOn.mono ((isAffineCurve_iff γ).mp hγ)).comp
        continuousOn_fst (fun _ hq ↦ hq.1)
    refine (hw_fst.mul (continuousOn_deformFactor_prod ((isAffineCurve_iff γ).mp hγ) hcb)).zpow₀ _
      fun q hq ↦ Or.inl ?_
    obtain ⟨q₀, hq₀⟩ := (isAffineCurve_iff γ).mp hγ hq.1
    have hw0 : wFun q.1 ≠ 0 := by rw [← hq₀]; exact wFun_ne_zero_affineIncl q₀
    exact mul_ne_zero hw0 (deformFactor_ne_zero _ _ _ _)
  obtain ⟨hg'_cont, hdiff⟩ := hg' hcb hWk
    ((mdifferentiableOn_zeta_range_affineIncl.continuousOn.mono hγ).comp
      continuousOn_fst (fun _ hq ↦ hq.1))
  refine (hasDerivAt_integral_smul_mvfderiv_zeta γ hγ hε
    (g := fun P t ↦ (wFun P * deformFactor m a₀ (Function.update a r t) (zeta P)) ^
      ((j : ℤ) * n) / (zeta P - Function.update a r t i)) (g' := g')
    (fun z hz ↦ (hWk.comp (continuousOn_id.prodMk continuousOn_const)
      (fun _ hP ↦ ⟨hP, Metric.ball_subset_closedBall hz⟩)).div
      ((mdifferentiableOn_zeta_range_affineIncl.continuousOn.mono hγ).sub continuousOn_const)
      (fun P hP ↦ sub_ne_zero_of_norm_sub_lt (hcb P hP z (Metric.ball_subset_closedBall hz) i)))
    hg'_cont hdiff).congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds (a r) hε] with t ht
  have htb := hupd t (Metric.ball_subset_closedBall ht)
  classical simp only [deformClosedCurveVal, htb, ↓reduceDIte]
  exact integral_deformClosedCurve_omegaDiff γ hγ (hD_inj _ htb) (hD_close _ htb) j n i
private lemma hasDerivAt_deformClosedCurve_integral_ne
    (γ : ClosedCurve (SuperellipticSurface hm hN ha₀)) (hγ : IsAffineCurve γ)
    {D : Set (Fin N → ℂ)} (hD : IsOpen D) (haD : a ∈ D) (hD_inj : ∀ b ∈ D, Function.Injective b)
    (hD_close : ∀ b ∈ D, ∀ x ∈ γ.trace, ∀ k : Fin N, ‖b k - a₀ k‖ < ‖zeta x - a₀ k‖)
    {j : ℕ} {n : ℤ} {i r : Fin N} (hri : r ≠ i) :
    HasDerivAt (fun t ↦ deformClosedCurveVal γ hγ hD_inj hD_close j n i (Function.update a r t))
      (-((((j : ℤ) * n : ℤ) : ℂ) / (m : ℂ)) * (a i - a r)⁻¹ *
        ((deformClosedCurve γ hγ (hD_inj a haD) (hD_close a haD)).integral
          (omegaDiff hm hN (hD_inj a haD) j n i) -
         (deformClosedCurve γ hγ (hD_inj a haD) (hD_close a haD)).integral
          (omegaDiff hm hN (hD_inj a haD) j n r))) (a r) := by
  let W : SuperellipticSurface hm hN ha₀ → ℂ → ℂ := fun P t ↦
    wFun P * deformFactor m a₀ (Function.update a r t) (zeta P)
  have hderiv := hasDerivAt_deformClosedCurve_aux γ hγ hD haD hD_inj hD_close (j := j) (n := n)
    (i := i) (r := r) (fun P t ↦ -((((j : ℤ) * n : ℤ) : ℂ) / (m : ℂ)) * W P t ^ ((j : ℤ) * n) /
      ((zeta P - a i) * (zeta P - t))) fun hcb hWk hz ↦ by
    refine ⟨(continuousOn_const.mul hWk).div ((hz.sub continuousOn_const).mul
      (hz.sub continuousOn_snd)) (fun q hq ↦ mul_ne_zero
        (sub_ne_zero_of_norm_sub_lt (by
          simpa [Function.update_of_ne hri.symm] using hcb q.1 hq.1 q.2 hq.2 i))
        (sub_ne_zero_of_norm_sub_lt (by
          simpa [Function.update_self] using hcb q.1 hq.1 q.2 hq.2 r))), fun P hP z hz ↦ ?_⟩
    have hc : ‖z - a₀ r‖ < ‖zeta P - a₀ r‖ := by
      simpa [Function.update_self] using hcb P hP z (Metric.ball_subset_closedBall hz) r
    convert (hasDerivAt_deformW_zpow (a := a) P (hγ hP) r z ((j : ℤ) * n) hc).div_const
      (zeta P - a i) using 1
    · ext t; rw [Function.update_of_ne hri.symm]
    · dsimp only [W]; simp only [div_eq_mul_inv, mul_inv]; ring
  convert hderiv using 1
  rw [integral_deformClosedCurve_omegaDiff, integral_deformClosedCurve_omegaDiff]
  have hair : a i - a r ≠ 0 := sub_ne_zero.mpr ((hD_inj a haD).ne hri.symm)
  have hint (k : Fin N) : IntervalIntegrable (γ.pullbackForm
      ((fun P : SuperellipticSurface hm hN ha₀ ↦
        (wFun P * deformFactor m a₀ a (zeta P)) ^ ((j : ℤ) * n) / (zeta P - a k)) •
        mvfderiv 𝓘(ℂ) (zeta : SuperellipticSurface hm hN ha₀ → ℂ))) volume γ.a γ.b :=
    γ.intervalIntegrable_pullbackForm_smul
      (by simpa only [pow_one] using continuousOn_deform_integrand hγ (hD_close a haD) _ k 1)
      (holomorphicAt_mvfderiv_zeta_of_affine hγ)
  rw [ClosedCurve.integral_def, ClosedCurve.integral_def, ClosedCurve.integral_def,
    ← intervalIntegral.integral_sub (hint i) (hint r), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le γ.lt.le] at ht
  have hzi := sub_ne_zero_of_norm_sub_lt (hD_close a haD (γ t) (γ.apply_mem_trace ht) i)
  have hzr := sub_ne_zero_of_norm_sub_lt (hD_close a haD (γ t) (γ.apply_mem_trace ht) r)
  simp only [ClosedCurve.pullbackForm_smul, W, Function.update_eq_self]
  rw [← sub_mul, ← mul_assoc]; congr 1; field_simp [hair, hzi, hzr]; ring
private lemma hasDerivAt_deformClosedCurve_integral_self
    (γ : ClosedCurve (SuperellipticSurface hm hN ha₀)) (hγ : IsAffineCurve γ)
    {D : Set (Fin N → ℂ)} (hD : IsOpen D) (haD : a ∈ D) (hD_inj : ∀ b ∈ D, Function.Injective b)
    (hD_close : ∀ b ∈ D, ∀ x ∈ γ.trace, ∀ k : Fin N, ‖b k - a₀ k‖ < ‖zeta x - a₀ k‖)
    {j : ℕ} {n : ℤ} (i : Fin N) :
    HasDerivAt (fun t ↦ deformClosedCurveVal γ hγ hD_inj hD_close j n i (Function.update a i t))
      ((1 - (((j : ℤ) * n : ℤ) : ℂ) / (m : ℂ)) *
        (deformClosedCurve γ hγ (hD_inj a haD) (hD_close a haD)).integral
          ((fun P : SuperellipticSurface hm hN (hD_inj a haD) ↦
            wFun P ^ ((j : ℤ) * n) / (zeta P - a i) ^ 2) •
            mvfderiv 𝓘(ℂ) (zeta : SuperellipticSurface hm hN (hD_inj a haD) → ℂ))) (a i) := by
  let W : SuperellipticSurface hm hN ha₀ → ℂ → ℂ := fun P t ↦
    wFun P * deformFactor m a₀ (Function.update a i t) (zeta P)
  have hderiv := hasDerivAt_deformClosedCurve_aux γ hγ hD haD hD_inj hD_close (j := j) (n := n)
    (i := i) (r := i) (fun P t ↦ (1 - (((j : ℤ) * n : ℤ) : ℂ) / (m : ℂ)) * W P t ^ ((j : ℤ) * n) /
      (zeta P - t) ^ 2) fun hcb hWk hz ↦ by
    have hden : ∀ q ∈ γ.trace ×ˢ Metric.closedBall (a i) _, zeta q.1 - q.2 ≠ 0 := fun q hq ↦
      sub_ne_zero_of_norm_sub_lt (by simpa [Function.update_self] using hcb q.1 hq.1 q.2 hq.2 i)
    refine ⟨(continuousOn_const.mul hWk).div ((hz.sub continuousOn_snd).pow 2)
      (fun q hq ↦ pow_ne_zero 2 (hden q hq)), fun P hP z hz ↦ ?_⟩
    have hzc := Metric.ball_subset_closedBall hz
    have hc : ‖z - a₀ i‖ < ‖zeta P - a₀ i‖ := by simpa [Function.update_self] using hcb P hP z hzc i
    have hne := hden (P, z) ⟨hP, hzc⟩
    have hd_inv : HasDerivAt (fun u : ℂ ↦ (zeta P - u)⁻¹) (1 / (zeta P - z) ^ 2) z := by
      have hsub := ((hasDerivAt_id z).const_sub (zeta P)).inv hne; rwa [neg_neg] at hsub
    convert (hasDerivAt_deformW_zpow (a := a) P (hγ hP) i z ((j : ℤ) * n) hc).mul hd_inv using 1
    · ext u; simp [Function.update_self, div_eq_mul_inv]
    · field_simp [hne]; ring
  convert hderiv using 1
  rw [integral_deformClosedCurve_div_pow γ hγ (hD_inj a haD) (hD_close a haD) j n i 2,
    ClosedCurve.integral_def, ClosedCurve.integral_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [ClosedCurve.pullbackForm_smul, W, Function.update_eq_self]; ring
private lemma hasDerivAt_deformComplexCycle_lift
    (Γ : ComplexCycle (SuperellipticSurface hm hN ha₀)) (hΓ : IsAffineCycle Γ)
    {D : Set (Fin N → ℂ)} (hD : IsOpen D) (haD : a ∈ D) (hD_inj : ∀ b ∈ D, Function.Injective b)
    (hD_close : ∀ b ∈ D, ∀ x ∈ Γ.trace, ∀ k : Fin N, ‖b k - a₀ k‖ < ‖zeta x - a₀ k‖)
    {j : ℕ} {n : ℤ} (i r : Fin N) {F : (Fin N → ℂ) → ℂ}
    (hF : ∀ (b : Fin N → ℂ) (hb : b ∈ D), F b = ComplexCycle.integral
      (omegaDiff hm hN (hD_inj b hb) j n i) (deformComplexCycle Γ hΓ (hD_inj b hb) (hD_close b hb)))
    (dγ : {γ // γ ∈ Γ.support} → ℂ)
    (hdγ : ∀ γ : {γ // γ ∈ Γ.support}, HasDerivAt
      (fun t ↦ deformClosedCurveVal γ.1 (isAffineCurve_of_mem_support hΓ γ.2) hD_inj
        (fun b hb ↦ close_of_mem_support (hD_close b hb) γ.2) j n i (Function.update a r t))
      (dγ γ) (a r)) :
    HasDerivAt (fun t ↦ F (Function.update a r t))
      (∑ γ ∈ Γ.support.attach, Γ γ.1 * dγ γ) (a r) := by
  obtain ⟨ε, hε, hupd⟩ := update_mem_of_isOpen hD haD r
  refine (HasDerivAt.fun_sum fun (γ : {γ // γ ∈ Γ.support}) (_ : γ ∈ Γ.support.attach) ↦
    (hdγ γ).const_mul (Γ γ.1)).congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds (a r) hε] with t ht
  have htb := hupd t (Metric.ball_subset_closedBall ht)
  rw [hF _ htb, integral_deformComplexCycle_eq_sum]
  exact Finset.sum_congr rfl fun γ _ ↦ by
    classical simp only [deformClosedCurveVal, htb, ↓reduceDIte]

/-- Partial derivative with respect to `a_r` (`r ≠ i`) of the deformed `1`-cycle integral of
`Ω_i^{(j)}(a)`. -/
theorem hasDerivAt_deformComplexCycle_integral_ne
    (Γ : ComplexCycle (SuperellipticSurface hm hN ha₀)) (hΓ : IsAffineCycle Γ)
    {D : Set (Fin N → ℂ)} (hD : IsOpen D) (haD : a ∈ D) (hD_inj : ∀ b ∈ D, Function.Injective b)
    (hD_close : ∀ b ∈ D, ∀ x ∈ Γ.trace, ∀ k : Fin N, ‖b k - a₀ k‖ < ‖zeta x - a₀ k‖)
    {j : ℕ} {n : ℤ} {i r : Fin N} (hri : r ≠ i) {F : (Fin N → ℂ) → ℂ}
    (hF : ∀ (b : Fin N → ℂ) (hb : b ∈ D), F b = ComplexCycle.integral
      (omegaDiff hm hN (hD_inj b hb) j n i)
      (deformComplexCycle Γ hΓ (hD_inj b hb) (hD_close b hb))) :
    HasDerivAt (fun t ↦ F (Function.update a r t))
      (-((((j : ℤ) * n : ℤ) : ℂ) / (m : ℂ)) * (a i - a r)⁻¹ *
        (ComplexCycle.integral (omegaDiff hm hN (hD_inj a haD) j n i)
          (deformComplexCycle Γ hΓ (hD_inj a haD) (hD_close a haD)) -
         ComplexCycle.integral (omegaDiff hm hN (hD_inj a haD) j n r)
          (deformComplexCycle Γ hΓ (hD_inj a haD) (hD_close a haD)))) (a r) := by
  convert hasDerivAt_deformComplexCycle_lift Γ hΓ hD haD hD_inj hD_close i r hF _ (fun γ ↦
    hasDerivAt_deformClosedCurve_integral_ne γ.1 (isAffineCurve_of_mem_support hΓ γ.2) hD haD hD_inj
      (fun b hb ↦ close_of_mem_support (hD_close b hb) γ.2) hri) using 1
  rw [integral_deformComplexCycle_eq_sum, integral_deformComplexCycle_eq_sum,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Diagonal partial derivative with respect to `a_i` of the deformed `1`-cycle integral of
`Ω_i^{(j)}(a)`. -/
theorem hasDerivAt_deformComplexCycle_integral_self
    (Γ : ComplexCycle (SuperellipticSurface hm hN ha₀)) (hΓ : IsAffineCycle Γ)
    {D : Set (Fin N → ℂ)} (hD : IsOpen D) (haD : a ∈ D) (hD_inj : ∀ b ∈ D, Function.Injective b)
    (hD_close : ∀ b ∈ D, ∀ x ∈ Γ.trace, ∀ k : Fin N, ‖b k - a₀ k‖ < ‖zeta x - a₀ k‖)
    {j : ℕ} {n : ℤ} (i : Fin N) {F : (Fin N → ℂ) → ℂ}
    (hF : ∀ (b : Fin N → ℂ) (hb : b ∈ D), F b = ComplexCycle.integral
      (omegaDiff hm hN (hD_inj b hb) j n i)
      (deformComplexCycle Γ hΓ (hD_inj b hb) (hD_close b hb))) :
    HasDerivAt (fun t ↦ F (Function.update a i t))
      (-∑ r ∈ Finset.univ.erase i, -((((j : ℤ) * n : ℤ) : ℂ) / (m : ℂ)) * (a i - a r)⁻¹ *
        (ComplexCycle.integral (omegaDiff hm hN (hD_inj a haD) j n i)
          (deformComplexCycle Γ hΓ (hD_inj a haD) (hD_close a haD)) -
         ComplexCycle.integral (omegaDiff hm hN (hD_inj a haD) j n r)
          (deformComplexCycle Γ hΓ (hD_inj a haD) (hD_close a haD)))) (a i) := by
  convert hasDerivAt_deformComplexCycle_lift Γ hΓ hD haD hD_inj hD_close i i hF _ (fun γ ↦
    hasDerivAt_deformClosedCurve_integral_self γ.1 (isAffineCurve_of_mem_support hΓ γ.2) hD haD
      hD_inj (fun b hb ↦ close_of_mem_support (hD_close b hb) γ.2) i) using 1
  rw [← integral_wFun_zpow_div_sub_sq_eq (deformComplexCycle Γ hΓ (hD_inj a haD) (hD_close a haD))
    (deformComplexCycle_trace_subset Γ hΓ (hD_inj a haD) (hD_close a haD)) j n i,
    integral_deformComplexCycle_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end Deriv

section DeformBall
variable (hm : 0 < m) (hN : 0 < N) (ha₀ : Function.Injective a₀) (p : ℕ)
  (γ : ℕ → ComplexCycle (SuperellipticSurface hm hN ha₀))
  (hγ : ∀ d ∈ Finset.Icc 1 (p - 1), IsAffineCycle (γ d))

include hγ in
private lemma exists_deformRadius : ∃ ε : ℝ, 0 < ε ∧ ε ≤ finiteRadius ha₀ ∧
    ∀ d ∈ Finset.Icc 1 (p - 1), ∀ x ∈ (γ d).trace, ∀ k : Fin N, ε ≤ ‖zeta x - a₀ k‖ := by
  let K : Set (SuperellipticSurface hm hN ha₀) := ⋃ d ∈ Finset.Icc 1 (p - 1), (γ d).trace
  by_cases hK : K.Nonempty
  · have hK_aff : K ⊆ Set.range (affineIncl hm hN ha₀) := fun x hx ↦ by
      simp only [K, Set.mem_iUnion, exists_prop] at hx; obtain ⟨d, hd, hx⟩ := hx; exact hγ d hd hx
    have hmin : ∀ k : Fin N, ∃ x ∈ K, IsMinOn (fun y ↦ ‖zeta y - a₀ k‖) K x := fun k ↦
      ((Finset.Icc 1 (p - 1)).isCompact_biUnion fun d _ ↦ (γ d).isCompact_trace).exists_isMinOn hK
        (((mdifferentiableOn_zeta_range_affineIncl.continuousOn.mono hK_aff).sub
          continuousOn_const).norm)
    let f : Fin N → ℝ := fun k ↦ ‖zeta (hmin k).choose - a₀ k‖
    have hU : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    refine ⟨min (finiteRadius ha₀) (Finset.univ.inf' hU f),
      lt_min (finiteRadius_pos ha₀) ((Finset.lt_inf'_iff hU).mpr fun k _ ↦ ?_), min_le_left _ _,
      fun d hd x hx k ↦ (min_le_right _ _).trans ((Finset.inf'_le f (Finset.mem_univ k)).trans
        ((hmin k).choose_spec.2 (Set.mem_biUnion hd hx)))⟩
    obtain ⟨q, hq⟩ := hK_aff (hmin k).choose_spec.1
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (hq ▸ zeta_ne_a_affineIncl q k))
  · exact ⟨finiteRadius ha₀, finiteRadius_pos ha₀, le_rfl,
      fun d hd x hx _ ↦ absurd ⟨x, Set.mem_biUnion hd hx⟩ hK⟩

/-- Positive radius `ε ≤ finiteRadius ha₀` ensuring every `a` in `Metric.ball a₀ ε` is injective
and keeps all affine cycle traces `γ d` (`1 ≤ d ≤ p - 1`) away from the branch points. -/
noncomputable def deformRadius : ℝ := (exists_deformRadius hm hN ha₀ p γ hγ).choose
theorem deformRadius_pos : 0 < deformRadius hm hN ha₀ p γ hγ :=
  (exists_deformRadius hm hN ha₀ p γ hγ).choose_spec.1
theorem deformRadius_le_finiteRadius : deformRadius hm hN ha₀ p γ hγ ≤ finiteRadius ha₀ :=
  (exists_deformRadius hm hN ha₀ p γ hγ).choose_spec.2.1
theorem deformRadius_le_norm_sub {d : ℕ} (hd : d ∈ Finset.Icc 1 (p - 1))
    {x : SuperellipticSurface hm hN ha₀} (hx : x ∈ (γ d).trace) (k : Fin N) :
    deformRadius hm hN ha₀ p γ hγ ≤ ‖zeta x - a₀ k‖ :=
  (exists_deformRadius hm hN ha₀ p γ hγ).choose_spec.2.2 d hd x hx k

/-- Open ball around `a₀` on which the branch points stay pairwise distinct and every affine cycle
`γ d` (`1 ≤ d ≤ p - 1`) deforms holomorphically. -/
noncomputable def deformBall : Set (Fin N → ℂ) := Metric.ball a₀ (deformRadius hm hN ha₀ p γ hγ)
theorem deformBall_def :
    deformBall hm hN ha₀ p γ hγ = Metric.ball a₀ (deformRadius hm hN ha₀ p γ hγ) := by rfl
theorem isOpen_deformBall : IsOpen (deformBall hm hN ha₀ p γ hγ) := Metric.isOpen_ball
theorem mem_deformBall_self : a₀ ∈ deformBall hm hN ha₀ p γ hγ :=
  Metric.mem_ball_self (deformRadius_pos hm hN ha₀ p γ hγ)
theorem injective_of_mem_deformBall (ha : a ∈ deformBall hm hN ha₀ p γ hγ) :
    Function.Injective a := by
  intro i j hij; by_contra hne
  have hlt := (dist_pi_lt_iff (deformRadius_pos hm hN ha₀ p γ hγ)).mp (Metric.mem_ball.mp ha)
  have hi : ‖a i - a₀ i‖ < deformRadius hm hN ha₀ p γ hγ := by simpa [dist_eq_norm] using hlt i
  have hj : ‖a j - a₀ j‖ < deformRadius hm hN ha₀ p γ hγ := by simpa [dist_eq_norm] using hlt j
  have htri : ‖a₀ i - a₀ j‖ ≤ ‖a j - a₀ j‖ + ‖a i - a₀ i‖ := by
    rw [show a₀ i - a₀ j = (a j - a₀ j) - (a i - a₀ i) by rw [hij]; ring]; exact norm_sub_le _ _
  linarith [two_mul_finiteRadius_lt ha₀ hne, deformRadius_le_finiteRadius hm hN ha₀ p γ hγ]
theorem close_of_mem_deformBall (ha : a ∈ deformBall hm hN ha₀ p γ hγ) {d : ℕ}
    (hd : d ∈ Finset.Icc 1 (p - 1)) {x : SuperellipticSurface hm hN ha₀} (hx : x ∈ (γ d).trace)
    (k : Fin N) : ‖a k - a₀ k‖ < ‖zeta x - a₀ k‖ :=
  lt_of_lt_of_le (by
    simpa [dist_eq_norm] using
      (dist_pi_lt_iff (deformRadius_pos hm hN ha₀ p γ hγ)).mp (Metric.mem_ball.mp ha) k)
    (deformRadius_le_norm_sub hm hN ha₀ p γ hγ hd hx k)

/-- The deformed Schlesinger matrix family `B(a)` on `deformBall` (totalized to `0` outside
`deformBall`). -/
noncomputable def deformedSchlesingerMatrix (θ : Fin N → ℂ) (n : ℤ) (a : Fin N → ℂ) :
    Fin N → Matrix (Fin p) (Fin p) ℂ := by
  classical exact if ha : a ∈ deformBall hm hN ha₀ p γ hγ then
    (schlesingerMatrix hm hN (injective_of_mem_deformBall hm hN ha₀ p γ hγ ha) p θ n
      fun d ↦ if hd : d ∈ Finset.Icc 1 (p - 1) then
        deformComplexCycle (γ d) (hγ d hd) (injective_of_mem_deformBall hm hN ha₀ p γ hγ ha)
          (fun _ hx k ↦ close_of_mem_deformBall hm hN ha₀ p γ hγ ha hd hx k) else 0)
  else 0
theorem deformedSchlesingerMatrix_eq_of_mem (θ : Fin N → ℂ) (n : ℤ)
    (haD : a ∈ deformBall hm hN ha₀ p γ hγ) (ha : Function.Injective a)
    (hclose : ∀ d ∈ Finset.Icc 1 (p - 1), ∀ x ∈ (γ d).trace, ∀ k : Fin N,
      ‖a k - a₀ k‖ < ‖zeta x - a₀ k‖) :
    deformedSchlesingerMatrix hm hN ha₀ p γ hγ θ n a =
      schlesingerMatrix hm hN ha p θ n (fun d ↦ if hd : d ∈ Finset.Icc 1 (p - 1) then
        deformComplexCycle (γ d) (hγ d hd) ha (hclose d hd) else 0) := by
  classical simp only [deformedSchlesingerMatrix, haD, ↓reduceDIte]
theorem deformedSchlesingerMatrix_self (θ : Fin N → ℂ) (n : ℤ) :
    deformedSchlesingerMatrix hm hN ha₀ p γ hγ θ n a₀ = schlesingerMatrix hm hN ha₀ p θ n γ := by
  have hmem := mem_deformBall_self hm hN ha₀ p γ hγ
  rw [deformedSchlesingerMatrix_eq_of_mem hm hN ha₀ p γ hγ θ n hmem ha₀
    (fun _ hd _ hx k ↦ close_of_mem_deformBall hm hN ha₀ p γ hγ hmem hd hx k)]
  funext i; ext k l
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · have hd : (l : ℕ) - (k : ℕ) ∈ Finset.Icc 1 (p - 1) :=
      Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt (Fin.lt_def.mp hkl), by omega⟩
    rw [schlesingerMatrix_apply_of_gt hm hN ha₀ p θ n _ i hkl,
      schlesingerMatrix_apply_of_gt hm hN ha₀ p θ n γ i hkl]
    simp only [hd, ↓reduceDIte]; exact integral_deformComplexCycle_self _ _ _ _
  · simp
  · simp [hlk]

/-- `deformedSchlesingerMatrix` solves the Schlesinger system on `deformBall`. -/
theorem isSchlesingerSolution_deformedSchlesingerMatrix (θ : Fin N → ℂ) (n : ℤ) :
    IsSchlesingerSolution (deformBall hm hN ha₀ p γ hγ)
      (deformedSchlesingerMatrix hm hN ha₀ p γ hγ θ n) := by
  let D := deformBall hm hN ha₀ p γ hγ
  let B := deformedSchlesingerMatrix hm hN ha₀ p γ hγ θ n
  have hD : IsOpen D := isOpen_deformBall hm hN ha₀ p γ hγ
  have hD_inj : ∀ b ∈ D, Function.Injective b :=
    fun _ hb ↦ injective_of_mem_deformBall hm hN ha₀ p γ hγ hb
  have hcl : ∀ b ∈ D, ∀ d ∈ Finset.Icc 1 (p - 1), ∀ x ∈ (γ d).trace, ∀ k : Fin N,
      ‖b k - a₀ k‖ < ‖zeta x - a₀ k‖ :=
    fun _ hb _ hd _ hx k ↦ close_of_mem_deformBall hm hN ha₀ p γ hγ hb hd hx k
  intro a haD i k l
  let γa : ℕ → ComplexCycle (SuperellipticSurface hm hN (hD_inj a haD)) := fun d ↦
    if hd : d ∈ Finset.Icc 1 (p - 1) then
      deformComplexCycle (γ d) (hγ d hd) (hD_inj a haD) (hcl a haD d hd) else 0
  have hBa : B a = schlesingerMatrix hm hN (hD_inj a haD) p θ n γa :=
    deformedSchlesingerMatrix_eq_of_mem hm hN ha₀ p γ hγ θ n haD (hD_inj a haD) (hcl a haD)
  rcases lt_or_ge k l with hkl | hlk
  · let d : ℕ := (l : ℕ) - (k : ℕ)
    have hd_mem : d ∈ Finset.Icc 1 (p - 1) :=
      Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt (Fin.lt_def.mp hkl), by omega⟩
    have hcoeff : -((((l : ℕ) : ℂ) - ((k : ℕ) : ℂ)) * ((n : ℂ) / (m : ℂ))) =
        -((((d : ℤ) * n : ℤ) : ℂ) / (m : ℂ)) := by
      have hsub : ((d : ℕ) : ℂ) = ((l : ℕ) : ℂ) - ((k : ℕ) : ℂ) := by
        dsimp only [d]; rw [Nat.cast_sub (Fin.lt_def.mp hkl).le]
      push_cast; rw [hsub]; ring
    have hF : ∀ (b : Fin N → ℂ) (hb : b ∈ D), B b i k l =
        ComplexCycle.integral (omegaDiff hm hN (hD_inj b hb) d n i)
          (deformComplexCycle (γ d) (hγ d hd_mem) (hD_inj b hb) (hcl b hb d hd_mem)) := by
      intro b hb; dsimp only [B]
      rw [deformedSchlesingerMatrix_eq_of_mem hm hN ha₀ p γ hγ θ n hb (hD_inj b hb) (hcl b hb),
        schlesingerMatrix_apply_of_gt hm hN (hD_inj b hb) p θ n _ i hkl]
      simp only [d, hd_mem, ↓reduceDIte]
    have hcomm (r : Fin N) : (a i - a r)⁻¹ * ((B a i * B a r - B a r * B a i) k l) =
        -((((d : ℤ) * n : ℤ) : ℂ) / (m : ℂ)) * (a i - a r)⁻¹ *
          (ComplexCycle.integral (omegaDiff hm hN (hD_inj a haD) d n i)
            (deformComplexCycle (γ d) (hγ d hd_mem) (hD_inj a haD) (hcl a haD d hd_mem)) -
           ComplexCycle.integral (omegaDiff hm hN (hD_inj a haD) d n r)
            (deformComplexCycle (γ d) (hγ d hd_mem) (hD_inj a haD) (hcl a haD d hd_mem))) := by
      rw [hBa, commutator_schlesingerMatrix]
      simp only [hkl, ↓reduceIte, schlesingerMatrix_apply_of_gt hm hN (hD_inj a haD) p θ n γa i hkl,
        schlesingerMatrix_apply_of_gt hm hN (hD_inj a haD) p θ n γa r hkl, γa, d, hd_mem,
        ↓reduceDIte, hcoeff]; ring
    refine ⟨fun j hji ↦ hcomm j ▸ hasDerivAt_deformComplexCycle_integral_ne (γ d) (hγ d hd_mem) hD
      haD hD_inj (fun b hb ↦ hcl b hb d hd_mem) hji hF, ?_⟩
    rw [Finset.sum_congr rfl fun j _ ↦ hcomm j]
    exact hasDerivAt_deformComplexCycle_integral_self (γ d) (hγ d hd_mem) hD haD hD_inj
      (fun b hb ↦ hcl b hb d hd_mem) i hF
  · have hcomm0 (j : Fin N) : (B a i * B a j - B a j * B a i) k l = 0 := by
      rw [hBa, commutator_schlesingerMatrix]; simp only [not_lt.mpr hlk, ↓reduceIte]
    have hconst (r : Fin N) : HasDerivAt (fun t ↦ B (Function.update a r t) i k l) 0 (a r) := by
      obtain ⟨ε, hε, hupd⟩ := update_mem_of_isOpen hD haD r
      refine (hasDerivAt_const (a r)
        (if k = l then exponent θ n m k i else 0)).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (a r) hε] with t ht
      have htb := hupd t (Metric.ball_subset_closedBall ht); dsimp only [B]
      rw [deformedSchlesingerMatrix_eq_of_mem hm hN ha₀ p γ hγ θ n htb (hD_inj _ htb) (hcl _ htb),
        schlesingerMatrix_apply]
      simp only [not_lt.mpr (Fin.le_def.mp hlk), ↓reduceIte]
    refine ⟨fun j _ ↦ by rw [hcomm0 j, mul_zero]; exact hconst j, ?_⟩
    rw [Finset.sum_eq_zero fun j _ ↦ by rw [hcomm0 j, mul_zero], neg_zero]; exact hconst i

end DeformBall

/-- **Theorem 1 (`\label{thmDGS}`, Dragović–Gontsov–Shramchenko)**:
Given affine `1`-cycles `γ 1, ..., γ (p - 1)` on `SuperellipticSurface hm hN ha₀`, there exist an
open neighborhood `D` of `a₀` inside the configuration space of distinct branch points and a matrix
family `B` on `D` that extends `schlesingerMatrix hm hN ha₀ p θ n γ` via canonical holomorphic
cycle deformation and satisfies the Schlesinger system. -/
theorem schlesingerMatrix_isSchlesingerSolution (hm : 0 < m) (hN : 0 < N)
    (ha₀ : Function.Injective a₀) (p : ℕ) (θ : Fin N → ℂ) (n : ℤ)
    (γ : ℕ → ComplexCycle (SuperellipticSurface hm hN ha₀))
    (hγ : ∀ d ∈ Finset.Icc 1 (p - 1), IsAffineCycle (γ d)) :
    ∃ (D : Set (Fin N → ℂ)) (B : (Fin N → ℂ) → Fin N → Matrix (Fin p) (Fin p) ℂ),
      IsOpen D ∧ a₀ ∈ D ∧ (∀ a ∈ D, Function.Injective a) ∧
      (∀ a ∈ D, ∀ d ∈ Finset.Icc 1 (p - 1), ∀ x ∈ (γ d).trace, ∀ k : Fin N,
        ‖a k - a₀ k‖ < ‖zeta x - a₀ k‖) ∧
      B a₀ = schlesingerMatrix hm hN ha₀ p θ n γ ∧
      (∀ (a : Fin N → ℂ) (_haD : a ∈ D) (ha : Function.Injective a)
        (hclose : ∀ d ∈ Finset.Icc 1 (p - 1), ∀ x ∈ (γ d).trace, ∀ k : Fin N,
          ‖a k - a₀ k‖ < ‖zeta x - a₀ k‖),
        B a = schlesingerMatrix hm hN ha p θ n
          (fun d ↦ if hd : d ∈ Finset.Icc 1 (p - 1) then
            deformComplexCycle (γ d) (hγ d hd) ha (hclose d hd) else 0)) ∧
      IsSchlesingerSolution D B :=
  ⟨deformBall hm hN ha₀ p γ hγ, deformedSchlesingerMatrix hm hN ha₀ p γ hγ θ n,
    isOpen_deformBall hm hN ha₀ p γ hγ, mem_deformBall_self hm hN ha₀ p γ hγ,
    fun _ ha ↦ injective_of_mem_deformBall hm hN ha₀ p γ hγ ha,
    fun _ ha _ hd _ hx k ↦ close_of_mem_deformBall hm hN ha₀ p γ hγ ha hd hx k,
    deformedSchlesingerMatrix_self hm hN ha₀ p γ hγ θ n,
    fun _ haD ha hclose ↦ deformedSchlesingerMatrix_eq_of_mem hm hN ha₀ p γ hγ θ n haD ha hclose,
    isSchlesingerSolution_deformedSchlesingerMatrix hm hN ha₀ p γ hγ θ n⟩

end Theorem1

end Papers.arxiv_2507_10692
