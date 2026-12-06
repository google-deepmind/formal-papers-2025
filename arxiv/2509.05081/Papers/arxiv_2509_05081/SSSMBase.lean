module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ferko, Michele Galli, Zejun
   Huang, Gabriele Tartaglino-Mazzucchelli, "Soliton Surfaces and the Geometry of Integrable
   Deformations of the $\mathbb{CP}^{N-1}$ Model", arXiv:2509.05081 (v1),
   https://arxiv.org/abs/2509.05081. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Auxiliary Field Symmetric Space Sigma Models & $\sqrt{T\bar{T}}$ (`arXiv:2509.05081v1`)
Section 5.1, $\mathbb{CP}^{N-1}$ trace collapse (`cpnDeltaNu2_comm`), Section 5.3, and
Appendix B (`rootTT_t_jv_eq`) of `arXiv:2509.05081v1`. -/

public section
namespace Papers.arxiv_2509_05081
open Complex Filter Set
open scoped Matrix Topology
noncomputable section
local notation "Mat" m:max => Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ

/-! ### 1. Symmetric Z2-graded Lie algebra and Maurer–Cartan projection -/
section Z2GradedLie
/-- Prop-level Lie-ring bracket axioms avoiding `AddCommGroup` diamonds with `NormedSpace`. -/
class IsLieRingBracket (𝔤 : Type*) [AddCommGroup 𝔤] [Bracket 𝔤 𝔤] : Prop where
  add_lie : ∀ x y z : 𝔤, ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆
  lie_add : ∀ x y z : 𝔤, ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆
  lie_self : ∀ x : 𝔤, ⁅x, x⁆ = 0
  leibniz_lie : ∀ x y z : 𝔤, ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆
/-- Prop-level Lie-algebra bracket axioms over `𝕜`. -/
class IsLieBracket (𝕜 𝔤 : Type*) [CommRing 𝕜] [AddCommGroup 𝔤] [Module 𝕜 𝔤] [Bracket 𝔤 𝔤] :
    Prop extends IsLieRingBracket 𝔤 where
  lie_smul : ∀ (t : 𝕜) (x y : 𝔤), ⁅x, t • y⁆ = t • ⁅x, y⁆
instance (priority := 100) instIsLieRingBracketOfLieRing {𝔤 : Type*} [LieRing 𝔤] :
    IsLieRingBracket 𝔤 := ⟨_root_.add_lie, _root_.lie_add, _root_.lie_self, _root_.leibniz_lie⟩
instance (priority := 100) instIsLieRingBracketMatrix {R m : Type*} [NonUnitalRing R] [Fintype m] :
    IsLieRingBracket (Matrix m m R) := by
  refine ⟨?_, ?_, fun _ ↦ by simp [Ring.lie_def], ?_⟩ <;> intro x y z <;>
    simp only [Ring.lie_def, add_mul, mul_add, mul_sub, sub_mul, mul_assoc] <;> abel
instance (priority := 100) instIsLieBracketOfLieAlgebra {𝕜 𝔤 : Type*} [CommRing 𝕜] [LieRing 𝔤]
    [LieAlgebra 𝕜 𝔤] : IsLieBracket 𝕜 𝔤 := ⟨_root_.lie_smul⟩
instance (priority := 100) instIsLieBracketMatrix {𝕜 m : Type*} [CommRing 𝕜] [Fintype m] :
    IsLieBracket 𝕜 (Matrix m m 𝕜) :=
  ⟨fun _ _ _ ↦ by simp only [Ring.lie_def, Matrix.mul_smul, Matrix.smul_mul, smul_sub]⟩
open IsLieRingBracket (add_lie lie_add lie_self)
section
variable {𝔤 : Type*} [AddCommGroup 𝔤] [Bracket 𝔤 𝔤] [IsLieRingBracket 𝔤]
private theorem lie_skew' (x y : 𝔤) : ⁅x, y⁆ = -⁅y, x⁆ := eq_neg_of_add_eq_zero_right <| by
  simpa [add_lie, lie_self] using (lie_add (x + y) x y).symm.trans (lie_self (x + y))
private theorem lie_neg' (x y : 𝔤) : ⁅x, -y⁆ = -⁅x, y⁆ := eq_neg_of_add_eq_zero_right (by
  have h := lie_add x 0 0; rw [add_zero] at h; rw [← lie_add, add_neg_cancel, left_eq_add.mp h])
private theorem neg_lie' (x y : 𝔤) : ⁅-x, y⁆ = -⁅x, y⁆ := by
  rw [lie_skew' (-x) y, lie_neg', neg_neg, ← lie_skew']
private theorem lie_sub' (x y z : 𝔤) : ⁅x, y - z⁆ = ⁅x, y⁆ - ⁅x, z⁆ := by
  rw [sub_eq_add_neg, lie_add, lie_neg', ← sub_eq_add_neg]
private theorem sub_lie' (x y z : 𝔤) : ⁅x - y, z⁆ = ⁅x, z⁆ - ⁅y, z⁆ := by
  rw [sub_eq_add_neg, add_lie, neg_lie', ← sub_eq_add_neg]
end
private theorem smul_lie' {𝕜 𝔤 : Type*} [CommRing 𝕜] [AddCommGroup 𝔤] [Module 𝕜 𝔤] [Bracket 𝔤 𝔤]
    [IsLieBracket 𝕜 𝔤] (t : 𝕜) (x y : 𝔤) : ⁅t • x, y⁆ = t • ⁅x, y⁆ := by
  rw [lie_skew' (t • x) y, IsLieBracket.lie_smul, ← smul_neg, ← lie_skew']
variable {𝕜 𝔤 : Type*} [CommRing 𝕜] [AddCommGroup 𝔤] [Module 𝕜 𝔤]
/-- Symmetric $\mathbb{Z}_2$-grading $\mathfrak{g}^{(0)} \oplus \mathfrak{g}^{(2)}$. -/
class IsSymmZ2Grading [Bracket 𝔤 𝔤] (g0 g2 : Submodule 𝕜 𝔤) : Prop where
  isCompl : IsCompl g0 g2
  lie_mem_zero_zero : ∀ {x y : 𝔤}, x ∈ g0 → y ∈ g0 → ⁅x, y⁆ ∈ g0
  lie_mem_zero_two : ∀ {x y : 𝔤}, x ∈ g0 → y ∈ g2 → ⁅x, y⁆ ∈ g2
  lie_mem_two_two : ∀ {x y : 𝔤}, x ∈ g2 → y ∈ g2 → ⁅x, y⁆ ∈ g0
theorem IsSymmZ2Grading.lie_mem_two_zero [Bracket 𝔤 𝔤] [IsLieRingBracket 𝔤]
    {g0 g2 : Submodule 𝕜 𝔤} {x y : 𝔤} (hx : x ∈ g2) (hy : y ∈ g0) [IsSymmZ2Grading g0 g2] :
    ⁅x, y⁆ ∈ g2 := by rw [lie_skew']; exact g2.neg_mem (IsSymmZ2Grading.lie_mem_zero_two hy hx)
section
variable (g0 g2 : Submodule 𝕜 𝔤) (h : IsCompl g0 g2)
/-- Projection onto $\mathfrak{g}^{(0)}$ along $\mathfrak{g}^{(2)}$. -/
def proj0 : 𝔤 →ₗ[𝕜] 𝔤 := g0.projection g2 h
theorem proj0_def : proj0 g0 g2 h = g0.projection g2 h := by rfl
/-- Projection onto $\mathfrak{g}^{(2)}$ along $\mathfrak{g}^{(0)}$. -/
def proj2 : 𝔤 →ₗ[𝕜] 𝔤 := g2.projection g0 h.symm
theorem proj2_def : proj2 g0 g2 h = g2.projection g0 h.symm := by rfl
@[simp] theorem proj0_add_proj2 (x : 𝔤) :
    proj0 g0 g2 h x + proj2 g0 g2 h x = x := Submodule.projection_add_projection_eq_self h x
@[simp] theorem proj0_mem (x : 𝔤) : proj0 g0 g2 h x ∈ g0 := Submodule.projection_apply_mem h x
@[simp] theorem proj2_mem (x : 𝔤) : proj2 g0 g2 h x ∈ g2 := Submodule.projection_apply_mem h.symm x
end
/-- $a_0 + a_2 = 0$ with $a_0 \in \mathfrak{g}^{(0)}, a_2 \in \mathfrak{g}^{(2)}$ forces $0$. -/
theorem eq_zero_of_add_mem_g0_g2 {g0 g2 : Submodule 𝕜 𝔤} (h : IsCompl g0 g2) {a0 a2 : 𝔤}
    (h0 : a0 ∈ g0) (h2 : a2 ∈ g2) (hsum : a0 + a2 = 0) : a0 = 0 ∧ a2 = 0 :=
  have ha0 : a0 = 0 := (Submodule.mem_bot 𝕜).mp <| h.disjoint.le_bot ⟨h0,
    eq_neg_of_add_eq_zero_left hsum ▸ g2.neg_mem h2⟩; ⟨ha0, by rwa [ha0, zero_add] at hsum⟩
end Z2GradedLie
open IsLieRingBracket (add_lie lie_add)
local notation "P0" => proj0
local notation "P2" => proj2
local notation "z2c" => IsSymmZ2Grading.isCompl

section CalculusOnWorldsheet
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
/-- Directional coordinate partial derivative $\partial_v f(x) = D f(x)(v)$. -/
def dirDeriv (v : E) (f : E → F) (x : E) : F := fderiv ℝ f x v
theorem dirDeriv_def (v : E) (f : E → F) (x : E) : dirDeriv v f x = fderiv ℝ f x v := by rfl
theorem dirDeriv_linearMap_comp (v : E) (L : F →ₗ[ℝ] G) (hL : Continuous L) {f : E → F} {x : E}
    (hf : DifferentiableAt ℝ f x) : dirDeriv v (fun y ↦ L (f y)) x = L (dirDeriv v f x) :=
  congrArg (· v) ((⟨L, hL⟩ : F →L[ℝ] G).hasFDerivAt.comp x hf.hasFDerivAt).fderiv
end CalculusOnWorldsheet
local notation "dd" => dirDeriv
local notation "Df" => DifferentiableAt ℝ

section SSSMCovariant
open IsSymmZ2Grading (lie_mem_zero_zero lie_mem_zero_two lie_mem_two_two)
variable {𝕜 : Type*} [CommRing 𝕜] {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
  [Module 𝕜 𝔤] [Bracket 𝔤 𝔤] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
section
variable (basis : Fin 2 → E) (g0 g2 : Submodule 𝕜 𝔤) (h : IsCompl g0 g2) (j : Fin 2 → E → 𝔤)
/-- The $H$-covariant derivative $\mathcal{D}_\mu X = \partial_\mu X + [j_\mu^{(0)}, X]$. -/
def sssmCovDeriv (μ : Fin 2) (X : E → 𝔤) (x : E) : 𝔤 := dd (basis μ) X x + ⁅P0 g0 g2 h (j μ x), X x⁆
theorem sssmCovDeriv_def (μ : Fin 2) (X : E → 𝔤) (x : E) :
    sssmCovDeriv basis g0 g2 h j μ X x = dd (basis μ) X x + ⁅P0 g0 g2 h (j μ x), X x⁆ := by rfl
/-- The $\mathfrak{g}^{(0)}$ field strength $F_{\mu\nu}^{(0)}$. -/
def sssmFieldStrength (μ ν : Fin 2) (x : E) : 𝔤 :=
  dd (basis μ) (fun y ↦ P0 g0 g2 h (j ν y)) x - dd (basis ν) (fun y ↦ P0 g0 g2 h (j μ y)) x +
    ⁅P0 g0 g2 h (j μ x), P0 g0 g2 h (j ν x)⁆
theorem sssmFieldStrength_def (μ ν : Fin 2) (x : E) : sssmFieldStrength basis g0 g2 h j μ ν x =
    dd (basis μ) (fun y ↦ P0 g0 g2 h (j ν y)) x - dd (basis ν) (fun y ↦ P0 g0 g2 h (j μ y)) x +
      ⁅P0 g0 g2 h (j μ x), P0 g0 g2 h (j ν x)⁆ := by rfl
end
omit [NormedSpace ℝ 𝔤] [Bracket 𝔤 𝔤] in
private theorem continuous_proj2_of_proj0 {g0 g2 : Submodule 𝕜 𝔤} (h : IsCompl g0 g2)
    (hc0 : Continuous (P0 g0 g2 h)) : Continuous (P2 g0 g2 h) :=
  (continuous_id.sub hc0).congr fun y ↦ (eq_sub_of_add_eq' (proj0_add_proj2 g0 g2 h y)).symm
/-- Maurer–Cartan projection theorem (line 1912). -/
theorem maurerCartan_projection [Algebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 𝔤] [IsLieRingBracket 𝔤]
    (basis : Fin 2 → E) (g0 g2 : Submodule 𝕜 𝔤) [IsSymmZ2Grading g0 g2] (hc0 : Continuous (P0 g0
    g2 z2c)) {j : Fin 2 → E → 𝔤} {x : E} (μ ν : Fin 2) (hjμ : Df (j μ) x) (hjν : Df (j ν) x)
    (hmc : dd (basis μ) (j ν) x - dd (basis ν) (j μ) x + ⁅j μ x, j ν x⁆ = 0) :
    sssmFieldStrength basis g0 g2 z2c j μ ν x + ⁅P2 g0 g2 z2c (j μ x), P2 g0 g2 z2c (j ν x)⁆ = 0 ∧
      sssmCovDeriv basis g0 g2 z2c j μ (fun y ↦ P2 g0 g2 z2c (j ν y)) x -
      sssmCovDeriv basis g0 g2 z2c j ν (fun y ↦ P2 g0 g2 z2c (j μ y)) x = 0 := by
  let h : IsCompl g0 g2 := z2c; let p0 := P0 g0 g2 h; let p2 := P2 g0 g2 h
  have hc2 := continuous_proj2_of_proj0 h hc0
  have hd (L : 𝔤 →ₗ[𝕜] 𝔤) hL α f (hf : Df f x) : dd (basis α) (fun y ↦ L (f y)) x =
      L (dd (basis α) f x) := dirDeriv_linearMap_comp (basis α) (L.restrictScalars ℝ) hL hf
  refine eq_zero_of_add_mem_g0_g2 h ?_ ?_ (by
    rw [sssmFieldStrength_def, sssmCovDeriv_def, sssmCovDeriv_def, ← hmc, ← proj0_add_proj2 g0 g2 h
      (dd (basis μ) (j ν) x), ← hd p0 hc0 μ _ hjν, ← hd p2 hc2 μ _ hjν, ← proj0_add_proj2 g0 g2
      h (dd (basis ν) (j μ) x), ← hd p0 hc0 ν _ hjμ, ← hd p2 hc2 ν _ hjμ]
    conv_rhs => rw [← proj0_add_proj2 g0 g2 h (j μ x), ← proj0_add_proj2 g0 g2 h (j ν x)]
    simp only [p0, p2, add_lie, lie_add, lie_skew' (P2 g0 g2 h (j μ x)) (P0 g0 g2 h (j ν x))]
    abel)
  · rw [sssmFieldStrength_def, hd p0 hc0 μ _ hjν, hd p0 hc0 ν _ hjμ]; exact g0.add_mem (g0.add_mem
      (g0.sub_mem (proj0_mem ..) (proj0_mem ..)) (lie_mem_zero_zero (g2 := g2) (proj0_mem ..)
      (proj0_mem ..))) (lie_mem_two_two (g0 := g0) (proj2_mem ..) (proj2_mem ..))
  · rw [sssmCovDeriv_def, sssmCovDeriv_def, hd p2 hc2 μ _ hjν, hd p2 hc2 ν _ hjμ]; exact g2.sub_mem
      (g2.add_mem (proj2_mem ..) (lie_mem_zero_two (proj0_mem ..) (proj2_mem ..)))
      (g2.add_mem (proj2_mem ..) (lie_mem_zero_two (proj0_mem ..) (proj2_mem ..)))
end SSSMCovariant
local notation "Cov" => sssmCovDeriv

section CPNCosetGrading
/-- Block-diagonal subalgebra $\mathfrak{g}^{(0)} \cong \mathfrak{gl}_1 \oplus \mathfrak{gl}_n$. -/
def cpnCosetG0 (n : ℕ) : Submodule ℂ (Mat n) :=
  { carrier := Set.ofPred fun M ↦ ∀ i j, (i = 0 ↔ j ≠ 0) → M i j = 0
    add_mem' := fun ha hb i j h ↦ by simp [ha i j h, hb i j h]
    zero_mem' := fun _ _ _ ↦ rfl, smul_mem' := fun _ _ ha i j h ↦ by simp [ha i j h] }
/-- Off-diagonal coset complement $\mathfrak{g}^{(2)}$ (lines 2024–2047). -/
def cpnCosetG2 (n : ℕ) : Submodule ℂ (Mat n) :=
  { carrier := Set.ofPred fun V ↦ ∀ i j, (i = 0 ↔ j = 0) → V i j = 0
    add_mem' := fun ha hb i j h ↦ by simp [ha i j h, hb i j h]
    zero_mem' := fun _ _ _ ↦ rfl, smul_mem' := fun _ _ ha i j h ↦ by simp [ha i j h] }
theorem mem_cpnCosetG0_iff {n : ℕ} (M : Mat n) :
    M ∈ cpnCosetG0 n ↔ ∀ i j : Fin (n + 1), (i = 0 ↔ j ≠ 0) → M i j = 0 := Iff.rfl
theorem mem_cpnCosetG2_iff {n : ℕ} (V : Mat n) :
    V ∈ cpnCosetG2 n ↔ ∀ i j : Fin (n + 1), (i = 0 ↔ j = 0) → V i j = 0 := Iff.rfl
private abbrev cpnBlk {n : ℕ} (i j : Fin (n + 1)) : Bool := xor (decide (i = 0)) (decide (j = 0))
private theorem cpnBlock_mul {n : ℕ} {p q : Bool} {x y : Mat n}
    (hx : ∀ i j, cpnBlk i j ≠ p → x i j = 0) (hy : ∀ i j, cpnBlk i j ≠ q → y i j = 0) :
    ∀ i j, cpnBlk i j ≠ xor p q → (x * y) i j = 0 := fun i j hij ↦ by
  have hd : ∀ {a b c r s : Bool}, xor a b = r → xor b c = s → xor a c = xor r s := by decide
  rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ ↦ if hp : cpnBlk i k = p then
    mul_eq_zero_of_right _ (hy k j fun hq ↦ hij (hd hp hq)) else mul_eq_zero_of_left (hx i k hp) _
private theorem cpnBlock_lie {n : ℕ} {p q : Bool} {x y : Mat n}
    (hx : ∀ i j, cpnBlk i j ≠ p → x i j = 0) (hy : ∀ i j, cpnBlk i j ≠ q → y i j = 0) :
    ∀ i j, cpnBlk i j ≠ xor p q → ⁅x, y⁆ i j = 0 := fun i j hij ↦ by
  rw [Ring.lie_def, Matrix.sub_apply, cpnBlock_mul hx hy i j hij,
    cpnBlock_mul hy hx i j (Bool.xor_comm p q ▸ hij), sub_zero]
/-- Symmetric $\mathbb{Z}_2$-grading of $\mathfrak{gl}(n + 1, \mathbb{C})$ into `1 ⊕ n` blocks. -/
theorem isSymmZ2Grading_cpnCoset (n : ℕ) : IsSymmZ2Grading (cpnCosetG0 n) (cpnCosetG2 n) := by
  have h0x {x : Mat n} (hx : x ∈ cpnCosetG0 n) i j (_ : cpnBlk i j ≠ false) : x i j = 0 :=
    hx i j (by by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp_all [cpnBlk])
  have h2x {x : Mat n} (hx : x ∈ cpnCosetG2 n) i j (_ : cpnBlk i j ≠ true) : x i j = 0 :=
    hx i j (by by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp_all [cpnBlk])
  refine ⟨⟨Submodule.disjoint_def.mpr fun M h0 h2 ↦ by
      ext i j; exact if h : i = 0 ↔ j = 0 then h2 i j h else h0 i j (by tauto),
    codisjoint_iff.mpr (eq_top_iff.mpr fun M _ ↦ by
      let M0 : Mat n := Matrix.of fun i j ↦ if (i = 0 ↔ j = 0) then M i j else 0
      rw [show M = M0 + (M - M0) from by abel]; exact Submodule.add_mem_sup (fun i j _ ↦ by
        dsimp [M0]; split_ifs <;> tauto) fun i j h ↦ by simp [M0, h])⟩,
    fun hx hy i j _ ↦ cpnBlock_lie (h0x hx) (h0x hy) i j (by by_cases hi : i = 0 <;> simp_all),
    fun hx hy i j _ ↦ cpnBlock_lie (h0x hx) (h2x hy) i j (by by_cases hi : i = 0 <;> simp_all),
    fun hx hy i j _ ↦ cpnBlock_lie (h2x hx) (h2x hy) i j (by by_cases hi : i = 0 <;> simp_all)⟩
/-- Non-vacuity of the $\mathbb{CP}^{N-1}$ coset $\mathbb{Z}_2$-grading for $N = n + 1 \ge 2$. -/
theorem nonvacuous_cpnCoset_grading {n : ℕ} (hn : 1 ≤ n) : ∃ h ∈ cpnCosetG0 n,
    ∃ e1 ∈ cpnCosetG2 n, ∃ e2 ∈ cpnCosetG2 n, ⁅e1, e2⁆ ≠ 0 ∧ ⁅h, e1⁆ ≠ 0 := by
  let k : Fin (n + 1) := ⟨1, Nat.succ_lt_succ hn⟩; have hk : k ≠ 0 := by simp [k, Fin.ext_iff]
  refine ⟨Matrix.single 0 0 1, ?_, Matrix.single 0 k 1, ?_, Matrix.single k 0 1, ?_,
    fun hz ↦ by simpa [Ring.lie_def, hk] using congrArg (· 0 0) hz,
    fun hz ↦ by simpa [Ring.lie_def, hk] using congrArg (· 0 k) hz⟩ <;>
  · intro i j hij; simp only [Matrix.single_apply, ite_eq_right_iff]; rintro ⟨rfl, rfl⟩; simp_all
end CPNCosetGrading

/-! ### 2. AF-SSSM equations of motion, J identities, and Lax flatness -/
section AFSSSMEOM
variable {𝔤 : Type*} [AddCommGroup 𝔤]
/-- Auxiliary-field current $\mathfrak{J}_\pm = -(j_\pm + 2 v_\pm)$ (line 1969). -/
def afSSSMJ (j v : 𝔤) : 𝔤 := -(j + 2 • v)
theorem afSSSMJ_def (j v : 𝔤) : afSSSMJ j v = -(j + 2 • v) := by rfl
/-- Auxiliary-field algebraic EOM $v_\pm^{(2)} + j_\pm^{(2)} + \Delta_\pm = 0$ (line 1962). -/
def afSSSMvEOM (j v Δ : Fin 2 → 𝔤) : Prop := ∀ μ : Fin 2, v μ + j μ + Δ μ = 0
theorem afSSSMvEOM_iff (j v Δ : Fin 2 → 𝔤) :
    afSSSMvEOM j v Δ ↔ ∀ μ : Fin 2, v μ + j μ + Δ μ = 0 := Iff.rfl
private theorem solve_j_of_vEOM {j v Δ : Fin 2 → 𝔤} (hv : afSSSMvEOM j v Δ) (μ : Fin 2) :
    j μ = -v μ - Δ μ := eq_sub_iff_add_eq.mpr (eq_neg_iff_add_eq_zero.mpr (by rw [← hv μ]; abel))
private theorem afSSSMJ_eq_of_vEOM {j v Δ : Fin 2 → 𝔤} (hv : afSSSMvEOM j v Δ) (μ : Fin 2) :
    afSSSMJ (j μ) (v μ) = -v μ + Δ μ := by rw [afSSSMJ_def, solve_j_of_vEOM hv μ, two_smul]; abel
section
variable [Bracket 𝔤 𝔤] [IsLieRingBracket 𝔤]
/-- Commutator cancellation $[v_-, j_+] + [v_+, j_-] = 0$ (line 1973). -/
theorem bracket_v_j_add_eq_zero_of_vEOM {j v Δ : Fin 2 → 𝔤} (hv : afSSSMvEOM j v Δ)
    (hdp : ⁅Δ 0, v 1⁆ = 0) (hdm : ⁅Δ 1, v 0⁆ = 0) : ⁅v 1, j 0⁆ + ⁅v 0, j 1⁆ = 0 := by
  rw [solve_j_of_vEOM hv 0, solve_j_of_vEOM hv 1]; simp only [lie_sub', lie_neg',
    lie_skew' (v 1) (Δ 0), lie_skew' (v 0) (Δ 1), hdp, hdm, lie_skew' (v 1) (v 0)]; abel
/-- First commutator identity $[\mathfrak{J}_+, \mathfrak{J}_-] = [j_+, j_-]$ (line 1979). -/
theorem afSSSMJ_bracket_J_eq {j v Δ : Fin 2 → 𝔤} (hv : afSSSMvEOM j v Δ) (hdp : ⁅Δ 0, v 1⁆ = 0)
    (hdm : ⁅Δ 1, v 0⁆ = 0) : ⁅afSSSMJ (j 0) (v 0), afSSSMJ (j 1) (v 1)⁆ = ⁅j 0, j 1⁆ := by
  rw [afSSSMJ_eq_of_vEOM hv 0, afSSSMJ_eq_of_vEOM hv 1, solve_j_of_vEOM hv 0, solve_j_of_vEOM hv 1]
  simp only [add_lie, sub_lie', neg_lie', lie_add, lie_sub', lie_neg', hdp, hdm,
    lie_skew' (v 0) (Δ 1)]; abel
/-- Second commutator identity $[\mathfrak{J}_+, j_-] = [j_+, \mathfrak{J}_-]$ (line 1979). -/
theorem afSSSMJ_bracket_j_eq {j v Δ : Fin 2 → 𝔤} (hv : afSSSMvEOM j v Δ) (hdp : ⁅Δ 0, v 1⁆ = 0)
    (hdm : ⁅Δ 1, v 0⁆ = 0) : ⁅afSSSMJ (j 0) (v 0), j 1⁆ = ⁅j 0, afSSSMJ (j 1) (v 1)⁆ := by
  rw [afSSSMJ_eq_of_vEOM hv 0, afSSSMJ_eq_of_vEOM hv 1, solve_j_of_vEOM hv 0, solve_j_of_vEOM hv 1]
  simp only [add_lie, sub_lie', neg_lie', lie_add, lie_sub', lie_neg', hdp, hdm,
    lie_skew' (v 0) (Δ 1)]; abel
end
end AFSSSMEOM

section AFSSSMLaxSection
open IsLieBracket (lie_smul)
local notation "fS" => sssmFieldStrength
/-- AF-SSSM Lax connection $L_\pm(z)$ (line 1985), index `0` for `+` and `1` for `-`. -/
def afSSSMLax {𝔤 E : Type*} [AddCommGroup 𝔤] [Module ℂ 𝔤] (g0 g2 : Submodule ℂ 𝔤)
    (h : IsCompl g0 g2) (j v : Fin 2 → E → 𝔤) (z : ℂ) (μ : Fin 2) (x : E) : 𝔤 :=
  -P0 g0 g2 h (j μ x) - ((z ^ 2 + 1) / (z ^ 2 - 1)) • P2 g0 g2 h (j μ x) + ((if μ = 0 then (1 : ℂ)
    else -1) * (2 * z) / (z ^ 2 - 1)) • afSSSMJ (P2 g0 g2 h (j μ x)) (P2 g0 g2 h (v μ x))
theorem afSSSMLax_def {𝔤 E : Type*} [AddCommGroup 𝔤] [Module ℂ 𝔤] (g0 g2 : Submodule ℂ 𝔤)
    (h : IsCompl g0 g2) (j v : Fin 2 → E → 𝔤) (z : ℂ) (μ : Fin 2) (x : E) :
    afSSSMLax g0 g2 h j v z μ x = -P0 g0 g2 h (j μ x) - ((z ^ 2 + 1) / (z ^ 2 - 1)) •
      P2 g0 g2 h (j μ x) + ((if μ = 0 then (1 : ℂ) else -1) * (2 * z) / (z ^ 2 - 1)) •
      afSSSMJ (P2 g0 g2 h (j μ x)) (P2 g0 g2 h (v μ x)) := by rfl
local notation "Lax" => afSSSMLax
variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤] [Bracket 𝔤 𝔤]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Projected AF-SSSM current $\mathfrak{J}_\mu^{(2)}$. -/
abbrev afSSSMJ2 [Module ℂ 𝔤] (g0 g2 : Submodule ℂ 𝔤) (h : IsCompl g0 g2) (j v : Fin 2 → E → 𝔤)
    (μ : Fin 2) (y : E) : 𝔤 := afSSSMJ (P2 g0 g2 h (j μ y)) (P2 g0 g2 h (v μ y))
local notation "J2" => afSSSMJ2
section
variable [Module ℂ 𝔤] (basis : Fin 2 → E) (g0 g2 : Submodule ℂ 𝔤) (h : IsCompl g0 g2)
  (j v : Fin 2 → E → 𝔤)
local notation "C0" => Cov basis g0 g2 h j
local notation "J2'" => J2 g0 g2 h j v
local notation "p2" => P2 g0 g2 h
/-- Off-shell AF-SSSM $g$-EOM (line 1963). -/
def afSSSMgEOM (x : E) : Prop :=
  C0 0 (J2' 1) x + C0 1 (J2' 0) x = 2 • (⁅p2 (v 1 x), p2 (j 0 x)⁆ + ⁅p2 (v 0 x), p2 (j 1 x)⁆)
theorem afSSSMgEOM_iff (x : E) : afSSSMgEOM basis g0 g2 h j v x ↔ C0 0 (J2' 1) x + C0 1 (J2' 0) x =
    2 • (⁅p2 (v 1 x), p2 (j 0 x)⁆ + ⁅p2 (v 0 x), p2 (j 1 x)⁆) := Iff.rfl
/-- On-shell $\mathcal{D}_+ \mathfrak{J}_-^{(2)} + \mathcal{D}_- \mathfrak{J}_+^{(2)} = 0$. -/
def afSSSMOnShellEOM (x : E) : Prop := C0 0 (J2' 1) x + C0 1 (J2' 0) x = 0
theorem afSSSMOnShellEOM_iff (x : E) :
    afSSSMOnShellEOM basis g0 g2 h j v x ↔ C0 0 (J2' 1) x + C0 1 (J2' 0) x = 0 := Iff.rfl
/-- On `afSSSMvEOM` with chiral commutation, `afSSSMgEOM ↔ afSSSMOnShellEOM` (lines 1972–1975). -/
theorem afSSSMgEOM_iff_onShellEOM [IsLieRingBracket 𝔤] (Δ : Fin 2 → 𝔤) (x : E)
    (hv : afSSSMvEOM (fun μ ↦ p2 (j μ x)) (fun μ ↦ p2 (v μ x)) Δ)
    (hdp : ⁅Δ 0, p2 (v 1 x)⁆ = 0) (hdm : ⁅Δ 1, p2 (v 0 x)⁆ = 0) :
    afSSSMgEOM basis g0 g2 h j v x ↔ afSSSMOnShellEOM basis g0 g2 h j v x := by
  rw [afSSSMgEOM_iff, afSSSMOnShellEOM_iff, bracket_v_j_add_eq_zero_of_vEOM hv hdp hdm, smul_zero]
end
/-- Exact algebraic decomposition of the Lax curvature (lines 1080, 1979–1985). -/
theorem afSSSMLax_curvature_eq [NormedSpace ℂ 𝔤] [IsScalarTower ℝ ℂ 𝔤] [IsLieBracket ℂ 𝔤]
    (basis : Fin 2 → E) (g0 g2 : Submodule ℂ 𝔤) (h : IsCompl g0 g2) (hc0 : Continuous (P0 g0 g2
    h)) (j v : Fin 2 → E → 𝔤) (x : E) (hj0 : Df (j 0) x) (hj1 : Df (j 1) x) (hv0 : Df (v 0) x)
    (hv1 : Df (v 1) x) {z : ℂ} (hz1 : z ^ 2 - 1 ≠ 0) (hJJ : ⁅J2 g0 g2 h j v 0 x, J2 g0 g2 h j v
    1 x⁆ = ⁅P2 g0 g2 h (j 0 x), P2 g0 g2 h (j 1 x)⁆) (hJj : ⁅J2 g0 g2 h j v 0 x, P2 g0 g2 h (j 1
    x)⁆ = ⁅P2 g0 g2 h (j 0 x), J2 g0 g2 h j v 1 x⁆) : dd (basis 0) (fun y ↦ Lax g0 g2 h j v z 1
    y) x - dd (basis 1) (fun y ↦ Lax g0 g2 h j v z 0 y) x - ⁅Lax g0 g2 h j v z 0 x, Lax g0 g2 h j
    v z 1 x⁆ = -(fS basis g0 g2 h j 0 1 x + ⁅P2 g0 g2 h (j 0 x), P2 g0 g2 h (j 1 x)⁆) - ((z ^ 2 +
    1) / (z ^ 2 - 1)) • (Cov basis g0 g2 h j 0 (fun y ↦ P2 g0 g2 h (j 1 y)) x - Cov basis g0 g2 h
    j 1 (fun y ↦ P2 g0 g2 h (j 0 y)) x) - ((2 * z) / (z ^ 2 - 1)) • (Cov basis g0 g2 h j 0 (J2 g0
    g2 h j v 1) x + Cov basis g0 g2 h j 1 (J2 g0 g2 h j v 0) x) := by
  let p0 := P0 g0 g2 h; let p2 := P2 g0 g2 h; let L := Lax g0 g2 h j v z; let J := J2 g0 g2 h j v
  have hc2 := continuous_proj2_of_proj0 h hc0; have h10 : (1 : Fin 2) ≠ 0 := by decide
  have dp (K : 𝔤 →ₗ[ℂ] 𝔤) hK {f} (hf : Df f x) : Df (fun y ↦ K (f y)) x :=
    (⟨K.restrictScalars ℝ, hK⟩ : 𝔤 →L[ℝ] 𝔤).differentiableAt.comp x hf
  set a := (z ^ 2 + 1) / (z ^ 2 - 1); set b := (2 * z) / (z ^ 2 - 1)
  have hab : a ^ 2 - b ^ 2 = 1 := by simp only [a, b]; field_simp [hz1]; ring
  have hdL α μ (hj : Df (j μ) x) (hv : Df (v μ) x) : dd (basis α) (fun y ↦ L μ y) x = (-dd (basis
      α) (fun y ↦ p0 (j μ y)) x - a • dd (basis α) (fun y ↦ p2 (j μ y)) x) + ((if μ = 0 then
      (1 : ℂ) else -1) * b) • dd (basis α) (J μ) x := by
    let d : ℂ := (if μ = 0 then (1 : ℂ) else -1) * b
    have hJ : Df (J μ) x := ((dp p2 hc2 hj).fun_add ((dp p2 hc2 hv).fun_const_smul 2)).fun_neg
    have hL : HasFDerivAt (fun y ↦ -p0 (j μ y) - a • p2 (j μ y) + d • J μ y) _ x :=
      ((dp p0 hc0 hj).hasFDerivAt.neg.sub ((dp p2 hc2 hj).hasFDerivAt.const_smul a)).add
        (hJ.hasFDerivAt.const_smul d)
    rw [dirDeriv_def, show (fun y ↦ L μ y) = fun y ↦ -p0 (j μ y) - a • p2 (j μ y) + d • J μ y from
      funext fun y ↦ by fin_cases μ <;> simp [L, J, afSSSMLax_def, p0, p2, a, b, d, mul_div_assoc,
      neg_div], hL.fderiv]; fin_cases μ <;> simp [dirDeriv_def, d]
  have hbr : ⁅L 0 x, L 1 x⁆ = ⁅p0 (j 0 x), p0 (j 1 x)⁆ + a • (⁅p0 (j 0 x), p2 (j 1 x)⁆ -
      ⁅p0 (j 1 x), p2 (j 0 x)⁆) + b • (⁅p0 (j 0 x), J 1 x⁆ + ⁅p0 (j 1 x), J 0 x⁆) +
      (a ^ 2 - b ^ 2) • ⁅p2 (j 0 x), p2 (j 1 x)⁆ := by
    simp only [L, afSSSMLax_def, ↓reduceIte, one_mul, h10, neg_one_mul, neg_div]
    change ⁅-p0 (j 0 x) - a • p2 (j 0 x) + b • J 0 x, -p0 (j 1 x) - a • p2 (j 1 x) + (-b) • J 1
      x⁆ = _
    simp only [p0, p2, J, add_lie, sub_lie', neg_lie', smul_lie' (𝕜 := ℂ), lie_add, lie_sub',
      lie_neg', lie_smul (𝕜 := ℂ), hJJ, hJj, lie_skew' (P2 g0 g2 h (j 0 x)) (P0 g0 g2 h (j 1 x)),
      lie_skew' (J2 g0 g2 h j v 0 x) (P0 g0 g2 h (j 1 x)), smul_smul, sub_smul, smul_sub,
      smul_add, neg_smul, smul_neg, sq, mul_comm b a]; abel
  rw [hdL 0 1 hj1 hv1, hdL 1 0 hj0 hv0, hbr, hab, one_smul]; simp only [sssmFieldStrength_def,
    sssmCovDeriv_def, ↓reduceIte, one_mul, h10, neg_one_mul, smul_add, smul_sub, neg_smul]; abel
/-- Equivalence of Lax flatness and `afSSSMOnShellEOM` for $z \neq 0, z^2 \neq 1$. -/
theorem afSSSMLax_flat_iff_onShellEOM [NormedSpace ℂ 𝔤] [IsScalarTower ℝ ℂ 𝔤] [IsLieBracket ℂ 𝔤]
    (basis : Fin 2 → E) (g0 g2 : Submodule ℂ 𝔤) [IsSymmZ2Grading g0 g2] (hc0 : Continuous (P0 g0
    g2 z2c)) (j v : Fin 2 → E → 𝔤) (x : E) (hj0 : Df (j 0) x) (hj1 : Df (j 1) x) (hv0 : Df (v 0)
    x) (hv1 : Df (v 1) x) (hmc : dd (basis 0) (j 1) x - dd (basis 1) (j 0) x + ⁅j 0 x, j 1 x⁆ =
    0) (hJJ : ⁅J2 g0 g2 z2c j v 0 x, J2 g0 g2 z2c j v 1 x⁆ = ⁅P2 g0 g2 z2c (j 0 x), P2 g0 g2 z2c
    (j 1 x)⁆) (hJj : ⁅J2 g0 g2 z2c j v 0 x, P2 g0 g2 z2c (j 1 x)⁆ = ⁅P2 g0 g2 z2c (j 0 x), J2 g0
    g2 z2c j v 1 x⁆) {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ^ 2 - 1 ≠ 0) : dd (basis 0) (fun y ↦ Lax g0
    g2 z2c j v z 1 y) x - dd (basis 1) (fun y ↦ Lax g0 g2 z2c j v z 0 y) x - ⁅Lax g0 g2 z2c j v z
    0 x, Lax g0 g2 z2c j v z 1 x⁆ = 0 ↔ afSSSMOnShellEOM basis g0 g2 z2c j v x := by
  have ⟨hmc0, hmc2⟩ := maurerCartan_projection basis g0 g2 hc0 0 1 hj0 hj1 hmc
  rw [afSSSMLax_curvature_eq basis g0 g2 z2c hc0 j v x hj0 hj1 hv0 hv1 hz1 hJJ hJj, hmc0, hmc2,
    neg_zero, smul_zero, sub_zero, zero_sub, neg_eq_zero, afSSSMOnShellEOM_iff, smul_eq_zero,
    or_iff_right (div_ne_zero (mul_ne_zero two_ne_zero hz0) hz1)]
end AFSSSMLaxSection

/-! ### 3. CP^(N-1) coset chiral trace collapse and analytic AF instanton lifting -/
section CPNTraceCollapse
variable {n : ℕ} {V : Mat n} (hV : V ∈ cpnCosetG2 n)
include hV
/-- Entrywise block formula for $V^2$ when $V \in \mathfrak{g}^{(2)}$ (line 2050). -/
theorem cpnCosetG2_sq_apply (i j : Fin (n + 1)) : (V ^ 2) i j = if i = 0 ∧ j = 0 then
    ∑ k : Fin (n + 1), V 0 k * V k 0 else if i ≠ 0 ∧ j ≠ 0 then V i 0 * V 0 j else 0 := by
  rw [sq, Matrix.mul_apply]; split_ifs with h1 h2
  · rcases h1 with ⟨rfl, rfl⟩; rfl
  · exact Finset.sum_eq_single 0 (fun k _ _ ↦ by have := hV i k; have := hV k j; simp_all)
      (by simp)
  · exact Finset.sum_eq_zero fun k _ ↦ by
      have := hV i k; have := hV k j; by_cases hi : i = 0 <;> by_cases hk : k = 0 <;> simp_all
/-- Identity $(V^2)_{0,0} = \frac{1}{2} \mathrm{tr}(V^2)$ for $V \in \mathfrak{g}^{(2)}$. -/
theorem cpnCosetG2_sq_zero_zero_eq_half_trace : (V ^ 2) 0 0 = (1 / 2 : ℂ) * (V ^ 2).trace := by
  have h00 : (V ^ 2) 0 0 = ∑ k, V 0 k * V k 0 := by simpa using cpnCosetG2_sq_apply hV 0 0
  have hdiag i : Matrix.diag (V ^ 2) i = V 0 i * V i 0 + if i = 0 then (V ^ 2) 0 0 else 0 := by
    rw [Matrix.diag_apply, cpnCosetG2_sq_apply hV i i]
    by_cases hi : i = 0 <;> [ (subst hi; simp [hV 0 0 Iff.rfl, ← h00]); simp [hi, mul_comm] ]
  rw [Matrix.trace]; simp only [hdiag, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, ← h00, ← two_mul]; ring
/-- Cubic reduction $V \cdot V^2 = (V^2)_{0,0} \cdot V$ (line 2058). -/
theorem cpnCosetG2_mul_sq : V * V ^ 2 = ((V ^ 2) 0 0) • V := by
  have h00 : (V ^ 2) 0 0 = ∑ k, V 0 k * V k 0 := by simpa using cpnCosetG2_sq_apply hV 0 0
  ext i j; rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]; by_cases hj : j = 0
  · subst hj; rw [Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [cpnCosetG2_sq_apply hV k 0, hk])
      (by simp), mul_comm]
  · by_cases hi : i = 0
    · subst hi; have ht k : V 0 k * (V ^ 2) k j = V 0 k * V k 0 * V 0 j := by
        rw [cpnCosetG2_sq_apply hV k j]; by_cases hk : k = 0 <;> simp [hk, hj, hV 0 0 Iff.rfl,
          mul_assoc]
      simp only [ht, ← Finset.sum_mul, ← h00]
    · rw [hV i j (by tauto), mul_zero]; exact Finset.sum_eq_zero fun k _ ↦ if hk : k = 0 then
        by simp [hk, cpnCosetG2_sq_apply hV 0 j, hj] else by simp [hV i k (by tauto)]
/-- Quartic reduction $(V^2)^2 = (V^2)_{0,0} \cdot V^2$ (line 2059). -/
theorem cpnCosetG2_sq_sq : (V ^ 2) ^ 2 = ((V ^ 2) 0 0) • V ^ 2 := by
  rw [sq]; nth_rw 1 [sq]; rw [mul_assoc, cpnCosetG2_mul_sq hV, Matrix.mul_smul, ← sq]
theorem cpnCosetG2_pow_odd (k : ℕ) : V ^ (2 * k + 1) = ((V ^ 2) 0 0) ^ k • V := by
  induction k with | zero => simp | succ k ih => rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by
    omega, pow_add, ih, Matrix.smul_mul, cpnCosetG2_mul_sq hV, smul_smul, ← pow_succ]
theorem cpnCosetG2_pow_even (k : ℕ) : V ^ (2 * k + 2) = ((V ^ 2) 0 0) ^ k • V ^ 2 := by
  rw [pow_succ, cpnCosetG2_pow_odd hV k, Matrix.smul_mul, sq]
/-- Odd chiral traces vanish: $\mathrm{tr}(V^{2k+1}) = 0$ for $V \in \mathfrak{g}^{(2)}$ (2065). -/
theorem cpnCosetG2_trace_pow_odd (k : ℕ) : (V ^ (2 * k + 1)).trace = 0 := by
  have htr : V.trace = 0 := Finset.sum_eq_zero fun i _ ↦ hV i i Iff.rfl
  rw [cpnCosetG2_pow_odd hV k, Matrix.trace_smul, htr, smul_zero]
/-- Even chiral trace collapse $\mathrm{tr}(V^{2k+2}) = 2^{-k} \mathrm{tr}(V^2)^{k+1}$ (2065). -/
theorem cpnCosetG2_trace_pow_even (k : ℕ) :
    (V ^ (2 * k + 2)).trace = (1 / (2 : ℂ) ^ k) * (V ^ 2).trace ^ (k + 1) := by
  rw [cpnCosetG2_pow_even hV k, Matrix.trace_smul, smul_eq_mul,
    cpnCosetG2_sq_zero_zero_eq_half_trace hV, mul_pow, one_div, inv_pow, pow_succ']; ring
end CPNTraceCollapse

section AnalyticInstantonLifting
open scoped Matrix.Norms.Frobenius
local notation "G0" => cpnCosetG0
local notation "G2" => cpnCosetG2
local notation "MatF" n => Mat n →L[ℂ] ℂ
local notation "DfC" => DifferentiableAt ℂ
local notation "J2" => afSSSMJ2
variable {n : ℕ}
/-- Chiral quartic invariant $\nu_2 = \mathrm{tr}(v_+^2)\,\mathrm{tr}(v_-^2)$ (line 2071). -/
def cpnNu2 (vp vm : Mat n) : ℂ := (vp ^ 2).trace * (vm ^ 2).trace
theorem cpnNu2_def (vp vm : Mat n) : cpnNu2 vp vm = (vp ^ 2).trace * (vm ^ 2).trace := by rfl
/-- Variation $\Delta_\pm = 2 E'(\nu_2) \mathrm{tr}(v_\pm^2) v_\mp$ (line 2075). -/
def cpnDeltaNu2 (E' : ℂ) (vSelf vOpp : Mat n) : Mat n := (2 * E' * (vSelf ^ 2).trace) • vOpp
theorem cpnDeltaNu2_def (E' : ℂ) (vSelf vOpp : Mat n) :
    cpnDeltaNu2 E' vSelf vOpp = (2 * E' * (vSelf ^ 2).trace) • vOpp := by rfl
local notation "dNu2" => cpnDeltaNu2
theorem cpnDeltaNu2_comm (E' : ℂ) (vSelf vOpp : Mat n) :
    ⁅cpnDeltaNu2 E' vSelf vOpp, vOpp⁆ = 0 := by
  rw [cpnDeltaNu2_def, Ring.lie_def, Matrix.smul_mul, Matrix.mul_smul, sub_self]
/-- Continuous linear trace pairing $H \mapsto \mathrm{tr}(A H)$ on complex matrices. -/
abbrev matrixTracePair (A : Mat n) : MatF n :=
  ((Matrix.traceLinearMap (Fin (n + 1)) ℂ ℂ).comp (LinearMap.mulLeft ℂ A)).toContinuousLinearMap
local notation "trP" => matrixTracePair
theorem matrixTracePair_zero : trP (0 : Mat n) = 0 := by ext H; simp
/-- Fréchet derivative of $V \mapsto \mathrm{tr}(V^2)$ at $V$ is $H \mapsto 2\,\mathrm{tr}(VH)$. -/
theorem hasFDerivAt_trace_sq (V : Mat n) :
    HasFDerivAt (fun M : Mat n ↦ (M ^ 2).trace) ((2 : ℂ) • trP V) V := by
  let htr := (Matrix.traceLinearMap (Fin (n + 1)) ℂ ℂ).toContinuousLinearMap
  rw [show (fun M : Mat n ↦ (M ^ 2).trace) = fun M ↦ htr (M * M) from funext fun M ↦ by simp
    [htr, sq], show (2 : ℂ) • trP V = htr.comp (V • ContinuousLinearMap.id ℂ _ + MulOpposite.op V
    • ContinuousLinearMap.id ℂ _) from by ext H; simp [htr, Matrix.trace_mul_comm H V, two_mul]]
  exact htr.hasFDerivAt.comp V ((hasFDerivAt_id V).mul' (hasFDerivAt_id V))
/-- Exact variation of $E(\nu_2)$ wrt $v_\mp$ is represented by `cpnDeltaNu2` (line 2075). -/
theorem hasFDerivAt_interactionNu2 {E : ℂ → ℂ} {E' : ℂ} (vp vm : Mat n) (hE : HasDerivAt E E'
    (cpnNu2 vp vm)) :
    HasFDerivAt (fun W ↦ E (cpnNu2 vp W)) (trP (cpnDeltaNu2 E' vp vm)) vm := by
  have hp : trP (dNu2 E' vp vm) = (ContinuousLinearMap.toSpanSingleton ℂ E').comp
      ((vp ^ 2).trace • ((2 : ℂ) • trP vm)) := by
    ext H; change _ = (vp ^ 2).trace * (2 * (vm * H).trace) * E'; simp [cpnDeltaNu2_def]; ring
  exact hp ▸ hE.hasFDerivAt.comp vm ((hasFDerivAt_trace_sq vm).const_mul (vp ^ 2).trace)
/-- Abstract AF-SSSM instanton lifting (lines 2164–2178). -/
theorem afSSSM_lift_of_delta_eq_zero {𝔤 E : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    [NormedSpace ℂ 𝔤] [Bracket 𝔤 𝔤] [IsLieRingBracket 𝔤]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (basis : Fin 2 → E) (g0 g2 : Submodule ℂ 𝔤) (h :
    IsCompl g0 g2) (j v : Fin 2 → E → 𝔤) (Δ : Fin 2 → 𝔤) (x : E) (hv : ∀ μ : Fin 2, ∀ᶠ y in 𝓝 x,
    P2 g0 g2 h (v μ y) = -P2 g0 g2 h (j μ y)) (hΔ : Δ 0 = 0 ∧ Δ 1 = 0) (hseed : Cov basis g0 g2 h j
    0 (fun y ↦ P2 g0 g2 h (j 1 y)) x + Cov basis g0 g2 h j 1 (fun y ↦ P2 g0 g2 h (j 0 y)) x = 0) :
    (∀ μ : Fin 2, afSSSMJ (P2 g0 g2 h (j μ x)) (P2 g0 g2 h (v μ x)) = P2 g0 g2 h (j μ x)) ∧
      afSSSMvEOM (fun μ ↦ P2 g0 g2 h (j μ x)) (fun μ ↦ P2 g0 g2 h (v μ x)) Δ ∧
      afSSSMgEOM basis g0 g2 h j v x := by
  refine ⟨fun μ ↦ by rw [afSSSMJ_def, (hv μ).self_of_nhds, two_smul]; abel, fun μ ↦ by
    fin_cases μ <;> simp [(hv _).self_of_nhds, hΔ.1, hΔ.2], ?_⟩
  have hD α β : Cov basis g0 g2 h j α (J2 g0 g2 h j v β) x =
      Cov basis g0 g2 h j α (fun y ↦ P2 g0 g2 h (j β y)) x := by
    have hJ : J2 g0 g2 h j v β =ᶠ[𝓝 x] fun y ↦ P2 g0 g2 h (j β y) := (hv β).mono fun y hy ↦ by
      dsimp only [afSSSMJ2]; rw [afSSSMJ_def, hy, two_smul]; abel
    simp only [sssmCovDeriv_def, dirDeriv_def, hJ.fderiv_eq, hJ.self_of_nhds]
  rw [afSSSMgEOM_iff, hD 0 1, hD 1 0, hseed, (hv 0).self_of_nhds, (hv 1).self_of_nhds, neg_lie',
    neg_lie', lie_skew' (P2 g0 g2 h (j 1 x)) (P2 g0 g2 h (j 0 x)), neg_neg, add_neg_cancel,
    smul_zero]
private theorem eq_zero_of_trace_mul_conjTranspose_eq_zero {M : Mat n} (h : (M * Mᴴ).trace = 0) :
    M = 0 := by
  have hre : ∑ i, ∑ j, ((M i j).re ^ 2 + (M i j).im ^ 2) = 0 := by
    simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply, map_sum, Complex.mul_re, sub_neg_eq_add,
      ← sq] using congrArg Complex.re h
  ext i j; have hij := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity).mp
      hre i (Finset.mem_univ _)) j (Finset.mem_univ _)
  simp only [Matrix.zero_apply, Complex.ext_iff, Complex.zero_re, Complex.zero_im]
  exact ⟨by nlinarith, by nlinarith⟩
/-- Coset $\mathfrak{g}^{(2)}$ projection abbreviation for $\mathbb{CP}^n$. -/
abbrev cpnProj2 (h : IsCompl (G0 n) (G2 n)) := P2 (G0 n) (G2 n) h
local notation "p2c" => cpnProj2
/-- General gradient lifting criterion (lines 2188–2192). -/
theorem afsm_lift_of_grad_eq_zero {m : ℕ} {E : (Fin m → ℂ) → ℂ} {inv : Mat n × Mat n → Fin m → ℂ}
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] (basis : Fin 2 → S) (j v : Fin 2 → S →
    Mat n) (Δ : Fin 2 → Mat n) (x : S) (hcompl : IsCompl (G0 n) (G2 n)) (hinv : DfC inv (-p2c
    hcompl (j 0 x), -p2c hcompl (j 1 x))) (hgrad : HasFDerivAt E (0 : (Fin m → ℂ) →L[ℂ] ℂ) (inv
    (-p2c hcompl (j 0 x), -p2c hcompl (j 1 x)))) (hrep0 : HasFDerivAt (fun W ↦ E (inv (-p2c hcompl
    (j 0 x), W))) (trP (Δ 0)) (-p2c hcompl (j 1 x))) (hrep1 : HasFDerivAt (fun W ↦ E (inv (W, -p2c
    hcompl (j 1 x)))) (trP (Δ 1)) (-p2c hcompl (j 0 x))) (hv : ∀ μ : Fin 2, ∀ᶠ y in 𝓝 x, p2c
    hcompl (v μ y) = -p2c hcompl (j μ y)) (hseed : Cov basis (G0 n) (G2 n) hcompl j 0 (fun y ↦ p2c
    hcompl (j 1 y)) x + Cov basis (G0 n) (G2 n) hcompl j 1 (fun y ↦ p2c hcompl (j 0 y)) x = 0) :
    Δ 0 = 0 ∧ Δ 1 = 0 ∧ afSSSMvEOM (fun μ ↦ p2c hcompl (j μ x)) (fun μ ↦ p2c hcompl (v μ x)) Δ ∧
      afSSSMgEOM basis (G0 n) (G2 n) hcompl j v x := by
  let jp := -p2c hcompl (j 0 x); let jm := -p2c hcompl (j 1 x)
  have hc0 := hgrad.comp jm (hinv.hasFDerivAt.comp jm ((hasFDerivAt_const jp jm).prodMk
    (hasFDerivAt_id (𝕜 := ℂ) jm))); have hc1 := hgrad.comp jp (hinv.hasFDerivAt.comp jp
    ((hasFDerivAt_id (𝕜 := ℂ) jp).prodMk (hasFDerivAt_const jm jp)))
  rw [ContinuousLinearMap.zero_comp] at hc0 hc1
  have hΔ0 := eq_zero_of_trace_mul_conjTranspose_eq_zero (congrArg (· (Δ 0)ᴴ) (hrep0.unique hc0))
  have hΔ1 := eq_zero_of_trace_mul_conjTranspose_eq_zero (congrArg (· (Δ 1)ᴴ) (hrep1.unique hc1))
  exact ⟨hΔ0, hΔ1, (afSSSM_lift_of_delta_eq_zero basis _ _ hcompl j v Δ x hv ⟨hΔ0, hΔ1⟩ hseed).2⟩
/-- Analytic $E(\nu_2)$ instanton lifting (lines 2159–2181). -/
theorem cpnCoset_instanton_lift_of_analytic {E : ℂ → ℂ} (hE : AnalyticAt ℂ E 0) {S : Type*}
    [NormedAddCommGroup S] [NormedSpace ℝ S] (basis : Fin 2 → S) (j v : Fin 2 → S → Mat n) (x : S)
    (hcompl : IsCompl (G0 n) (G2 n)) (hj0 : ((p2c hcompl (j 0 x)) ^ 2).trace = 0) (hj1 : ((p2c
    hcompl (j 1 x)) ^ 2).trace = 0) (hv : ∀ μ : Fin 2, ∀ᶠ y in 𝓝 x, p2c hcompl (v μ y) = -p2c
    hcompl (j μ y)) (hseed : Cov basis (G0 n) (G2 n) hcompl j 0 (fun y ↦ p2c hcompl (j 1 y)) x + Cov
    basis (G0 n) (G2 n) hcompl j 1 (fun y ↦ p2c hcompl (j 0 y)) x = 0) : let E' := deriv E 0
    let p2 := p2c hcompl; HasFDerivAt (fun W ↦ E (cpnNu2 (p2 (v 0 x)) W)) (0 : MatF n) (p2 (v 1
    x)) ∧ HasFDerivAt (fun W ↦ E (cpnNu2 W (p2 (v 1 x)))) (0 : MatF n) (p2 (v 0 x)) ∧ dNu2 E' (p2
    (v 0 x)) (p2 (v 1 x)) = 0 ∧ dNu2 E' (p2 (v 1 x)) (p2 (v 0 x)) = 0 ∧ afSSSMvEOM (fun μ ↦ p2 (j
    μ x)) (fun μ ↦ p2 (v μ x)) (fun μ ↦ if μ = 0 then dNu2 E' (p2 (v 0 x)) (p2 (v 1 x)) else dNu2
    E' (p2 (v 1 x)) (p2 (v 0 x))) ∧ afSSSMgEOM basis (G0 n) (G2 n) hcompl j v x := by
  let p2 := p2c hcompl; let E' := deriv E 0; let v0 := p2 (v 0 x); let v1 := p2 (v 1 x)
  have hv0 : (v0 ^ 2).trace = 0 := by dsimp [v0]; rw [(hv 0).self_of_nhds, neg_sq]; exact hj0
  have hv1 : (v1 ^ 2).trace = 0 := by dsimp [v1]; rw [(hv 1).self_of_nhds, neg_sq]; exact hj1
  have hd0 : dNu2 E' v0 v1 = 0 := by simp [cpnDeltaNu2_def, hv0]
  have hd1 : dNu2 E' v1 v0 = 0 := by simp [cpnDeltaNu2_def, hv1]
  have hEd : HasDerivAt E E' 0 := hE.differentiableAt.hasDerivAt
  have h0 := hasFDerivAt_interactionNu2 v0 v1 (by simpa [cpnNu2_def, hv0] using hEd)
  have h1 := hasFDerivAt_interactionNu2 v1 v0 (by simpa [cpnNu2_def, hv1] using hEd)
  rw [hd0, matrixTracePair_zero] at h0; rw [hd1, matrixTracePair_zero, show (fun W ↦ E (cpnNu2
    v1 W)) = fun W ↦ E (cpnNu2 W v1) from funext fun W ↦ by simp [cpnNu2_def, mul_comm]] at h1
  exact ⟨h0, h1, hd0, hd1, (afSSSM_lift_of_delta_eq_zero basis _ _ hcompl j v _ x hv
    ⟨hd0, hd1⟩ hseed).2⟩
end AnalyticInstantonLifting

/-! ### 4. Root-TTbar AF elimination (Appendix B), discrepancy notes, and minimization -/
section RootTTElimination
local notation "RMat" m:max => Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ
local notation "ch" => Real.cosh
local notation "sh" => Real.sinh
local notation "th" => Real.tanh
/-- Appendix B auxiliary-field $\sqrt{T\bar{T}}$ Lagrangian (line 2711). -/
def rootTTLagrangianRaw (A s_pm t_vv t_jv_pm t_jv_mp nu2 : ℝ) : ℝ :=
  (1 / 2) * s_pm + t_vv + t_jv_pm + t_jv_mp + A * √nu2
theorem rootTTLagrangianRaw_def (A s_pm t_vv t_jv_pm t_jv_mp nu2 : ℝ) : rootTTLagrangianRaw
    A s_pm t_vv t_jv_pm t_jv_mp nu2 = (1 / 2) * s_pm + t_vv + t_jv_pm + t_jv_mp + A * √nu2 := by rfl
local notation "Lraw" => rootTTLagrangianRaw
/-- Appendix B reduced quantity $\mathcal{L}_0$ (line 2726). -/
def rootTTLagrangianZero (s_pm t_vv t_jv_pm : ℝ) : ℝ := (1 / 2) * s_pm + t_vv + 2 * t_jv_pm
theorem rootTTLagrangianZero_def (s_pm t_vv t_jv_pm : ℝ) :
    rootTTLagrangianZero s_pm t_vv t_jv_pm = (1 / 2) * s_pm + t_vv + 2 * t_jv_pm := by rfl
local notation "L0z" => rootTTLagrangianZero
/-- Symmetry $\mathrm{tr}(j_+ v_-) = \mathrm{tr}(j_- v_+)$ (line 2722). -/
theorem rootTT_t_jv_eq {A t_vv t_jv_pm t_jv_mp nu2 : ℝ} (ht1 : t_vv + t_jv_pm = -A * √nu2)
    (ht2 : t_vv + t_jv_mp = -A * √nu2) : t_jv_pm = t_jv_mp := by linarith
private theorem rootTT_elim_step {A s t x y a b nu2 : ℝ} (hnu : nu2 = a * b) (hnupos : 0 < nu2)
    (h1 : x + s + (A / √nu2) * a * y = 0) (h2 : y + t + (A / √nu2) * b * x = 0) :
    (1 - A ^ 2) * x + s = (A / √nu2) * a * t := by
  have hsr : √nu2 ≠ 0 := (Real.sqrt_pos.mpr hnupos).ne'; field_simp [hsr] at h1 h2 ⊢
  linarith [(mul_eq_zero.mp (by linear_combination √nu2 * h1 - A * a * h2 - A ^ 2 * x *
    ((Real.sq_sqrt hnupos.le).trans hnu) : √nu2 * (√nu2 * (x * (1 - A ^ 2) + s) - A * a * t) =
    0)).resolve_left hsr]
section
variable {A s_pm t_vv t_jv_pm t_jv_mp t_jv_pp t_jv_mm t_j_pp t_j_mm t_v_pp t_v_mm nu2 : ℝ}
/-- Appendix B elimination identities (lines 2753–2754). -/
theorem rootTT_solvefornu (hnu : nu2 = t_v_pp * t_v_mm) (hnupos : 0 < nu2) (ht1 : t_vv + t_jv_pm
    = -A * √nu2) (ht2 : t_vv + t_jv_mp = -A * √nu2) (hpm : t_jv_pm + s_pm + (A / √nu2) * t_v_mm *
    t_jv_pp = 0) (hpp : t_jv_pp + t_j_pp + (A / √nu2) * t_v_pp * t_jv_pm = 0) (hmp : t_jv_mp + s_pm
    + (A / √nu2) * t_v_pp * t_jv_mm = 0) (hmm : t_jv_mm + t_j_mm + (A / √nu2) * t_v_mm * t_jv_mp =
    0) : let L0 := L0z s_pm t_vv t_jv_pm; (1 - A ^ 2) * L0 + (1 / 2) * (1 + A ^ 2) * s_pm + A *
    (1 - A ^ 2) * √nu2 = (A / √nu2) * t_v_mm * t_j_pp ∧ (1 - A ^ 2) * L0 + (1 / 2) * (1 + A ^ 2) *
    s_pm + A * (1 - A ^ 2) * √nu2 = (A / √nu2) * t_v_pp * t_j_mm := by
  have hp1 := rootTT_elim_step (by rw [hnu, mul_comm]) hnupos hpm hpp
  have hp2 := rootTT_elim_step hnu hnupos hmp hmm; rw [rootTTLagrangianZero_def]
  exact ⟨by linear_combination (1 - A ^ 2) * ht1 + hp1,
    by rw [rootTT_t_jv_eq ht1 ht2]; linear_combination (1 - A ^ 2) * ht2 + hp2⟩
/-- Eliminated $\sqrt{T\bar{T}}$ Lagrangian (line 2764) for $|A| < 1$ and positive branch. -/
theorem rootTT_lagrangian_elim (hnu : nu2 = t_v_pp * t_v_mm) (hnupos : 0 < nu2) (hA : |A| < 1)
    (hbranch : 0 ≤ t_v_mm * t_j_pp) (ht1 : t_vv + t_jv_pm = -A * √nu2) (ht2 : t_vv + t_jv_mp = -A
    * √nu2) (hpm : t_jv_pm + s_pm + (A / √nu2) * t_v_mm * t_jv_pp = 0) (hpp : t_jv_pp + t_j_pp + (A
    / √nu2) * t_v_pp * t_jv_pm = 0) (hmp : t_jv_mp + s_pm + (A / √nu2) * t_v_pp * t_jv_mm = 0)
    (hmm : t_jv_mm + t_j_mm + (A / √nu2) * t_v_mm * t_jv_mp = 0) : Lraw A s_pm t_vv t_jv_pm
    t_jv_mp nu2 = -(1 / 2) * ((1 + A ^ 2) / (1 - A ^ 2)) * s_pm + (A / (1 - A ^ 2)) * √(t_j_pp *
    t_j_mm) := by
  have ⟨hs1, hs2⟩ := rootTT_solvefornu hnu hnupos ht1 ht2 hpm hpp hmp hmm
  have hne : 1 - A ^ 2 ≠ 0 := by have := (sq_lt_one_iff_abs_lt_one A).mpr hA; linarith
  have hsr : √nu2 ≠ 0 := (Real.sqrt_pos.mpr hnupos).ne'
  have hQ : (A / √nu2) * t_v_mm * t_j_pp = A * √(t_j_pp * t_j_mm) := by
    by_cases hA0 : A = 0; · simp [hA0]
    · have hbr : t_v_mm * t_j_pp = t_v_pp * t_j_mm := mul_left_cancel₀ (div_ne_zero hA0 hsr)
        (by linear_combination hs2 - hs1)
      rw [show (A / √nu2) * t_v_mm * t_j_pp = A * (t_v_mm * t_j_pp / √nu2) by ring,
        ← Real.sqrt_sq (div_nonneg hbranch (Real.sqrt_nonneg _))]; congr 2
      field_simp [hsr]; rw [Real.sq_sqrt hnupos.le, hnu]; linear_combination (t_v_mm * t_j_pp) * hbr
  rw [rootTTLagrangianZero_def, rootTT_t_jv_eq ht1 ht2, hQ] at hs1
  rw [rootTTLagrangianRaw_def, rootTT_t_jv_eq ht1 ht2]; field_simp [hne]; linarith
end
/-- Matrix-level derivation of Appendix B (lines 2711–2764) from the matrix $v$-EOM. -/
theorem rootTT_matrix_trace_elim {n : ℕ} {A : ℝ} (hA : |A| < 1) (jp jm vp vm : RMat n) (hnupos : 0 <
    (vp ^ 2).trace * (vm ^ 2).trace) (hbranch : 0 ≤ (vm ^ 2).trace * (jp ^ 2).trace) (heom_p : vp +
    jp + (A / √((vp ^ 2).trace * (vm ^ 2).trace) * (vp ^ 2).trace) • vm = 0) (heom_m : vm + jm + (A
    / √((vp ^ 2).trace * (vm ^ 2).trace) * (vm ^ 2).trace) • vp = 0) : Lraw A (jp * jm).trace (vp *
    vm).trace (jp * vm).trace (jm * vp).trace ((vp ^ 2).trace * (vm ^ 2).trace) = -(1 / 2) * ((1 +
    A ^ 2) / (1 - A ^ 2)) * (jp * jm).trace + (A / (1 - A ^ 2)) * √((jp ^ 2).trace *
    (jm ^ 2).trace) := by
  set nu2 := (vp ^ 2).trace * (vm ^ 2).trace
  have tr_eom {u j w : RMat n} {c : ℝ} (h : u + j + (A / √nu2 * c) • w = 0) (M) :
      (M * u).trace + (M * j).trace + (A / √nu2) * c * (M * w).trace = 0 := by
    simpa [Matrix.mul_add, Matrix.mul_smul, mul_assoc] using congrArg (fun X ↦ (M * X).trace) h
  have tp := tr_eom heom_p; have tm := tr_eom heom_m
  have ht1 : (vp * vm).trace + (jp * vm).trace = -A * √nu2 := by
    have h := tp vm; simp only [← sq, Matrix.trace_mul_comm vm] at h
    rw [mul_assoc, div_mul_eq_mul_div, mul_div_assoc, Real.div_sqrt] at h; linarith
  have ht2 : (vp * vm).trace + (jm * vp).trace = -A * √nu2 := by
    have h := tm vp; simp only [← sq, Matrix.trace_mul_comm vp jm] at h
    rw [mul_assoc, mul_comm (vm ^ 2).trace, div_mul_eq_mul_div, mul_div_assoc, Real.div_sqrt] at h
    linarith
  exact rootTT_lagrangian_elim rfl hnupos hA hbranch ht1 ht2 (tm jp) (by simpa [sq] using tp jp)
    (by simpa [Matrix.trace_mul_comm jm jp] using tp jm) (by simpa [sq] using tm jm)
/-- Joint non-vacuity witness for Appendix B on $2 \times 2$ real matrices. -/
theorem rootTT_matrix_witness : let X : RMat 1 := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
    let A : ℝ := 1 / 2; let vp := X; let vm := X; let jp := (-(3 / 2 : ℝ)) • X; let jm := jp
    |A| < 1 ∧ 0 < (vp ^ 2).trace * (vm ^ 2).trace ∧ 0 ≤ (vm ^ 2).trace * (jp ^ 2).trace ∧ vp + jp
      + (A / √((vp ^ 2).trace * (vm ^ 2).trace) * (vp ^ 2).trace) • vm = 0 ∧ vm + jm + (A /
      √((vp ^ 2).trace * (vm ^ 2).trace) * (vm ^ 2).trace) • vp = 0 := by
  dsimp only; set X : RMat 1 := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
  have hX2 : X ^ 2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, sq, Matrix.mul_apply, Fin.sum_univ_two]
  have htr : (X ^ 2).trace = 2 := by rw [hX2, Matrix.trace_one, Fintype.card_fin]; norm_num
  refine ⟨by norm_num, by rw [htr]; norm_num, by rw [smul_pow, hX2, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, smul_eq_mul]; norm_num, ?_, ?_⟩ <;>
  · rw [htr, show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ext i j
    fin_cases i <;> fin_cases j <;> simp [X] <;> norm_num
/-- Hyperbolic identity $\frac{1 + \tanh^2(\gamma/2)}{1 - \tanh^2(\gamma/2)} = \cosh\gamma$. -/
theorem tanh_half_one_add_sq_div (γ : ℝ) : (1 + th (γ / 2) ^ 2) / (1 - th (γ / 2) ^ 2) = ch γ := by
  rw [Real.tanh_eq_sinh_div_cosh]; conv_rhs => rw [show γ = 2 * (γ / 2) by ring, Real.cosh_two_mul]
  field_simp [(Real.cosh_pos (γ / 2)).ne']; rw [Real.cosh_sq_sub_sinh_sq (γ / 2)]
/-- Hyperbolic identity $\frac{\tanh(\gamma/2)}{1 - \tanh^2(\gamma/2)} = \frac{1}{2}\sinh\gamma$. -/
theorem tanh_half_div_one_sub_sq (γ : ℝ) : th (γ / 2) / (1 - th (γ / 2) ^ 2) = (1 / 2) * sh γ := by
  rw [Real.tanh_eq_sinh_div_cosh]; conv_rhs => rw [show γ = 2 * (γ / 2) by ring, Real.sinh_two_mul]
  field_simp [(Real.cosh_pos (γ / 2)).ne']; rw [Real.cosh_sq_sub_sinh_sq (γ / 2)]; ring
/-- Repaired Eq. (2764) at $A = \tanh(\gamma/2)$. -/
theorem rootTT_lagrangian_cosh_sinh {γ s_pm t_vv t_jv_pm t_jv_mp t_jv_pp t_jv_mm t_j_pp t_j_mm
    t_v_pp t_v_mm nu2 : ℝ} (hnu : nu2 = t_v_pp * t_v_mm) (hnupos : 0 < nu2) (hbranch : 0 ≤ t_v_mm
    * t_j_pp) (ht1 : t_vv + t_jv_pm = -th (γ / 2) * √nu2) (ht2 : t_vv + t_jv_mp = -th (γ / 2) *
    √nu2) (hpm : t_jv_pm + s_pm + (th (γ / 2) / √nu2) * t_v_mm * t_jv_pp = 0) (hpp : t_jv_pp +
    t_j_pp + (th (γ / 2) / √nu2) * t_v_pp * t_jv_pm = 0) (hmp : t_jv_mp + s_pm + (th (γ / 2) / √nu2)
    * t_v_pp * t_jv_mm = 0) (hmm : t_jv_mm + t_j_mm + (th (γ / 2) / √nu2) * t_v_mm * t_jv_mp = 0) :
    Lraw (th (γ / 2)) s_pm t_vv t_jv_pm t_jv_mp nu2 = -(1 / 2) * ch γ * s_pm + (1 / 2) * sh γ *
      √(t_j_pp * t_j_mm) := by
  rw [rootTT_lagrangian_elim hnu hnupos (Real.abs_tanh_lt_one (γ / 2)) hbranch ht1 ht2 hpm hpp hmp
    hmm, tanh_half_one_add_sq_div, tanh_half_div_one_sub_sq]
/-- Discrepancy between line 2227 and Appendix B line 2764. -/
theorem rootTT_eq2227_discrepancy :
    (∀ γ : ℝ, γ ≠ 0 → ch γ ≠ ch (γ / 2) ∧ sh γ ≠ sh (γ / 2)) ∧ -(1 / 2 : ℝ) * ch 2 * 1 +
      (1 / 2 : ℝ) * sh 2 * √1 ≠ -(1 / 2 : ℝ) * (ch (2 / 2) * 1 + sh (2 / 2) * √1) := by
  refine ⟨fun γ hγ ↦ ?_, fun hbad ↦ ?_⟩
  · have he : Real.exp (γ / 2) ≠ 1 := by
      simpa using Real.exp_injective.ne (div_ne_zero hγ two_ne_zero)
    have hep := Real.exp_pos (γ / 2)
    have hgt : 1 < ch (γ / 2) := by
      rw [Real.cosh_eq, Real.exp_neg]; field_simp
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr he)]
    refine ⟨fun heq ↦ by
        nth_rw 1 [show γ = 2 * (γ / 2) by ring] at heq; rw [Real.cosh_two_mul] at heq; nlinarith,
      fun heq ↦ by
        nth_rw 1 [show γ = 2 * (γ / 2) by ring] at heq; rw [Real.sinh_two_mul] at heq
        have hs : sh (γ / 2) = 0 := (mul_eq_zero.mp (by linarith :
          sh (γ / 2) * (2 * ch (γ / 2) - 1) = 0)).resolve_right (by linarith)
        nlinarith [Real.cosh_sq_sub_sinh_sq (γ / 2)]⟩
  · have h1 := Real.cosh_sub_sinh 2; have h2 := Real.cosh_add_sinh 1; norm_num at hbad
    exact absurd (by linarith : Real.exp (-2) = Real.exp 1) (Real.exp_injective.ne (by norm_num))
/-- Euclidean $\sqrt{T\bar{T}}$ Lagrangian (lines 2237–2248). -/
def rootTTEuclidLagrangian (γ s_pm rho2 : ℝ) : ℝ :=
  (1 / 2) * ch γ * (-s_pm) + (1 / 2) * sh γ * √rho2
theorem rootTTEuclidLagrangian_def (γ s_pm rho2 : ℝ) : rootTTEuclidLagrangian γ s_pm rho2 =
    (1 / 2) * ch γ * (-s_pm) + (1 / 2) * sh γ * √rho2 := by rfl
local notation "LEuc" => rootTTEuclidLagrangian
private theorem sinh_nonneg_of_nonneg {γ : ℝ} (hγ : 0 ≤ γ) : 0 ≤ sh γ := by
  rw [Real.sinh_eq]; linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hγ), Real.one_le_exp hγ]
/-- Discrepancy note for Section 5.3.1 (lines 2240–2248): on the positive square-root branch
$+\sqrt{\rho_2}$, the hypothesis $0 \le \gamma$ (implicit in Section 5.3.1) is strictly
necessary. For every $\gamma < 0$, $\sinh \gamma < 0$ flips the $\sqrt{\rho_2}$ term negative,
so at $k_* = k = 1$, $\rho_2^* = 0$, $\rho_2 = 1$ both the pointwise Euclidean Lagrangian and its
integrated action on $[0, 1]$ (with Lebesgue measure) strictly decrease away from the instanton. -/
theorem erratum_rootTTEuclid_neg_gamma_counterexample {γ : ℝ} (hγ : γ < 0) :
    LEuc γ (-1) 1 < LEuc γ (-1) 0 ∧
      ∫ _ in Set.Icc (0 : ℝ) 1, LEuc γ (-1) 1 <
        ∫ _ in Set.Icc (0 : ℝ) 1, LEuc γ (-1) 0 := by
  have hsh : sh γ < 0 := by
    rw [Real.sinh_eq]
    linarith [Real.exp_lt_one_iff.mpr hγ, Real.one_lt_exp_iff.mpr (neg_pos.mpr hγ)]
  have hpt : LEuc γ (-1) 1 < LEuc γ (-1) 0 := by
    rw [rootTTEuclidLagrangian_def, rootTTEuclidLagrangian_def, Real.sqrt_one, Real.sqrt_zero]
    linarith
  refine ⟨hpt, ?_⟩
  rw [MeasureTheory.setIntegral_const, MeasureTheory.setIntegral_const,
    Real.volume_real_Icc_of_le (by norm_num)]
  simpa using hpt
/-- Pointwise positive-branch minimization (Section 5.3.1, lines 2240–2248), explicitly guarding
$\gamma \ge 0$ (required by `erratum_rootTTEuclid_neg_gamma_counterexample`) and $\rho_2 \ge 0$. -/
theorem rootTTEuclidLagrangian_min_pointwise {γ kStar k rho2Star rho2 : ℝ} (hγ : 0 ≤ γ)
    (_ : 0 ≤ rho2) (hk : kStar ≤ k) (hrho : rho2Star = 0) :
    LEuc γ (-kStar) rho2Star ≤ LEuc γ (-k) rho2 := by
  rw [rootTTEuclidLagrangian_def, rootTTEuclidLagrangian_def, hrho, Real.sqrt_zero]
  nlinarith [sinh_nonneg_of_nonneg hγ, Real.sqrt_nonneg rho2, Real.cosh_pos γ]
open MeasureTheory (Measure Integrable integral_const_mul integral_nonneg integral_add) in
/-- Integrated positive-branch Euclidean action minimization (lines 2240–2248), explicitly guarding
$\gamma \ge 0$ (required by `erratum_rootTTEuclid_neg_gamma_counterexample`), finite-action
integrability of $k_*$, and non-negativity $\rho_2 \ge 0$. -/
theorem rootTTEuclidAction_min {α : Type*} [MeasurableSpace α] (μ : Measure α) {γ : ℝ} (hγ : 0 ≤ γ)
    {kStar k rho2 : α → ℝ} (_ : Integrable kStar μ) (hk : Integrable k μ)
    (hrho : Integrable (fun x ↦ √(rho2 x)) μ) (_ : ∀ x, 0 ≤ rho2 x)
    (hmin : ∫ x, (1 / 2 : ℝ) * kStar x ∂μ ≤ ∫ x, (1 / 2 : ℝ) * k x ∂μ) :
    ∫ x, LEuc γ (-kStar x) 0 ∂μ ≤ ∫ x, LEuc γ (-k x) (rho2 x) ∂μ := by
  have h1 : (fun x ↦ LEuc γ (-kStar x) 0) = fun x ↦ ch γ * ((1 / 2 : ℝ) * kStar x) :=
    funext fun x ↦ by simp [rootTTEuclidLagrangian_def]; ring
  have h2 : (fun x ↦ LEuc γ (-k x) (rho2 x)) = fun x ↦ ch γ * ((1 / 2 : ℝ) * k x) +
      (1 / 2) * sh γ * √(rho2 x) := funext fun x ↦ by simp [rootTTEuclidLagrangian_def]; ring
  have hpos : 0 ≤ ∫ x, (1 / 2 : ℝ) * sh γ * √(rho2 x) ∂μ :=
    integral_nonneg fun x ↦ by have := sinh_nonneg_of_nonneg hγ; positivity
  rw [h1, h2, integral_add ((hk.const_mul _).const_mul _) (hrho.const_mul _),
    integral_const_mul (ch γ), integral_const_mul (ch γ)]
  linarith [mul_le_mul_of_nonneg_left hmin (Real.cosh_pos γ).le]
open MeasureTheory (Measure Integrable volume integral_mono) in
/-- Non-degenerate continuum witness for `rootTTEuclidAction_min` at $\gamma = 1 > 0$ on
$[0, 1]$ with Lebesgue measure and non-constant $k(x) = 1 + x^2$, $\rho_2(x) = x^2$. -/
theorem rootTTEuclidAction_min_witness :
    let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let kStar : ℝ → ℝ := fun _ ↦ 1
    let k : ℝ → ℝ := fun x ↦ 1 + x ^ 2
    let rho2 : ℝ → ℝ := fun x ↦ x ^ 2
    Integrable kStar μ ∧ Integrable k μ ∧ Integrable (fun x ↦ √(rho2 x)) μ ∧
      (∀ x, 0 ≤ rho2 x) ∧
      ∫ x, (1 / 2 : ℝ) * kStar x ∂μ ≤ ∫ x, (1 / 2 : ℝ) * k x ∂μ ∧
      ∫ x, LEuc 1 (-kStar x) 0 ∂μ ≤ ∫ x, LEuc 1 (-k x) (rho2 x) ∂μ := by
  intro μ kStar k rho2
  have hkS : Integrable kStar μ := continuousOn_const.integrableOn_Icc
  have hkI : Integrable k μ :=
    (by fun_prop : ContinuousOn k (Set.Icc 0 1)).integrableOn_Icc
  have hrhoI : Integrable (fun x ↦ √(rho2 x)) μ :=
    (by fun_prop : ContinuousOn (fun x ↦ √(rho2 x)) (Set.Icc 0 1)).integrableOn_Icc
  have hrho0 : ∀ x, 0 ≤ rho2 x := fun x ↦ sq_nonneg x
  have hmin : ∫ x, (1 / 2 : ℝ) * kStar x ∂μ ≤ ∫ x, (1 / 2 : ℝ) * k x ∂μ :=
    integral_mono (hkS.const_mul _) (hkI.const_mul _) fun x ↦ by
      simp [kStar, k]; nlinarith [sq_nonneg x]
  exact ⟨hkS, hkI, hrhoI, hrho0, hmin,
    rootTTEuclidAction_min μ (by norm_num) hkS hkI hrhoI hrho0 hmin⟩
end RootTTElimination
end
end Papers.arxiv_2509_05081
