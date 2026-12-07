module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Arnault, Philippe Gaborit, Nicolas
   Saussay, "(2,2)-GB Codes: Classification and Comparison With Weight-4 Surface Codes",
   arXiv:2507.21237, https://arxiv.org/abs/2507.21237v1, DOI:
   https://doi.org/10.1109/tit.2026.3691161. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21237.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.GraphicSum
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.InformationTheory.Hamming

import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 2 Foundations: Stabilizer Commutation, CSS Codespace, Cayley Graphs, and Torus Codes

This module proves the foundational Section 2 lemmas (`L246–385`) of Arnault, Gaborit, and Saussay
(`arXiv:2507.21237v1`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

1. **Pauli operators, stabilizer commutation, CSS codespace, and dimension (`L246–275`)**:
   `pauliOp`, multiplication/commutation of Pauli products, matrix commutation condition
   $\mathbf{A}_X \mathbf{A}_Z^\intercal + \mathbf{A}_Z \mathbf{A}_X^\intercal = 0$,
   `stabilizerSubspace`, identification of `QuantumCoding.CSSCode.cssCodespace` with
   `QuantumInformation.cssCodeSpace`, dimension theorem
   $\dim_{\mathbb{C}}(\mathcal{Q}) = 2^{n - \mathrm{rk}(\mathbf{H}_X) - \mathrm{rk}(\mathbf{H}_Z)}$,
   CSS swap symmetries, and permutation/submatrix invariance of `Commutes`, `logicalDim`, `xDist`,
   `zDist`, and `dist`.
2. **Cayley multigraphs and incidence matrices (`L277–335`)**: adjacency, looplessness, cocycle and
   face cardinalities and count identifications, graph incidence vector identification
   (`Matroid.graphIncVec`), CSS orthogonality $\mathbf{H}_X \mathbf{H}_Z^\intercal = 0$, and
   `(cayleyCSSCode G g₁ g₂).Commutes`.
3. **2D lattices and periodic torus CSS codes (`L342–385`)**: basis equivalence
   `bd07EvenLattice r = bd07EvenLatticeAlt r`, determinant formulas, quotient cardinality
   $|\mathbb{Z}^2 / L| = |\det(e_1, e_2)|$, shortest Manhattan norm, and
   `(torusCSSCode L).Commutes`.
-/

public section

namespace Papers.arxiv_2507_21237

open QuantumInformation Matrix
open scoped Graph

/-! ### 1. Canonical CSS Codespace, Dimension, and Submatrix Invariance (`L246–275`) -/

section CanonicalCSSLemmas

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_cases a with rfl | rfl <;> decide

lemma cssCode_def {mX mZ ι : Type*}
    (H_X : Matrix mX ι (ZMod 2)) (H_Z : Matrix mZ ι (ZMod 2)) :
    cssCode H_X H_Z = ⟨H_X, H_Z⟩ := rfl

lemma cssCode_commutes_iff {mX mZ ι : Type*} [Fintype ι]
    (H_X : Matrix mX ι (ZMod 2)) (H_Z : Matrix mZ ι (ZMod 2)) :
    (cssCode H_X H_Z).Commutes ↔ H_X * H_Zᵀ = 0 :=
  QuantumCoding.CSSCode.commutes_iff _

lemma cssCode_logicalDim {mX mZ ι : Type*} [Fintype ι]
    (H_X : Matrix mX ι (ZMod 2)) (H_Z : Matrix mZ ι (ZMod 2)) :
    (cssCode H_X H_Z).logicalDim = Fintype.card ι - H_X.rank - H_Z.rank :=
  QuantumCoding.CSSCode.logicalDim_def _

lemma cssCode_dist {mX mZ ι : Type*} [Fintype ι] [Fintype mX] [Fintype mZ]
    (H_X : Matrix mX ι (ZMod 2)) (H_Z : Matrix mZ ι (ZMod 2)) :
    (cssCode H_X H_Z).dist = min (cssCode H_X H_Z).xDist (cssCode H_X H_Z).zDist :=
  QuantumCoding.CSSCode.dist_def _

/-- Two Pauli products $X^{\mathbf{u}}$ and $Z^{\mathbf{v}}$ commute if and only if
$\mathbf{u} \cdot \mathbf{v} = 0$ over $\mathbb{F}_2$ (`L256–260`). -/
theorem pauliXProd_commute_pauliZProd_iff {n : ℕ} (u v : Fin n → ZMod 2) :
    Commute (pauliXProd u) (pauliZProd v) ↔ u ⬝ᵥ v = 0 :=
  QuantumInformation.commute_pauliXProd_pauliZProd_iff u v

/-- General $n$-qubit Pauli operator $i^m X^{\mathbf{u}} Z^{\mathbf{v}}$ (`L246–248`). -/
@[expose]
def pauliOp {n : ℕ} (m : ZMod 4) (u v : Fin n → ZMod 2) :
    QubitSpace n →ₗ[ℂ] QubitSpace n :=
  (Complex.I ^ m.val) • (pauliXProd u ∘ₗ pauliZProd v)

lemma pauliOp_def {n : ℕ} (m : ZMod 4) (u v : Fin n → ZMod 2) :
    pauliOp m u v = (Complex.I ^ m.val) • (pauliXProd u ∘ₗ pauliZProd v) := rfl

private lemma dotProduct_zmod2_eq_card_inter_support {n : ℕ} (v u : Fin n → ZMod 2) :
    v ⬝ᵥ u = (((QuantumCoding.CSSCode.support u ∩ QuantumCoding.CSSCode.support v).card : ℕ) :
      ZMod 2) := by
  classical
  have hterm : ∀ i : Fin n,
      v i * u i = if i ∈ QuantumCoding.CSSCode.support u ∩ QuantumCoding.CSSCode.support v
        then (1 : ZMod 2) else 0 := by
    intro i
    simp only [Finset.mem_inter, QuantumCoding.CSSCode.mem_support_iff]
    rcases zmod2_cases (u i) with hui | hui <;> rcases zmod2_cases (v i) with hvi | hvi <;>
      simp [hui, hvi]
  calc
    v ⬝ᵥ u = ∑ i : Fin n, v i * u i := rfl
    _ = ∑ i : Fin n,
        if i ∈ QuantumCoding.CSSCode.support u ∩ QuantumCoding.CSSCode.support v
          then (1 : ZMod 2) else 0 := Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = ∑ _i ∈ QuantumCoding.CSSCode.support u ∩ QuantumCoding.CSSCode.support v, (1 : ZMod 2) := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = ((QuantumCoding.CSSCode.support u ∩ QuantumCoding.CSSCode.support v).card : ZMod 2) := by
      simp

private lemma complex_i_pow_mod_four (k : ℕ) : Complex.I ^ (k % 4) = Complex.I ^ k := by
  have h : Complex.I ^ k = Complex.I ^ (4 * (k / 4) + k % 4) := by
    rw [Nat.div_add_mod]
  rw [h, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

private lemma neg_one_pow_card_eq_i_pow_two_mul_val {n : ℕ} (v u : Fin n → ZMod 2) :
    (-1 : ℂ) ^ (QuantumCoding.CSSCode.support u ∩ QuantumCoding.CSSCode.support v).card =
      Complex.I ^ (2 * (v ⬝ᵥ u).val) := by
  have hval : (v ⬝ᵥ u).val =
      (QuantumCoding.CSSCode.support u ∩ QuantumCoding.CSSCode.support v).card % 2 := by
    rw [dotProduct_zmod2_eq_card_inter_support, ZMod.val_natCast]
  set k := (QuantumCoding.CSSCode.support u ∩ QuantumCoding.CSSCode.support v).card
  have hk : (-1 : ℂ) ^ k = (-1 : ℂ) ^ (k % 2) := by
    conv_lhs => rw [← Nat.div_add_mod k 2]
    rw [pow_add, pow_mul]
    norm_num
  rw [hk, ← hval]
  have h2 : (-1 : ℂ) = Complex.I ^ 2 := by simp [Complex.I_sq]
  rw [h2, ← pow_mul]

/-- Multiplication of two $n$-qubit Pauli operators (`L248`). -/
theorem pauliOp_comp {n : ℕ} (m₁ m₂ : ZMod 4) (u₁ v₁ u₂ v₂ : Fin n → ZMod 2) :
    pauliOp m₁ u₁ v₁ ∘ₗ pauliOp m₂ u₂ v₂ =
      pauliOp (m₁ + m₂ + 2 * ((v₁ ⬝ᵥ u₂).val : ZMod 4)) (u₁ + u₂) (v₁ + v₂) := by
  rw [pauliOp_def, pauliOp_def, pauliOp_def]
  rw [LinearMap.comp_smul, LinearMap.smul_comp, smul_smul]
  have hzx : pauliZProd v₁ ∘ₗ pauliXProd u₂ =
      ((-1 : ℂ) ^ (QuantumCoding.CSSCode.support u₂ ∩
        QuantumCoding.CSSCode.support v₁).card) •
        (pauliXProd u₂ ∘ₗ pauliZProd v₁) := by
    have h := QuantumInformation.pauliXProd_comp_pauliZProd u₂ v₁
    set s : ℂ := (-1 : ℂ) ^ (QuantumCoding.CSSCode.support u₂ ∩
      QuantumCoding.CSSCode.support v₁).card
    have hs2 : s * s = 1 := by
      dsimp [s]
      rw [← mul_pow]
      norm_num
    calc
      pauliZProd v₁ ∘ₗ pauliXProd u₂ = (1 : ℂ) • (pauliZProd v₁ ∘ₗ pauliXProd u₂) := by
        simp
      _ = (s * s) • (pauliZProd v₁ ∘ₗ pauliXProd u₂) := by rw [hs2]
      _ = s • (s • (pauliZProd v₁ ∘ₗ pauliXProd u₂)) := by rw [smul_smul]
      _ = s • (pauliXProd u₂ ∘ₗ pauliZProd v₁) := by rw [← h]
  have hcomp : (pauliXProd u₁ ∘ₗ pauliZProd v₁) ∘ₗ (pauliXProd u₂ ∘ₗ pauliZProd v₂) =
      ((-1 : ℂ) ^ (QuantumCoding.CSSCode.support u₂ ∩
        QuantumCoding.CSSCode.support v₁).card) •
        (pauliXProd (u₁ + u₂) ∘ₗ pauliZProd (v₁ + v₂)) := by
    calc
      (pauliXProd u₁ ∘ₗ pauliZProd v₁) ∘ₗ (pauliXProd u₂ ∘ₗ pauliZProd v₂)
          = pauliXProd u₁ ∘ₗ ((pauliZProd v₁ ∘ₗ pauliXProd u₂) ∘ₗ pauliZProd v₂) := by
        simp only [LinearMap.comp_assoc]
      _ = pauliXProd u₁ ∘ₗ
          ((((-1 : ℂ) ^ (QuantumCoding.CSSCode.support u₂ ∩
              QuantumCoding.CSSCode.support v₁).card) •
            (pauliXProd u₂ ∘ₗ pauliZProd v₁)) ∘ₗ pauliZProd v₂) := by
        rw [hzx]
      _ = ((-1 : ℂ) ^ (QuantumCoding.CSSCode.support u₂ ∩
            QuantumCoding.CSSCode.support v₁).card) •
          ((pauliXProd u₁ ∘ₗ pauliXProd u₂) ∘ₗ (pauliZProd v₁ ∘ₗ pauliZProd v₂)) := by
        simp only [LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.comp_assoc]
      _ = ((-1 : ℂ) ^ (QuantumCoding.CSSCode.support u₂ ∩
            QuantumCoding.CSSCode.support v₁).card) •
          (pauliXProd (u₁ + u₂) ∘ₗ pauliZProd (v₁ + v₂)) := by
        rw [← pauliXProd_add, ← pauliZProd_add]
  rw [hcomp, smul_smul]
  congr 1
  rw [neg_one_pow_card_eq_i_pow_two_mul_val]
  have hval : (m₁ + m₂ + 2 * ((v₁ ⬝ᵥ u₂).val : ZMod 4)).val =
      (m₁.val + m₂.val + 2 * (v₁ ⬝ᵥ u₂).val) % 4 := by
    rw [ZMod.val_add, ZMod.val_add, ZMod.val_mul, ZMod.val_natCast]
    have h2 : (2 : ZMod 4).val = 2 := by decide
    rw [h2]
    omega
  rw [hval, complex_i_pow_mod_four, pow_add, pow_add]
  ring

private lemma pauliOp_apply_witness {n : ℕ} (m : ZMod 4) (u v : Fin n → ZMod 2) :
    ∃ (ψ : QubitSpace n) (x₀ : Fin n → Bool), (pauliOp m u v ψ).ofLp x₀ = Complex.I ^ m.val := by
  let ψ : QubitSpace n := WithLp.toLp 2 (fun x : Fin n → Bool ↦
    if x = fun _ ↦ false then (1 : ℂ) else 0)
  let x₀ : Fin n → Bool := fun i ↦ decide (u i ≠ 0)
  refine ⟨ψ, x₀, ?_⟩
  rw [pauliOp_def, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, LinearMap.comp_apply,
    pauliXProd_apply, pauliZProd_apply]
  have hx : ∀ i, (if u i ≠ 0 then !x₀ i else x₀ i) = false := by
    intro i
    dsimp [x₀]
    by_cases h : u i = 0 <;> simp [h]
  have hprod : (∏ i : Fin n, if v i ≠ 0 then bitSpin false else 1 : ℝ) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    split_ifs <;> simp [bitSpin_eq_one_sub_two_ite]
  simp_rw [hx]
  rw [hprod]
  simp [ψ]

/-- Two phase-free Pauli operators $X^{\mathbf{u}_1} Z^{\mathbf{v}_1}$ and
$X^{\mathbf{u}_2} Z^{\mathbf{v}_2}$ commute if and only if
$\mathbf{u}_1 \cdot \mathbf{v}_2 + \mathbf{v}_1 \cdot \mathbf{u}_2 = 0$ over $\mathbb{F}_2$. -/
theorem pauliOp_comm_iff {n : ℕ} (u₁ v₁ u₂ v₂ : Fin n → ZMod 2) :
    pauliOp 0 u₁ v₁ ∘ₗ pauliOp 0 u₂ v₂ = pauliOp 0 u₂ v₂ ∘ₗ pauliOp 0 u₁ v₁ ↔
      u₁ ⬝ᵥ v₂ + v₁ ⬝ᵥ u₂ = 0 := by
  rw [pauliOp_comp, pauliOp_comp]
  simp only [zero_add]
  have hadd1 : u₂ + u₁ = u₁ + u₂ := add_comm u₂ u₁
  have hadd2 : v₂ + v₁ = v₁ + v₂ := add_comm v₂ v₁
  have hdot : v₂ ⬝ᵥ u₁ = u₁ ⬝ᵥ v₂ := dotProduct_comm v₂ u₁
  rw [hadd1, hadd2, hdot]
  constructor
  · intro heq
    obtain ⟨ψ, x₀, h1⟩ := pauliOp_apply_witness (2 * ((v₁ ⬝ᵥ u₂).val : ZMod 4))
      (u₁ + u₂) (v₁ + v₂)
    have heq' := congrFun (congrArg WithLp.ofLp (LinearMap.congr_fun heq ψ)) x₀
    have h2 : (pauliOp (2 * ((u₁ ⬝ᵥ v₂).val : ZMod 4)) (u₁ + u₂) (v₁ + v₂) ψ).ofLp x₀ =
        Complex.I ^ (2 * ((u₁ ⬝ᵥ v₂).val : ZMod 4)).val := by
      rw [pauliOp_def, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul] at h1 ⊢
      have hphase : (Complex.I ^ (2 * ((v₁ ⬝ᵥ u₂).val : ZMod 4)).val) ≠ 0 :=
        pow_ne_zero _ Complex.I_ne_zero
      have hbase : ((pauliXProd (u₁ + u₂) ∘ₗ pauliZProd (v₁ + v₂)) ψ).ofLp x₀ = 1 := by
        have h1' : Complex.I ^ (2 * ((v₁ ⬝ᵥ u₂).val : ZMod 4)).val *
            ((pauliXProd (u₁ + u₂) ∘ₗ pauliZProd (v₁ + v₂)) ψ).ofLp x₀ =
            Complex.I ^ (2 * ((v₁ ⬝ᵥ u₂).val : ZMod 4)).val * 1 := by
          simpa using h1
        exact mul_left_cancel₀ hphase h1'
      rw [hbase, mul_one]
    rw [h1, h2] at heq'
    have hval1 : (2 * ((v₁ ⬝ᵥ u₂).val : ZMod 4)).val = 2 * (v₁ ⬝ᵥ u₂).val := by
      rw [ZMod.val_mul, ZMod.val_natCast]
      have hv : (v₁ ⬝ᵥ u₂).val < 2 := ZMod.val_lt _
      have h2' : (2 : ZMod 4).val = 2 := by decide
      rw [h2']
      omega
    have hval2 : (2 * ((u₁ ⬝ᵥ v₂).val : ZMod 4)).val = 2 * (u₁ ⬝ᵥ v₂).val := by
      rw [ZMod.val_mul, ZMod.val_natCast]
      have hv : (u₁ ⬝ᵥ v₂).val < 2 := ZMod.val_lt _
      have h2' : (2 : ZMod 4).val = 2 := by decide
      rw [h2']
      omega
    rw [hval1, hval2] at heq'
    have hdot_eq : u₁ ⬝ᵥ v₂ = v₁ ⬝ᵥ u₂ := by
      rcases zmod2_cases (u₁ ⬝ᵥ v₂) with h1' | h1' <;>
        rcases zmod2_cases (v₁ ⬝ᵥ u₂) with h2' | h2'
      · rw [h1', h2']
      · rw [h1', h2'] at heq'
        norm_num [ZMod.val_zero, ZMod.val_one, Complex.I_sq] at heq'
      · rw [h1', h2'] at heq'
        norm_num [ZMod.val_zero, ZMod.val_one, Complex.I_sq] at heq'
      · rw [h1', h2']
    rw [hdot_eq]
    exact zmod2_add_self _
  · intro hsum
    have hdot_eq : v₁ ⬝ᵥ u₂ = u₁ ⬝ᵥ v₂ := by
      rcases zmod2_cases (u₁ ⬝ᵥ v₂) with h1 | h1 <;>
        rcases zmod2_cases (v₁ ⬝ᵥ u₂) with h2 | h2
      · rw [h1, h2]
      · simp [h1, h2] at hsum
      · simp [h1, h2] at hsum
      · rw [h1, h2]
    rw [hdot_eq]

/-- Matrix commutation criterion for stabilizer generators $(\mathbf{A}_X \mid \mathbf{A}_Z)$:
pairwise commutation holds iff
$\mathbf{A}_X \mathbf{A}_Z^\intercal + \mathbf{A}_Z \mathbf{A}_X^\intercal = 0$
over $\mathbb{F}_2$ (`L254–255`). -/
theorem stabilizerCommute_iff {m : Type*} {n : ℕ} (A_X A_Z : Matrix m (Fin n) (ZMod 2)) :
    (∀ r s : m,
      pauliOp 0 (A_X.row r) (A_Z.row r) ∘ₗ pauliOp 0 (A_X.row s) (A_Z.row s) =
      pauliOp 0 (A_X.row s) (A_Z.row s) ∘ₗ pauliOp 0 (A_X.row r) (A_Z.row r)) ↔
      A_X * A_Zᵀ + A_Z * A_Xᵀ = 0 := by
  simp_rw [pauliOp_comm_iff, ← Matrix.ext_iff, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.zero_apply]
  rfl

/-- Stabilizer codespace $\mathcal{Q} = \{ |\psi\rangle \in (\mathbb{C}^2)^{\otimes n} :
S |\psi\rangle = |\psi\rangle \ \forall S \in \mathbb{S} \}$ (`L252–253`). -/
@[expose]
def stabilizerSubspace {n : ℕ} (S : Set (QubitSpace n →ₗ[ℂ] QubitSpace n)) :
    Submodule ℂ (QubitSpace n) :=
  ⨅ g ∈ S, Module.End.eigenspace g 1

lemma stabilizerSubspace_def {n : ℕ} (S : Set (QubitSpace n →ₗ[ℂ] QubitSpace n)) :
    stabilizerSubspace S = ⨅ g ∈ S, Module.End.eigenspace g 1 := rfl

@[simp]
theorem mem_stabilizerSubspace_iff {n : ℕ}
    (S : Set (QubitSpace n →ₗ[ℂ] QubitSpace n)) (ψ : QubitSpace n) :
    ψ ∈ stabilizerSubspace S ↔ ∀ g ∈ S, g ψ = ψ := by
  simp [stabilizerSubspace_def]

/-- Identification of `(cssCode H_X H_Z).cssCodespace` with the `stabilizerSubspace` of its
$X$- and $Z$-type stabilizer generators (`L252–267`). -/
theorem cssCodespace_eq_stabilizerSubspace {mX mZ : Type*} {n : ℕ}
    (H_X : Matrix mX (Fin n) (ZMod 2)) (H_Z : Matrix mZ (Fin n) (ZMod 2)) :
    (cssCode H_X H_Z).cssCodespace =
      stabilizerSubspace
        (Set.range (fun r ↦ pauliXProd (H_X.row r)) ∪
         Set.range (fun s ↦ pauliZProd (H_Z.row s))) := by
  ext ψ
  rw [QuantumCoding.CSSCode.mem_cssCodespace_iff, mem_stabilizerSubspace_iff]
  simp only [cssCode_hX, cssCode_hZ, Set.mem_union, Set.mem_range]
  constructor
  · rintro ⟨hX, hZ⟩ g (⟨r, rfl⟩ | ⟨s, rfl⟩)
    · exact hX r
    · exact hZ s
  · intro h
    exact ⟨fun r ↦ h _ (Or.inl ⟨r, rfl⟩), fun s ↦ h _ (Or.inr ⟨s, rfl⟩)⟩

theorem pauliXProd_eq_toEuclideanLin_pauliX {n : ℕ} (u : Fin n → ZMod 2) :
    pauliXProd u = Matrix.toEuclideanLin (pauliX u).1 := by
  refine LinearMap.ext fun ψ ↦ PiLp.ext fun x ↦ ?_
  rw [pauliXProd_apply, toEuclideanLin_pauliX_apply]
  refine congrArg ψ.ofLp (funext fun i ↦ ?_)
  rcases zmod2_cases (u i) with h | h <;> simp [h]

private lemma finset_prod_bitSpin_eq_ite {n : ℕ} (s : Finset (Fin n)) (w : Fin n → ZMod 2)
    (x : Fin n → Bool) :
    ((∏ i ∈ s, if w i ≠ 0 then bitSpin (x i) else 1 : ℝ) : ℂ) =
      if (∑ i ∈ s, w i * (if x i then (1 : ZMod 2) else 0)) = 0 then 1 else -1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Complex.ofReal_mul, ih]
    set S : ZMod 2 := ∑ j ∈ s, w j * (if x j then (1 : ZMod 2) else 0)
    have htrue : bitSpin true = -1 := by simp [bitSpin_eq_one_sub_two_ite]; norm_num
    have hfalse : bitSpin false = 1 := by simp [bitSpin_eq_one_sub_two_ite]
    have hm : (-1 : ℂ) * (-1 : ℂ) = 1 := by norm_num
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases zmod2_cases (w i) with hwi | hwi
    · rcases zmod2_cases S with hs | hs <;> simp [hwi, hs]
    · cases hxi : x i
      · rcases zmod2_cases S with hs | hs <;> simp [hwi, hs, hfalse]
      · rcases zmod2_cases S with hs | hs
        · simp [hwi, hs, htrue]
        · simp [hwi, hs, htrue, hm, h11]

theorem pauliZProd_eq_toEuclideanLin_pauliZ {n : ℕ} (w : Fin n → ZMod 2) :
    pauliZProd w = Matrix.toEuclideanLin (pauliZ w).1 := by
  refine LinearMap.ext fun ψ ↦ PiLp.ext fun x ↦ ?_
  rw [pauliZProd_apply, toEuclideanLin_pauliZ_apply]
  congr 1
  simpa [dotProduct] using finset_prod_bitSpin_eq_ite Finset.univ w x

/-- Identification of `QuantumCoding.CSSCode.cssCodespace` with
`QuantumInformation.cssCodeSpace`. -/
theorem cssCodespace_eq_cssCodeSpace {mX mZ : Type*} [Fintype mX] [Fintype mZ] {n : ℕ}
    (C : QuantumCoding.CSSCode (Fin n) mX mZ) :
    C.cssCodespace = QuantumInformation.cssCodeSpace C.xStabilizerCode C.zStabilizerCode := by
  ext ψ
  rw [QuantumCoding.CSSCode.mem_cssCodespace_iff, QuantumInformation.mem_cssCodeSpace_iff]
  simp_rw [← pauliXProd_eq_toEuclideanLin_pauliX, ← pauliZProd_eq_toEuclideanLin_pauliZ]
  refine ⟨fun ⟨hX, hZ⟩ ↦ ⟨fun u hu ↦ C.pauliXProd_eq_self_of_mem_cssCodespace
      ((QuantumCoding.CSSCode.mem_cssCodespace_iff C ψ).mpr ⟨hX, hZ⟩) hu,
    fun w hw ↦ C.pauliZProd_eq_self_of_mem_cssCodespace
      ((QuantumCoding.CSSCode.mem_cssCodespace_iff C ψ).mpr ⟨hX, hZ⟩) hw⟩,
    fun ⟨hX, hZ⟩ ↦ ⟨fun j ↦ hX (C.hX.row j) (by
        rw [C.xStabilizerCode_def]; exact Matrix.row_mem_generatedBy C.hX j),
      fun k ↦ hZ (C.hZ.row k) (by
        rw [C.zStabilizerCode_def]; exact Matrix.row_mem_generatedBy C.hZ k)⟩⟩

/-- Dimension of the CSS codespace (`L271`): for any commuting CSS code on `n` physical qubits,
$\dim_{\mathbb{C}}(\mathcal{Q}) = 2^{n - \mathrm{rk}(\mathbf{H}_X) - \mathrm{rk}(\mathbf{H}_Z)}$. -/
theorem finrank_cssCodespace {mX mZ : Type*} [Finite mX] [Finite mZ] {n : ℕ}
    {C : QuantumCoding.CSSCode (Fin n) mX mZ} (hC : C.Commutes) :
    Module.finrank ℂ C.cssCodespace = 2 ^ C.logicalDim := by
  let _ := Fintype.ofFinite mX
  let _ := Fintype.ofFinite mZ
  have hOrth : C.xStabilizerCode ≤ C.zStabilizerCode.euclideanDual :=
    C.xNormalizerCode_eq_euclideanDual_zStabilizerCode ▸ hC.xStabilizerCode_le_xNormalizerCode
  rw [cssCodespace_eq_cssCodeSpace, QuantumInformation.finrank_cssCodeSpace hOrth,
    C.xStabilizerCode_def, C.zStabilizerCode_def, Matrix.finrank_generatedBy,
    Matrix.finrank_generatedBy, C.logicalDim_def, Fintype.card_fin]

lemma map_span_row_submatrix {m m' ι ι' : Type*}
    (M : Matrix m ι (ZMod 2)) (em : m' ≃ m) (eC : ι' ≃ ι) :
    (Submodule.span (ZMod 2) (Set.range (M.submatrix em eC).row)).map
        (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) eC.symm).toLinearMap =
      Submodule.span (ZMod 2) (Set.range M.row) := by
  rw [LinearMap.map_span]
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ ⟨_, ⟨r', rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨em r', funext fun j ↦ by simp [Matrix.row]⟩
  · rintro _ ⟨r, rfl⟩
    exact Submodule.subset_span ⟨(M.submatrix em eC).row (em.symm r), ⟨em.symm r, rfl⟩,
      funext fun j ↦ by simp [Matrix.row]⟩

lemma map_generatedBy_submatrix {m m' ι ι' : Type*} [Fintype m] [Fintype m']
    (M : Matrix m ι (ZMod 2)) (eR : m' ≃ m) (eC : ι' ≃ ι) :
    (M.submatrix eR eC).generatedBy.map
        (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) eC.symm).toLinearMap =
      M.generatedBy := by
  rw [Matrix.generatedBy_eq_span_rows, Matrix.generatedBy_eq_span_rows]
  exact map_span_row_submatrix M eR eC

lemma rank_submatrix_equiv {m m' ι ι' : Type*} [Finite m] [Finite m']
    [Fintype ι] [Fintype ι'] (M : Matrix m ι (ZMod 2)) (eR : m' ≃ m) (eC : ι' ≃ ι) :
    (M.submatrix eR eC).rank = M.rank := by
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row,
    ← map_span_row_submatrix M eR eC, LinearEquiv.finrank_map_eq]

lemma checkedBy_submatrix_iff {m m' ι ι' : Type*} [Fintype ι] [Fintype ι']
    (M : Matrix m ι (ZMod 2)) (eR : m' ≃ m) (eC : ι' ≃ ι) (v : ι' → ZMod 2) :
    v ∈ (M.submatrix eR eC).checkedBy ↔ (v ∘ eC.symm) ∈ M.checkedBy := by
  rw [Matrix.mem_checkedBy_iff, Matrix.mem_checkedBy_iff]
  constructor
  · intro hv
    ext r
    have hr := congrFun hv (eR.symm r)
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.apply_symm_apply,
      Pi.zero_apply] at hr ⊢
    have hsum : (∑ x : ι', M r (eC x) * v x) = ∑ i : ι, M r i * (v ∘ eC.symm) i := by
      rw [← Equiv.sum_comp eC (fun i : ι ↦ M r i * (v ∘ eC.symm) i)]
      simp
    exact hsum.symm.trans hr
  · intro hv
    ext r'
    have hr := congrFun hv (eR r')
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.zero_apply] at hr ⊢
    have hsum : (∑ x : ι', M (eR r') (eC x) * v x) =
        ∑ i : ι, M (eR r') i * (v ∘ eC.symm) i := by
      rw [← Equiv.sum_comp eC (fun i : ι ↦ M (eR r') i * (v ∘ eC.symm) i)]
      simp
    exact hsum.trans hr

lemma generatedBy_submatrix_iff {m m' ι ι' : Type*} [Fintype m] [Fintype m']
    (M : Matrix m ι (ZMod 2)) (eR : m' ≃ m) (eC : ι' ≃ ι) (v : ι' → ZMod 2) :
    v ∈ (M.submatrix eR eC).generatedBy ↔ (v ∘ eC.symm) ∈ M.generatedBy := by
  let φ := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) eC.symm
  have hmem : v ∈ (M.submatrix eR eC).generatedBy ↔
      φ v ∈ (M.submatrix eR eC).generatedBy.map φ.toLinearMap := by
    constructor
    · exact Submodule.mem_map_of_mem
    · rintro ⟨w, hw, heq⟩
      exact (φ.injective heq) ▸ hw
  rw [hmem, map_generatedBy_submatrix]
  rfl

theorem cssCode_submatrix_commutes {mX mZ mX' mZ' ι ι' : Type*} [Fintype ι] [Fintype ι']
    (H_X : Matrix mX ι (ZMod 2)) (H_Z : Matrix mZ ι (ZMod 2))
    (eX : mX' ≃ mX) (eZ : mZ' ≃ mZ) (eC : ι' ≃ ι) :
    (cssCode (H_X.submatrix eX eC) (H_Z.submatrix eZ eC)).Commutes ↔
      (cssCode H_X H_Z).Commutes := by
  rw [cssCode_commutes_iff, cssCode_commutes_iff]
  have hmul : (H_X.submatrix eX eC) * (H_Z.submatrix eZ eC)ᵀ =
      (H_X * H_Zᵀ).submatrix eX eZ := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply]
    exact Equiv.sum_comp eC (fun j ↦ H_X (eX i) j * H_Z (eZ k) j)
  rw [hmul]
  constructor
  · intro h0
    ext i k
    simpa using congrFun (congrFun h0 (eX.symm i)) (eZ.symm k)
  · intro h0
    ext i' k'
    simp [h0]

theorem cssCode_submatrix_logicalDim {mX mZ mX' mZ' ι ι' : Type*}
    [Fintype ι] [Fintype ι'] [Finite mX] [Finite mZ] [Finite mX'] [Finite mZ']
    (H_X : Matrix mX ι (ZMod 2)) (H_Z : Matrix mZ ι (ZMod 2))
    (eX : mX' ≃ mX) (eZ : mZ' ≃ mZ) (eC : ι' ≃ ι) :
    (cssCode (H_X.submatrix eX eC) (H_Z.submatrix eZ eC)).logicalDim =
      (cssCode H_X H_Z).logicalDim := by
  rw [cssCode_logicalDim, cssCode_logicalDim, Fintype.card_congr eC,
    rank_submatrix_equiv H_X eX eC, rank_submatrix_equiv H_Z eZ eC]

theorem cssCode_submatrix_xDistENat {mX mZ mX' mZ' ι ι' : Type*}
    [Fintype ι] [Fintype ι'] [Fintype mX] [Fintype mX']
    (H_X : Matrix mX ι (ZMod 2)) (H_Z : Matrix mZ ι (ZMod 2))
    (eX : mX' ≃ mX) (eZ : mZ' ≃ mZ) (eC : ι' ≃ ι) :
    (cssCode (H_X.submatrix eX eC) (H_Z.submatrix eZ eC)).xDistENat =
      (cssCode H_X H_Z).xDistENat := by
  refine eq_of_forall_le_iff fun d ↦ ?_
  rw [QuantumCoding.CSSCode.le_xDistENat_iff, QuantumCoding.CSSCode.le_xDistENat_iff]
  simp only [QuantumCoding.CSSCode.xNormalizerCode_def,
    QuantumCoding.CSSCode.xStabilizerCode_def, cssCode_hX, cssCode_hZ]
  constructor
  · intro h v hv1 hv2
    have hv1' : (v ∘ eC) ∈ (H_Z.submatrix eZ eC).checkedBy := by
      rw [checkedBy_submatrix_iff]; simpa [Function.comp_def] using hv1
    have hv2' : (v ∘ eC) ∉ (H_X.submatrix eX eC).generatedBy := by
      rw [generatedBy_submatrix_iff]; simpa [Function.comp_def] using hv2
    simpa [Equiv.hammingNorm_comp] using h (v ∘ eC) hv1' hv2'
  · intro h v hv1 hv2
    rw [checkedBy_submatrix_iff] at hv1
    rw [generatedBy_submatrix_iff] at hv2
    simpa [Equiv.hammingNorm_comp] using h (v ∘ eC.symm) hv1 hv2

theorem cssCode_submatrix_zDistENat {mX mZ mX' mZ' ι ι' : Type*}
    [Fintype ι] [Fintype ι'] [Fintype mZ] [Fintype mZ']
    (H_X : Matrix mX ι (ZMod 2)) (H_Z : Matrix mZ ι (ZMod 2))
    (eX : mX' ≃ mX) (eZ : mZ' ≃ mZ) (eC : ι' ≃ ι) :
    (cssCode (H_X.submatrix eX eC) (H_Z.submatrix eZ eC)).zDistENat =
      (cssCode H_X H_Z).zDistENat := by
  refine eq_of_forall_le_iff fun d ↦ ?_
  rw [QuantumCoding.CSSCode.le_zDistENat_iff, QuantumCoding.CSSCode.le_zDistENat_iff]
  simp only [QuantumCoding.CSSCode.zNormalizerCode_def,
    QuantumCoding.CSSCode.zStabilizerCode_def, cssCode_hX, cssCode_hZ]
  constructor
  · intro h v hv1 hv2
    have hv1' : (v ∘ eC) ∈ (H_X.submatrix eX eC).checkedBy := by
      rw [checkedBy_submatrix_iff]; simpa [Function.comp_def] using hv1
    have hv2' : (v ∘ eC) ∉ (H_Z.submatrix eZ eC).generatedBy := by
      rw [generatedBy_submatrix_iff]; simpa [Function.comp_def] using hv2
    simpa [Equiv.hammingNorm_comp] using h (v ∘ eC) hv1' hv2'
  · intro h v hv1 hv2
    rw [checkedBy_submatrix_iff] at hv1
    rw [generatedBy_submatrix_iff] at hv2
    simpa [Equiv.hammingNorm_comp] using h (v ∘ eC.symm) hv1 hv2

theorem cssCode_submatrix_xDist {mX mZ mX' mZ' ι ι' : Type*}
    [Fintype ι] [Fintype ι'] [Fintype mX] [Fintype mX']
    (H_X : Matrix mX ι (ZMod 2)) (H_Z : Matrix mZ ι (ZMod 2))
    (eX : mX' ≃ mX) (eZ : mZ' ≃ mZ) (eC : ι' ≃ ι) :
    (cssCode (H_X.submatrix eX eC) (H_Z.submatrix eZ eC)).xDist =
      (cssCode H_X H_Z).xDist := by
  rw [QuantumCoding.CSSCode.xDist_def, QuantumCoding.CSSCode.xDist_def,
    cssCode_submatrix_xDistENat]

theorem cssCode_submatrix_zDist {mX mZ mX' mZ' ι ι' : Type*}
    [Fintype ι] [Fintype ι'] [Fintype mZ] [Fintype mZ']
    (H_X : Matrix mX ι (ZMod 2)) (H_Z : Matrix mZ ι (ZMod 2))
    (eX : mX' ≃ mX) (eZ : mZ' ≃ mZ) (eC : ι' ≃ ι) :
    (cssCode (H_X.submatrix eX eC) (H_Z.submatrix eZ eC)).zDist =
      (cssCode H_X H_Z).zDist := by
  rw [QuantumCoding.CSSCode.zDist_def, QuantumCoding.CSSCode.zDist_def,
    cssCode_submatrix_zDistENat]

theorem cssCode_submatrix_dist {mX mZ mX' mZ' ι ι' : Type*}
    [Fintype ι] [Fintype ι'] [Fintype mX] [Fintype mZ] [Fintype mX'] [Fintype mZ']
    (H_X : Matrix mX ι (ZMod 2)) (H_Z : Matrix mZ ι (ZMod 2))
    (eX : mX' ≃ mX) (eZ : mZ' ≃ mZ) (eC : ι' ≃ ι) :
    (cssCode (H_X.submatrix eX eC) (H_Z.submatrix eZ eC)).dist =
      (cssCode H_X H_Z).dist := by
  rw [cssCode_dist, cssCode_dist, cssCode_submatrix_xDist, cssCode_submatrix_zDist]

lemma exists_mem_xNormalizerCode_notMem_xStabilizerCode {Q C_X C_Z : Type*}
    [Fintype Q] [Fintype C_X] {C : QuantumCoding.CSSCode Q C_X C_Z}
    (hC : C.Commutes) (hk : 0 < C.logicalDim) :
    ∃ v : Q → ZMod 2, v ∈ C.xNormalizerCode ∧ v ∉ C.xStabilizerCode := by
  obtain ⟨v, hv⟩ := hC.xNormalizer_sdiff_xStabilizer_nonempty_iff_logicalDim_pos.mpr hk
  exact ⟨v, hv.1, hv.2⟩

lemma exists_mem_zNormalizerCode_notMem_zStabilizerCode {Q C_X C_Z : Type*}
    [Fintype Q] [Fintype C_Z] {C : QuantumCoding.CSSCode Q C_X C_Z}
    (hC : C.Commutes) (hk : 0 < C.logicalDim) :
    ∃ v : Q → ZMod 2, v ∈ C.zNormalizerCode ∧ v ∉ C.zStabilizerCode := by
  obtain ⟨v, hv⟩ := hC.zNormalizer_sdiff_zStabilizer_nonempty_iff_logicalDim_pos.mpr hk
  exact ⟨v, hv.1, hv.2⟩

lemma le_xDist_of_le_xDistENat {Q C_X C_Z : Type*} [Fintype Q] [Fintype C_X]
    {C : QuantumCoding.CSSCode Q C_X C_Z} (hk : 0 < C.logicalDim)
    {d : ℕ} (hd : (d : ℕ∞) ≤ C.xDistENat) :
    d ≤ C.xDist := by
  rw [C.xDistENat_eq_coe_xDist (C.xDistENat_ne_top_of_logicalDim_pos hk), Nat.cast_le] at hd
  exact hd

lemma xDist_le_hammingNorm {Q C_X C_Z : Type*} [Fintype Q] [Fintype C_X]
    {C : QuantumCoding.CSSCode Q C_X C_Z} {v : Q → ZMod 2}
    (hv1 : v ∈ C.xNormalizerCode) (hv2 : v ∉ C.xStabilizerCode) :
    C.xDist ≤ hammingNorm v := by
  have hle := C.xDistENat_le_hammingNorm hv1 hv2
  have hne : C.xDistENat ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
  rw [C.xDistENat_eq_coe_xDist hne, Nat.cast_le] at hle
  exact hle

lemma le_zDist_of_le_zDistENat {Q C_X C_Z : Type*} [Fintype Q] [Fintype C_Z]
    {C : QuantumCoding.CSSCode Q C_X C_Z} (hk : 0 < C.logicalDim)
    {d : ℕ} (hd : (d : ℕ∞) ≤ C.zDistENat) :
    d ≤ C.zDist := by
  rw [C.zDistENat_eq_coe_zDist (C.zDistENat_ne_top_of_logicalDim_pos hk), Nat.cast_le] at hd
  exact hd

lemma zDist_le_hammingNorm {Q C_X C_Z : Type*} [Fintype Q] [Fintype C_Z]
    {C : QuantumCoding.CSSCode Q C_X C_Z} {v : Q → ZMod 2}
    (hv1 : v ∈ C.zNormalizerCode) (hv2 : v ∉ C.zStabilizerCode) :
    C.zDist ≤ hammingNorm v := by
  have hle := C.zDistENat_le_hammingNorm hv1 hv2
  have hne : C.zDistENat ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
  rw [C.zDistENat_eq_coe_zDist hne, Nat.cast_le] at hle
  exact hle

lemma cssCode_logicalDim_comm {mX mZ ι : Type*} [Fintype ι]
    (H_X : Matrix mX ι (ZMod 2)) (H_Z : Matrix mZ ι (ZMod 2)) :
    (cssCode H_X H_Z).logicalDim = (cssCode H_Z H_X).logicalDim := by
  rw [cssCode_logicalDim, cssCode_logicalDim]
  omega

lemma cssCode_xDistENat_eq_zDistENat_swap {mX mZ ι : Type*} [Fintype ι] [Fintype mX]
    (H_X : Matrix mX ι (ZMod 2)) (H_Z : Matrix mZ ι (ZMod 2)) :
    (cssCode H_X H_Z).xDistENat = (cssCode H_Z H_X).zDistENat := by
  rw [QuantumCoding.CSSCode.xDistENat_def, QuantumCoding.CSSCode.zDistENat_def,
    QuantumCoding.CSSCode.xNormalizerCode_def, QuantumCoding.CSSCode.zNormalizerCode_def,
    QuantumCoding.CSSCode.xStabilizerCode_def, QuantumCoding.CSSCode.zStabilizerCode_def,
    cssCode_hX, cssCode_hZ, cssCode_hX, cssCode_hZ]

lemma cssCode_xDist_eq_zDist_swap {mX mZ ι : Type*} [Fintype ι] [Fintype mX]
    (H_X : Matrix mX ι (ZMod 2)) (H_Z : Matrix mZ ι (ZMod 2)) :
    (cssCode H_X H_Z).xDist = (cssCode H_Z H_X).zDist := by
  rw [QuantumCoding.CSSCode.xDist_def, QuantumCoding.CSSCode.zDist_def,
    cssCode_xDistENat_eq_zDistENat_swap]

lemma cssCode_dist_comm {mX mZ ι : Type*} [Fintype ι] [Fintype mX] [Fintype mZ]
    (H_X : Matrix mX ι (ZMod 2)) (H_Z : Matrix mZ ι (ZMod 2)) :
    (cssCode H_X H_Z).dist = (cssCode H_Z H_X).dist := by
  rw [cssCode_dist, cssCode_dist, cssCode_xDist_eq_zDist_swap H_X H_Z,
    ← cssCode_xDist_eq_zDist_swap H_Z H_X, min_comm]

lemma dist_le_xDist {Q C_X C_Z : Type*} [Fintype Q] [Fintype C_X] [Fintype C_Z]
    (C : QuantumCoding.CSSCode Q C_X C_Z) : C.dist ≤ C.xDist := by
  rw [QuantumCoding.CSSCode.dist_def]
  exact min_le_left _ _

lemma dist_le_zDist {Q C_X C_Z : Type*} [Fintype Q] [Fintype C_X] [Fintype C_Z]
    (C : QuantumCoding.CSSCode Q C_X C_Z) : C.dist ≤ C.zDist := by
  rw [QuantumCoding.CSSCode.dist_def]
  exact min_le_right _ _

lemma le_xDist_iff {Q C_X C_Z : Type*} [Fintype Q] [Fintype C_X]
    {C : QuantumCoding.CSSCode Q C_X C_Z} (hk : 0 < C.logicalDim) {d : ℕ} :
    d ≤ C.xDist ↔ ∀ v ∈ C.xNormalizerCode, v ∉ C.xStabilizerCode → d ≤ hammingNorm v := by
  have hcast : (d : ℕ∞) ≤ C.xDistENat ↔ d ≤ C.xDist := by
    rw [C.xDistENat_eq_coe_xDist (C.xDistENat_ne_top_of_logicalDim_pos hk), Nat.cast_le]
  rw [← hcast, C.le_xDistENat_iff]
  simp [Nat.cast_le]

lemma le_zDist_iff {Q C_X C_Z : Type*} [Fintype Q] [Fintype C_Z]
    {C : QuantumCoding.CSSCode Q C_X C_Z} (hk : 0 < C.logicalDim) {d : ℕ} :
    d ≤ C.zDist ↔ ∀ v ∈ C.zNormalizerCode, v ∉ C.zStabilizerCode → d ≤ hammingNorm v := by
  have hcast : (d : ℕ∞) ≤ C.zDistENat ↔ d ≤ C.zDist := by
    rw [C.zDistENat_eq_coe_zDist (C.zDistENat_ne_top_of_logicalDim_pos hk), Nat.cast_le]
  rw [← hcast, C.le_zDistENat_iff]
  simp [Nat.cast_le]

lemma zDist_eq_zero_of_le {Q C_X C_Z : Type*} [Fintype Q] [Fintype C_Z]
    {C : QuantumCoding.CSSCode Q C_X C_Z} (h : C.zNormalizerCode ≤ C.zStabilizerCode) :
    C.zDist = 0 := by
  have hdiff : (C.zNormalizerCode : Set (Q → ZMod 2)) \ C.zStabilizerCode = ∅ :=
    Set.sdiff_eq_empty.mpr h
  have htop : C.zDistENat = ⊤ := C.zDistENat_eq_top_iff.mpr hdiff
  rw [C.zDist_def, htop]
  rfl

lemma exists_mem_zNormalizerCode_notMem_zStabilizerCode_hammingNorm_eq_zDist
    {Q C_X C_Z : Type*} [Fintype Q] [Fintype C_Z]
    {C : QuantumCoding.CSSCode Q C_X C_Z}
    (hne : ∃ v ∈ C.zNormalizerCode, v ∉ C.zStabilizerCode) :
    ∃ v ∈ C.zNormalizerCode, v ∉ C.zStabilizerCode ∧ hammingNorm v = C.zDist := by
  let S : Set ℕ := {k : ℕ | ∃ v ∈ C.zNormalizerCode, v ∉ C.zStabilizerCode ∧ hammingNorm v = k}
  have hSne : S.Nonempty := by
    obtain ⟨v, hv1, hv2⟩ := hne
    exact ⟨hammingNorm v, v, hv1, hv2, rfl⟩
  obtain ⟨v, hv1, hv2, hvw⟩ := Nat.sInf_mem hSne
  refine ⟨v, hv1, hv2, ?_⟩
  have hle : C.zDist ≤ hammingNorm v := zDist_le_hammingNorm hv1 hv2
  have hge : hammingNorm v ≤ C.zDist := by
    have hleENat : ((hammingNorm v : ℕ) : ℕ∞) ≤ C.zDistENat := by
      rw [C.le_zDistENat_iff]
      intro w hw1 hw2
      rw [Nat.cast_le, hvw]
      exact Nat.sInf_le ⟨w, hw1, hw2, rfl⟩
    have hneTop : C.zDistENat ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) (C.zDistENat_le_hammingNorm hv1 hv2)
    rw [C.zDistENat_eq_coe_zDist hneTop, Nat.cast_le] at hleENat
    exact hleENat
  omega

/-- Bundle of CSS code parameter invariances under row and column equivalence reindexings. -/
theorem cssCode_submatrix_perm_params {mX mZ mX' mZ' ι ι' : Type*}
    [Fintype ι] [Fintype ι'] [Fintype mX] [Fintype mZ] [Fintype mX'] [Fintype mZ']
    (H_X : Matrix mX ι (ZMod 2)) (H_Z : Matrix mZ ι (ZMod 2))
    (eX : mX' ≃ mX) (eZ : mZ' ≃ mZ) (eC : ι' ≃ ι) :
    ((cssCode (H_X.submatrix eX eC) (H_Z.submatrix eZ eC)).Commutes ↔
      (cssCode H_X H_Z).Commutes) ∧
    (cssCode (H_X.submatrix eX eC) (H_Z.submatrix eZ eC)).logicalDim =
      (cssCode H_X H_Z).logicalDim ∧
    (cssCode (H_X.submatrix eX eC) (H_Z.submatrix eZ eC)).xDist = (cssCode H_X H_Z).xDist ∧
    (cssCode (H_X.submatrix eX eC) (H_Z.submatrix eZ eC)).zDist = (cssCode H_X H_Z).zDist ∧
    (cssCode (H_X.submatrix eX eC) (H_Z.submatrix eZ eC)).dist = (cssCode H_X H_Z).dist :=
  ⟨cssCode_submatrix_commutes H_X H_Z eX eZ eC,
   cssCode_submatrix_logicalDim H_X H_Z eX eZ eC,
   cssCode_submatrix_xDist H_X H_Z eX eZ eC,
   cssCode_submatrix_zDist H_X H_Z eX eZ eC,
   cssCode_submatrix_dist H_X H_Z eX eZ eC⟩

private lemma permMatrix_mul_mul_permMatrix {m ι : Type*}
    [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
    (σR : Equiv.Perm m) (H : Matrix m ι (ZMod 2)) (σC : Equiv.Perm ι) :
    σR.permMatrix (ZMod 2) * H * σC.permMatrix (ZMod 2) = H.submatrix σR σC.symm := by
  ext i j
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have hrow : ∀ x : m, (H * σC.permMatrix (ZMod 2)) x j = H x (σC.symm j) := fun x ↦ by
    have hvec : (H.row x) ᵥ* σC.permMatrix (ZMod 2) = (H.row x) ∘ σC.symm :=
      Matrix.vecMul_permMatrix σC
    simpa [Matrix.vecMul, dotProduct, Matrix.mul_apply, Matrix.row] using congrFun hvec j
  simp_rw [hrow]
  simp

/-- Permutation-matrix invariance (`L331–335`): if
$\mathbf{H}_X' = \mathbf{P}\mathbf{H}_X\mathbf{Q}$ and
$\mathbf{H}_Z' = \mathbf{R}\mathbf{H}_Z\mathbf{Q}$ for permutation matrices $\mathbf{P},
\mathbf{Q}, \mathbf{R}$, then $CSS(\mathbf{H}_X', \mathbf{H}_Z')$ and $CSS(\mathbf{H}_X,
\mathbf{H}_Z)$ have identical commutativity and parameters $[n, k, d_X, d_Z, d]$. -/
theorem remarks_different_orderings {mX mZ ι : Type*}
    [Fintype mX] [DecidableEq mX] [Fintype mZ] [DecidableEq mZ] [Fintype ι] [DecidableEq ι]
    (H_X : Matrix mX ι (ZMod 2)) (H_Z : Matrix mZ ι (ZMod 2))
    (σX : Equiv.Perm mX) (σZ : Equiv.Perm mZ) (σC : Equiv.Perm ι) :
    let H_X' := σX.permMatrix (ZMod 2) * H_X * σC.permMatrix (ZMod 2)
    let H_Z' := σZ.permMatrix (ZMod 2) * H_Z * σC.permMatrix (ZMod 2)
    ((cssCode H_X' H_Z').Commutes ↔ (cssCode H_X H_Z).Commutes) ∧
    (cssCode H_X' H_Z').logicalDim = (cssCode H_X H_Z).logicalDim ∧
    (cssCode H_X' H_Z').xDist = (cssCode H_X H_Z).xDist ∧
    (cssCode H_X' H_Z').zDist = (cssCode H_X H_Z).zDist ∧
    (cssCode H_X' H_Z').dist = (cssCode H_X H_Z).dist := by
  dsimp only
  rw [permMatrix_mul_mul_permMatrix, permMatrix_mul_mul_permMatrix]
  exact cssCode_submatrix_perm_params H_X H_Z σX σZ σC.symm

end CanonicalCSSLemmas

/-! ### 2. Cayley Multigraph and Incidence Matrix Lemmas (`L277–335`) -/

section CayleyMultigraphLemmas

@[simp]
lemma vertexSet_cayleyMultigraph (G : Type*) [AddCommGroup G] (g₁ g₂ : G) :
    V(cayleyMultigraph G g₁ g₂) = Set.univ := rfl

@[simp]
lemma edgeSet_cayleyMultigraph (G : Type*) [AddCommGroup G] (g₁ g₂ : G) :
    E(cayleyMultigraph G g₁ g₂) = Set.univ := rfl

@[simp]
lemma cayleyMultigraph_isLink_inl {G : Type*} [AddCommGroup G] (g₁ g₂ h x y : G) :
    (cayleyMultigraph G g₁ g₂).IsLink (Sum.inl h) x y ↔ s(x, y) = s(h, h + g₁) := Iff.rfl

@[simp]
lemma cayleyMultigraph_isLink_inr {G : Type*} [AddCommGroup G] (g₁ g₂ h x y : G) :
    (cayleyMultigraph G g₁ g₂).IsLink (Sum.inr h) x y ↔ s(x, y) = s(h, h + g₂) := Iff.rfl

lemma cayleyMultigraph_adj_iff {G : Type*} [AddCommGroup G] (g₁ g₂ u v : G) :
    (cayleyMultigraph G g₁ g₂).Adj u v ↔
      v = u + g₁ ∨ v = u - g₁ ∨ v = u + g₂ ∨ v = u - g₂ := by
  constructor
  · rintro ⟨e, he⟩
    cases e with
    | inl h =>
      rw [cayleyMultigraph_isLink_inl, Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (by abel))
    | inr h =>
      rw [cayleyMultigraph_isLink_inr, Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (by abel)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨Sum.inl u, (cayleyMultigraph_isLink_inl g₁ g₂ u u (u + g₁)).mpr rfl⟩
    · exact ⟨Sum.inl (u - g₁), (cayleyMultigraph_isLink_inl g₁ g₂ (u - g₁) u (u - g₁)).mpr (by
        rw [sub_add_cancel, Sym2.eq_swap])⟩
    · exact ⟨Sum.inr u, (cayleyMultigraph_isLink_inr g₁ g₂ u u (u + g₂)).mpr rfl⟩
    · exact ⟨Sum.inr (u - g₂), (cayleyMultigraph_isLink_inr g₁ g₂ (u - g₂) u (u - g₂)).mpr (by
        rw [sub_add_cancel, Sym2.eq_swap])⟩

lemma cayleyMultigraph_loopless_iff {G : Type*} [AddCommGroup G] (g₁ g₂ : G) :
    (cayleyMultigraph G g₁ g₂).Loopless ↔ g₁ ≠ 0 ∧ g₂ ≠ 0 := by
  rw [(cayleyMultigraph G g₁ g₂).loopless_iff]
  constructor
  · intro h
    refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · apply h (Sum.inl 0) 0
      change (cayleyMultigraph G g₁ g₂).IsLink (Sum.inl 0) 0 0
      rw [cayleyMultigraph_isLink_inl, h1, add_zero]
    · apply h (Sum.inr 0) 0
      change (cayleyMultigraph G g₁ g₂).IsLink (Sum.inr 0) 0 0
      rw [cayleyMultigraph_isLink_inr, h2, add_zero]
  · rintro ⟨hg₁, hg₂⟩ e x hx
    change (cayleyMultigraph G g₁ g₂).IsLink e x x at hx
    cases e with
    | inl y =>
      rw [cayleyMultigraph_isLink_inl, Sym2.eq_iff] at hx
      rcases hx with ⟨hxy, hxy'⟩ | ⟨hxy, hxy'⟩
      · exact hg₁ (by have := hxy.symm.trans hxy'; simpa using this)
      · exact hg₁ (by have := hxy'.symm.trans hxy; simpa using this)
    | inr y =>
      rw [cayleyMultigraph_isLink_inr, Sym2.eq_iff] at hx
      rcases hx with ⟨hxy, hxy'⟩ | ⟨hxy, hxy'⟩
      · exact hg₂ (by have := hxy.symm.trans hxy'; simpa using this)
      · exact hg₂ (by have := hxy'.symm.trans hxy; simpa using this)

@[simp]
lemma cayleyHX_apply_inl {G : Type*} [AddCommGroup G] [DecidableEq G] (g₁ g₂ v h : G) :
    cayleyHX G g₁ g₂ v (Sum.inl h) =
      (if v = h then 1 else 0) + (if v = h + g₁ then 1 else 0) := rfl

@[simp]
lemma cayleyHX_apply_inr {G : Type*} [AddCommGroup G] [DecidableEq G] (g₁ g₂ v h : G) :
    cayleyHX G g₁ g₂ v (Sum.inr h) =
      (if v = h then 1 else 0) + (if v = h + g₂ then 1 else 0) := rfl

@[simp]
lemma cayleyHZ_apply_inl {G : Type*} [AddCommGroup G] [DecidableEq G] (g₁ g₂ p h : G) :
    cayleyHZ G g₁ g₂ p (Sum.inl h) =
      (if h = p then 1 else 0) + (if h = p + g₂ then 1 else 0) := rfl

@[simp]
lemma cayleyHZ_apply_inr {G : Type*} [AddCommGroup G] [DecidableEq G] (g₁ g₂ p h : G) :
    cayleyHZ G g₁ g₂ p (Sum.inr h) =
      (if h = p then 1 else 0) + (if h = p + g₁ then 1 else 0) := rfl

@[simp]
lemma cayleyCocycle_card {G : Type*} [AddCommGroup G] (g₁ g₂ g : G) :
    (cayleyCocycle g₁ g₂ g).card = 4 := by
  rw [cayleyCocycle_def]
  rfl

@[simp]
lemma cayleyFace_card {G : Type*} [AddCommGroup G] (g₁ g₂ g : G) :
    (cayleyFace g₁ g₂ g).card = 4 := by
  rw [cayleyFace_def]
  rfl

lemma cayleyHX_eq_count_cayleyCocycle (G : Type*) [AddCommGroup G] [DecidableEq G]
    (g₁ g₂ g : G) (e : G ⊕ G) :
    ((cayleyCocycle g₁ g₂ g).count e : ZMod 2) = cayleyHX G g₁ g₂ g e := by
  rw [cayleyCocycle_def]
  cases e with
  | inl h =>
    rw [cayleyHX_apply_inl]
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
      Sum.inl.injEq, reduceCtorEq, ↓reduceIte, add_zero, Nat.cast_add]
    have h1 : (if g = h then (1 : ZMod 2) else 0) = if h = g then 1 else 0 := by
      simp [eq_comm]
    have h2 : (if g = h + g₁ then (1 : ZMod 2) else 0) = if h = g - g₁ then 1 else 0 := by
      have : g = h + g₁ ↔ h = g - g₁ := ⟨fun heq ↦ by rw [heq, add_sub_cancel_right],
        fun heq ↦ by rw [heq, sub_add_cancel]⟩
      simp [this]
    rw [h1, h2]
    push_cast
    ring
  | inr h =>
    rw [cayleyHX_apply_inr]
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
      Sum.inr.injEq, reduceCtorEq, ↓reduceIte, add_zero, Nat.cast_add]
    have h1 : (if g = h then (1 : ZMod 2) else 0) = if h = g then 1 else 0 := by
      simp [eq_comm]
    have h2 : (if g = h + g₂ then (1 : ZMod 2) else 0) = if h = g - g₂ then 1 else 0 := by
      have : g = h + g₂ ↔ h = g - g₂ := ⟨fun heq ↦ by rw [heq, add_sub_cancel_right],
        fun heq ↦ by rw [heq, sub_add_cancel]⟩
      simp [this]
    rw [h1, h2]
    push_cast
    ring

lemma cayleyHZ_eq_count_cayleyFace (G : Type*) [AddCommGroup G] [DecidableEq G]
    (g₁ g₂ p : G) (e : G ⊕ G) :
    ((cayleyFace g₁ g₂ p).count e : ZMod 2) = cayleyHZ G g₁ g₂ p e := by
  rw [cayleyFace_def]
  cases e with
  | inl h =>
    rw [cayleyHZ_apply_inl]
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
      Sum.inl.injEq, reduceCtorEq, ↓reduceIte, add_zero, Nat.cast_add]
    push_cast
    ring
  | inr h =>
    rw [cayleyHZ_apply_inr]
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
      Sum.inr.injEq, reduceCtorEq, ↓reduceIte, add_zero, Nat.cast_add]
    push_cast
    ring

/-- Identification of `cayleyHX` with `Matroid.graphIncVec (cayleyMultigraph G g₁ g₂)`. -/
lemma cayleyHX_eq_graphIncVec {G : Type*} [AddCommGroup G] [DecidableEq G]
    (g₁ g₂ : G) (v : G) (e : G ⊕ G) :
    cayleyHX G g₁ g₂ v e = Matroid.graphIncVec (cayleyMultigraph G g₁ g₂) e v := by
  classical
  cases e with
  | inl h =>
    have hlink : (cayleyMultigraph G g₁ g₂).IsLink (Sum.inl h) h (h + g₁) := rfl
    rw [Matroid.graphIncVec_of_isLink hlink v, cayleyHX_apply_inl]
    convert rfl
  | inr h =>
    have hlink : (cayleyMultigraph G g₁ g₂).IsLink (Sum.inr h) h (h + g₂) := rfl
    rw [Matroid.graphIncVec_of_isLink hlink v, cayleyHX_apply_inr]
    convert rfl

/-- CSS orthogonality $\mathbf{H}_X \mathbf{H}_Z^\intercal = 0$ for the Cayley multigraph CSS
code on any finite abelian group `G` (`L314–321`). -/
theorem cayleyHX_mul_cayleyHZ_transpose (G : Type*) [AddCommGroup G] [DecidableEq G]
    [Fintype G] (g₁ g₂ : G) :
    cayleyHX G g₁ g₂ * (cayleyHZ G g₁ g₂)ᵀ = 0 := by
  ext v p
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
    Fintype.sum_sum_type, cayleyHX_apply_inl, cayleyHX_apply_inr,
    cayleyHZ_apply_inl, cayleyHZ_apply_inr]
  have hid : ∀ x : G,
      (((if v = x then (1 : ZMod 2) else 0) + (if v = x + g₁ then 1 else 0)) *
        ((if x = p then 1 else 0) + (if x = p + g₂ then 1 else 0))) +
      (((if v = x then (1 : ZMod 2) else 0) + (if v = x + g₂ then 1 else 0)) *
        ((if x = p then 1 else 0) + (if x = p + g₁ then 1 else 0))) =
      ((if v = x then 1 else 0) * (if x = p then 1 else 0) +
       (if v = x then 1 else 0) * (if x = p then 1 else 0)) +
      ((if v = x + g₁ then 1 else 0) * (if x = p + g₂ then 1 else 0) +
       (if v = x + g₂ then 1 else 0) * (if x = p + g₁ then 1 else 0)) +
      ((if v = x then 1 else 0) * (if x = p + g₂ then 1 else 0) +
       (if v = x + g₂ then 1 else 0) * (if x = p then 1 else 0)) +
      ((if v = x + g₁ then 1 else 0) * (if x = p then 1 else 0) +
       (if v = x then 1 else 0) * (if x = p + g₁ then 1 else 0)) := fun x ↦ by ring
  have hsum :
      (∑ x : G, ((if v = x then (1 : ZMod 2) else 0) + (if v = x + g₁ then 1 else 0)) *
          ((if x = p then 1 else 0) + (if x = p + g₂ then 1 else 0))) +
        (∑ x : G, ((if v = x then (1 : ZMod 2) else 0) + (if v = x + g₂ then 1 else 0)) *
          ((if x = p then 1 else 0) + (if x = p + g₁ then 1 else 0))) =
      (∑ x : G, ((if v = x then (1 : ZMod 2) else 0) * (if x = p then 1 else 0) +
        (if v = x then 1 else 0) * (if x = p then 1 else 0))) +
      (∑ x : G, ((if v = x + g₁ then (1 : ZMod 2) else 0) * (if x = p + g₂ then 1 else 0) +
        (if v = x + g₂ then 1 else 0) * (if x = p + g₁ then 1 else 0))) +
      (∑ x : G, ((if v = x then (1 : ZMod 2) else 0) * (if x = p + g₂ then 1 else 0) +
        (if v = x + g₂ then 1 else 0) * (if x = p then 1 else 0))) +
      (∑ x : G, ((if v = x + g₁ then (1 : ZMod 2) else 0) * (if x = p then 1 else 0) +
        (if v = x then 1 else 0) * (if x = p + g₁ then 1 else 0))) := by
    rw [← Finset.sum_add_distrib]
    simp_rw [hid, Finset.sum_add_distrib]
  rw [hsum]
  have hs1 : (∑ x : G, ((if v = x then (1 : ZMod 2) else 0) * (if x = p then 1 else 0) +
      (if v = x then 1 else 0) * (if x = p then 1 else 0))) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ zmod2_add_self _
  have hs2 : (∑ x : G, ((if v = x + g₁ then (1 : ZMod 2) else 0) * (if x = p + g₂ then 1 else 0) +
      (if v = x + g₂ then 1 else 0) * (if x = p + g₁ then 1 else 0))) = 0 := by
    rw [Finset.sum_add_distrib, Finset.sum_eq_single (p + g₂)
      (fun x _ hx ↦ by simp [hx]) (fun h ↦ False.elim (h (Finset.mem_univ _))),
      Finset.sum_eq_single (p + g₁)
      (fun x _ hx ↦ by simp [hx]) (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp only [↓reduceIte, mul_one]
    have hadd : p + g₂ + g₁ = p + g₁ + g₂ := by abel
    rw [hadd]
    exact zmod2_add_self _
  have hs3 : (∑ x : G, ((if v = x then (1 : ZMod 2) else 0) * (if x = p + g₂ then 1 else 0) +
      (if v = x + g₂ then 1 else 0) * (if x = p then 1 else 0))) = 0 := by
    rw [Finset.sum_add_distrib, Finset.sum_eq_single (p + g₂)
      (fun x _ hx ↦ by simp [hx]) (fun h ↦ False.elim (h (Finset.mem_univ _))),
      Finset.sum_eq_single p
      (fun x _ hx ↦ by simp [hx]) (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp only [↓reduceIte, mul_one]
    exact zmod2_add_self _
  have hs4 : (∑ x : G, ((if v = x + g₁ then (1 : ZMod 2) else 0) * (if x = p then 1 else 0) +
      (if v = x then 1 else 0) * (if x = p + g₁ then 1 else 0))) = 0 := by
    rw [Finset.sum_add_distrib, Finset.sum_eq_single p
      (fun x _ hx ↦ by simp [hx]) (fun h ↦ False.elim (h (Finset.mem_univ _))),
      Finset.sum_eq_single (p + g₁)
      (fun x _ hx ↦ by simp [hx]) (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp only [↓reduceIte, mul_one]
    exact zmod2_add_self _
  rw [hs1, hs2, hs3, hs4, add_zero, add_zero, add_zero]

theorem cayleyCSSCode_commutes (G : Type*) [AddCommGroup G] [DecidableEq G]
    [Fintype G] (g₁ g₂ : G) :
    (cayleyCSSCode G g₁ g₂).Commutes :=
  (cssCode_commutes_iff _ _).mpr (cayleyHX_mul_cayleyHZ_transpose G g₁ g₂)

end CayleyMultigraphLemmas

/-! ### 3. 2D Lattice and Torus Surface-Code Lemmas (`L342–385`) -/

section SurfaceLatticeLemmas

@[simp]
lemma vec2_add (x₁ y₁ x₂ y₂ : ℤ) : vec2 x₁ y₁ + vec2 x₂ y₂ = vec2 (x₁ + x₂) (y₁ + y₂) := by
  ext i
  fin_cases i <;> rfl

@[simp]
lemma vec2_sub (x₁ y₁ x₂ y₂ : ℤ) : vec2 x₁ y₁ - vec2 x₂ y₂ = vec2 (x₁ - x₂) (y₁ - y₂) := by
  ext i
  fin_cases i <;> rfl

@[simp]
lemma vec2_neg (x y : ℤ) : -vec2 x y = vec2 (-x) (-y) := by
  ext i
  fin_cases i <;> rfl

lemma vec2_zsmul (c x y : ℤ) : c • vec2 x y = vec2 (c * x) (c * y) := by
  ext i
  fin_cases i <;> rfl

@[simp]
lemma vec2_zero_eq : vec2 0 0 = 0 := by
  ext i
  fin_cases i <;> rfl

@[simp]
lemma vec2_inj {x₁ y₁ x₂ y₂ : ℤ} : vec2 x₁ y₁ = vec2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

lemma intL1Norm_vec2 (x y : ℤ) :
    Combinatorics.Grid.intL1Norm (vec2 x y) = x.natAbs + y.natAbs := by
  rw [Combinatorics.Grid.intL1Norm_def, Fin.sum_univ_two]
  rfl

lemma mem_latticeSpan_iff (v₁ v₂ w : Fin 2 → ℤ) :
    w ∈ latticeSpan v₁ v₂ ↔ ∃ x y : ℤ, x • v₁ + y • v₂ = w := by
  rw [latticeSpan_def, AddSubgroup.mem_closure_pair]

/-- Equivalence of the two bases $\mathbb{Z}(r, r) \oplus \mathbb{Z}(r, -r)$ and
$\mathbb{Z}(r, r) \oplus \mathbb{Z}(2r, 0)$ for `bd07EvenLattice r` (`L378–382`, `L1281`). -/
theorem bd07EvenLattice_eq_alt (r : ℕ) :
    bd07EvenLattice r = bd07EvenLatticeAlt r := by
  ext w
  rw [bd07EvenLattice_def, bd07EvenLatticeAlt_def, mem_latticeSpan_iff, mem_latticeSpan_iff]
  constructor
  · rintro ⟨a, b, rfl⟩
    refine ⟨a - b, b, ?_⟩
    ext i
    fin_cases i <;> simp <;> ring
  · rintro ⟨x, y, rfl⟩
    refine ⟨x + y, y, ?_⟩
    ext i
    fin_cases i <;> simp <;> ring

lemma latticeDet_bd07EvenLattice (r : ℕ) :
    latticeDet (vec2 r r) (vec2 r (-r)) = 2 * r ^ 2 := by
  rw [latticeDet_def, vec2_zero_idx, vec2_one_idx, vec2_zero_idx, vec2_one_idx]
  have h : (r : ℤ) * -(r : ℤ) - (r : ℤ) * (r : ℤ) = -((2 * r ^ 2 : ℕ) : ℤ) := by
    push_cast; ring
  rw [h, Int.natAbs_neg, Int.natAbs_natCast]

lemma latticeDet_bd07OddLattice (t : ℕ) :
    latticeDet (vec2 (t + 1) t) (vec2 (-t) (t + 1)) = t ^ 2 + (t + 1) ^ 2 := by
  rw [latticeDet_def, vec2_zero_idx, vec2_one_idx, vec2_zero_idx, vec2_one_idx]
  have h : ((t : ℤ) + 1) * ((t : ℤ) + 1) - (t : ℤ) * -(t : ℤ) =
      ((t ^ 2 + (t + 1) ^ 2 : ℕ) : ℤ) := by
    push_cast; ring
  rw [h, Int.natAbs_natCast]

lemma latticeDet_kitaevLattice (n : ℕ) :
    latticeDet (vec2 n 0) (vec2 0 n) = n ^ 2 := by
  rw [latticeDet_def, vec2_zero_idx, vec2_one_idx, vec2_zero_idx, vec2_one_idx]
  have h : (n : ℤ) * (n : ℤ) - 0 * 0 = ((n ^ 2 : ℕ) : ℤ) := by
    push_cast; ring
  rw [h, Int.natAbs_natCast]

/-- Quotient cardinality of a full-rank 2D integer sublattice (`L343`):
$|\mathbb{Z}^2 / (\mathbb{Z} e_1 \oplus \mathbb{Z} e_2)| = |\det(e_1, e_2)|$. -/
theorem natCard_quotient_latticeSpan_eq_latticeDet {e₁ e₂ : Fin 2 → ℤ}
    (hdet : latticeDet e₁ e₂ ≠ 0) :
    Nat.card ((Fin 2 → ℤ) ⧸ latticeSpan e₁ e₂) = latticeDet e₁ e₂ := by
  let v : Fin 2 → (Fin 2 → ℤ) := fun i ↦ if i = 0 then e₁ else e₂
  have hdet_int : e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0 ≠ 0 := by
    intro h0
    apply hdet
    rw [latticeDet_def, h0]
    rfl
  have hv_indep : LinearIndependent ℤ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : c 0 * e₁ 0 + c 1 * e₂ 0 = 0 := by
      have hc0 := congrFun hc 0
      simpa [v, Fin.sum_univ_two] using hc0
    have h1 : c 0 * e₁ 1 + c 1 * e₂ 1 = 0 := by
      have hc1 := congrFun hc 1
      simpa [v, Fin.sum_univ_two] using hc1
    have hc0 : c 0 * (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) = 0 := by
      calc
        c 0 * (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0)
            = (c 0 * e₁ 0 + c 1 * e₂ 0) * e₂ 1 - (c 0 * e₁ 1 + c 1 * e₂ 1) * e₂ 0 := by ring
        _ = 0 := by rw [h0, h1]; ring
    have hc1 : c 1 * (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) = 0 := by
      calc
        c 1 * (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0)
            = e₁ 0 * (c 0 * e₁ 1 + c 1 * e₂ 1) - e₁ 1 * (c 0 * e₁ 0 + c 1 * e₂ 0) := by ring
        _ = 0 := by rw [h0, h1]; ring
    fin_cases i
    · exact (mul_eq_zero.mp hc0).resolve_right hdet_int
    · exact (mul_eq_zero.mp hc1).resolve_right hdet_int
  let bN := Module.Basis.span hv_indep
  let N := Submodule.span ℤ (Set.range v)
  have hrange : Set.range v = {e₁, e₂} := by
    ext w
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [v]
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hN_eq : N.toAddSubgroup = latticeSpan e₁ e₂ := by
    rw [latticeSpan_def, ← hrange]
    exact Submodule.span_int_eq_addSubgroupClosure (Set.range v)
  have hcard_eq : Nat.card ((Fin 2 → ℤ) ⧸ latticeSpan e₁ e₂) = Nat.card ((Fin 2 → ℤ) ⧸ N) := by
    have heqv := QuotientAddGroup.quotientAddEquivOfEq hN_eq.symm
    exact Nat.card_congr heqv.toEquiv
  have hdet_eq : ((Pi.basisFun ℤ (Fin 2)).det ((↑) ∘ bN)).natAbs = latticeDet e₁ e₂ := by
    have hfun : ((↑) ∘ bN : Fin 2 → Fin 2 → ℤ) = v := by
      ext i j
      exact congrFun (Module.Basis.coe_span_apply hv_indep i) j
    have hv0 : v 0 = e₁ := rfl
    have hv1 : v 1 = e₂ := by simp [v]
    rw [hfun, Pi.basisFun_det_apply, Matrix.det_fin_two]
    simp only [Matrix.of_apply, hv0, hv1, latticeDet_def]
  rw [hcard_eq, ← Submodule.natAbs_det_basis_change (Pi.basisFun ℤ (Fin 2)) N bN, hdet_eq]

lemma minManhattanNorm_le {L : AddSubgroup (Fin 2 → ℤ)} {u : Fin 2 → ℤ}
    (huL : u ∈ L) (hu0 : u ≠ 0) :
    minManhattanNorm L ≤ Combinatorics.Grid.intL1Norm u :=
  Nat.sInf_le ⟨u, huL, hu0, rfl⟩

lemma le_minManhattanNorm_iff {L : AddSubgroup (Fin 2 → ℤ)}
    (hne : ∃ u ∈ L, u ≠ 0) {d : ℕ} :
    d ≤ minManhattanNorm L ↔ ∀ u ∈ L, u ≠ 0 → d ≤ Combinatorics.Grid.intL1Norm u := by
  have hnonempty : ({k : ℕ | ∃ u ∈ L, u ≠ 0 ∧ Combinatorics.Grid.intL1Norm u = k} :
      Set ℕ).Nonempty := by
    obtain ⟨u, huL, hu0⟩ := hne
    exact ⟨Combinatorics.Grid.intL1Norm u, u, huL, hu0, rfl⟩
  rw [minManhattanNorm_def, le_csInf_iff (OrderBot.bddBelow _) hnonempty]
  constructor
  · intro h u huL hu0
    exact h (Combinatorics.Grid.intL1Norm u) ⟨u, huL, hu0, rfl⟩
  · rintro h k ⟨u, huL, hu0, rfl⟩
    exact h u huL hu0

lemma torusHX_eq_cayleyHX (L : AddSubgroup (Fin 2 → ℤ))
    [DecidableEq ((Fin 2 → ℤ) ⧸ L)] :
    torusHX L = cayleyHX ((Fin 2 → ℤ) ⧸ L) (torusGen1 L) (torusGen2 L) := by
  rw [torusHX_def]
  convert rfl

lemma torusHZ_eq_cayleyHZ (L : AddSubgroup (Fin 2 → ℤ))
    [DecidableEq ((Fin 2 → ℤ) ⧸ L)] :
    torusHZ L = cayleyHZ ((Fin 2 → ℤ) ⧸ L) (torusGen1 L) (torusGen2 L) := by
  rw [torusHZ_def]
  convert rfl

theorem torusCSSCode_commutes (L : AddSubgroup (Fin 2 → ℤ))
    [Fintype ((Fin 2 → ℤ) ⧸ L)] :
    (torusCSSCode L).Commutes := by
  classical
  rw [torusCSSCode_def, cssCode_commutes_iff, torusHX_eq_cayleyHX, torusHZ_eq_cayleyHZ]
  exact cayleyHX_mul_cayleyHZ_transpose _ _ _

end SurfaceLatticeLemmas

end Papers.arxiv_2507_21237
