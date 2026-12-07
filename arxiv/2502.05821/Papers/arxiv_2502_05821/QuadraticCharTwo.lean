module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Eberhard, Luca Sabatini,
   "Probabilistic construction of some extremal p-groups", arXiv:2502.05821,
   https://arxiv.org/abs/2502.05821, DOI: https://doi.org/10.1016/j.jalgebra.2025.06.013.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05821.HigmanReduction
public import Papers.arxiv_2502_05821.PoissonBounds
public import Papers.arxiv_2502_05821.SectionFourBounds
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Probability.Distributions.Uniform

import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Random Quadratic Maps over $\mathbb{F}_2$ and Extremal $d$-Maximal $2$-Groups

Formalization of Proposition 4.5 (`\label{prop:alt-3}`, ll. 742–773) and Appendix A.2
(`\label{appendix-2}`, ll. 900–933) from Eberhard and Sabatini's *"Probabilistic construction of
some extremal $p$-groups"* (`arXiv:2502.05821v2`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Upper-triangular quadratic maps (`QuadParamTwo`)**: `UpperTriPair`, `QuadParamTwo`,
  `QuadParamTwo.toBilin`, `QuadParamTwo.isAlt_toBilin`, `QuadParamTwo.toQuad`,
  `QuadParamTwo.isQuadraticAssocWith`, `uniformQuadTwoMeasure`,
  `isProbabilityMeasure_uniformQuadTwoMeasure`, `probReal_quadImageSpan_le`.
- **Proposition 4.5 and Appendix A.2 (`IsBadQuadSubspace`)**: `IsBadQuadSubspace`,
  `isBadQuadSubspace_def`, `isBadQuadSubspace_iff`, `probReal_exists_badQuadSubspace_lt`,
  `probReal_exists_badQuadSubspace_lt_one`, `tendsto_probReal_no_badQuadSubspace_atTop`,
  `witnessQuadThree`, `witnessQuadFour`, `witnessQuadFive`, `witnessQuadSix`,
  `probReal_no_badQuadSubspace_pos`, `exists_no_badQuadSubspace`,
  `exists_isDMaximal_higmanGroup_two`.
-/

@[expose] public section

namespace Papers.arxiv_2502_05821

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

section ScopedInstances

/-- Upper-triangular index pairs $(i, j)$ with $0 \le i \le j < n$. -/
abbrev UpperTriPair (n : ℕ) := {p : Fin n × Fin n // p.1 ≤ p.2}

/-- Upper-triangular coordinates for quadratic maps $\mathbb{F}_2^n \to \mathbb{F}_2^m$. -/
abbrev QuadParamTwo (n m : ℕ) := Fin m → UpperTriPair n → ZMod 2

/-- Discrete measurable space on `QuadParamTwo n m`. -/
scoped instance instMeasurableSpaceQuadParamTwo {n m : ℕ} :
    MeasurableSpace (QuadParamTwo n m) := ⊤

/-- Singleton sets are measurable in the discrete measurable space on `QuadParamTwo n m`. -/
scoped instance instMeasurableSingletonClassQuadParamTwo {n m : ℕ} :
    MeasurableSingletonClass (QuadParamTwo n m) := ⟨fun _ ↦ trivial⟩

end ScopedInstances

/-! ### 1. Upper-Triangular Quadratic Maps over $\mathbb{F}_2$ -/

section QuadParamTwoDef

/-- Alternating $\mathbb{F}_2$-bilinear map
$(B_q(x, y))_k = \sum_{i < j} q_{k,(i,j)}(x_i y_j + x_j y_i)$. -/
def QuadParamTwo.toBilin {n m : ℕ} (q : QuadParamTwo n m) :
    LinearMap.BilinMap (ZMod 2) (Fin n → ZMod 2) (Fin m → ZMod 2) :=
  LinearMap.mk₂ (ZMod 2)
    (fun x y k ↦ ∑ p : UpperTriPair n,
      if p.1.1 < p.1.2 then q k p * (x p.1.1 * y p.1.2 + x p.1.2 * y p.1.1) else 0)
    (fun _ _ _ ↦ by
      ext k; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> ring)
    (fun _ _ _ ↦ by
      ext k; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> ring)
    (fun _ _ _ ↦ by
      ext k; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> ring)
    (fun _ _ _ ↦ by
      ext k; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> ring)

/-- Coordinate evaluation of `q.toBilin`. -/
@[simp, grind =]
lemma QuadParamTwo.toBilin_apply {n m : ℕ} (q : QuadParamTwo n m)
    (x y : Fin n → ZMod 2) (k : Fin m) :
    q.toBilin x y k = ∑ p : UpperTriPair n,
      if p.1.1 < p.1.2 then q k p * (x p.1.1 * y p.1.2 + x p.1.2 * y p.1.1) else 0 := rfl

/-- The bilinear map `q.toBilin` is alternating over $\mathbb{F}_2$. -/
theorem QuadParamTwo.isAlt_toBilin {n m : ℕ} (q : QuadParamTwo n m) :
    ∀ x : Fin n → ZMod 2, q.toBilin x x = 0 := by
  intro x; ext k; simp only [QuadParamTwo.toBilin_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun p _ ↦ ?_; split_ifs
  · have h : x p.1.1 * x p.1.2 + x p.1.2 * x p.1.1 = (2 : ZMod 2) * (x p.1.1 * x p.1.2) := by ring
    rw [h, show (2 : ZMod 2) = 0 from rfl, zero_mul, mul_zero]
  · rfl

/-- Quadratic map $(F_q(x))_k = \sum_{i \le j} q_{k,(i,j)} x_i x_j$ parameterized by `q`. -/
def QuadParamTwo.toQuad {n m : ℕ} (q : QuadParamTwo n m) (x : Fin n → ZMod 2)
    (k : Fin m) : ZMod 2 :=
  ∑ p : UpperTriPair n, q k p * (x p.1.1 * x p.1.2)

/-- Coordinate evaluation of `q.toQuad`. -/
@[simp, grind =]
lemma QuadParamTwo.toQuad_apply {n m : ℕ} (q : QuadParamTwo n m)
    (x : Fin n → ZMod 2) (k : Fin m) :
    q.toQuad x k = ∑ p : UpperTriPair n, q k p * (x p.1.1 * x p.1.2) := rfl

/-- `q.toQuad` is a quadratic map associated to the alternating bilinear map `q.toBilin`. -/
theorem QuadParamTwo.isQuadraticAssocWith {n m : ℕ} (q : QuadParamTwo n m) :
    IsQuadraticAssocWith q.toBilin q.toQuad := by
  intro x y; ext k
  simp only [QuadParamTwo.toQuad_apply, QuadParamTwo.toBilin_apply, Pi.add_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; rcases eq_or_lt_of_le p.2 with heq | hlt
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (heq ▸ lt_irrefl _), heq]
    have h2 : q k p * ((x p.1.2 + y p.1.2) * (x p.1.2 + y p.1.2)) =
        q k p * (x p.1.2 * x p.1.2) + q k p * (y p.1.2 * y p.1.2) +
          q k p * ((2 : ZMod 2) * (x p.1.2 * y p.1.2)) := by ring
    rw [h2, show (2 : ZMod 2) = 0 from rfl, zero_mul, mul_zero, add_zero]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]; ring

/-- Uniform probability measure on `QuadParamTwo n m`. -/
noncomputable def uniformQuadTwoMeasure (n m : ℕ) : Measure (QuadParamTwo n m) :=
  Measure.uniformOfFinset Finset.univ

/-- `uniformQuadTwoMeasure n m` is a probability measure. -/
instance isProbabilityMeasure_uniformQuadTwoMeasure (n m : ℕ) :
    IsProbabilityMeasure (uniformQuadTwoMeasure n m) :=
  ⟨by rw [uniformQuadTwoMeasure, Measure.uniformOfFinset_apply]; simp [ENNReal.div_self]⟩

end QuadParamTwoDef

/-! ### 2. Subspace Image Containment Probability -/

section SubspaceImageProb
private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl
private lemma zmod_two_add_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 from rfl, zero_smul]
private lemma eq_sum_single_zmod2 {n : ℕ} (v : Fin n → ZMod 2) :
    v = ∑ i : Fin n, v i • Pi.single i 1 := by ext j; simp [Finset.sum_apply, Pi.single_apply]
private lemma upperTriPair_single_diag {n : ℕ} (i : Fin n) (p : UpperTriPair n) :
    (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) p.1.1 *
        (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) p.1.2 =
      if p = ⟨(i, i), le_rfl⟩ then 1 else 0 := by
  by_cases hp : p = ⟨(i, i), le_rfl⟩
  · subst hp; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp]
    have hne : p.1.1 ≠ i ∨ p.1.2 ≠ i := by
      by_contra h; push Not at h; exact hp (Subtype.ext (Prod.ext h.1 h.2))
    rcases hne with h1 | h2
    · simp [h1]
    · simp [h2]
private lemma toQuad_single {n m : ℕ} (q : QuadParamTwo n m) (i : Fin n) (k : Fin m) :
    q.toQuad (Pi.single i 1) k = q k ⟨(i, i), le_rfl⟩ := by
  simp [QuadParamTwo.toQuad_apply, upperTriPair_single_diag]
private lemma toBilin_single_of_lt {n m : ℕ} (q : QuadParamTwo n m) {i j : Fin n} (hij : i < j)
    (k : Fin m) : q.toBilin (Pi.single i 1) (Pi.single j 1) k = q k ⟨(i, j), hij.le⟩ := by
  simp only [QuadParamTwo.toBilin_apply]; rw [Finset.sum_eq_single ⟨(i, j), hij.le⟩]
  · simp [hij, hij.ne']
  · intro p _ hp; split_ifs with hlt
    · have h1 : (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) p.1.1 *
          (Pi.single j (1 : ZMod 2) : Fin n → ZMod 2) p.1.2 = 0 := by
        by_cases hi : p.1.1 = i
        · simp [show p.1.2 ≠ j from fun hj ↦ hp (Subtype.ext (Prod.ext hi hj))]
        · simp [hi]
      have h2 : (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) p.1.2 *
          (Pi.single j (1 : ZMod 2) : Fin n → ZMod 2) p.1.1 = 0 := by
        by_cases hi : p.1.2 = i
        · simp [show p.1.1 ≠ j from fun hj ↦ lt_asymm hij (hi ▸ hj ▸ hlt)]
        · simp [hi]
      rw [h1, h2, add_zero, mul_zero]
    · rfl
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Recover upper-triangular coordinates from `F : (Fin n → ZMod 2) → (Fin m → ZMod 2)`. -/
def extractQuadParam {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) : QuadParamTwo n m :=
  fun k p ↦ if p.1.1 = p.1.2 then F (Pi.single p.1.1 1) k
    else F (Pi.single p.1.1 1 + Pi.single p.1.2 1) k +
      F (Pi.single p.1.1 1) k + F (Pi.single p.1.2 1) k
private lemma extractQuadParam_toQuad {n m : ℕ} (q : QuadParamTwo n m) :
    extractQuadParam q.toQuad = q := by
  ext k p; simp only [extractQuadParam]; split_ifs with heq
  · rw [toQuad_single, ← (Subtype.ext (Prod.ext rfl heq.symm) : p = ⟨(p.1.1, p.1.1), le_rfl⟩)]
  · have hlt : p.1.1 < p.1.2 := lt_of_le_of_ne p.2 heq
    have hassoc := congrFun (q.isQuadraticAssocWith (Pi.single p.1.1 1) (Pi.single p.1.2 1)) k
    simp only [Pi.add_apply] at hassoc; rw [hassoc, toBilin_single_of_lt q hlt k]
    have hring : q.toQuad (Pi.single p.1.1 1) k + q.toQuad (Pi.single p.1.2 1) k +
        q k ⟨(p.1.1, p.1.2), hlt.le⟩ + q.toQuad (Pi.single p.1.1 1) k +
        q.toQuad (Pi.single p.1.2 1) k =
        (q.toQuad (Pi.single p.1.1 1) k + q.toQuad (Pi.single p.1.1 1) k) +
        (q.toQuad (Pi.single p.1.2 1) k + q.toQuad (Pi.single p.1.2 1) k) +
        q k ⟨(p.1.1, p.1.2), hlt.le⟩ := by ring
    rw [hring, zmod_two_add_self, zmod_two_add_self, zero_add, zero_add]
private lemma toQuad_extractQuadParam_of_isQuadraticAssocWith {n m : ℕ}
    {B : LinearMap.BilinMap (ZMod 2) (Fin n → ZMod 2) (Fin m → ZMod 2)}
    {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    (hB : ∀ x, B x x = 0) (hF : IsQuadraticAssocWith B F) : (extractQuadParam F).toQuad = F := by
  let q := extractQuadParam F
  have hsingle : ∀ i : Fin n, q.toQuad (Pi.single i 1) = F (Pi.single i 1) := fun i ↦ by
    ext k; rw [toQuad_single]; simp [q, extractQuadParam]
  have hlt_eq : ∀ {i j : Fin n}, i < j →
      q.toBilin (Pi.single i 1) (Pi.single j 1) = B (Pi.single i 1) (Pi.single j 1) := by
    intro i j hlt; ext k; rw [toBilin_single_of_lt q hlt k]
    simp only [q, extractQuadParam, ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne]
    have hFk := congrFun (hF (Pi.single i 1) (Pi.single j 1)) k
    simp only [Pi.add_apply] at hFk; rw [hFk]
    have hring : F (Pi.single i 1) k + F (Pi.single j 1) k + B (Pi.single i 1) (Pi.single j 1) k +
        F (Pi.single i 1) k + F (Pi.single j 1) k =
        (F (Pi.single i 1) k + F (Pi.single i 1) k) +
        (F (Pi.single j 1) k + F (Pi.single j 1) k) + B (Pi.single i 1) (Pi.single j 1) k := by ring
    rw [hring, zmod_two_add_self, zmod_two_add_self, zero_add, zero_add]
  have hsymm : ∀ (A : LinearMap.BilinMap (ZMod 2) (Fin n → ZMod 2) (Fin m → ZMod 2)),
      (∀ x, A x x = 0) → ∀ u v, A u v = A v u := fun A hA u v ↦ by
    have h0 := hA (u + v); simp only [map_add, LinearMap.add_apply, hA, zero_add, add_zero] at h0
    have h0' : A u v + A v u = 0 := by rwa [add_comm] at h0
    calc A u v = A u v + (A u v + A v u) := by rw [h0', add_zero]
      _ = (A u v + A u v) + A v u := by rw [add_assoc]
      _ = A v u := by rw [zmod_two_add_self, zero_add]
  have hBeq : q.toBilin = B := by
    refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
    rw [eq_sum_single_zmod2 u, eq_sum_single_zmod2 v]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (v j • ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    refine congrArg (u i • ·) ?_; rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hlt_eq hlt
    · rw [q.isAlt_toBilin, hB]
    · rw [hsymm q.toBilin q.isAlt_toBilin, hsymm B hB]; exact hlt_eq hgt
  refine funext fun x ↦ ?_
  have hsum : ∀ s : Finset (Fin n),
      q.toQuad (∑ i ∈ s, x i • Pi.single i 1) = F (∑ i ∈ s, x i • Pi.single i 1) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp [q.isQuadraticAssocWith.map_zero, hF.map_zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, q.isQuadraticAssocWith, hF, ih, hBeq]; congr 2
      rcases zmod2_cases (x a) with h0 | h1
      · simp [h0, q.isQuadraticAssocWith.map_zero, hF.map_zero]
      · simp [h1, hsingle a]
  simpa [← eq_sum_single_zmod2 x] using hsum Finset.univ

/-- Pull back `q : QuadParamTwo n m` along a linear automorphism of `Fin n → ZMod 2`. -/
def pullbackQuad {n m : ℕ} (e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2))
    (q : QuadParamTwo n m) : QuadParamTwo n m :=
  extractQuadParam (fun x ↦ q.toQuad (e x))
private lemma pullbackQuad_toQuad {n m : ℕ}
    (e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2))
    (q : QuadParamTwo n m) (x : Fin n → ZMod 2) :
    (pullbackQuad e q).toQuad x = q.toQuad (e x) := by
  let Be : LinearMap.BilinMap (ZMod 2) (Fin n → ZMod 2) (Fin m → ZMod 2) :=
    LinearMap.mk₂ (ZMod 2) (fun u v ↦ q.toBilin (e u) (e v))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  have hFe : IsQuadraticAssocWith Be (fun u ↦ q.toQuad (e u)) := fun u v ↦ by
    change q.toQuad (e (u + v)) = q.toQuad (e u) + q.toQuad (e v) + q.toBilin (e u) (e v)
    rw [map_add, q.isQuadraticAssocWith]
  exact congrFun
    (toQuad_extractQuadParam_of_isQuadraticAssocWith (fun u ↦ q.isAlt_toBilin (e u)) hFe) x
private def pullbackQuadEquiv {n m : ℕ}
    (e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) :
    QuadParamTwo n m ≃ QuadParamTwo n m where
  toFun := pullbackQuad e
  invFun := pullbackQuad e.symm
  left_inv q := by
    have hq : (pullbackQuad e.symm (pullbackQuad e q)).toQuad = q.toQuad :=
      funext fun x ↦ by rw [pullbackQuad_toQuad, pullbackQuad_toQuad, e.apply_symm_apply]
    rw [← extractQuadParam_toQuad (pullbackQuad e.symm (pullbackQuad e q)), hq,
      extractQuadParam_toQuad]
  right_inv q := by
    have hq : (pullbackQuad e (pullbackQuad e.symm q)).toQuad = q.toQuad :=
      funext fun x ↦ by rw [pullbackQuad_toQuad, pullbackQuad_toQuad, e.symm_apply_apply]
    rw [← extractQuadParam_toQuad (pullbackQuad e (pullbackQuad e.symm q)), hq,
      extractQuadParam_toQuad]
private def coordSubspace (n h : ℕ) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  Submodule.span (ZMod 2) {v : Fin n → ZMod 2 | ∃ i : Fin n, i.val < h ∧ v = Pi.single i 1}
private lemma exists_linearEquiv_coordSubspace {n h : ℕ}
    (H : Submodule (ZMod 2) (Fin n → ZMod 2)) (hH : Module.finrank (ZMod 2) H = h) :
    ∃ e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2),
      (coordSubspace n h).map e.toLinearMap = H := by
  have hn_dim : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n := Module.finrank_fin_fun _
  have hle : h ≤ n := by have h1 := Submodule.finrank_le H; rw [hH, hn_dim] at h1; exact h1
  obtain ⟨H', hHH'⟩ := Submodule.exists_isCompl H
  have hdim_sum := Submodule.finrank_add_eq_of_isCompl hHH'; rw [hn_dim, hH] at hdim_sum
  let bH := Module.finBasisOfFinrankEq (ZMod 2) H hH
  let bH' := Module.finBasisOfFinrankEq (ZMod 2) H' (by omega : Module.finrank (ZMod 2) H' = n - h)
  let idxEquiv : Fin h ⊕ Fin (n - h) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (by omega : h + (n - h) = n))
  let b : Module.Basis (Fin n) (ZMod 2) (Fin n → ZMod 2) :=
    ((bH.prod bH').reindex idxEquiv).map (Submodule.prodEquivOfIsCompl H H' hHH')
  let e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) := b.equivFun.symm
  have hmap_le : (coordSubspace n h).map e.toLinearMap ≤ H := by
    rw [Submodule.map_le_iff_le_comap, coordSubspace, Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩
    have hidx : idxEquiv.symm i = Sum.inl ⟨i.val, hi⟩ := by
      apply idxEquiv.injective; rw [Equiv.apply_symm_apply]; ext; simp [idxEquiv, finSumFinEquiv]
    change e (Pi.single i 1) ∈ H
    simp [e, b, Module.Basis.equivFun_symm_apply, Module.Basis.reindex_apply, hidx]
  have hdim_coord : Module.finrank (ZMod 2) (coordSubspace n h) = h := by
    let v : Fin h → (Fin n → ZMod 2) := fun j ↦ Pi.single ⟨j.val, lt_of_lt_of_le j.isLt hle⟩ 1
    have hv_li : LinearIndependent (ZMod 2) v := by
      rw [Fintype.linearIndependent_iff]; intro g hg j
      have h0 := congrFun hg ⟨j.val, lt_of_lt_of_le j.isLt hle⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
      rw [Finset.sum_eq_single j] at h0
      · simpa [v] using h0
      · intro r _ hrj; simp [v, show r.val ≠ j.val from fun h ↦ hrj (Fin.ext h)]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    have hspan_v : Submodule.span (ZMod 2) (Set.range v) = coordSubspace n h := by
      rw [coordSubspace]; congr 1; ext x
      exact ⟨by rintro ⟨j, rfl⟩; exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hle⟩, j.isLt, rfl⟩,
        by rintro ⟨i, hi, rfl⟩; exact ⟨⟨i.val, hi⟩, rfl⟩⟩
    rw [← hspan_v, finrank_span_eq_card hv_li, Fintype.card_fin]
  refine ⟨e, Submodule.eq_of_le_of_finrank_eq hmap_le ?_⟩
  rw [(Submodule.equivMapOfInjective e.toLinearMap e.injective (coordSubspace n h)).symm.finrank_eq,
    hdim_coord, hH]
private lemma card_upperTriPair (h : ℕ) : Fintype.card (UpperTriPair h) = h * (h + 1) / 2 := by
  induction h with
  | zero => simp
  | succ h ih =>
    let e : UpperTriPair (h + 1) ≃ UpperTriPair h ⊕ Fin (h + 1) :=
      { toFun := fun p ↦ if hlt : p.1.2.val < h then
            Sum.inl ⟨⟨⟨p.1.1.val, lt_of_le_of_lt p.2 hlt⟩, ⟨p.1.2.val, hlt⟩⟩, p.2⟩
          else Sum.inr p.1.1
        invFun := fun s ↦ match s with
          | Sum.inl q => ⟨⟨q.1.1.castSucc, q.1.2.castSucc⟩, q.2⟩
          | Sum.inr i => ⟨⟨i, Fin.last h⟩, Fin.le_last i⟩
        left_inv := fun p ↦ by
          dsimp only; split_ifs with hlt
          · ext <;> rfl
          · have hlast : p.1.2 = Fin.last h := by ext; simp; omega
            ext <;> simp [hlast]
        right_inv := fun s ↦ by
          rcases s with q | i
          · dsimp only; split_ifs with hlt
            · rfl
            · exact absurd q.1.2.isLt hlt
          · dsimp only; split_ifs with hlt
            · simp at hlt
            · rfl }
    have hstep : (h + 1) * (h + 1 + 1) = h * (h + 1) + 2 * (h + 1) := by ring
    rw [Fintype.card_congr e, Fintype.card_sum, ih, Fintype.card_fin, hstep,
      Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
private lemma quadImageSpan_coordSubspace_le_iff {n m h : ℕ}
    (q : QuadParamTwo n m) (K : Submodule (ZMod 2) (Fin m → ZMod 2)) :
    quadImageSpan (ZMod 2) q.toQuad (coordSubspace n h) ≤ K ↔
      ∀ p : UpperTriPair n, p.1.1.val < h → p.1.2.val < h → (fun k : Fin m ↦ q k p) ∈ K := by
  constructor
  · intro hle p hp1 hp2
    by_cases heq : p.1.1 = p.1.2
    · have hp : p = ⟨(p.1.1, p.1.1), le_rfl⟩ := Subtype.ext (Prod.ext rfl heq.symm)
      have hvec : (fun k : Fin m ↦ q k p) = q.toQuad (Pi.single p.1.1 1) := by
        ext k; rw [toQuad_single, ← hp]
      rw [hvec]; exact hle (mem_quadImageSpan (Submodule.subset_span ⟨p.1.1, hp1, rfl⟩))
    · have hlt : p.1.1 < p.1.2 := lt_of_le_of_ne p.2 heq
      have hp : p = ⟨(p.1.1, p.1.2), hlt.le⟩ := Subtype.ext rfl
      have hvec : (fun k : Fin m ↦ q k p) =
          q.toQuad (Pi.single p.1.1 1 + Pi.single p.1.2 1) +
            q.toQuad (Pi.single p.1.1 1) + q.toQuad (Pi.single p.1.2 1) := by
        ext k
        have hassoc := congrFun (q.isQuadraticAssocWith (Pi.single p.1.1 1) (Pi.single p.1.2 1)) k
        simp only [Pi.add_apply] at hassoc ⊢
        calc q k p = (q.toQuad (Pi.single p.1.1 1) k + q.toQuad (Pi.single p.1.1 1) k) +
              (q.toQuad (Pi.single p.1.2 1) k + q.toQuad (Pi.single p.1.2 1) k) + q k p := by
              rw [zmod_two_add_self, zmod_two_add_self, zero_add, zero_add]
          _ = q.toQuad (Pi.single p.1.1 1) k + q.toQuad (Pi.single p.1.2 1) k +
              q.toBilin (Pi.single p.1.1 1) (Pi.single p.1.2 1) k +
              q.toQuad (Pi.single p.1.1 1) k + q.toQuad (Pi.single p.1.2 1) k := by
              rw [toBilin_single_of_lt q hlt k, ← hp]; ring
          _ = _ := by rw [← hassoc]
      rw [hvec]; have hm1 : Pi.single p.1.1 (1 : ZMod 2) ∈ coordSubspace n h :=
        Submodule.subset_span ⟨p.1.1, hp1, rfl⟩
      have hm2 : Pi.single p.1.2 (1 : ZMod 2) ∈ coordSubspace n h :=
        Submodule.subset_span ⟨p.1.2, hp2, rfl⟩
      exact K.add_mem (K.add_mem (hle (mem_quadImageSpan (Submodule.add_mem _ hm1 hm2)))
        (hle (mem_quadImageSpan hm1))) (hle (mem_quadImageSpan hm2))
  · intro hall; refine Submodule.span_le.mpr ?_; rintro _ ⟨x, hx, rfl⟩
    have hx_supp : ∀ i : Fin n, ¬ i.val < h → x i = 0 := by
      have hle_supp : coordSubspace n h ≤
          { carrier := {v : Fin n → ZMod 2 | ∀ i : Fin n, ¬ i.val < h → v i = 0}
            add_mem' := fun ha hb i hi ↦ by simp [ha i hi, hb i hi]
            zero_mem' := fun _ _ ↦ rfl
            smul_mem' := fun c {a} ha i hi ↦ by simp [ha i hi] } := by
        rw [coordSubspace, Submodule.span_le]
        rintro _ ⟨j, hj, rfl⟩ i hi; simp [show i ≠ j from fun h ↦ hi (h ▸ hj)]
      exact hle_supp hx
    have hvec : q.toQuad x =
        ∑ p : UpperTriPair n, (x p.1.1 * x p.1.2) • (fun k : Fin m ↦ q k p) := by
      ext k; simp [QuadParamTwo.toQuad_apply, mul_comm]
    rw [hvec]; refine Submodule.sum_mem K fun p _ ↦ ?_
    by_cases hp : p.1.1.val < h ∧ p.1.2.val < h
    · exact K.smul_mem _ (hall p hp.1 hp.2)
    · have h0 : x p.1.1 * x p.1.2 = 0 := by
        by_cases h1 : p.1.1.val < h
        · rw [hx_supp p.1.2 (fun h2 ↦ hp ⟨h1, h2⟩), mul_zero]
        · rw [hx_supp p.1.1 h1, zero_mul]
      rw [h0, zero_smul]; exact K.zero_mem

/-- Subspace image containment probability for a uniformly random quadratic map over $\mathbb{F}_2$:
$\Pr(F_q(H) \le K) = 2^{-\frac{h(h+1)}{2}(m - k)}$ when $\dim H = h$ and $\dim K = k$. -/
theorem probReal_quadImageSpan_le (n m : ℕ)
    (H : Submodule (ZMod 2) (Fin n → ZMod 2)) {h : ℕ} (hH : Module.finrank (ZMod 2) H = h)
    (K : Submodule (ZMod 2) (Fin m → ZMod 2)) {k : ℕ} (hK : Module.finrank (ZMod 2) K = k) :
    (uniformQuadTwoMeasure n m).real {q | quadImageSpan (ZMod 2) q.toQuad H ≤ K} =
      ((2 : ℝ) ^ (h * (h + 1) / 2 * (m - k)))⁻¹ := by
  classical
  have hhn : h ≤ n := by
    have hle := Submodule.finrank_le H; rw [hH, Module.finrank_fin_fun] at hle; exact hle
  have hkm : k ≤ m := by
    have hle := Submodule.finrank_le K; rw [hK, Module.finrank_fin_fun] at hle; exact hle
  obtain ⟨e, heH⟩ := exists_linearEquiv_coordSubspace H hH
  have hreal_eq : ∀ s : Set (QuadParamTwo n m),
      (uniformQuadTwoMeasure n m).real s =
        (Fintype.card {q : QuadParamTwo n m // q ∈ s} : ℝ) /
          (Fintype.card (QuadParamTwo n m) : ℝ) := fun s ↦ by
    simp [uniformQuadTwoMeasure, Measure.real, Measure.uniformOfFinset_apply,
      ENNReal.toReal_div, Fintype.card_subtype]
  have hset_equiv :
      {q : QuadParamTwo n m // quadImageSpan (ZMod 2) q.toQuad H ≤ K} ≃
        {q : QuadParamTwo n m // quadImageSpan (ZMod 2) q.toQuad (coordSubspace n h) ≤ K} :=
    Equiv.subtypeEquiv (pullbackQuadEquiv e) fun q ↦ by
      have himg : quadImageSpan (ZMod 2) (pullbackQuadEquiv e q).toQuad (coordSubspace n h) =
          quadImageSpan (ZMod 2) q.toQuad H := by
        refine congrArg (Submodule.span (ZMod 2)) ?_
        rw [← heH, Submodule.map_coe, ← Set.image_comp]
        congr 1; ext x k; exact congrFun (pullbackQuad_toQuad e q x) k
      rw [himg]
  let PSub := {p : UpperTriPair n // p.1.1.val < h ∧ p.1.2.val < h}
  let PComp := {p : UpperTriPair n // ¬ (p.1.1.val < h ∧ p.1.2.val < h)}
  have hsub_equiv : PSub ≃ UpperTriPair h :=
    { toFun := fun p ↦ ⟨⟨⟨p.1.1.1.val, p.2.1⟩, ⟨p.1.1.2.val, p.2.2⟩⟩, p.1.2⟩
      invFun := fun q ↦ ⟨⟨⟨⟨q.1.1.val, lt_of_lt_of_le q.1.1.isLt hhn⟩,
        ⟨q.1.2.val, lt_of_lt_of_le q.1.2.isLt hhn⟩⟩, q.2⟩, ⟨q.1.1.isLt, q.1.2.isLt⟩⟩
      left_inv := fun _ ↦ by ext <;> rfl
      right_inv := fun _ ↦ by ext <;> rfl }
  have hcard_PSub : Fintype.card PSub = h * (h + 1) / 2 :=
    (Fintype.card_congr hsub_equiv).trans (card_upperTriPair h)
  have hcard_split : Fintype.card (UpperTriPair n) = Fintype.card PSub + Fintype.card PComp := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl (fun p : UpperTriPair n ↦
      p.1.1.val < h ∧ p.1.2.val < h)).symm
  let splitEquiv :
      {q : QuadParamTwo n m // quadImageSpan (ZMod 2) q.toQuad (coordSubspace n h) ≤ K} ≃
        (PSub → ↥K) × (PComp → Fin m → ZMod 2) :=
    { toFun := fun q ↦
        (fun p ↦ ⟨fun k ↦ q.1 k p.1,
          (quadImageSpan_coordSubspace_le_iff q.1 K).mp q.2 p.1 p.2.1 p.2.2⟩,
         fun p k ↦ q.1 k p.1)
      invFun := fun fg ↦
        ⟨fun k p ↦ if hp : p.1.1.val < h ∧ p.1.2.val < h then (fg.1 ⟨p, hp⟩).1 k
          else fg.2 ⟨p, hp⟩ k,
         (quadImageSpan_coordSubspace_le_iff _ K).mpr fun p hp1 hp2 ↦ by
           have heq : (fun k : Fin m ↦ if hp : p.1.1.val < h ∧ p.1.2.val < h then
               (fg.1 ⟨p, hp⟩).1 k else fg.2 ⟨p, hp⟩ k) = (fg.1 ⟨p, ⟨hp1, hp2⟩⟩).1 := by
             ext k; split_ifs with h'
             · rfl
             · exact absurd ⟨hp1, hp2⟩ h'
           rw [heq]; exact (fg.1 ⟨p, ⟨hp1, hp2⟩⟩).2⟩
      left_inv := fun q ↦ by ext k p; dsimp only; split_ifs <;> rfl
      right_inv := fun fg ↦ by
        ext p k
        · dsimp only; split_ifs with h'
          · rfl
          · exact absurd p.2 h'
        · dsimp only; split_ifs with h'
          · exact absurd h' p.2
          · rfl }
  have hcard_K : Fintype.card ↥K = 2 ^ k := by
    have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := K); rwa [ZMod.card, hK] at hc
  rw [hreal_eq]
  change (Fintype.card {q : QuadParamTwo n m // quadImageSpan (ZMod 2) q.toQuad H ≤ K} : ℝ) /
    (Fintype.card (QuadParamTwo n m) : ℝ) = _
  rw [Fintype.card_congr hset_equiv, Fintype.card_congr splitEquiv, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
    ZMod.card, Fintype.card_fin, hcard_K, hcard_split, hcard_PSub]
  push_cast
  have htot : ((2 : ℝ) ^ (h * (h + 1) / 2 + Fintype.card PComp)) ^ m =
      ((2 : ℝ) ^ m) ^ (h * (h + 1) / 2) * ((2 : ℝ) ^ m) ^ Fintype.card PComp := by
    rw [← pow_mul, mul_comm _ m, pow_mul, pow_add]
  have hcomp_ne : ((2 : ℝ) ^ m) ^ Fintype.card PComp ≠ 0 := by positivity
  rw [htot, mul_div_mul_right _ _ hcomp_ne]
  have hm_pow : (2 : ℝ) ^ m = (2 : ℝ) ^ k * (2 : ℝ) ^ (m - k) := by
    rw [← pow_add, show k + (m - k) = m by omega]
  have hnum_ne : ((2 : ℝ) ^ k) ^ (h * (h + 1) / 2) ≠ 0 := by positivity
  rw [hm_pow, mul_pow, div_mul_cancel_left₀ hnum_ne, ← pow_mul, mul_comm (m - k)]

end SubspaceImageProb

/-! ### 3. Proposition 4.5 Union Bound and Asymptotic Limit -/

section Proposition44Tail

/-- A proper subspace $H < \mathbb{F}_2^n$ is *bad* for $F$ if
$\dim(\mathbb{F}_2^{n-2}/F(H)) \ge \dim(\mathbb{F}_2^n/H)$. -/
def IsBadQuadSubspace {n : ℕ}
    (F : (Fin n → ZMod 2) → (Fin (n - 2) → ZMod 2))
    (H : Submodule (ZMod 2) (Fin n → ZMod 2)) : Prop :=
  H < ⊤ ∧
    Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ H) ≤
      Module.finrank (ZMod 2) ((Fin (n - 2) → ZMod 2) ⧸ quadImageSpan (ZMod 2) F H)

/-- Definitional unfolding of `IsBadQuadSubspace`. -/
theorem isBadQuadSubspace_def {n : ℕ}
    (F : (Fin n → ZMod 2) → (Fin (n - 2) → ZMod 2))
    (H : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    IsBadQuadSubspace F H ↔ H < ⊤ ∧
      Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ H) ≤
        Module.finrank (ZMod 2) ((Fin (n - 2) → ZMod 2) ⧸ quadImageSpan (ZMod 2) F H) :=
  Iff.rfl

/-- Dimension characterization: `IsBadQuadSubspace F H ↔ H < ⊤ ∧ dim F(H) + 2 ≤ dim H`
for $n \ge 2$. -/
theorem isBadQuadSubspace_iff {n : ℕ} (hn : 2 ≤ n)
    (F : (Fin n → ZMod 2) → (Fin (n - 2) → ZMod 2))
    (H : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    IsBadQuadSubspace F H ↔ H < ⊤ ∧
      Module.finrank (ZMod 2) (quadImageSpan (ZMod 2) F H) + 2 ≤ Module.finrank (ZMod 2) H := by
  rw [isBadQuadSubspace_def]; refine and_congr_right fun _ ↦ ?_
  have h1 := Submodule.finrank_quotient_add_finrank H
  have h2 := Submodule.finrank_quotient_add_finrank (quadImageSpan (ZMod 2) F H)
  rw [Module.finrank_fin_fun] at h1 h2; omega
private lemma quadMeasure_biUnion_finset_le {ι : Type*} (n m : ℕ) (s : Finset ι)
    (f : ι → Set (QuadParamTwo n m)) :
    (uniformQuadTwoMeasure n m).real (⋃ i ∈ s, f i) ≤
      ∑ i ∈ s, (uniformQuadTwoMeasure n m).real (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (measureReal_union_le _ _).trans (add_le_add_right ih _)
private noncomputable def dimSubspaceTwoFinset (n h : ℕ) :
    Finset (Submodule (ZMod 2) (Fin n → ZMod 2)) := by
  classical
  exact Finset.univ.filter (fun H : Submodule (ZMod 2) (Fin n → ZMod 2) ↦
    Module.finrank (ZMod 2) H = h)
private lemma mem_dimSubspaceTwoFinset {n h : ℕ} {H : Submodule (ZMod 2) (Fin n → ZMod 2)} :
    H ∈ dimSubspaceTwoFinset n h ↔ Module.finrank (ZMod 2) H = h := by
  classical
  simp [dimSubspaceTwoFinset]
private lemma card_dimSubspaceTwoFinset_real (n h : ℕ) :
    ((dimSubspaceTwoFinset n h).card : ℝ) = qBinom (2 : ℝ) n h := by
  classical
  have hc : (dimSubspaceTwoFinset n h).card = qBinom 2 n h := by
    dsimp only [dimSubspaceTwoFinset]; rw [Finset.filter_congr_decidable]
    have h0 := Submodule.card_finrank_eq (F := ZMod 2) (V := Fin n → ZMod 2) h
    rwa [ZMod.card, Module.finrank_fin_fun] at h0
  rw [hc]; simpa using (Nat.castRingHom ℝ).map_qBinom 2 n h
private lemma qBinom_two_two_lt_four_mul_pow {n : ℕ} (hn : 4 ≤ n) :
    qBinom (2 : ℝ) n 2 < 4 * (2 : ℝ) ^ (2 * (n - 2)) := by
  rw [qBinom_eq_pow_mul_prod_div_prod (by norm_num : (1 : ℝ) < 2) (by omega : 2 ≤ n)]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.sub_zero,
    zero_add, one_add_one_eq_two, pow_one]
  have h1 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
  have h2 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (n - 1) := by positivity
  have h1_lt : (2 : ℝ)⁻¹ ^ n < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have h2_lt : (2 : ℝ)⁻¹ ^ (n - 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hnum_lt : (1 - (2 : ℝ)⁻¹ ^ n) * (1 - (2 : ℝ)⁻¹ ^ (n - 1)) < 1 := by nlinarith
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * (n - 2)) := by positivity
  have hden : (1 - (2 : ℝ)⁻¹) * (1 - (2 : ℝ)⁻¹ ^ 2) = 3 / 8 := by norm_num
  rw [hden]; nlinarith

/-- Proposition 4.5 union bound for $n \ge 4$:
$\Pr(\exists H < \mathbb{F}_2^n,\, H\text{ bad for }F_q) <
16 \cdot 2^{-(n-2)} + 16(n-3)2^{-2(n-3)}$. -/
theorem probReal_exists_badQuadSubspace_lt {n : ℕ} (hn : 4 ≤ n) :
    (uniformQuadTwoMeasure n (n - 2)).real
        {q : QuadParamTwo n (n - 2) | ∃ H < ⊤, IsBadQuadSubspace q.toQuad H} <
      16 * ((2 : ℝ) ^ (n - 2))⁻¹ +
        16 * ((n - 3 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * (n - 3)))⁻¹ := by
  let S_H (h : ℕ) := dimSubspaceTwoFinset n h
  let S_K (h : ℕ) := dimSubspaceTwoFinset (n - 2) (h - 2)
  have hsub : {q : QuadParamTwo n (n - 2) | ∃ H < ⊤, IsBadQuadSubspace q.toQuad H} ⊆
      ⋃ h ∈ Finset.Icc 2 (n - 1), ⋃ H ∈ S_H h, ⋃ K ∈ S_K h,
        {q | quadImageSpan (ZMod 2) q.toQuad H ≤ K} := by
    intro q ⟨H, hHlt, hbad⟩
    have hdim := ((isBadQuadSubspace_iff (by omega) q.toQuad H).mp hbad).2
    have hH_lt_n : Module.finrank (ZMod 2) H < n := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_lt hHlt.ne
    let U := quadImageSpan (ZMod 2) q.toQuad H
    have htop_dim : Module.finrank (ZMod 2) (Fin (n - 2) → ZMod 2) = n - 2 :=
      Module.finrank_fin_fun _
    let d := (Module.finrank (ZMod 2) H - 2) - Module.finrank (ZMod 2) U
    have hd_le :
        d ≤ Module.finrank (ZMod 2) (Fin (n - 2) → ZMod 2) - Module.finrank (ZMod 2) U := by
      dsimp only [d]; rw [htop_dim]; omega
    obtain ⟨K, hdimK, hinfK⟩ := Submodule.exists_finrank_eq_add_and_inf_eq U U le_rfl hd_le
    rw [Set.mem_iUnion₂]
    refine ⟨Module.finrank (ZMod 2) H, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [Set.mem_iUnion₂]; refine ⟨H, mem_dimSubspaceTwoFinset.mpr rfl, ?_⟩
    rw [Set.mem_iUnion₂]; refine ⟨K, mem_dimSubspaceTwoFinset.mpr ?_, inf_eq_right.mp hinfK⟩
    dsimp only [d, U] at hdimK; omega
  have hterm_le : ∀ h ∈ Finset.Icc 2 (n - 1),
      (uniformQuadTwoMeasure n (n - 2)).real
          (⋃ H ∈ S_H h, ⋃ K ∈ S_K h, {q | quadImageSpan (ZMod 2) q.toQuad H ≤ K}) ≤
        qBinom (2 : ℝ) n h * qBinom (2 : ℝ) (n - 2) (h - 2) *
          ((2 : ℝ) ^ (h * (h + 1) / 2 * (n - h)))⁻¹ := by
    intro h hh; rw [Finset.mem_Icc] at hh
    have hH_prob : ∀ H ∈ S_H h,
        (uniformQuadTwoMeasure n (n - 2)).real
            (⋃ K ∈ S_K h, {q | quadImageSpan (ZMod 2) q.toQuad H ≤ K}) ≤
          qBinom (2 : ℝ) (n - 2) (h - 2) * ((2 : ℝ) ^ (h * (h + 1) / 2 * (n - h)))⁻¹ := by
      intro H hH; rw [mem_dimSubspaceTwoFinset] at hH
      have hK_prob : ∀ K ∈ S_K h,
          (uniformQuadTwoMeasure n (n - 2)).real
              {q | quadImageSpan (ZMod 2) q.toQuad H ≤ K} =
            ((2 : ℝ) ^ (h * (h + 1) / 2 * (n - h)))⁻¹ := by
        intro K hK; rw [mem_dimSubspaceTwoFinset] at hK
        rw [probReal_quadImageSpan_le n (n - 2) H hH K hK,
          show (n - 2) - (h - 2) = n - h by omega]
      calc (uniformQuadTwoMeasure n (n - 2)).real
              (⋃ K ∈ S_K h, {q | quadImageSpan (ZMod 2) q.toQuad H ≤ K})
          ≤ ∑ K ∈ S_K h, (uniformQuadTwoMeasure n (n - 2)).real
              {q | quadImageSpan (ZMod 2) q.toQuad H ≤ K} :=
            quadMeasure_biUnion_finset_le n (n - 2) (S_K h) _
        _ = qBinom (2 : ℝ) (n - 2) (h - 2) * ((2 : ℝ) ^ (h * (h + 1) / 2 * (n - h)))⁻¹ := by
            rw [Finset.sum_congr rfl hK_prob, Finset.sum_const, nsmul_eq_mul,
              card_dimSubspaceTwoFinset_real]
    calc (uniformQuadTwoMeasure n (n - 2)).real
            (⋃ H ∈ S_H h, ⋃ K ∈ S_K h, {q | quadImageSpan (ZMod 2) q.toQuad H ≤ K})
        ≤ ∑ H ∈ S_H h, (uniformQuadTwoMeasure n (n - 2)).real
            (⋃ K ∈ S_K h, {q | quadImageSpan (ZMod 2) q.toQuad H ≤ K}) :=
          quadMeasure_biUnion_finset_le n (n - 2) (S_H h) _
      _ ≤ ∑ _H ∈ S_H h,
            qBinom (2 : ℝ) (n - 2) (h - 2) * ((2 : ℝ) ^ (h * (h + 1) / 2 * (n - h)))⁻¹ :=
          Finset.sum_le_sum hH_prob
      _ = qBinom (2 : ℝ) n h * qBinom (2 : ℝ) (n - 2) (h - 2) *
            ((2 : ℝ) ^ (h * (h + 1) / 2 * (n - h)))⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul, card_dimSubspaceTwoFinset_real, mul_assoc]
  have hqb_le : ∀ h ∈ Finset.Icc 2 (n - 1),
      qBinom (2 : ℝ) n h * qBinom (2 : ℝ) (n - 2) (h - 2) *
          ((2 : ℝ) ^ (h * (h + 1) / 2 * (n - h)))⁻¹ ≤
        16 * ((2 : ℝ) ^ (h * (n - h)) * (2 : ℝ) ^ ((h - 2) * (n - h)) *
          ((2 : ℝ) ^ (h * (h + 1) / 2 * (n - h)))⁻¹) := by
    intro h hh; rw [Finset.mem_Icc] at hh
    have hqb1 := qBinom_le_four_mul_pow (by decide : 2 ≤ 2) n h
    have hqb2 : qBinom (2 : ℝ) (n - 2) (h - 2) ≤ 4 * (2 : ℝ) ^ ((h - 2) * (n - h)) := by
      simpa [show (n - 2) - (h - 2) = n - h by omega] using
        qBinom_le_four_mul_pow (by decide : 2 ≤ 2) (n - 2) (h - 2)
    calc qBinom (2 : ℝ) n h * qBinom (2 : ℝ) (n - 2) (h - 2) *
            ((2 : ℝ) ^ (h * (h + 1) / 2 * (n - h)))⁻¹
        ≤ (4 * (2 : ℝ) ^ (h * (n - h))) * (4 * (2 : ℝ) ^ ((h - 2) * (n - h))) *
            ((2 : ℝ) ^ (h * (h + 1) / 2 * (n - h)))⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul hqb1 hqb2
            (qBinom_nonneg (by norm_num) (n - 2) (h - 2)) (by positivity)) (by positivity)
      _ = 16 * ((2 : ℝ) ^ (h * (n - h)) * (2 : ℝ) ^ ((h - 2) * (n - h)) *
            ((2 : ℝ) ^ (h * (h + 1) / 2 * (n - h)))⁻¹) := by ring
  have hqb_lt2 :
      qBinom (2 : ℝ) n 2 * qBinom (2 : ℝ) (n - 2) (2 - 2) *
          ((2 : ℝ) ^ (2 * (2 + 1) / 2 * (n - 2)))⁻¹ <
        16 * ((2 : ℝ) ^ (2 * (n - 2)) * (2 : ℝ) ^ ((2 - 2) * (n - 2)) *
          ((2 : ℝ) ^ (2 * (2 + 1) / 2 * (n - 2)))⁻¹) := by
    have hqb1 := qBinom_two_two_lt_four_mul_pow hn
    have hqb2 : qBinom (2 : ℝ) (n - 2) 0 = 1 := qBinom_zero_right (2 : ℝ) (n - 2)
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ (2 * (2 + 1) / 2 * (n - 2)))⁻¹ := by positivity
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * (n - 2)) := by positivity
    simp only [Nat.sub_self, hqb2, mul_one, zero_mul, pow_zero]; nlinarith [mul_pos hpow_pos hpos]
  have h2mem : (2 : ℕ) ∈ Finset.Icc 2 (n - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  calc (uniformQuadTwoMeasure n (n - 2)).real
          {q : QuadParamTwo n (n - 2) | ∃ H < ⊤, IsBadQuadSubspace q.toQuad H}
      ≤ (uniformQuadTwoMeasure n (n - 2)).real
          (⋃ h ∈ Finset.Icc 2 (n - 1), ⋃ H ∈ S_H h, ⋃ K ∈ S_K h,
            {q | quadImageSpan (ZMod 2) q.toQuad H ≤ K}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ h ∈ Finset.Icc 2 (n - 1),
          (uniformQuadTwoMeasure n (n - 2)).real
            (⋃ H ∈ S_H h, ⋃ K ∈ S_K h, {q | quadImageSpan (ZMod 2) q.toQuad H ≤ K}) :=
        quadMeasure_biUnion_finset_le n (n - 2) (Finset.Icc 2 (n - 1)) _
    _ < ∑ h ∈ Finset.Icc 2 (n - 1),
          16 * ((2 : ℝ) ^ (h * (n - h)) * (2 : ℝ) ^ ((h - 2) * (n - h)) *
            ((2 : ℝ) ^ (h * (h + 1) / 2 * (n - h)))⁻¹) :=
        Finset.sum_lt_sum (fun h hh ↦ (hterm_le h hh).trans (hqb_le h hh))
          ⟨2, h2mem, (hterm_le 2 h2mem).trans_lt hqb_lt2⟩
    _ ≤ 16 * ((2 : ℝ) ^ (n - 2))⁻¹ + 16 * ((n - 3 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * (n - 3)))⁻¹ :=
        sum_prop44_bound_le hn

/-- For $n \ge 7$, a random quadratic map $\mathbb{F}_2^n \to \mathbb{F}_2^{n-2}$ has a bad
subspace with probability $< 1$. -/
theorem probReal_exists_badQuadSubspace_lt_one {n : ℕ} (hn : 7 ≤ n) :
    (uniformQuadTwoMeasure n (n - 2)).real
        {q : QuadParamTwo n (n - 2) | ∃ H < ⊤, IsBadQuadSubspace q.toQuad H} < 1 :=
  lt_trans (probReal_exists_badQuadSubspace_lt (by omega : 4 ≤ n)) (prop44_bound_lt_one hn)
private lemma probReal_no_badQuadSubspace_eq_one_sub (n : ℕ) :
    (uniformQuadTwoMeasure n (n - 2)).real
        {q : QuadParamTwo n (n - 2) | ∀ H < ⊤, ¬ IsBadQuadSubspace q.toQuad H} =
      1 - (uniformQuadTwoMeasure n (n - 2)).real
        {q : QuadParamTwo n (n - 2) | ∃ H < ⊤, IsBadQuadSubspace q.toQuad H} := by
  have hcompl :
      {q : QuadParamTwo n (n - 2) | ∃ H < ⊤, IsBadQuadSubspace q.toQuad H}ᶜ =
        {q : QuadParamTwo n (n - 2) | ∀ H < ⊤, ¬ IsBadQuadSubspace q.toQuad H} := by ext q; simp
  have hadd := measureReal_add_measureReal_compl
    (μ := uniformQuadTwoMeasure n (n - 2))
    (s := {q : QuadParamTwo n (n - 2) | ∃ H < ⊤, IsBadQuadSubspace q.toQuad H}) trivial
  rw [probReal_univ, hcompl] at hadd; linarith

/-- Proposition 4.5 asymptotic limit: $\Pr(\forall H < \mathbb{F}_2^n,\, H\text{ not bad}) \to 1$
as $n \to \infty$. -/
theorem tendsto_probReal_no_badQuadSubspace_atTop :
    Tendsto (fun n : ℕ ↦
        (uniformQuadTwoMeasure n (n - 2)).real
          {q : QuadParamTwo n (n - 2) | ∀ H < ⊤, ¬ IsBadQuadSubspace q.toQuad H})
      atTop (𝓝 1) := by
  have hex : Tendsto (fun n : ℕ ↦
      (uniformQuadTwoMeasure n (n - 2)).real
        {q : QuadParamTwo n (n - 2) | ∃ H < ⊤, IsBadQuadSubspace q.toQuad H})
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_prop44_bound_atTop_n (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 4] with n hn
    exact (probReal_exists_badQuadSubspace_lt hn).le
  simp_rw [probReal_no_badQuadSubspace_eq_one_sub]
  simpa using tendsto_const_nhds.sub hex

end Proposition44Tail

/-! ### 4. Small-Dimension Witnesses ($n = 2, 3, 4, 5, 6$) and Main Proposition 4.5 Theorems -/

section SmallCasesAndMain

/-- For $n = 2$, no proper subspace $H < \mathbb{F}_2^2$ is bad, so the avoidance probability
equals $1$. -/
theorem probReal_no_badQuadSubspace_two :
    (uniformQuadTwoMeasure 2 (2 - 2)).real
        {q : QuadParamTwo 2 (2 - 2) | ∀ H < ⊤, ¬ IsBadQuadSubspace q.toQuad H} = 1 := by
  have huniv :
      {q : QuadParamTwo 2 (2 - 2) | ∀ H < ⊤, ¬ IsBadQuadSubspace q.toQuad H} = Set.univ := by
    ext q; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; intro H hHlt hbad
    have hdim := ((isBadQuadSubspace_iff (le_refl 2) q.toQuad H).mp hbad).2
    have hle : Module.finrank (ZMod 2) H ≤ 2 := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le H
    exact hHlt.ne (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega))
  rw [huniv, probReal_univ]
private def natToVec {n : ℕ} (x : ℕ) : Fin n → ZMod 2 := fun i ↦ if x.testBit i.val then 1 else 0
private def vecToNat {n : ℕ} (v : Fin n → ZMod 2) : ℕ :=
  ∑ i : Fin n, if v i = 1 then 2 ^ i.val else 0
private lemma vecToNat_lt {n : ℕ} (v : Fin n → ZMod 2) : vecToNat v < 2 ^ n := by
  induction n with
  | zero => simp [vecToNat]
  | succ n ih =>
    rw [vecToNat, Fin.sum_univ_castSucc]
    change vecToNat (Fin.init v) + (if v (Fin.last n) = 1 then 2 ^ (Fin.last n).val else 0) <
      2 ^ (n + 1)
    have hlt := ih (Fin.init v); simp only [Fin.val_last]; rw [pow_succ']; split_ifs <;> omega
private lemma testBit_two_pow_sum_lt {n : ℕ} (v : Fin n → ZMod 2) (j : Fin n) :
    (vecToNat v).testBit j.val = decide (v j = 1) := by
  have h01 : ¬ ((0 : ZMod 2) = 1) := by decide
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    rw [vecToNat, Fin.sum_univ_castSucc]; change (vecToNat (Fin.init v) +
      (if v (Fin.last n) = 1 then 2 ^ (Fin.last n).val else 0)).testBit j.val = decide (v j = 1)
    have hlt : vecToNat (Fin.init v) < 2 ^ n := vecToNat_lt (Fin.init v)
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [Fin.val_last]; rcases zmod2_cases (v (Fin.last n)) with h0 | h1
      · rw [h0, ite_eq_right_iff.mpr fun h ↦ absurd h h01, add_zero,
          Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]; rfl
      · simp only [h1, ↓reduceIte, decide_true, Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hdiv : (vecToNat (Fin.init v) + 2 ^ n) / 2 ^ n = 1 := by
          rw [Nat.add_div_right _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hlt]
        simp [hdiv]
    · simp only [Fin.val_castSucc, Fin.val_last]; rcases zmod2_cases (v (Fin.last n)) with h0 | h1
      · rw [h0, ite_eq_right_iff.mpr fun h ↦ absurd h h01, add_zero]; exact ih (Fin.init v) i
      · simp only [h1, ↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hsplit : 2 ^ n = 2 ^ i.val * (2 * 2 ^ (n - i.val - 1)) := by
          rw [← pow_succ', ← pow_add, show i.val + (n - i.val - 1 + 1) = n by omega]
        rw [hsplit, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i.val),
          Nat.and_comm 1, Nat.and_one_is_mod, Nat.add_mul_mod_self_left]
        have hih := ih (Fin.init v) i
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod,
          Fin.init] at hih
        exact hih
private lemma natToVec_vecToNat {n : ℕ} (v : Fin n → ZMod 2) : natToVec (vecToNat v) = v := by
  ext j; simp only [natToVec, testBit_two_pow_sum_lt]
  rcases zmod2_cases (v j) with h0 | h1
  · simp [h0]
  · simp [h1]
private lemma vecToNat_natToVec {n x : ℕ} (hx : x < 2 ^ n) :
    vecToNat (natToVec x : Fin n → ZMod 2) = x := by
  induction n generalizing x with
  | zero => simp at hx; simp [hx, vecToNat]
  | succ n ih =>
    rw [vecToNat, Fin.sum_univ_castSucc]
    have hinit : ∑ i : Fin n, (if (natToVec x : Fin (n + 1) → ZMod 2) i.castSucc = 1 then
        2 ^ i.castSucc.val else 0) = vecToNat (natToVec (x % 2 ^ n) : Fin n → ZMod 2) :=
      Finset.sum_congr rfl fun i _ ↦ by simp [natToVec, Nat.testBit_mod_two_pow, i.isLt]
    have h2pos : 0 < 2 ^ n := Nat.two_pow_pos n; rw [hinit, ih (Nat.mod_lt x h2pos)]
    have hdiv_lt : x / 2 ^ n < 2 := by rw [Nat.div_lt_iff_lt_mul h2pos]; simpa [pow_succ'] using hx
    have hbit : ((natToVec x : Fin (n + 1) → ZMod 2) (Fin.last n) = 1) ↔ x / 2 ^ n = 1 := by
      simp only [natToVec, Fin.val_last, Nat.testBit, Nat.shiftRight_eq_div_pow]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ hdiv_lt) with hd | hd <;>
        simp [hd]
    have hdm := Nat.mod_add_div x (2 ^ n)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ hdiv_lt) with hd0 | hd1
    · rw [ite_eq_right_iff.mpr fun hb ↦ by have := hbit.mp hb; omega, add_zero]
      calc x % 2 ^ n = x % 2 ^ n + 2 ^ n * (x / 2 ^ n) := by rw [hd0, mul_zero, add_zero]
        _ = x := hdm
    · rw [ite_eq_left_iff.mpr fun hnb ↦ absurd (hbit.mpr hd1) hnb, Fin.val_last]
      calc x % 2 ^ n + 2 ^ n = x % 2 ^ n + 2 ^ n * (x / 2 ^ n) := by rw [hd1, mul_one]
        _ = x := hdm
private lemma natToVec_xor {n x y : ℕ} :
    (natToVec (x ^^^ y) : Fin n → ZMod 2) = natToVec x + natToVec y := by
  ext i; simp only [natToVec, Pi.add_apply, Nat.testBit_xor]
  cases x.testBit i.val <;> cases y.testBit i.val <;> decide
private lemma vecToNat_add {n : ℕ} (u v : Fin n → ZMod 2) :
    vecToNat (u + v) = vecToNat u ^^^ vecToNat v := by
  have hxor := Nat.xor_lt_two_pow (vecToNat_lt u) (vecToNat_lt v)
  rw [← vecToNat_natToVec hxor, natToVec_xor, natToVec_vecToNat, natToVec_vecToNat]
private lemma vecToNat_eq_zero_iff {n : ℕ} (v : Fin n → ZMod 2) : vecToNat v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; simp [vecToNat, show (0 : ZMod 2) ≠ 1 from by decide]⟩
  rw [← natToVec_vecToNat v, h]; ext i; simp [natToVec]
private def bitDotAux : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, acc => acc % 2 == 1
  | k + 1, a, x, acc => bitDotAux k (a >>> 1) (x >>> 1) (acc + ((a &&& x) &&& 1))
private def bitDot (n a x : ℕ) : Bool := bitDotAux n a x 0
private lemma bitDotAux_eq (k a x acc : ℕ) :
    bitDotAux k a x acc =
      ((acc + ∑ i : Fin k, ((a >>> i.val) &&& (x >>> i.val) &&& 1)) % 2 == 1) := by
  induction k generalizing a x acc with
  | zero => simp [bitDotAux]
  | succ k ih =>
    rw [bitDotAux, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.shiftRight_zero, Fin.val_succ, ← Nat.shiftRight_add,
      Nat.add_comm 1]; congr 2; ring
private lemma linearForm_eq_zero_iff_bitDot {n : ℕ}
    (f : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) (v : Fin n → ZMod 2) :
    f v = 0 ↔ bitDot n (vecToNat (fun i ↦ f (Pi.single i 1))) (vecToNat v) = false := by
  let a := vecToNat (fun i ↦ f (Pi.single i 1)); let x := vecToNat v
  have hfv : f v = ∑ i : Fin n, v i * f (Pi.single i 1) := by
    conv_lhs => rw [eq_sum_single_zmod2 v]; simp [map_sum, map_smul, smul_eq_mul]
  have hbit_cast : ∀ (m : ℕ) (r : ZMod 2) (i : Fin n),
      ((m >>> i.val) &&& 1 == 1) = decide (r = 1) →
      (r : ZMod 2) = (((m >>> i.val) &&& 1 : ℕ) : ZMod 2) := by
    intro m r i hmr; have hle : (m >>> i.val) &&& 1 ≤ 1 := Nat.and_le_right
    rcases zmod2_cases r with rfl | rfl
    · rw [show decide ((0 : ZMod 2) = 1) = false by decide, beq_eq_false_iff_ne] at hmr
      rw [show (m >>> i.val) &&& 1 = 0 by omega, Nat.cast_zero]
    · simp only [decide_true, beq_iff_eq] at hmr; rw [hmr, Nat.cast_one]
  have hterm : ∀ i : Fin n,
      (v i * f (Pi.single i 1) : ZMod 2) =
        (((a >>> i.val) &&& (x >>> i.val) &&& 1 : ℕ) : ZMod 2) := by
    intro i; have ha := hbit_cast a (f (Pi.single i 1)) i (by
      simpa [a, Nat.testBit] using testBit_two_pow_sum_lt (fun j ↦ f (Pi.single j 1)) i)
    have hx := hbit_cast x (v i) i (by simpa [x, Nat.testBit] using testBit_two_pow_sum_lt v i)
    rw [hx, ha, ← Nat.cast_mul]; congr 1
    have hand_eq : ∀ u w : ℕ, u ≤ 1 → w ≤ 1 → u &&& w = w * u := by
      intro u w hu hw
      rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;>
        rcases (by omega : w = 0 ∨ w = 1) with rfl | rfl <;> decide
    have hbits : ((a >>> i.val) &&& (x >>> i.val) &&& 1) =
        ((a >>> i.val) &&& 1) &&& ((x >>> i.val) &&& 1) := by
      apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_and]
      cases (a >>> i.val).testBit k <;> cases (x >>> i.val).testBit k <;>
        cases (1 : ℕ).testBit k <;> rfl
    rw [hbits, hand_eq _ _ Nat.and_le_right Nat.and_le_right]
  have hsum_cast : f v =
      (((∑ i : Fin n, ((a >>> i.val) &&& (x >>> i.val) &&& 1) : ℕ)) : ZMod 2) := by
    rw [hfv, Nat.cast_sum]; exact Finset.sum_congr rfl fun i _ ↦ hterm i
  rw [hsum_cast, bitDot, bitDotAux_eq, zero_add, ZMod.natCast_eq_zero_iff,
    Nat.dvd_iff_mod_eq_zero, beq_eq_false_iff_ne]
  have hmod2 : (∑ i : Fin n, ((a >>> i.val) &&& (x >>> i.val) &&& 1)) % 2 < 2 :=
    Nat.mod_lt _ (by decide)
  dsimp only [a, x] at hmod2 ⊢; omega
private def quadNatEval {n m : ℕ} (q : QuadParamTwo n m) (x : ℕ) : ℕ :=
  vecToNat (q.toQuad (natToVec x))
private def quadNatTable (n : ℕ) (q : QuadParamTwo n (n - 2)) : List ℕ :=
  (List.range (2 ^ n)).map (quadNatEval q)
private lemma quadNatTable_getD {n : ℕ} (q : QuadParamTwo n (n - 2)) {x : ℕ} (hx : x < 2 ^ n) :
    (quadNatTable n q).getD x 0 = quadNatEval q x := by simp [quadNatTable, hx]
private def badDim2Bool (n : ℕ) (tbl : List ℕ) : Bool :=
  (List.range' 1 (2 ^ n - 1)).any fun x ↦ tbl.getD x 0 == 0 &&
    (List.range' (x + 1) (2 ^ n - (x + 1))).any fun y ↦
      tbl.getD y 0 == 0 && tbl.getD (x ^^^ y) 0 == 0
private def badDim3Bool (n : ℕ) (tbl : List ℕ) : Bool :=
  (List.range' 1 (2 ^ n - 1)).any fun x ↦
    let fx := tbl.getD x 0
    (List.range' (x + 1) (2 ^ n - (x + 1))).any fun y ↦
      let fy := tbl.getD y 0; let fxy := tbl.getD (x ^^^ y) 0
      let g1 := if fx != 0 then fx else if fy != 0 then fy else fxy
      (fx == 0 || fx == g1) && (fy == 0 || fy == g1) && (fxy == 0 || fxy == g1) &&
      (List.range' (y + 1) (2 ^ n - (y + 1))).any fun z ↦
        z != (x ^^^ y) &&
        let fz := tbl.getD z 0; let fxz := tbl.getD (x ^^^ z) 0; let fyz := tbl.getD (y ^^^ z) 0
        let g := if g1 != 0 then g1 else if fz != 0 then fz else if fxz != 0 then fxz else fyz
        (fz == 0 || fz == g) && (fxz == 0 || fxz == g) && (fyz == 0 || fyz == g)
private def badHyperplaneBool (n : ℕ) (tbl : List ℕ) : Bool :=
  (List.range' 1 (2 ^ n - 1)).any fun a ↦
    (List.range' 1 (2 ^ (n - 2) - 1)).any fun c ↦
      (List.range' 1 (2 ^ n - 1)).all fun x ↦ bitDot n a x || !bitDot (n - 2) c (tbl.getD x 0)
private def badCodim2Bool (n : ℕ) (tbl : List ℕ) : Bool :=
  (List.range' 1 (2 ^ n - 1)).any fun a₁ ↦
    (List.range' (a₁ + 1) (2 ^ n - (a₁ + 1))).any fun a₂ ↦
      2 ≤ ((List.range' 1 (2 ^ (n - 2) - 1)).filter fun c ↦
        (List.range' 1 (2 ^ n - 1)).all fun x ↦
          bitDot n a₁ x || bitDot n a₂ x || !bitDot (n - 2) c (tbl.getD x 0)).length
private def hasBadQuadWitnessBool (n : ℕ) (q : QuadParamTwo n (n - 2)) : Bool :=
  let tbl := quadNatTable n q
  badDim2Bool n tbl || (decide (n = 6) && badDim3Bool n tbl) ||
  (decide (4 ≤ n) && badHyperplaneBool n tbl) || (decide (5 ≤ n) && badCodim2Bool n tbl)
private lemma mem_range'_one_sub {x B : ℕ} (hx0 : 0 < x) (hxB : x < B) :
    x ∈ List.range' 1 (B - 1) := List.mem_range'.mpr ⟨x - 1, by omega, by omega⟩
private lemma mem_range'_succ_sub {x y B : ℕ} (hxy : x < y) (hyB : y < B) :
    y ∈ List.range' (x + 1) (B - (x + 1)) :=
  List.mem_range'.mpr ⟨y - (x + 1), by omega, by omega⟩
private lemma exists_functional_vanishing_of_finrank_lt {m : ℕ}
    {U : Submodule (ZMod 2) (Fin m → ZMod 2)} (hU : Module.finrank (ZMod 2) U < m) :
    ∃ f : (Fin m → ZMod 2) →ₗ[ZMod 2] ZMod 2, f ≠ 0 ∧ U ≤ LinearMap.ker f := by
  have hq : 0 < Module.finrank (ZMod 2) ((Fin m → ZMod 2) ⧸ U) := by
    have hadd := Submodule.finrank_quotient_add_finrank U
    rw [Module.finrank_fin_fun] at hadd; omega
  let bQ := Module.finBasis (ZMod 2) ((Fin m → ZMod 2) ⧸ U)
  let idx0 : Fin (Module.finrank (ZMod 2) ((Fin m → ZMod 2) ⧸ U)) := ⟨0, hq⟩
  refine ⟨(bQ.coord idx0).comp U.mkQ, ?_,
    fun u hu ↦ by simp [(Submodule.Quotient.mk_eq_zero U).mpr hu]⟩
  intro hf0; obtain ⟨x, hx⟩ := Submodule.mkQ_surjective U (bQ idx0)
  have h1 := LinearMap.congr_fun hf0 x; simp [hx] at h1
private lemma exists_two_functionals_vanishing_of_finrank_le {m : ℕ}
    {U : Submodule (ZMod 2) (Fin m → ZMod 2)} (hU : Module.finrank (ZMod 2) U + 2 ≤ m) :
    ∃ f₁ f₂ : (Fin m → ZMod 2) →ₗ[ZMod 2] ZMod 2,
      f₁ ≠ 0 ∧ f₂ ≠ 0 ∧ f₁ ≠ f₂ ∧ U ≤ LinearMap.ker f₁ ∧ U ≤ LinearMap.ker f₂ := by
  have hq : 2 ≤ Module.finrank (ZMod 2) ((Fin m → ZMod 2) ⧸ U) := by
    have hadd := Submodule.finrank_quotient_add_finrank U
    rw [Module.finrank_fin_fun] at hadd; omega
  let bQ := Module.finBasis (ZMod 2) ((Fin m → ZMod 2) ⧸ U)
  let idx0 : Fin (Module.finrank (ZMod 2) ((Fin m → ZMod 2) ⧸ U)) := ⟨0, by omega⟩
  let idx1 : Fin (Module.finrank (ZMod 2) ((Fin m → ZMod 2) ⧸ U)) := ⟨1, by omega⟩
  refine ⟨(bQ.coord idx0).comp U.mkQ, (bQ.coord idx1).comp U.mkQ, ?_, ?_, ?_,
    fun u hu ↦ by simp [(Submodule.Quotient.mk_eq_zero U).mpr hu],
    fun u hu ↦ by simp [(Submodule.Quotient.mk_eq_zero U).mpr hu]⟩
  · intro hf0; obtain ⟨x, hx⟩ := Submodule.mkQ_surjective U (bQ idx0)
    have h1 := LinearMap.congr_fun hf0 x; simp [hx] at h1
  · intro hf0; obtain ⟨x, hx⟩ := Submodule.mkQ_surjective U (bQ idx1)
    have h1 := LinearMap.congr_fun hf0 x; simp [hx] at h1
  · intro h12; obtain ⟨x, hx⟩ := Submodule.mkQ_surjective U (bQ idx0)
    have h1 := LinearMap.congr_fun h12 x
    have hne : idx0 ≠ idx1 := fun h ↦ by
      have := congrArg Fin.val h; dsimp [idx0, idx1] at this; omega
    simp [hx, bQ.coord_apply, hne] at h1
private lemma functional_vecToNat_pos {n : ℕ}
    {f : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2} (hf : f ≠ 0) :
    0 < vecToNat (fun i ↦ f (Pi.single i 1)) := by
  refine Nat.pos_of_ne_zero fun h0 ↦ hf (LinearMap.ext fun v ↦ ?_)
  rw [vecToNat_eq_zero_iff] at h0; have h0' := congrFun h0
  rw [eq_sum_single_zmod2 v]; simp [map_sum, map_smul, h0']
private lemma functional_vecToNat_inj {n : ℕ}
    {f₁ f₂ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2}
    (heq : vecToNat (fun i ↦ f₁ (Pi.single i 1)) = vecToNat (fun i ↦ f₂ (Pi.single i 1))) :
    f₁ = f₂ := by
  have hv : (fun i ↦ f₁ (Pi.single i 1)) = (fun i ↦ f₂ (Pi.single i 1)) := by
    rw [← natToVec_vecToNat (fun i ↦ f₁ (Pi.single i 1)), heq, natToVec_vecToNat]
  have hv' := congrFun hv; refine LinearMap.ext fun v ↦ ?_
  rw [eq_sum_single_zmod2 v]; simp [map_sum, map_smul, hv']
private lemma ker_finrank_eq_sub_one {n : ℕ}
    {f : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2} (hf0 : f ≠ 0) :
    Module.finrank (ZMod 2) (LinearMap.ker f) = n - 1 := by
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  have hrg : LinearMap.range f = ⊤ := by
    obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
      by_contra hall; push Not at hall; exact hf0 (LinearMap.ext hall)
    exact eq_top_iff.mpr fun r _ ↦ ⟨(r * (f v)⁻¹) • v, by
      rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv, mul_one]⟩
  rw [hrg, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrk; omega
private lemma basis_vecToNat_pos {n d : ℕ} {H : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (bH : Module.Basis (Fin d) (ZMod 2) H) (i : Fin d) :
    0 < vecToNat (bH i : Fin n → ZMod 2) :=
  Nat.pos_of_ne_zero fun h ↦ bH.ne_zero i (Subtype.ext ((vecToNat_eq_zero_iff _).mp h))
private lemma basis_vecToNat_ne {n d : ℕ} {H : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (bH : Module.Basis (Fin d) (ZMod 2) H) {i j : Fin d} (hij : i ≠ j) :
    vecToNat (bH i : Fin n → ZMod 2) ≠ vecToNat (bH j : Fin n → ZMod 2) := by
  intro heq
  have hv : (bH i : Fin n → ZMod 2) = (bH j : Fin n → ZMod 2) := by
    rw [← natToVec_vecToNat (bH i : Fin n → ZMod 2), heq, natToVec_vecToNat]
  exact hij (bH.injective (Subtype.ext hv))
private lemma basis_vecToNat_xor_ne {n d : ℕ} {H : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (bH : Module.Basis (Fin d) (ZMod 2) H) {i₁ i₂ i₃ : Fin d} (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) :
    vecToNat (bH i₃ : Fin n → ZMod 2) ≠
      vecToNat (bH i₁ : Fin n → ZMod 2) ^^^ vecToNat (bH i₂ : Fin n → ZMod 2) := by
  intro heq; rw [← vecToNat_add] at heq
  have hv : (bH i₃ : Fin n → ZMod 2) = (bH i₁ : Fin n → ZMod 2) + (bH i₂ : Fin n → ZMod 2) := by
    rw [← natToVec_vecToNat (bH i₃ : Fin n → ZMod 2), heq, natToVec_vecToNat]
  have hc := congrArg (fun x : H ↦ bH.repr x i₃) (Subtype.ext hv : bH i₃ = bH i₁ + bH i₂)
  simp [Module.Basis.repr_self, h13, h23] at hc
private lemma bitDot_quad_false_of_mem_ker {n : ℕ} (q : QuadParamTwo n (n - 2))
    {U : Submodule (ZMod 2) (Fin (n - 2) → ZMod 2)}
    {g : (Fin (n - 2) → ZMod 2) →ₗ[ZMod 2] ZMod 2} (hg : U ≤ LinearMap.ker g)
    {x : ℕ} (hx : x < 2 ^ n) (hxU : q.toQuad (natToVec x) ∈ U) :
    bitDot (n - 2) (vecToNat (fun k ↦ g (Pi.single k 1))) ((quadNatTable n q).getD x 0) =
      false := by
  have hqg := hg hxU; rw [LinearMap.mem_ker, linearForm_eq_zero_iff_bitDot] at hqg
  rw [quadNatTable_getD q hx]; exact hqg
private lemma forall_mem_six {P : ℕ → Prop} {a₁ a₂ a₃ a₄ a₅ a₆ : ℕ}
    (h1 : P a₁) (h2 : P a₂) (h3 : P a₃) (h4 : P a₄) (h5 : P a₅) (h6 : P a₆) :
    ∀ y ∈ [a₁, a₂, a₃, a₄, a₅, a₆], P y := by
  intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
private lemma badDim3Bool_false_imp {f : ℕ → ℕ} {tbl : List ℕ}
    (hdim3 : badDim3Bool 6 tbl = false) (htbl : ∀ x < 2 ^ 6, tbl.getD x 0 = f x)
    {x₁ x₂ x₃ : ℕ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃) (hx₃_lt : x₃ < 2 ^ 6)
    (hx₃_ne : x₃ ≠ x₁ ^^^ x₂)
    (heq_y : ∀ a b, a ∈ [f x₁, f x₂, f (x₁ ^^^ x₂), f x₃, f (x₁ ^^^ x₃), f (x₂ ^^^ x₃)] →
      b ∈ [f x₁, f x₂, f (x₁ ^^^ x₂), f x₃, f (x₁ ^^^ x₃), f (x₂ ^^^ x₃)] →
      a ≠ 0 → b ≠ 0 → a = b) : False := by
  have hx₁_lt : x₁ < 2 ^ 6 := by omega
  have hx₂_lt : x₂ < 2 ^ 6 := by omega
  rw [badDim3Bool, List.any_eq_false] at hdim3
  have h1 := hdim3 x₁ (mem_range'_one_sub hx₁ hx₁_lt)
  rw [Bool.not_eq_true, List.any_eq_false] at h1
  have h2 := h1 x₂ (mem_range'_succ_sub hx₁₂ hx₂_lt)
  rw [htbl x₁ hx₁_lt, htbl x₂ hx₂_lt, htbl (x₁ ^^^ x₂) (Nat.xor_lt_two_pow hx₁_lt hx₂_lt)] at h2
  have hpair_ok :
      (let fx := f x₁; let fy := f x₂; let fxy := f (x₁ ^^^ x₂)
       let g1 := if fx != 0 then fx else if fy != 0 then fy else fxy
       (fx == 0 || fx == g1) && (fy == 0 || fy == g1) && (fxy == 0 || fxy == g1)) = true := by
    dsimp only
    have hall2 : ∀ y ∈ [f x₁, f x₂, f (x₁ ^^^ x₂)],
        (y == 0 || y ==
          (if f x₁ != 0 then f x₁ else if f x₂ != 0 then f x₂ else f (x₁ ^^^ x₂))) = true := by
      intro y hy; by_cases hy0 : y = 0
      · rw [hy0]; rfl
      · simp only [beq_eq_false_iff_ne.mpr hy0, Bool.false_or, beq_iff_eq]
        by_cases c1 : f x₁ = 0 <;> by_cases c2 : f x₂ = 0 <;> by_cases c3 : f (x₁ ^^^ x₂) = 0
        all_goals simp only [c1, c2, c3, bne_self_eq_false, bne_iff_ne, ne_eq,
          not_false_eq_true, ↓reduceIte, Bool.false_eq_true]
        all_goals first
          | (exfalso; simp only [c1, c2, c3, List.mem_cons, List.not_mem_nil, or_false] at hy
             rcases hy with rfl | rfl | rfl <;> exact absurd rfl hy0)
          | exact heq_y y (f x₁) (List.mem_append_left _ hy) (by simp) hy0 c1
          | exact heq_y y (f x₂) (List.mem_append_left _ hy) (by simp) hy0 c2
          | exact heq_y y (f (x₁ ^^^ x₂)) (List.mem_append_left _ hy) (by simp) hy0 c3
    exact Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨hall2 _ (by simp), hall2 _ (by simp)⟩, hall2 _ (by simp)⟩
  rw [Bool.not_eq_true] at h2; simp only [hpair_ok, Bool.true_and] at h2
  rw [List.any_eq_false] at h2; have h3 := h2 x₃ (mem_range'_succ_sub hx₂₃ hx₃_lt)
  rw [htbl x₃ hx₃_lt, htbl (x₁ ^^^ x₃) (Nat.xor_lt_two_pow hx₁_lt hx₃_lt),
    htbl (x₂ ^^^ x₃) (Nat.xor_lt_two_pow hx₂_lt hx₃_lt)] at h3
  have h3_ok :
      (let fx := f x₁; let fy := f x₂; let fxy := f (x₁ ^^^ x₂)
       let g1 := if fx != 0 then fx else if fy != 0 then fy else fxy
       let fz := f x₃; let fxz := f (x₁ ^^^ x₃); let fyz := f (x₂ ^^^ x₃)
       let g := if g1 != 0 then g1 else if fz != 0 then fz else if fxz != 0 then fxz else fyz
       (fz == 0 || fz == g) && (fxz == 0 || fxz == g) && (fyz == 0 || fyz == g)) = true := by
    dsimp only
    have hall : ∀ y ∈ [f x₁, f x₂, f (x₁ ^^^ x₂), f x₃, f (x₁ ^^^ x₃), f (x₂ ^^^ x₃)],
        (y == 0 || y ==
          (if (if f x₁ != 0 then f x₁ else if f x₂ != 0 then f x₂ else f (x₁ ^^^ x₂)) != 0
           then (if f x₁ != 0 then f x₁ else if f x₂ != 0 then f x₂ else f (x₁ ^^^ x₂))
           else if f x₃ != 0 then f x₃
           else if f (x₁ ^^^ x₃) != 0 then f (x₁ ^^^ x₃) else f (x₂ ^^^ x₃))) = true := by
      intro y hy; by_cases hy0 : y = 0
      · rw [hy0]; rfl
      · simp only [beq_eq_false_iff_ne.mpr hy0, Bool.false_or, beq_iff_eq]
        by_cases c1 : f x₁ = 0 <;> by_cases c2 : f x₂ = 0 <;> by_cases c3 : f (x₁ ^^^ x₂) = 0 <;>
          by_cases c4 : f x₃ = 0 <;> by_cases c5 : f (x₁ ^^^ x₃) = 0 <;>
          by_cases c6 : f (x₂ ^^^ x₃) = 0
        all_goals simp only [c1, c2, c3, c4, c5, c6, bne_self_eq_false, bne_iff_ne, ne_eq,
          not_false_eq_true, ↓reduceIte, Bool.false_eq_true]
        all_goals first
          | (exfalso
             simp only [c1, c2, c3, c4, c5, c6, List.mem_cons, List.not_mem_nil, or_false] at hy
             rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd rfl hy0)
          | exact heq_y y (f x₁) hy (by simp) hy0 c1
          | exact heq_y y (f x₂) hy (by simp) hy0 c2
          | exact heq_y y (f (x₁ ^^^ x₂)) hy (by simp) hy0 c3
          | exact heq_y y (f x₃) hy (by simp) hy0 c4
          | exact heq_y y (f (x₁ ^^^ x₃)) hy (by simp) hy0 c5
          | exact heq_y y (f (x₂ ^^^ x₃)) hy (by simp) hy0 c6
    exact Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨hall _ (by simp), hall _ (by simp)⟩, hall _ (by simp)⟩
  rw [Bool.not_eq_true, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at h3
  rcases h3 with heq3 | hfalse
  · exact hx₃_ne heq3
  · rw [h3_ok] at hfalse; cases hfalse
private theorem no_badQuadSubspace_of_witness {n : ℕ} (hn3 : 3 ≤ n) (hn6 : n ≤ 6)
    (q : QuadParamTwo n (n - 2)) (hw : hasBadQuadWitnessBool n q = false) :
    ∀ H < ⊤, ¬ IsBadQuadSubspace q.toQuad H := by
  classical
  intro H hHlt hbad; have hdim := ((isBadQuadSubspace_iff (by omega) q.toQuad H).mp hbad).2
  have hH_lt_n : Module.finrank (ZMod 2) H < n := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_lt hHlt.ne
  simp only [hasBadQuadWitnessBool, Bool.or_eq_false_iff] at hw
  have hdim2 : badDim2Bool n (quadNatTable n q) = false := hw.1.1.1
  rcases (by omega : Module.finrank (ZMod 2) H = 2 ∨
      (4 ≤ n ∧ Module.finrank (ZMod 2) H = n - 1) ∨
      (5 ≤ n ∧ Module.finrank (ZMod 2) H = n - 2) ∨
      (n = 6 ∧ Module.finrank (ZMod 2) H = 3)) with
      hh2 | ⟨hn4, hhyp⟩ | ⟨hn5, hcod2⟩ | ⟨hn6_eq, hh3⟩
  · have hU0 : quadImageSpan (ZMod 2) q.toQuad H = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    let bH := Module.finBasisOfFinrankEq (ZMod 2) H hh2
    let i₀ : Fin 2 := ⟨0, by decide⟩; let i₁ : Fin 2 := ⟨1, by decide⟩
    let u : Fin n → ZMod 2 := bH i₀; let v : Fin n → ZMod 2 := bH i₁
    have hfq : ∀ w ∈ H, quadNatEval q (vecToNat w) = 0 := fun w hwH ↦ by
      have hm := mem_quadImageSpan (F := q.toQuad) hwH; rw [hU0, Submodule.mem_bot] at hm
      unfold quadNatEval; rw [natToVec_vecToNat, hm]; simp [vecToNat]
    have hpair : ∀ a b : ℕ, a < 2 ^ n → b < 2 ^ n → 0 < a → a < b →
        quadNatEval q a = 0 → quadNatEval q b = 0 → quadNatEval q (a ^^^ b) = 0 → False := by
      intro a b ha hb ha0 hab hfa hfb hfab; rw [badDim2Bool, List.any_eq_false] at hdim2
      have h1 := hdim2 a (mem_range'_one_sub ha0 ha)
      rw [Bool.not_eq_true, quadNatTable_getD q ha, hfa, beq_self_eq_true, Bool.true_and,
        List.any_eq_false] at h1
      have h2 := h1 b (mem_range'_succ_sub hab hb)
      rw [quadNatTable_getD q hb, quadNatTable_getD q (Nat.xor_lt_two_pow ha hb), hfb, hfab] at h2
      simp at h2
    have hfu := hfq u (bH i₀).2; have hfv := hfq v (bH i₁).2
    have hfuv : quadNatEval q (vecToNat u ^^^ vecToNat v) = 0 := by
      rw [← vecToNat_add]; exact hfq (u + v) (H.add_mem (bH i₀).2 (bH i₁).2)
    rcases lt_or_gt_of_ne (basis_vecToNat_ne bH (by decide : i₀ ≠ i₁)) with hlt | hgt
    · exact hpair _ _ (vecToNat_lt u) (vecToNat_lt v) (basis_vecToNat_pos bH i₀) hlt hfu hfv hfuv
    · rw [Nat.xor_comm] at hfuv
      exact hpair _ _ (vecToNat_lt v) (vecToNat_lt u) (basis_vecToNat_pos bH i₁) hgt hfv hfu hfuv
  · have hhyp_b : badHyperplaneBool n (quadNatTable n q) = false := by simpa [hn4] using hw.1.2
    obtain ⟨α, hα_ne, hH_ker⟩ :=
      exists_functional_vanishing_of_finrank_lt (by omega : Module.finrank (ZMod 2) H < n)
    obtain ⟨γ, hγ_ne, hU_ker⟩ := exists_functional_vanishing_of_finrank_lt
      (by omega : Module.finrank (ZMod 2) (quadImageSpan (ZMod 2) q.toQuad H) < n - 2)
    have hker_eq : LinearMap.ker α = H :=
      (Submodule.eq_of_le_of_finrank_eq hH_ker (by rw [ker_finrank_eq_sub_one hα_ne, hhyp])).symm
    let a := vecToNat (fun i ↦ α (Pi.single i 1))
    let c := vecToNat (fun k ↦ γ (Pi.single k 1))
    have hall_x : ((List.range' 1 (2 ^ n - 1)).all fun x ↦
        bitDot n a x || !bitDot (n - 2) c ((quadNatTable n q).getD x 0)) = true := by
      rw [List.all_eq_true]; intro x hx; rw [List.mem_range'] at hx
      have hx_lt : x < 2 ^ n := by omega
      by_cases hdot : bitDot n a x = true
      · simp [hdot]
      · rw [Bool.not_eq_true] at hdot
        have hv_ker : (natToVec x : Fin n → ZMod 2) ∈ LinearMap.ker α := by
          rw [LinearMap.mem_ker, linearForm_eq_zero_iff_bitDot, vecToNat_natToVec hx_lt]; exact hdot
        rw [hker_eq] at hv_ker
        have hdot_c := bitDot_quad_false_of_mem_ker q hU_ker hx_lt (mem_quadImageSpan hv_ker)
        simpa [List.getD_eq_getElem?_getD] using Or.inr hdot_c
    rw [badHyperplaneBool, List.any_eq_false] at hhyp_b
    have h1 := hhyp_b a (mem_range'_one_sub (functional_vecToNat_pos hα_ne) (vecToNat_lt _))
    rw [Bool.not_eq_true, List.any_eq_false] at h1
    exact h1 c (mem_range'_one_sub (functional_vecToNat_pos hγ_ne) (vecToNat_lt _)) hall_x
  · have hcod2_b : badCodim2Bool n (quadNatTable n q) = false := by simpa [hn5] using hw.2
    obtain ⟨α₁, α₂, hα₁0, hα₂0, hα₁₂, hH_ker1, hH_ker2⟩ :=
      exists_two_functionals_vanishing_of_finrank_le (by omega : Module.finrank (ZMod 2) H + 2 ≤ n)
    obtain ⟨γ₁, γ₂, hγ₁0, hγ₂0, hγ₁₂, hU_ker1, hU_ker2⟩ :=
      exists_two_functionals_vanishing_of_finrank_le
        (by omega : Module.finrank (ZMod 2) (quadImageSpan (ZMod 2) q.toQuad H) + 2 ≤ n - 2)
    have hker_inf : LinearMap.ker α₁ ⊓ LinearMap.ker α₂ = H := by
      have hle_inf : H ≤ LinearMap.ker α₁ ⊓ LinearMap.ker α₂ := le_inf hH_ker1 hH_ker2
      have hker_ne : LinearMap.ker α₁ ≠ LinearMap.ker α₂ := by
        intro hker_eq; apply hα₁₂; refine LinearMap.ext fun v ↦ ?_
        by_cases hv1 : α₁ v = 0
        · have hv2 : α₂ v = 0 := by
            rw [← LinearMap.mem_ker, ← hker_eq, LinearMap.mem_ker]; exact hv1
          rw [hv1, hv2]
        · have hv2 : α₂ v ≠ 0 := fun hv2 ↦ hv1 (by
            rw [← LinearMap.mem_ker, hker_eq, LinearMap.mem_ker]; exact hv2)
          rcases zmod2_cases (α₁ v) with h0 | h1; · exact (hv1 h0).elim
          rcases zmod2_cases (α₂ v) with h0' | h1'; · exact (hv2 h0').elim
          rw [h1, h1']
      have hlt_inf : LinearMap.ker α₁ ⊓ LinearMap.ker α₂ < LinearMap.ker α₁ :=
        lt_of_le_of_ne inf_le_left fun heq ↦ hker_ne
          (Submodule.eq_of_le_of_finrank_eq (heq ▸ inf_le_right)
            ((ker_finrank_eq_sub_one hα₁0).trans (ker_finrank_eq_sub_one hα₂0).symm))
      have hdim_lt := (Submodule.finrank_lt_finrank_of_lt hlt_inf).trans_eq
        (ker_finrank_eq_sub_one hα₁0)
      have hdim_ge : n - 2 ≤ Module.finrank (ZMod 2) ↥(LinearMap.ker α₁ ⊓ LinearMap.ker α₂) :=
        hcod2 ▸ Submodule.finrank_mono hle_inf
      exact (Submodule.eq_of_le_of_finrank_eq hle_inf (by omega)).symm
    have hcheck : ∀ (f₁ f₂ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2),
        f₁ ≠ 0 → f₂ ≠ 0 → LinearMap.ker f₁ ⊓ LinearMap.ker f₂ = H →
        vecToNat (fun i ↦ f₁ (Pi.single i 1)) < vecToNat (fun i ↦ f₂ (Pi.single i 1)) → False := by
      intro f₁ f₂ hf₁0 hf₂0 hinf ha12
      let a₁ := vecToNat (fun i ↦ f₁ (Pi.single i 1))
      let a₂ := vecToNat (fun i ↦ f₂ (Pi.single i 1))
      let goodC := (List.range' 1 (2 ^ (n - 2) - 1)).filter fun c ↦
        (List.range' 1 (2 ^ n - 1)).all fun x ↦
          bitDot n a₁ x || bitDot n a₂ x || !bitDot (n - 2) c ((quadNatTable n q).getD x 0)
      have hmem_good : ∀ (g : (Fin (n - 2) → ZMod 2) →ₗ[ZMod 2] ZMod 2),
          g ≠ 0 → quadImageSpan (ZMod 2) q.toQuad H ≤ LinearMap.ker g →
          vecToNat (fun k ↦ g (Pi.single k 1)) ∈ goodC := by
        intro g hg0 hg_le; refine List.mem_filter.mpr ⟨mem_range'_one_sub
          (functional_vecToNat_pos hg0) (vecToNat_lt _), ?_⟩
        rw [List.all_eq_true]; intro x hx; rw [List.mem_range'] at hx
        have hx_lt : x < 2 ^ n := by omega
        by_cases hd1 : bitDot n a₁ x = true
        · simp [hd1]
        · by_cases hd2 : bitDot n a₂ x = true
          · simp [hd2]
          · rw [Bool.not_eq_true] at hd1 hd2
            have hv1 : (natToVec x : Fin n → ZMod 2) ∈ LinearMap.ker f₁ := by
              rw [LinearMap.mem_ker, linearForm_eq_zero_iff_bitDot, vecToNat_natToVec hx_lt]
              exact hd1
            have hv2 : (natToVec x : Fin n → ZMod 2) ∈ LinearMap.ker f₂ := by
              rw [LinearMap.mem_ker, linearForm_eq_zero_iff_bitDot, vecToNat_natToVec hx_lt]
              exact hd2
            have hdot_g := bitDot_quad_false_of_mem_ker q hg_le hx_lt
              (mem_quadImageSpan (hinf ▸ ⟨hv1, hv2⟩ : (natToVec x : Fin n → ZMod 2) ∈ H))
            simpa [List.getD_eq_getElem?_getD] using Or.inr hdot_g
      have hc1_mem := hmem_good γ₁ hγ₁0 hU_ker1; have hc2_mem := hmem_good γ₂ hγ₂0 hU_ker2
      have hlen2 : 2 ≤ goodC.length := by
        by_contra hlt2
        rcases (by omega : goodC.length = 0 ∨ goodC.length = 1) with hl0 | hl1
        · rw [List.length_eq_zero_iff] at hl0; rw [hl0] at hc1_mem; cases hc1_mem
        · obtain ⟨g, hg_eq⟩ := List.length_eq_one_iff.mp hl1
          rw [hg_eq, List.mem_singleton] at hc1_mem hc2_mem
          exact hγ₁₂ (functional_vecToNat_inj (hc1_mem.trans hc2_mem.symm))
      rw [badCodim2Bool, List.any_eq_false] at hcod2_b
      have h1 := hcod2_b a₁ (mem_range'_one_sub (functional_vecToNat_pos hf₁0) (vecToNat_lt _))
      rw [Bool.not_eq_true, List.any_eq_false] at h1
      exact h1 a₂ (mem_range'_succ_sub ha12 (vecToNat_lt _)) (decide_eq_true hlen2)
    rcases lt_or_gt_of_ne (fun h ↦ hα₁₂ (functional_vecToNat_inj h)) with ha12 | ha21
    · exact hcheck α₁ α₂ hα₁0 hα₂0 hker_inf ha12
    · exact hcheck α₂ α₁ hα₂0 hα₁0
        ((inf_comm (a := LinearMap.ker α₂) (b := LinearMap.ker α₁)).trans hker_inf) ha21
  · subst hn6_eq
    have hdim3 : badDim3Bool 6 (quadNatTable 6 q) = false := by simpa using hw.1.1.2
    have hU_le1 : Module.finrank (ZMod 2) (quadImageSpan (ZMod 2) q.toQuad H) ≤ 1 := by omega
    have hU_eq_of_ne : ∀ y₁ y₂ : Fin (6 - 2) → ZMod 2,
        y₁ ∈ quadImageSpan (ZMod 2) q.toQuad H → y₂ ∈ quadImageSpan (ZMod 2) q.toQuad H →
        y₁ ≠ 0 → y₂ ≠ 0 → y₁ = y₂ := by
      intro y₁ y₂ hy₁ hy₂ hy₁0 hy₂0; by_contra hne
      have hcard : Nat.card ↥(quadImageSpan (ZMod 2) q.toQuad H) ≤ 2 := by
        have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := quadImageSpan (ZMod 2) q.toQuad H)
        rw [Nat.card_eq_fintype_card, hc, ZMod.card]
        exact Nat.pow_le_pow_right (by decide) hU_le1
      let s : Finset ↥(quadImageSpan (ZMod 2) q.toQuad H) := {0, ⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩}
      have hs3 : s.card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [Subtype.ext_iff, hne]
        · simp [Subtype.ext_iff, Ne.symm hy₁0, Ne.symm hy₂0]
      have hle := Finset.card_le_univ s; rw [hs3, ← Nat.card_eq_fintype_card] at hle; omega
    let bH := Module.finBasisOfFinrankEq (ZMod 2) H hh3
    have htriple : ∀ u₁ u₂ u₃ : Fin 6 → ZMod 2,
        u₁ ∈ H → u₂ ∈ H → u₃ ∈ H →
        0 < vecToNat u₁ → vecToNat u₁ < vecToNat u₂ → vecToNat u₂ < vecToNat u₃ →
        vecToNat u₃ ≠ vecToNat u₁ ^^^ vecToNat u₂ → False := by
      intro u₁ u₂ u₃ hu₁ hu₂ hu₃ hx₁ hx₁₂ hx₂₃ hx₃_ne
      let P : ℕ → Prop := fun y ↦ y < 2 ^ (6 - 2) ∧
        (natToVec y : Fin (6 - 2) → ZMod 2) ∈ quadImageSpan (ZMod 2) q.toQuad H
      have hmem_single : ∀ w ∈ H, P (quadNatEval q (vecToNat w)) := fun w hwH ↦
        ⟨vecToNat_lt _, by simp only [quadNatEval, natToVec_vecToNat]; exact mem_quadImageSpan hwH⟩
      have hmem_xor : ∀ w₁ w₂ : Fin 6 → ZMod 2, w₁ ∈ H → w₂ ∈ H →
          P (quadNatEval q (vecToNat w₁ ^^^ vecToNat w₂)) := fun w₁ w₂ hw₁ hw₂ ↦ by
        rw [← vecToNat_add]; exact hmem_single _ (H.add_mem hw₁ hw₂)
      have hmem_y := forall_mem_six (P := P) (hmem_single u₁ hu₁) (hmem_single u₂ hu₂)
        (hmem_xor u₁ u₂ hu₁ hu₂) (hmem_single u₃ hu₃)
        (hmem_xor u₁ u₃ hu₁ hu₃) (hmem_xor u₂ u₃ hu₂ hu₃)
      exact badDim3Bool_false_imp hdim3 (fun x hx ↦ quadNatTable_getD q hx)
        hx₁ hx₁₂ hx₂₃ (vecToNat_lt u₃) hx₃_ne fun a b ha hb ha0 hb0 ↦ by
          obtain ⟨halt, hamem⟩ := hmem_y a ha; obtain ⟨hblt, hbmem⟩ := hmem_y b hb
          have hvec := hU_eq_of_ne (natToVec a) (natToVec b) hamem hbmem
            (fun h ↦ ha0 (by rw [← vecToNat_natToVec halt, h, vecToNat]; simp))
            (fun h ↦ hb0 (by rw [← vecToNat_natToVec hblt, h, vecToNat]; simp))
          rw [← vecToNat_natToVec halt, hvec, vecToNat_natToVec hblt]
    let i₀ : Fin 3 := ⟨0, by decide⟩
    let i₁ : Fin 3 := ⟨1, by decide⟩
    let i₂ : Fin 3 := ⟨2, by decide⟩
    have hrun : ∀ (a b c : Fin 3), a ≠ c → b ≠ c →
        vecToNat (bH a : Fin 6 → ZMod 2) < vecToNat (bH b : Fin 6 → ZMod 2) →
        vecToNat (bH b : Fin 6 → ZMod 2) < vecToNat (bH c : Fin 6 → ZMod 2) → False :=
      fun a b c hac hbc hlt1 hlt2 ↦ htriple _ _ _ (bH a).2 (bH b).2 (bH c).2
        (basis_vecToNat_pos bH a) hlt1 hlt2 (basis_vecToNat_xor_ne bH hac hbc)
    rcases lt_or_gt_of_ne (basis_vecToNat_ne bH (by decide : i₀ ≠ i₁)) with h01 | h10 <;>
      rcases lt_or_gt_of_ne (basis_vecToNat_ne bH (by decide : i₀ ≠ i₂)) with h02 | h20 <;>
      rcases lt_or_gt_of_ne (basis_vecToNat_ne bH (by decide : i₁ ≠ i₂)) with h12 | h21
    · exact hrun i₀ i₁ i₂ (by decide) (by decide) h01 h12
    · exact hrun i₀ i₂ i₁ (by decide) (by decide) h02 h21
    · omega
    · exact hrun i₂ i₀ i₁ (by decide) (by decide) h20 h01
    · exact hrun i₁ i₀ i₂ (by decide) (by decide) h10 h02
    · omega
    · exact hrun i₁ i₂ i₀ (by decide) (by decide) h12 h20
    · exact hrun i₂ i₁ i₀ (by decide) (by decide) h21 h10

/-- Construct a `QuadParamTwo n m` from coordinate-wise lists of upper-triangular index pairs. -/
def quadParamOfPairs (n m : ℕ) (L : List (List (ℕ × ℕ))) : QuadParamTwo n m :=
  fun k p ↦ if (L.getD k.val []).contains (p.1.1.val, p.1.2.val) then 1 else 0

/-- Explicit witness $F_3 : \mathbb{F}_2^3 \to \mathbb{F}_2^1$ (Appendix A.2) with no bad proper
subspace. -/
def witnessQuadThree : QuadParamTwo 3 (3 - 2) :=
  quadParamOfPairs 3 (3 - 2) [[(0, 0), (1, 1), (1, 2), (2, 2)]]

/-- Explicit witness $F_4 : \mathbb{F}_2^4 \to \mathbb{F}_2^2$ (Appendix A.2) with no bad proper
subspace. -/
def witnessQuadFour : QuadParamTwo 4 (4 - 2) :=
  quadParamOfPairs 4 (4 - 2)
    [[(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 2), (2, 3)],
     [(0, 0), (0, 2), (1, 1), (1, 2), (2, 2), (2, 3), (3, 3)]]

/-- Explicit witness $F_5 : \mathbb{F}_2^5 \to \mathbb{F}_2^3$ (Appendix A.2) with no bad proper
subspace. -/
def witnessQuadFive : QuadParamTwo 5 (5 - 2) :=
  quadParamOfPairs 5 (5 - 2)
    [[(0, 0), (1, 1), (1, 2), (1, 3), (2, 2), (2, 4), (3, 3), (4, 4)],
     [(0, 1), (1, 3), (1, 4), (2, 3), (3, 3), (4, 4)],
     [(0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (1, 4), (3, 3)]]

/-- Explicit witness $F_6 : \mathbb{F}_2^6 \to \mathbb{F}_2^4$ (Appendix A.2) with no bad proper
subspace. -/
def witnessQuadSix : QuadParamTwo 6 (6 - 2) :=
  quadParamOfPairs 6 (6 - 2)
    [[(0, 0), (0, 3), (1, 1), (1, 4), (2, 2), (2, 4), (2, 5), (3, 4), (4, 5), (5, 5)],
     [(0, 0), (0, 2), (0, 3), (0, 5), (1, 4), (1, 5), (2, 3), (2, 4), (3, 3), (4, 4), (4, 5)],
     [(0, 1), (0, 4), (0, 5), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 2), (2, 5), (3, 3),
      (3, 5), (4, 4), (4, 5), (5, 5)],
     [(0, 2), (1, 1), (1, 3), (1, 4), (2, 3), (2, 4), (3, 3), (3, 5), (4, 4)]]

/-- Verification that `witnessQuadThree` has no bad proper subspace. -/
theorem no_badQuadSubspace_witnessQuadThree :
    ∀ H < ⊤, ¬ IsBadQuadSubspace witnessQuadThree.toQuad H :=
  no_badQuadSubspace_of_witness (by decide) (by decide) witnessQuadThree (by decide)

/-- Verification that `witnessQuadFour` has no bad proper subspace. -/
theorem no_badQuadSubspace_witnessQuadFour :
    ∀ H < ⊤, ¬ IsBadQuadSubspace witnessQuadFour.toQuad H :=
  no_badQuadSubspace_of_witness (by decide) (by decide) witnessQuadFour (by decide)

/-- Verification that `witnessQuadFive` has no bad proper subspace. -/
theorem no_badQuadSubspace_witnessQuadFive :
    ∀ H < ⊤, ¬ IsBadQuadSubspace witnessQuadFive.toQuad H :=
  no_badQuadSubspace_of_witness (by decide) (by decide) witnessQuadFive (by decide)

/-- Verification that `witnessQuadSix` has no bad proper subspace. -/
theorem no_badQuadSubspace_witnessQuadSix :
    ∀ H < ⊤, ¬ IsBadQuadSubspace witnessQuadSix.toQuad H :=
  no_badQuadSubspace_of_witness (by decide) (by decide) witnessQuadSix (by decide)
private lemma probReal_no_badQuadSubspace_pos_of_witness {n : ℕ}
    {q : QuadParamTwo n (n - 2)} (hq : ∀ H < ⊤, ¬ IsBadQuadSubspace q.toQuad H) :
    0 < (uniformQuadTwoMeasure n (n - 2)).real
      {q' : QuadParamTwo n (n - 2) | ∀ H < ⊤, ¬ IsBadQuadSubspace q'.toQuad H} := by
  have hsub : ({q} : Set (QuadParamTwo n (n - 2))) ⊆
      {q' : QuadParamTwo n (n - 2) | ∀ H < ⊤, ¬ IsBadQuadSubspace q'.toQuad H} := by
    rintro q' rfl; exact hq
  have hsingle : 0 < (uniformQuadTwoMeasure n (n - 2)).real {q} := by
    simp only [uniformQuadTwoMeasure, Measure.real, Measure.uniformOfFinset_apply_singleton,
      Finset.mem_univ, ↓reduceIte, Finset.card_univ, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      inv_pos]
    exact Nat.cast_pos.mpr Fintype.card_pos
  exact hsingle.trans_le (measureReal_mono hsub (measure_ne_top _ _))

/-- Proposition 4.5 positivity theorem: for every $n \ge 2$, a uniformly random quadratic map
$\mathbb{F}_2^n \to \mathbb{F}_2^{n-2}$ has no bad proper subspace with positive probability. -/
theorem probReal_no_badQuadSubspace_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < (uniformQuadTwoMeasure n (n - 2)).real
      {q : QuadParamTwo n (n - 2) | ∀ H < ⊤, ¬ IsBadQuadSubspace q.toQuad H} := by
  rcases (by omega : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ 7 ≤ n) with
    rfl | rfl | rfl | rfl | rfl | hn7
  · rw [probReal_no_badQuadSubspace_two]; exact zero_lt_one
  · exact probReal_no_badQuadSubspace_pos_of_witness no_badQuadSubspace_witnessQuadThree
  · exact probReal_no_badQuadSubspace_pos_of_witness no_badQuadSubspace_witnessQuadFour
  · exact probReal_no_badQuadSubspace_pos_of_witness no_badQuadSubspace_witnessQuadFive
  · exact probReal_no_badQuadSubspace_pos_of_witness no_badQuadSubspace_witnessQuadSix
  · rw [probReal_no_badQuadSubspace_eq_one_sub]
    linarith [probReal_exists_badQuadSubspace_lt_one hn7]

/-- Proposition 4.5 existence theorem: for every $n \ge 2$, there exists a quadratic map
$F_q : \mathbb{F}_2^n \to \mathbb{F}_2^{n-2}$ having no bad proper subspaces. -/
theorem exists_no_badQuadSubspace {n : ℕ} (hn : 2 ≤ n) :
    ∃ q : QuadParamTwo n (n - 2), ∀ H < ⊤, ¬ IsBadQuadSubspace q.toQuad H :=
  nonempty_of_measureReal_ne_zero (probReal_no_badQuadSubspace_pos hn).ne'

/-- Corollary via Higman's reduction: for every $n \ge 3$, there exists an extremal $d$-maximal
$2$-group $G_{B_q, F_q}$ of order $2^{2n - 2}$ in $\mathcal{H}_2(n, n - 2)$. -/
theorem exists_isDMaximal_higmanGroup_two {n : ℕ} (hn : 3 ≤ n) :
    ∃ q : QuadParamTwo n (n - 2),
      IsDMaximal (HigmanGroup 2
        (⟨q.toBilin, q.isAlt_toBilin⟩ :
          LinearMap.BilinMap.altSubmodule (ZMod 2) (Fin n → ZMod 2) (Fin (n - 2) → ZMod 2))
        q.toQuad) := by
  obtain ⟨q, hq⟩ := exists_no_badQuadSubspace (by omega : 2 ≤ n)
  let B : LinearMap.BilinMap.altSubmodule (ZMod 2) (Fin n → ZMod 2) (Fin (n - 2) → ZMod 2) :=
    ⟨q.toBilin, q.isAlt_toBilin⟩
  have hFmap : IsHigmanPowerMap 2 B.1 q.toQuad :=
    isHigmanPowerMap_two_iff.mpr q.isQuadraticAssocWith
  refine ⟨q, ((prop_reduction_dMaximal 2 B q.toQuad
    (Or.inl (by omega : 0 < n)) hFmap).mpr fun H hHlt ↦ ?_).2⟩
  have hnbad := hq H hHlt; rw [isBadQuadSubspace_def] at hnbad; push Not at hnbad
  rw [sup_eq_right.mpr (altImageSpan_le_quadImageSpan q.isQuadraticAssocWith H)]; exact hnbad hHlt

end SmallCasesAndMain

end Papers.arxiv_2502_05821
