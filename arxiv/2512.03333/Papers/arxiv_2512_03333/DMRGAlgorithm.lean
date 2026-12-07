module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Haoxuan Chen, Yuehaw Khoo, Lexing
   Ying, "Sketch Tomography: Hybridizing Classical Shadow and Matrix Product State",
   arXiv:2512.03333 (v2), https://arxiv.org/abs/2512.03333. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_03333.SketchAlgorithm
public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.NhdsWithin

/-!
# Mixed-Canonical MPS Gauge, Single-Site NLL Gradient, and One-Site DMRG Sweeps

Formalizes the mixed-canonical complex MPS gauge, normalization collapse, single-site core
linearization and Wirtinger/Fréchet gradient of `mpsNLL`, one-site DMRG sweeps,
first-order descent, and a nontrivial rank-`2` witness (`arXiv:2512.03333v2`,
`sn-article.tex` §5 `sec: MLE`, L1029–1069).

## Main declarations

* `IsLeftIsoAt`, `IsRightIsoAt`, `IsMixedCanonicalAt`, `sum_conjTranspose_prefixMat_mul_eq_one`,
  `sum_suffixMat_mul_conjTranspose_eq_one`, `mpsNormalization_eq_core_normSq_of_mixedCanonical`.
* `replaceSiteCore`, `mpsBornSuffixMat`, `mpsBornSiteEnv`, `mpsBornAmplitude_replaceSiteCore`,
  `leftEnvGram`, `rightEnvGram`, `siteCoreRealInnerCLM`, `mpsNLLCoreGrad`,
  `mpsNLLCoreGrad_eq_of_mixedCanonical`, `hasFDerivAt_mpsNLL_replaceSiteCore`.
* `dmrgCoreStep`, `dmrgSweepWithGauge`, `dmrgSweep`, `dmrgCoreStep_zero_lr`, `dmrgSweep_zero_lr`,
  `exists_dmrgCoreStep_strict_descent`, `exists_mixedCanonical_dmrg_witness_fin_two`.

## Source correspondence

* `sn-article.tex`: `\label{eqn: NLL}` (L1033–1035), `\label{eqn: def of Z in phi}` (L1041–1044),
  `\label{eqn: def of eval in phi}` (L1046–1049), and `\label{alg:DMRG}` (L1053–1069);
  `diagram_input.tex` (L823–909).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_03333

open Matrix Complex
open scoped ComplexOrder Matrix.Norms.Frobenius

private lemma suffix_ind {n : ℕ} (P : (c : ℕ) → c ≤ n → Prop) (hn : P n le_rfl)
    (hstep : ∀ c (hc : c < n), P (c + 1) hc → P c hc.le) : ∀ (c : ℕ) (hc : c ≤ n), P c hc := by
  have aux : ∀ (m c : ℕ) (hc : c ≤ n), n - c = m → P c hc := by
    intro m; induction m with
    | zero =>
      intro c hc hm; have hcn : c = n := by omega
      subst hcn; exact hn
    | succ m ih =>
      intro c hc hm; have hlt : c < n := by omega
      exact hstep c hlt (ih (c + 1) hlt (by omega))
  exact fun c hc ↦ aux (n - c) c hc rfl

private lemma sum_pull4 {ι₁ ι₂ ι₃ ι₄ M : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [Fintype ι₄] [AddCommMonoid M] (f : ι₁ → ι₂ → ι₃ → ι₄ → M) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ d, ∑ a, ∑ b, ∑ c, f a b c d := by
  trans ∑ a, ∑ b, ∑ d, ∑ c, f a b c d
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  · trans ∑ a, ∑ d, ∑ b, ∑ c, f a b c d
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    · exact Finset.sum_comm

/-! ### 1. Mixed-canonical complex MPS gauge and prefix/suffix contractions -/

section MixedCanonical

/-- Left-isometric gauge condition at MPS site `p`:
`∑ s : Fin 2, (F.slice p s)ᴴ * F.slice p s = 1` (`sn-article.tex:1062`). -/
def IsLeftIsoAt {n : ℕ} {a : Fin (n + 1) → ℕ}
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (p : Fin n) : Prop :=
  ∑ s : Fin 2, (F.slice p s)ᴴ * F.slice p s = 1

@[simp, grind =] theorem isLeftIsoAt_iff {n : ℕ} {a : Fin (n + 1) → ℕ}
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (p : Fin n) :
    IsLeftIsoAt F p ↔ ∑ s : Fin 2, (F.slice p s)ᴴ * F.slice p s = 1 := Iff.rfl

theorem isLeftIsoAt_def {n : ℕ} {a : Fin (n + 1) → ℕ}
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (p : Fin n) :
    IsLeftIsoAt F p = (∑ s : Fin 2, (F.slice p s)ᴴ * F.slice p s = 1) :=
  propext (isLeftIsoAt_iff F p)

/-- Right-isometric gauge condition at MPS site `p`:
`∑ s : Fin 2, F.slice p s * (F.slice p s)ᴴ = 1` (`sn-article.tex:1062`). -/
def IsRightIsoAt {n : ℕ} {a : Fin (n + 1) → ℕ}
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (p : Fin n) : Prop :=
  ∑ s : Fin 2, F.slice p s * (F.slice p s)ᴴ = 1

@[simp, grind =] theorem isRightIsoAt_iff {n : ℕ} {a : Fin (n + 1) → ℕ}
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (p : Fin n) :
    IsRightIsoAt F p ↔ ∑ s : Fin 2, F.slice p s * (F.slice p s)ᴴ = 1 := Iff.rfl

theorem isRightIsoAt_def {n : ℕ} {a : Fin (n + 1) → ℕ}
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (p : Fin n) :
    IsRightIsoAt F p = (∑ s : Fin 2, F.slice p s * (F.slice p s)ᴴ = 1) :=
  propext (isRightIsoAt_iff F p)

/-- Mixed-canonical gauge condition centered at MPS site `i`: sites `p < i` are left-isometric
and sites `p > i` are right-isometric (`sn-article.tex:1062`). -/
def IsMixedCanonicalAt {n : ℕ} {a : Fin (n + 1) → ℕ}
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (i : Fin n) : Prop :=
  (∀ p : Fin n, p.1 < i.1 → IsLeftIsoAt F p) ∧ (∀ p : Fin n, i.1 < p.1 → IsRightIsoAt F p)

@[simp, grind =] theorem isMixedCanonicalAt_iff {n : ℕ} {a : Fin (n + 1) → ℕ}
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (i : Fin n) :
    IsMixedCanonicalAt F i ↔
      (∀ p : Fin n, p.1 < i.1 → IsLeftIsoAt F p) ∧
      (∀ p : Fin n, i.1 < p.1 → IsRightIsoAt F p) := Iff.rfl

theorem isMixedCanonicalAt_def {n : ℕ} {a : Fin (n + 1) → ℕ}
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (i : Fin n) :
    IsMixedCanonicalAt F i = ((∀ p : Fin n, p.1 < i.1 → IsLeftIsoAt F p) ∧
      (∀ p : Fin n, i.1 < p.1 → IsRightIsoAt F p)) :=
  propext (isMixedCanonicalAt_iff F i)

/-- Prefix Gram contraction identity: if all sites `p < c` are left-isometric, then summing
`(F.prefixMat c hc _)ᴴ * F.prefixMat c hc _` over prefix configurations `Fin c → Fin 2` is `1`. -/
theorem sum_conjTranspose_prefixMat_mul_eq_one {n : ℕ} {a : Fin (n + 1) → ℕ}
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (c : ℕ) (hc : c ≤ n)
    (hleft : ∀ p : Fin n, p.1 < c → IsLeftIsoAt F p) :
    ∑ x : Fin c → Fin 2,
      (F.prefixMat c hc (fun l ↦ if h : l.1 < c then x ⟨l.1, h⟩ else 0))ᴴ *
        F.prefixMat c hc (fun l ↦ if h : l.1 < c then x ⟨l.1, h⟩ else 0) = 1 := by
  induction c with
  | zero =>
    rw [Fintype.sum_unique]
    simp only [TensorTrain.TTDecomposition.prefixMat_zero, Matrix.conjTranspose_one,
      Matrix.mul_one]
  | succ c ih =>
    have hc' : c ≤ n := Nat.le_of_succ_le hc
    rw [← Equiv.sum_comp (Fin.snocEquiv fun _ : Fin (c + 1) ↦ Fin 2), Fintype.sum_prod_type]
    simp_rw [Fin.snocEquiv_apply]
    have hstep : ∀ (x' : Fin c → Fin 2) (s : Fin 2),
        F.prefixMat (c + 1) hc (fun l ↦
          if h : l.1 < c + 1 then Fin.snoc (α := fun _ ↦ Fin 2) x' s ⟨l.1, h⟩ else 0) =
        F.prefixMat c hc' (fun l ↦ if h : l.1 < c then x' ⟨l.1, h⟩ else 0) *
          F.slice ⟨c, hc⟩ s := fun x' s ↦ by
      rw [TensorTrain.TTDecomposition.prefixMat_succ]
      congr 1
      · refine F.prefixMat_eq_of_eq_lt c hc' fun q hq ↦ ?_
        rw [dite_eq_left_of_eq_true (eq_true (Nat.lt_succ_of_lt hq)),
          dite_eq_left_of_eq_true (eq_true hq)]
        exact Fin.snoc_castSucc (α := fun _ ↦ Fin 2) s x' ⟨q.1, hq⟩
      · congr 1
        rw [dite_eq_left_of_eq_true (eq_true (Nat.lt_succ_self c))]
        exact Fin.snoc_last (α := fun _ ↦ Fin 2) s x'
    simp_rw [hstep, Matrix.conjTranspose_mul]
    have hmid := ih hc' fun p hp ↦ hleft p (Nat.lt_succ_of_lt hp)
    have hpull : ∀ s : Fin 2,
        (∑ x' : Fin c → Fin 2,
          ((F.slice ⟨c, hc⟩ s)ᴴ *
            (F.prefixMat c hc' (fun l ↦ if h : l.1 < c then x' ⟨l.1, h⟩ else 0))ᴴ) *
          (F.prefixMat c hc' (fun l ↦ if h : l.1 < c then x' ⟨l.1, h⟩ else 0) *
            F.slice ⟨c, hc⟩ s)) =
        (F.slice ⟨c, hc⟩ s)ᴴ *
          (∑ x' : Fin c → Fin 2,
            (F.prefixMat c hc' (fun l ↦ if h : l.1 < c then x' ⟨l.1, h⟩ else 0))ᴴ *
              F.prefixMat c hc' (fun l ↦ if h : l.1 < c then x' ⟨l.1, h⟩ else 0)) *
          F.slice ⟨c, hc⟩ s := fun s ↦ by
      let M : (Fin c → Fin 2) →
          Matrix (Fin (a ⟨c, Nat.lt_succ_of_le hc'⟩))
            (Fin (a ⟨c, Nat.lt_succ_of_le hc'⟩)) ℂ := fun x' ↦
        (F.prefixMat c hc' (fun l ↦ if h : l.1 < c then x' ⟨l.1, h⟩ else 0))ᴴ *
          F.prefixMat c hc' (fun l ↦ if h : l.1 < c then x' ⟨l.1, h⟩ else 0)
      have hassoc : ∀ x' : Fin c → Fin 2,
          ((F.slice ⟨c, hc⟩ s)ᴴ *
            (F.prefixMat c hc' (fun l ↦ if h : l.1 < c then x' ⟨l.1, h⟩ else 0))ᴴ) *
          (F.prefixMat c hc' (fun l ↦ if h : l.1 < c then x' ⟨l.1, h⟩ else 0) *
            F.slice ⟨c, hc⟩ s) =
          (F.slice ⟨c, hc⟩ s)ᴴ * M x' * F.slice ⟨c, hc⟩ s := fun _ ↦ by
        simp only [M, Matrix.mul_assoc]
      simp_rw [hassoc]
      change (∑ x' : Fin c → Fin 2, (F.slice ⟨c, hc⟩ s)ᴴ * M x' * F.slice ⟨c, hc⟩ s) =
        (F.slice ⟨c, hc⟩ s)ᴴ * (∑ x' : Fin c → Fin 2, M x') * F.slice ⟨c, hc⟩ s
      ext α β
      simp only [Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun s _ ↦ hpull s, hmid]
    simp_rw [Matrix.mul_one]
    exact (isLeftIsoAt_iff F ⟨c, hc⟩).mp (hleft ⟨c, hc⟩ (Nat.lt_succ_self c))

private lemma sum_suffixMat_aux {n : ℕ} {a : Fin (n + 1) → ℕ}
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) :
    ∀ (m c : ℕ) (hc : c ≤ n), n - c = m →
      (∀ p : Fin n, c ≤ p.1 → IsRightIsoAt F p) →
      ∑ x : Fin (n - c) → Fin 2,
        F.suffixMat c hc (fun l ↦ if h : c ≤ l.1 then x ⟨l.1 - c, by omega⟩ else 0) *
          (F.suffixMat c hc (fun l ↦ if h : c ≤ l.1 then x ⟨l.1 - c, by omega⟩ else 0))ᴴ = 1 := by
  intro m; induction m with
  | zero =>
    intro c hc hm _
    have hcn : c = n := by omega
    subst c
    have : IsEmpty (Fin (n - n)) :=
      ⟨fun k ↦ Nat.not_lt_zero k.1 (lt_of_lt_of_eq k.2 (Nat.sub_self n))⟩
    rw [Fintype.sum_unique]
    simp [TensorTrain.TTDecomposition.suffixMat_last]
  | succ m ih =>
    intro c hc hm hright
    have hlt : c < n := by omega
    let e : Fin 2 × (Fin (n - (c + 1)) → Fin 2) ≃ (Fin (n - c) → Fin 2) :=
      { toFun := fun ⟨s, x'⟩ k ↦ if hk : k.1 = 0 then s else x' ⟨k.1 - 1, by omega⟩
        invFun := fun x ↦ (x ⟨0, by omega⟩, fun k ↦ x ⟨k.1 + 1, by omega⟩)
        left_inv := fun ⟨s, x'⟩ ↦ Prod.ext (by simp) (funext fun k ↦ by simp)
        right_inv := fun x ↦ funext fun k ↦ by
          by_cases hk : k.1 = 0
          · simp [hk, show (⟨0, by omega⟩ : Fin (n - c)) = k from Fin.ext hk.symm]
          · simp [hk, show k.1 - 1 + 1 = k.1 by omega] }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hstep : ∀ (s : Fin 2) (x' : Fin (n - (c + 1)) → Fin 2),
        F.suffixMat c hc
          (fun l ↦ if h : c ≤ l.1 then e (s, x') ⟨l.1 - c, by omega⟩ else 0) =
        F.slice ⟨c, hlt⟩ s * F.suffixMat (c + 1) hlt
          (fun l ↦ if h : c + 1 ≤ l.1 then x' ⟨l.1 - (c + 1), by omega⟩ else 0) := fun s x' ↦ by
      rw [TensorTrain.TTDecomposition.suffixMat_eq_slice_mul F c hlt]
      congr 1
      · simp [e]
      · refine F.suffixMat_eq_of_eq_ge (c + 1) hlt fun q hq ↦ ?_
        have hqc : c ≤ q.1 := by omega
        have hne : q.1 - c ≠ 0 := by omega
        rw [dite_eq_left_of_eq_true (eq_true hqc), dite_eq_left_of_eq_true (eq_true hq)]
        simp [e, hne, show q.1 - c - 1 = q.1 - (c + 1) by omega]
    simp_rw [hstep, Matrix.conjTranspose_mul]
    have hmid := ih (c + 1) hlt (by omega) fun p hp ↦ hright p (by omega)
    have hassoc : ∀ (s : Fin 2) (x' : Fin (n - (c + 1)) → Fin 2),
        (F.slice ⟨c, hlt⟩ s * F.suffixMat (c + 1) hlt
          (fun l ↦ if h : c + 1 ≤ l.1 then x' ⟨l.1 - (c + 1), by omega⟩ else 0)) *
        ((F.suffixMat (c + 1) hlt
          (fun l ↦ if h : c + 1 ≤ l.1 then x' ⟨l.1 - (c + 1), by omega⟩ else 0))ᴴ *
          (F.slice ⟨c, hlt⟩ s)ᴴ) =
        F.slice ⟨c, hlt⟩ s *
          (F.suffixMat (c + 1) hlt
            (fun l ↦ if h : c + 1 ≤ l.1 then x' ⟨l.1 - (c + 1), by omega⟩ else 0) *
            (F.suffixMat (c + 1) hlt
              (fun l ↦ if h : c + 1 ≤ l.1 then x' ⟨l.1 - (c + 1), by omega⟩ else 0))ᴴ) *
          (F.slice ⟨c, hlt⟩ s)ᴴ := fun _ _ ↦ by simp only [Matrix.mul_assoc]
    simp_rw [hassoc, ← Matrix.sum_mul, ← Matrix.mul_sum, hmid, Matrix.mul_one]
    exact (isRightIsoAt_iff F ⟨c, hlt⟩).mp (hright ⟨c, hlt⟩ le_rfl)

/-- Suffix Gram contraction identity: if all sites `p ≥ c` are right-isometric, then summing
`F.suffixMat c hc _ * (F.suffixMat c hc _)ᴴ` over suffix configurations `Fin (n - c) → Fin 2`
yields `1`. -/
theorem sum_suffixMat_mul_conjTranspose_eq_one {n : ℕ} {a : Fin (n + 1) → ℕ}
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (c : ℕ) (hc : c ≤ n)
    (hright : ∀ p : Fin n, c ≤ p.1 → IsRightIsoAt F p) :
    ∑ x : Fin (n - c) → Fin 2,
      F.suffixMat c hc (fun l ↦ if h : c ≤ l.1 then x ⟨l.1 - c, by omega⟩ else 0) *
        (F.suffixMat c hc (fun l ↦ if h : c ≤ l.1 then x ⟨l.1 - c, by omega⟩ else 0))ᴴ = 1 :=
  sum_suffixMat_aux F (n - c) c hc rfl hright

end MixedCanonical

/-! ### 2. Single-site core linearization and Born amplitude -/

section CoreLinearization

/-- Replace only the site-`i` MPS core of `F` with `C`. -/
def replaceSiteCore {n : ℕ} {a : Fin (n + 1) → ℕ}
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (i : Fin n)
    (C : Fin (a i.castSucc) → Fin 2 → Fin (a i.succ) → ℂ) :
    TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ where
  cores p α s β := if h : p = i then C (h ▸ α) s (h ▸ β) else F.cores p α s β

@[simp, grind =] theorem replaceSiteCore_cores_eq {n : ℕ} {a : Fin (n + 1) → ℕ}
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (i : Fin n)
    (C : Fin (a i.castSucc) → Fin 2 → Fin (a i.succ) → ℂ)
    (α : Fin (a i.castSucc)) (s : Fin 2) (β : Fin (a i.succ)) :
    (replaceSiteCore F i C).cores i α s β = C α s β := by simp [replaceSiteCore]

@[simp, grind =] theorem replaceSiteCore_cores_ne {n : ℕ} {a : Fin (n + 1) → ℕ}
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) {i p : Fin n} (hp : p ≠ i)
    (C : Fin (a i.castSucc) → Fin 2 → Fin (a i.succ) → ℂ)
    (α : Fin (a p.castSucc)) (s : Fin 2) (β : Fin (a p.succ)) :
    (replaceSiteCore F i C).cores p α s β = F.cores p α s β := by simp [replaceSiteCore, hp]

@[simp] theorem replaceSiteCore_self {n : ℕ} {a : Fin (n + 1) → ℕ}
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (i : Fin n) :
    replaceSiteCore F i (F.cores i) = F := by
  ext p α s β; by_cases hp : p = i
  · subst hp; simp
  · simp [hp]

@[simp] theorem slice_replaceSiteCore_ne {n : ℕ} {a : Fin (n + 1) → ℕ}
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) {i p : Fin n} (hp : p ≠ i)
    (C : Fin (a i.castSucc) → Fin 2 → Fin (a i.succ) → ℂ) (s : Fin 2) :
    (replaceSiteCore F i C).slice p s = F.slice p s := by ext α β; simp [hp]

private lemma prefixMat_replaceSiteCore_of_le {n : ℕ} {a : Fin (n + 1) → ℕ}
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (i : Fin n)
    (C : Fin (a i.castSucc) → Fin 2 → Fin (a i.succ) → ℂ)
    (c : ℕ) (hc : c ≤ n) (hci : c ≤ i.1) (x : Fin n → Fin 2) :
    (replaceSiteCore F i C).prefixMat c hc x = F.prefixMat c hc x := by
  induction c with
  | zero =>
    rw [TensorTrain.TTDecomposition.prefixMat_zero, TensorTrain.TTDecomposition.prefixMat_zero]
  | succ c ih =>
    have hne : (⟨c, hc⟩ : Fin n) ≠ i := fun h ↦ by have hv : c = i.1 := congrArg Fin.val h; omega
    rw [TensorTrain.TTDecomposition.prefixMat_succ, TensorTrain.TTDecomposition.prefixMat_succ,
      ih (Nat.le_of_succ_le hc) (Nat.le_of_succ_le hci), slice_replaceSiteCore_ne F hne]

private lemma suffixMat_replaceSiteCore_of_gt {n : ℕ} {a : Fin (n + 1) → ℕ}
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (i : Fin n)
    (C : Fin (a i.castSucc) → Fin 2 → Fin (a i.succ) → ℂ)
    (c : ℕ) (hc : c ≤ n) (hic : i.1 < c) (x : Fin n → Fin 2) :
    (replaceSiteCore F i C).suffixMat c hc x = F.suffixMat c hc x := by
  refine suffix_ind (fun c hc ↦ i.1 < c → (replaceSiteCore F i C).suffixMat c hc x =
      F.suffixMat c hc x) (fun _ ↦ by simp) (fun c hlt ih hic' ↦ ?_) c hc hic
  have hne : (⟨c, hlt⟩ : Fin n) ≠ i := fun h ↦ by have hv : c = i.1 := congrArg Fin.val h; omega
  rw [TensorTrain.TTDecomposition.suffixMat_eq_slice_mul _ c hlt,
    TensorTrain.TTDecomposition.suffixMat_eq_slice_mul _ c hlt,
    slice_replaceSiteCore_ne F hne, ih (Nat.lt_succ_of_lt hic')]

/-- Suffix product of contracted MPS transfer matrices from site `c ≤ n` to `n`. -/
def mpsBornSuffixMat {n : ℕ} {a : Fin (n + 1) → ℕ}
    (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (b : Fin n → Fin 2)
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (c : ℕ) (hc : c ≤ n) :
    Matrix (Fin (a ⟨c, Nat.lt_succ_of_le hc⟩)) (Fin (a ⟨n, Nat.lt_succ_self n⟩)) ℂ :=
  if hlt : c < n then mpsTransferMat U b F ⟨c, hlt⟩ * mpsBornSuffixMat U b F (c + 1) hlt
  else Matrix.of fun α β ↦ if α.1 = β.1 then 1 else 0
termination_by n - c
decreasing_by omega

@[simp, grind =] theorem mpsBornSuffixMat_last {n : ℕ} {a : Fin (n + 1) → ℕ}
    (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (b : Fin n → Fin 2)
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) :
    mpsBornSuffixMat U b F n le_rfl = 1 := by
  rw [mpsBornSuffixMat]; ext α β; simp [Matrix.one_apply, Fin.ext_iff]

theorem mpsBornSuffixMat_eq_mul {n : ℕ} {a : Fin (n + 1) → ℕ}
    (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (b : Fin n → Fin 2)
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (c : ℕ) (hc : c < n) :
    mpsBornSuffixMat U b F c hc.le =
      mpsTransferMat U b F ⟨c, hc⟩ * mpsBornSuffixMat U b F (c + 1) hc := by
  rw [mpsBornSuffixMat]; simp [hc]

theorem mpsBornPrefixMat_mul_mpsBornSuffixMat {n : ℕ} {a : Fin (n + 1) → ℕ}
    (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (b : Fin n → Fin 2)
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (c : ℕ) (hc : c ≤ n) :
    mpsBornPrefixMat U b F c hc * mpsBornSuffixMat U b F c hc =
      mpsBornPrefixMat U b F n le_rfl := by
  refine suffix_ind (fun c hc ↦ mpsBornPrefixMat U b F c hc * mpsBornSuffixMat U b F c hc =
      mpsBornPrefixMat U b F n le_rfl) (by rw [mpsBornSuffixMat_last, Matrix.mul_one])
    (fun c hlt ih ↦ ?_) c hc
  rw [mpsBornSuffixMat_eq_mul U b F c hlt, ← Matrix.mul_assoc, ← mpsBornPrefixMat_succ]; exact ih

private lemma mpsTransferMat_replaceSiteCore_ne {n : ℕ} {a : Fin (n + 1) → ℕ}
    (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (b : Fin n → Fin 2)
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) {i p : Fin n} (hp : p ≠ i)
    (C : Fin (a i.castSucc) → Fin 2 → Fin (a i.succ) → ℂ) :
    mpsTransferMat U b (replaceSiteCore F i C) p = mpsTransferMat U b F p := by
  ext α β; simp [mpsTransferMat_apply, hp]

private lemma mpsBornPrefixMat_replaceSiteCore_of_le {n : ℕ} {a : Fin (n + 1) → ℕ}
    (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (b : Fin n → Fin 2)
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (i : Fin n)
    (C : Fin (a i.castSucc) → Fin 2 → Fin (a i.succ) → ℂ)
    (c : ℕ) (hc : c ≤ n) (hci : c ≤ i.1) :
    mpsBornPrefixMat U b (replaceSiteCore F i C) c hc = mpsBornPrefixMat U b F c hc := by
  induction c with
  | zero => rw [mpsBornPrefixMat_zero, mpsBornPrefixMat_zero]
  | succ c ih =>
    have hne : (⟨c, hc⟩ : Fin n) ≠ i := fun h ↦ by have hv : c = i.1 := congrArg Fin.val h; omega
    rw [mpsBornPrefixMat_succ, mpsBornPrefixMat_succ,
      ih (Nat.le_of_succ_le hc) (Nat.le_of_succ_le hci),
      mpsTransferMat_replaceSiteCore_ne _ _ _ hne]

private lemma mpsBornSuffixMat_replaceSiteCore_of_gt {n : ℕ} {a : Fin (n + 1) → ℕ}
    (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (b : Fin n → Fin 2)
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (i : Fin n)
    (C : Fin (a i.castSucc) → Fin 2 → Fin (a i.succ) → ℂ)
    (c : ℕ) (hc : c ≤ n) (hic : i.1 < c) :
    mpsBornSuffixMat U b (replaceSiteCore F i C) c hc = mpsBornSuffixMat U b F c hc := by
  refine suffix_ind (fun c hc ↦ i.1 < c → mpsBornSuffixMat U b (replaceSiteCore F i C) c hc =
      mpsBornSuffixMat U b F c hc) (fun _ ↦ by simp) (fun c hlt ih hic' ↦ ?_) c hc hic
  have hne : (⟨c, hlt⟩ : Fin n) ≠ i := fun h ↦ by have hv : c = i.1 := congrArg Fin.val h; omega
  rw [mpsBornSuffixMat_eq_mul _ _ _ c hlt, mpsBornSuffixMat_eq_mul _ _ _ c hlt,
    mpsTransferMat_replaceSiteCore_ne _ _ _ hne, ih (Nat.lt_succ_of_lt hic')]

private lemma mpsBornPrefixMat_split_replaceSiteCore {n : ℕ} {a : Fin (n + 1) → ℕ}
    (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (b : Fin n → Fin 2)
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (i : Fin n)
    (C : Fin (a i.castSucc) → Fin 2 → Fin (a i.succ) → ℂ) :
    mpsBornPrefixMat U b (replaceSiteCore F i C) n le_rfl =
      mpsBornPrefixMat U b F i.1 i.2.le * mpsTransferMat U b (replaceSiteCore F i C) i *
        mpsBornSuffixMat U b F (i.1 + 1) i.2 := by
  rw [← mpsBornPrefixMat_mul_mpsBornSuffixMat U b (replaceSiteCore F i C) (i.1 + 1) i.2,
    mpsBornPrefixMat_succ,
    mpsBornPrefixMat_replaceSiteCore_of_le U b F i C i.1 i.2.le le_rfl,
    mpsBornSuffixMat_replaceSiteCore_of_gt U b F i C (i.1 + 1) i.2 (Nat.lt_succ_self i.1)]

/-- Site-`i` linear environment tensor for the Born amplitude `⟨b | U | φ⟩`
(`sn-article.tex:1046–1049`). -/
def mpsBornSiteEnv {n : ℕ} {a : Fin (n + 1) → ℕ} [NeZero (a 0)] [NeZero (a (Fin.last n))]
    (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (b : Fin n → Fin 2)
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (i : Fin n)
    (α : Fin (a i.castSucc)) (s : Fin 2) (β : Fin (a i.succ)) : ℂ :=
  mpsBornPrefixMat U b F i.1 i.2.le
      ⟨0, (by exact NeZero.pos (a 0) : 0 < a ⟨0, Nat.zero_lt_succ n⟩)⟩ α *
    U i (b i) s *
    mpsBornSuffixMat U b F (i.1 + 1) i.2 β
      ⟨0, (by exact NeZero.pos (a (Fin.last n)) : 0 < a ⟨n, Nat.lt_succ_self n⟩)⟩

@[simp] theorem mpsBornSiteEnv_replaceSiteCore {n : ℕ} {a : Fin (n + 1) → ℕ}
    [NeZero (a 0)] [NeZero (a (Fin.last n))]
    (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (b : Fin n → Fin 2)
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (i : Fin n)
    (C : Fin (a i.castSucc) → Fin 2 → Fin (a i.succ) → ℂ) :
    mpsBornSiteEnv U b (replaceSiteCore F i C) i = mpsBornSiteEnv U b F i := by
  ext α s β
  simp [mpsBornSiteEnv, mpsBornPrefixMat_replaceSiteCore_of_le,
    mpsBornSuffixMat_replaceSiteCore_of_gt]

/-- Single-site linearization of `mpsBornAmplitude` with respect to core `i`
(`sn-article.tex:1046–1049`). -/
theorem mpsBornAmplitude_replaceSiteCore {n : ℕ} {a : Fin (n + 1) → ℕ}
    [NeZero (a 0)] [NeZero (a (Fin.last n))]
    (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (b : Fin n → Fin 2)
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (i : Fin n)
    (C : Fin (a i.castSucc) → Fin 2 → Fin (a i.succ) → ℂ) :
    mpsBornAmplitude U b (replaceSiteCore F i C) =
      ∑ α : Fin (a i.castSucc), ∑ s : Fin 2, ∑ β : Fin (a i.succ),
        mpsBornSiteEnv U b F i α s β * C α s β := by
  rw [mpsBornAmplitude_def, mpsBornPrefixMat_split_replaceSiteCore]
  change (_ : Matrix (Fin (a ⟨0, Nat.zero_lt_succ n⟩))
      (Fin (a ⟨n, Nat.lt_succ_self n⟩)) ℂ)
    ⟨0, (by exact NeZero.pos (a 0) : 0 < a ⟨0, Nat.zero_lt_succ n⟩)⟩
    ⟨0, (by exact NeZero.pos (a (Fin.last n)) : 0 < a ⟨n, Nat.lt_succ_self n⟩)⟩ = _
  simp only [Matrix.mul_apply, mpsTransferMat_apply, replaceSiteCore_cores_eq, mpsBornSiteEnv]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring

end CoreLinearization

/-! ### 3. Environment Grams, normalization collapse, and NLL gradient -/

section EnvGramsAndGrad

/-- Left environment Gram matrix `∑ x_L, P_i(x_L)[0, ·]ᴴ P_i(x_L)[0, ·]` at site `i`. -/
def leftEnvGram {n : ℕ} {a : Fin (n + 1) → ℕ} [NeZero (a 0)]
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (i : Fin n) :
    Matrix (Fin (a i.castSucc)) (Fin (a i.castSucc)) ℂ :=
  Matrix.of fun α₁ α₂ ↦ ∑ xL : Fin i.1 → Fin 2,
    star (F.prefixMat i.1 i.2.le (fun l ↦ if h : l.1 < i.1 then xL ⟨l.1, h⟩ else 0)
      ⟨0, (by exact NeZero.pos (a 0) : 0 < a ⟨0, Nat.zero_lt_succ n⟩)⟩ α₁) *
    F.prefixMat i.1 i.2.le (fun l ↦ if h : l.1 < i.1 then xL ⟨l.1, h⟩ else 0)
      ⟨0, (by exact NeZero.pos (a 0) : 0 < a ⟨0, Nat.zero_lt_succ n⟩)⟩ α₂

/-- Right environment Gram matrix `∑ x_R, S_{i+1}(x_R)[·, 0] S_{i+1}(x_R)[·, 0]ᴴ` at site `i`. -/
def rightEnvGram {n : ℕ} {a : Fin (n + 1) → ℕ} [NeZero (a (Fin.last n))]
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (i : Fin n) :
    Matrix (Fin (a i.succ)) (Fin (a i.succ)) ℂ :=
  Matrix.of fun β₁ β₂ ↦ ∑ xR : Fin (n - (i.1 + 1)) → Fin 2,
    F.suffixMat (i.1 + 1) i.2
      (fun l ↦ if h : i.1 + 1 ≤ l.1 then xR ⟨l.1 - (i.1 + 1), by omega⟩ else 0)
      β₁ ⟨0, (by exact NeZero.pos (a (Fin.last n)) : 0 < a ⟨n, Nat.lt_succ_self n⟩)⟩ *
    star (F.suffixMat (i.1 + 1) i.2
      (fun l ↦ if h : i.1 + 1 ≤ l.1 then xR ⟨l.1 - (i.1 + 1), by omega⟩ else 0)
      β₂ ⟨0, (by exact NeZero.pos (a (Fin.last n)) : 0 < a ⟨n, Nat.lt_succ_self n⟩)⟩)

@[simp] theorem leftEnvGram_replaceSiteCore {n : ℕ} {a : Fin (n + 1) → ℕ} [NeZero (a 0)]
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (i : Fin n)
    (C : Fin (a i.castSucc) → Fin 2 → Fin (a i.succ) → ℂ) :
    leftEnvGram (replaceSiteCore F i C) i = leftEnvGram F i := by
  ext α₁ α₂; simp [leftEnvGram, prefixMat_replaceSiteCore_of_le]

@[simp] theorem rightEnvGram_replaceSiteCore {n : ℕ} {a : Fin (n + 1) → ℕ}
    [NeZero (a (Fin.last n))] (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (i : Fin n)
    (C : Fin (a i.castSucc) → Fin 2 → Fin (a i.succ) → ℂ) :
    rightEnvGram (replaceSiteCore F i C) i = rightEnvGram F i := by
  ext β₁ β₂; simp [rightEnvGram, suffixMat_replaceSiteCore_of_gt]

theorem leftEnvGram_eq_one {n : ℕ} {a : Fin (n + 1) → ℕ} [NeZero (a 0)]
    (ha0 : a 0 = 1) (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (i : Fin n)
    (hleft : ∀ p : Fin n, p.1 < i.1 → IsLeftIsoAt F p) :
    leftEnvGram F i = 1 := by
  have hsum := congrFun₂ (sum_conjTranspose_prefixMat_mul_eq_one F i.1 i.2.le hleft)
  ext α₁ α₂
  let j0 : Fin (a ⟨0, Nat.zero_lt_succ n⟩) :=
    ⟨0, (by exact NeZero.pos (a 0) : 0 < a ⟨0, Nat.zero_lt_succ n⟩)⟩
  have hsub : ∀ γ : Fin (a ⟨0, Nat.zero_lt_succ n⟩), γ = j0 := fun γ ↦
    Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_eq γ.2
      (by simpa only [show (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 from rfl] using ha0)))
  have he := hsum α₁ α₂
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] at he
  have hL : leftEnvGram F i α₁ α₂ =
      ∑ c : Fin i.1 → Fin 2, ∑ j : Fin (a ⟨0, Nat.zero_lt_succ n⟩),
        star (F.prefixMat i.1 i.2.le (fun l ↦ if h : l.1 < i.1 then c ⟨l.1, h⟩ else 0) j α₁) *
          F.prefixMat i.1 i.2.le (fun l ↦ if h : l.1 < i.1 then c ⟨l.1, h⟩ else 0) j α₂ := by
    simp only [leftEnvGram, Matrix.of_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hsingle : (∑ j : Fin (a ⟨0, Nat.zero_lt_succ n⟩),
        star (F.prefixMat i.1 i.2.le (fun l ↦ if h : l.1 < i.1 then c ⟨l.1, h⟩ else 0) j α₁) *
          F.prefixMat i.1 i.2.le (fun l ↦ if h : l.1 < i.1 then c ⟨l.1, h⟩ else 0) j α₂) =
        star (F.prefixMat i.1 i.2.le (fun l ↦ if h : l.1 < i.1 then c ⟨l.1, h⟩ else 0) j0 α₁) *
          F.prefixMat i.1 i.2.le (fun l ↦ if h : l.1 < i.1 then c ⟨l.1, h⟩ else 0) j0 α₂ :=
      Fintype.sum_eq_single j0 fun γ hγ ↦ False.elim (hγ (hsub γ))
    exact hsingle.symm
  exact hL.trans he

theorem rightEnvGram_eq_one {n : ℕ} {a : Fin (n + 1) → ℕ} [NeZero (a (Fin.last n))]
    (han : a (Fin.last n) = 1) (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (i : Fin n)
    (hright : ∀ p : Fin n, i.1 < p.1 → IsRightIsoAt F p) :
    rightEnvGram F i = 1 := by
  have hsum := congrFun₂ (sum_suffixMat_mul_conjTranspose_eq_one F (i.1 + 1) i.2
    fun p hp ↦ hright p (by omega))
  ext β₁ β₂
  let d0 : Fin (a ⟨n, Nat.lt_succ_self n⟩) :=
    ⟨0, (by exact NeZero.pos (a (Fin.last n)) : 0 < a ⟨n, Nat.lt_succ_self n⟩)⟩
  have hsub : ∀ δ : Fin (a ⟨n, Nat.lt_succ_self n⟩), δ = d0 := fun δ ↦
    Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_eq δ.2
      (by simpa only [show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from rfl]
        using han)))
  have he := hsum β₁ β₂
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] at he
  have hR : rightEnvGram F i β₁ β₂ =
      ∑ c : Fin (n - (i.1 + 1)) → Fin 2, ∑ j : Fin (a ⟨n, Nat.lt_succ_self n⟩),
        F.suffixMat (i.1 + 1) i.2
          (fun l ↦ if h : i.1 + 1 ≤ l.1 then c ⟨l.1 - (i.1 + 1), by omega⟩ else 0) β₁ j *
        star (F.suffixMat (i.1 + 1) i.2
          (fun l ↦ if h : i.1 + 1 ≤ l.1 then c ⟨l.1 - (i.1 + 1), by omega⟩ else 0) β₂ j) := by
    simp only [rightEnvGram, Matrix.of_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hsingle : (∑ j : Fin (a ⟨n, Nat.lt_succ_self n⟩),
        F.suffixMat (i.1 + 1) i.2
          (fun l ↦ if h : i.1 + 1 ≤ l.1 then c ⟨l.1 - (i.1 + 1), by omega⟩ else 0) β₁ j *
        star (F.suffixMat (i.1 + 1) i.2
          (fun l ↦ if h : i.1 + 1 ≤ l.1 then c ⟨l.1 - (i.1 + 1), by omega⟩ else 0) β₂ j)) =
        F.suffixMat (i.1 + 1) i.2
          (fun l ↦ if h : i.1 + 1 ≤ l.1 then c ⟨l.1 - (i.1 + 1), by omega⟩ else 0) β₁ d0 *
        star (F.suffixMat (i.1 + 1) i.2
          (fun l ↦ if h : i.1 + 1 ≤ l.1 then c ⟨l.1 - (i.1 + 1), by omega⟩ else 0) β₂ d0) :=
      Fintype.sum_eq_single d0 fun δ hδ ↦ False.elim (hδ (hsub δ))
    exact hsingle.symm
  exact hR.trans he

private def splitSiteEquiv (n : ℕ) (i : Fin n) :
    (Fin i.1 → Fin 2) × Fin 2 × (Fin (n - (i.1 + 1)) → Fin 2) ≃ (Fin n → Fin 2) where
  toFun p l :=
    if hL : l.1 < i.1 then p.1 ⟨l.1, hL⟩
    else if hR : i.1 + 1 ≤ l.1 then p.2.2 ⟨l.1 - (i.1 + 1), by omega⟩
    else p.2.1
  invFun x := (fun l ↦ x ⟨l.1, by omega⟩, x i, fun l ↦ x ⟨i.1 + 1 + l.1, by omega⟩)
  left_inv p := by
    rcases p with ⟨xL, s, xR⟩
    refine Prod.ext (funext fun k ↦ by simp [k.2]) (Prod.ext (by simp) (funext fun k ↦ ?_))
    simp [show ¬ (i.1 + 1 + k.1 < i.1) by omega]
  right_inv x := funext fun l ↦ by
    by_cases hL : l.1 < i.1
    · simp [hL]
    · by_cases hR : i.1 + 1 ≤ l.1
      · simp [hL, hR, show i.1 + 1 + (l.1 - (i.1 + 1)) = l.1 by omega]
      · have hli : l = i := Fin.ext (by omega)
        simp [hli]

private lemma eval_replaceSiteCore_split {n : ℕ} {a : Fin (n + 1) → ℕ}
    [NeZero (a 0)] [NeZero (a (Fin.last n))]
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (i : Fin n)
    (C : Fin (a i.castSucc) → Fin 2 → Fin (a i.succ) → ℂ)
    (xL : Fin i.1 → Fin 2) (s : Fin 2) (xR : Fin (n - (i.1 + 1)) → Fin 2) :
    (replaceSiteCore F i C).eval (splitSiteEquiv n i (xL, s, xR)) =
      ∑ α : Fin (a i.castSucc), ∑ β : Fin (a i.succ),
        F.prefixMat i.1 i.2.le (fun l ↦ if h : l.1 < i.1 then xL ⟨l.1, h⟩ else 0)
          ⟨0, (by exact NeZero.pos (a 0) : 0 < a ⟨0, Nat.zero_lt_succ n⟩)⟩ α * C α s β *
        F.suffixMat (i.1 + 1) i.2
          (fun l ↦ if h : i.1 + 1 ≤ l.1 then xR ⟨l.1 - (i.1 + 1), by omega⟩ else 0)
          β ⟨0, (by exact NeZero.pos (a (Fin.last n)) : 0 < a ⟨n, Nat.lt_succ_self n⟩)⟩ := by
  rw [TensorTrain.TTDecomposition.eval_eq_sum_prefix_slice_suffix _ i]
  have hs : splitSiteEquiv n i (xL, s, xR) i = s := by simp [splitSiteEquiv]
  have hp : (replaceSiteCore F i C).prefixMat i.1 i.2.le (splitSiteEquiv n i (xL, s, xR)) =
      F.prefixMat i.1 i.2.le (fun l ↦ if h : l.1 < i.1 then xL ⟨l.1, h⟩ else 0) := by
    rw [prefixMat_replaceSiteCore_of_le F i C i.1 i.2.le le_rfl]
    refine F.prefixMat_eq_of_eq_lt i.1 i.2.le fun q hq ↦ ?_
    simp [splitSiteEquiv, hq, Fin.lt_def.mpr hq]
  have hq : (replaceSiteCore F i C).suffixMat (i.1 + 1) i.2 (splitSiteEquiv n i (xL, s, xR)) =
      F.suffixMat (i.1 + 1) i.2
        (fun l ↦ if h : i.1 + 1 ≤ l.1 then xR ⟨l.1 - (i.1 + 1), by omega⟩ else 0) := by
    rw [suffixMat_replaceSiteCore_of_gt F i C (i.1 + 1) i.2 (Nat.lt_succ_self i.1)]
    refine F.suffixMat_eq_of_eq_ge (i.1 + 1) i.2 fun q hq ↦ ?_
    have hiq : i < q := Fin.lt_def.mpr (by omega)
    simp [splitSiteEquiv, hq, hiq, lt_asymm hiq]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [hp, hq, hs, replaceSiteCore_cores_eq]

private lemma sum_split_prod_inner {XL XR A B : Type*}
    [Fintype XL] [Fintype XR] [Fintype A] [Fintype B]
    (p : XL → A → ℂ) (q : XR → B → ℂ) (C H : A → B → ℂ) :
    (∑ xL : XL, ∑ xR : XR,
      star (∑ α₁ : A, ∑ β₁ : B, p xL α₁ * C α₁ β₁ * q xR β₁) *
        (∑ α₂ : A, ∑ β₂ : B, p xL α₂ * H α₂ β₂ * q xR β₂)) =
      ∑ α₂ : A, ∑ β₂ : B, ∑ α₁ : A, ∑ β₁ : B,
        (∑ xL : XL, star (p xL α₁) * p xL α₂) * star (C α₁ β₁) *
          (∑ xR : XR, q xR β₂ * star (q xR β₁)) * H α₂ β₂ := by
  have hterm : ∀ z : XL × XR,
      star (∑ α₁ : A, ∑ β₁ : B, p z.1 α₁ * C α₁ β₁ * q z.2 β₁) *
        (∑ α₂ : A, ∑ β₂ : B, p z.1 α₂ * H α₂ β₂ * q z.2 β₂) =
      ∑ α₂ : A, ∑ β₂ : B, ∑ α₁ : A, ∑ β₁ : B,
        (star (p z.1 α₁) * p z.1 α₂) * star (C α₁ β₁) *
          (q z.2 β₂ * star (q z.2 β₁)) * H α₂ β₂ := fun z ↦ by
    simp_rw [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    conv_lhs => rw [sum_pull4, sum_pull4]
    refine Finset.sum_congr rfl fun α₂ _ ↦ Finset.sum_congr rfl fun β₂ _ ↦
      Finset.sum_congr rfl fun α₁ _ ↦ Finset.sum_congr rfl fun β₁ _ ↦ by ring
  rw [← Fintype.sum_prod_type']
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hs1 : (∑ α₂ : A, ∑ z : XL × XR, ∑ β₂ : B, ∑ α₁ : A, ∑ β₁ : B,
      (star (p z.1 α₁) * p z.1 α₂) * star (C α₁ β₁) *
        (q z.2 β₂ * star (q z.2 β₁)) * H α₂ β₂) =
      ∑ α₂ : A, ∑ β₂ : B, ∑ α₁ : A, ∑ β₁ : B, ∑ z : XL × XR,
        (star (p z.1 α₁) * p z.1 α₂) * star (C α₁ β₁) *
          (q z.2 β₂ * star (q z.2 β₁)) * H α₂ β₂ :=
    Finset.sum_congr rfl fun α₂ _ ↦ (sum_pull4 fun β₂ α₁ β₁ (z : XL × XR) ↦
      (star (p z.1 α₁) * p z.1 α₂) * star (C α₁ β₁) *
        (q z.2 β₂ * star (q z.2 β₁)) * H α₂ β₂).symm
  rw [hs1]
  refine Finset.sum_congr rfl fun α₂ _ ↦ Finset.sum_congr rfl fun β₂ _ ↦
    Finset.sum_congr rfl fun α₁ _ ↦ Finset.sum_congr rfl fun β₁ _ ↦ ?_
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma sum_star_eval_mul_eval {n : ℕ} {a : Fin (n + 1) → ℕ}
    [NeZero (a 0)] [NeZero (a (Fin.last n))]
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (i : Fin n)
    (C H : Fin (a i.castSucc) → Fin 2 → Fin (a i.succ) → ℂ) :
    (∑ x : Fin n → Fin 2,
      star ((replaceSiteCore F i C).eval x) * (replaceSiteCore F i H).eval x) =
      ∑ α : Fin (a i.castSucc), ∑ s : Fin 2, ∑ β : Fin (a i.succ),
        star ((leftEnvGram F i * Matrix.of (fun α' β' ↦ C α' s β') * rightEnvGram F i) α β) *
          H α s β := by
  rw [← Equiv.sum_comp (splitSiteEquiv n i), Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, eval_replaceSiteCore_split]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  let p : (Fin i.1 → Fin 2) → Fin (a i.castSucc) → ℂ := fun xL α ↦
    F.prefixMat i.1 i.2.le (fun l ↦ if h : l.1 < i.1 then xL ⟨l.1, h⟩ else 0)
      ⟨0, (by exact NeZero.pos (a 0) : 0 < a ⟨0, Nat.zero_lt_succ n⟩)⟩ α
  let q : (Fin (n - (i.1 + 1)) → Fin 2) → Fin (a i.succ) → ℂ := fun xR β ↦
    F.suffixMat (i.1 + 1) i.2
      (fun l ↦ if h : i.1 + 1 ≤ l.1 then xR ⟨l.1 - (i.1 + 1), by omega⟩ else 0)
      β ⟨0, (by exact NeZero.pos (a (Fin.last n)) : 0 < a ⟨n, Nat.lt_succ_self n⟩)⟩
  change (∑ xL, ∑ xR,
      star (∑ α₁, ∑ β₁, p xL α₁ * C α₁ s β₁ * q xR β₁) *
        (∑ α₂, ∑ β₂, p xL α₂ * H α₂ s β₂ * q xR β₂)) = _
  rw [sum_split_prod_inner p q (fun α β ↦ C α s β) (fun α β ↦ H α s β)]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  simp_rw [← Finset.sum_mul]
  congr 1
  simp only [Matrix.mul_apply, Matrix.of_apply, leftEnvGram, rightEnvGram, star_sum, star_mul',
    star_star]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α₁ _ ↦ Finset.sum_congr rfl fun β₁ _ ↦ ?_
  dsimp only [p, q]
  refine Finset.sum_congr rfl fun xL _ ↦ Finset.sum_congr rfl fun xR _ ↦ by ring

/-- **Canonical normalization collapse**: in mixed-canonical form centered at site `i` with unit
boundary bond ranks, `mpsNormalization F` reduces to the squared Frobenius norm of core `i`
(`sn-article.tex:1041–1044, 1062`). -/
theorem mpsNormalization_eq_core_normSq_of_mixedCanonical {n : ℕ} {a : Fin (n + 1) → ℕ}
    [NeZero (a 0)] [NeZero (a (Fin.last n))] (ha0 : a 0 = 1) (han : a (Fin.last n) = 1)
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (i : Fin n)
    (hmix : IsMixedCanonicalAt F i) :
    mpsNormalization F =
      ∑ α : Fin (a i.castSucc), ∑ s : Fin 2, ∑ β : Fin (a i.succ), ‖F.cores i α s β‖ ^ 2 := by
  have hnorm : ((mpsNormalization F : ℝ) : ℂ) =
      ∑ x : Fin n → Fin 2, star (F.eval x) * F.eval x := by
    rw [mpsNormalization_def, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have hid := sum_star_eval_mul_eval F i (F.cores i) (F.cores i)
  have hmat : ∀ s : Fin 2,
      leftEnvGram F i * Matrix.of (fun α' β' ↦ F.cores i α' s β') * rightEnvGram F i =
        Matrix.of (fun α' β' ↦ F.cores i α' s β') := fun s ↦ by
    rw [leftEnvGram_eq_one ha0 F i hmix.1, rightEnvGram_eq_one han F i hmix.2,
      Matrix.one_mul, Matrix.mul_one]
  simp only [replaceSiteCore_self, hmat, Matrix.of_apply] at hid
  have hc : ((mpsNormalization F : ℝ) : ℂ) =
      ((∑ α : Fin (a i.castSucc), ∑ s : Fin 2, ∑ β : Fin (a i.succ),
        ‖F.cores i α s β‖ ^ 2 : ℝ) : ℂ) := by
    rw [hnorm, hid, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun α _ ↦ by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun s _ ↦ by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  exact Complex.ofReal_injective hc

/-- Continuous `ℝ`-linear functional representing the real Frobenius inner product
`Re ∑ α s β, star (G α s β) * H α s β` on single-site MPS cores at site `i`. -/
def siteCoreRealInnerCLM {n : ℕ} {a : Fin (n + 1) → ℕ} (i : Fin n)
    (G : Fin (a i.castSucc) → Fin 2 → Fin (a i.succ) → ℂ) :
    (Fin (a i.castSucc) → Fin 2 → Fin (a i.succ) → ℂ) →L[ℝ] ℝ where
  toFun H := ∑ α : Fin (a i.castSucc), ∑ s : Fin 2, ∑ β : Fin (a i.succ),
    (star (G α s β) * H α s β).re
  map_add' H₁ H₂ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c H := by
    simp only [Pi.smul_apply, Complex.real_smul, RingHom.id_apply, smul_eq_mul]
    simp_rw [mul_left_comm (star _) (c : ℂ), Complex.re_ofReal_mul, ← Finset.mul_sum]
  cont := by
    refine continuous_finsetSum _ fun α _ ↦ continuous_finsetSum _ fun s _ ↦
      continuous_finsetSum _ fun β _ ↦ Complex.continuous_re.comp <|
        continuous_const.mul ((continuous_apply β).comp ((continuous_apply s).comp
          (continuous_apply α)))

@[simp, grind =] theorem siteCoreRealInnerCLM_apply {n : ℕ} {a : Fin (n + 1) → ℕ} (i : Fin n)
    (G H : Fin (a i.castSucc) → Fin 2 → Fin (a i.succ) → ℂ) :
    siteCoreRealInnerCLM i G H = ∑ α : Fin (a i.castSucc), ∑ s : Fin 2, ∑ β : Fin (a i.succ),
      (star (G α s β) * H α s β).re := by rfl

/-- Single-site NLL gradient at core `i` with respect to the real Frobenius inner product
`Re ∑ α s β, star (G α s β) * H α s β` (`sn-article.tex:1034, 1063`). -/
noncomputable def mpsNLLCoreGrad {n B : ℕ} {a : Fin (n + 1) → ℕ}
    [NeZero (a 0)] [NeZero (a (Fin.last n))]
    (U_samples : Fin B → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (b_samples : Fin B → Fin n → Fin 2)
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (i : Fin n) :
    Fin (a i.castSucc) → Fin 2 → Fin (a i.succ) → ℂ :=
  fun α s β ↦
    -((1 / (B : ℝ) : ℝ) : ℂ) * ∑ j : Fin B,
      ((2 / ‖mpsBornAmplitude (U_samples j) (b_samples j) F‖ ^ 2 : ℝ) : ℂ) *
        mpsBornAmplitude (U_samples j) (b_samples j) F *
        star (mpsBornSiteEnv (U_samples j) (b_samples j) F i α s β) +
    ((2 / mpsNormalization F : ℝ) : ℂ) *
      (leftEnvGram F i * Matrix.of (fun α' β' ↦ F.cores i α' s β') * rightEnvGram F i) α β

/-- Under mixed-canonical gauge at site `i` with unit boundary bond ranks, the `log Z` term of
`mpsNLLCoreGrad` simplifies to `(2 / mpsNormalization F) • F.cores i`. -/
theorem mpsNLLCoreGrad_eq_of_mixedCanonical {n B : ℕ} {a : Fin (n + 1) → ℕ}
    [NeZero (a 0)] [NeZero (a (Fin.last n))] (ha0 : a 0 = 1) (han : a (Fin.last n) = 1)
    (U_samples : Fin B → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (b_samples : Fin B → Fin n → Fin 2)
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (i : Fin n)
    (hmix : IsMixedCanonicalAt F i) :
    mpsNLLCoreGrad U_samples b_samples F i = fun α s β ↦
      -((1 / (B : ℝ) : ℝ) : ℂ) * ∑ j : Fin B,
        ((2 / ‖mpsBornAmplitude (U_samples j) (b_samples j) F‖ ^ 2 : ℝ) : ℂ) *
          mpsBornAmplitude (U_samples j) (b_samples j) F *
          star (mpsBornSiteEnv (U_samples j) (b_samples j) F i α s β) +
      ((2 / mpsNormalization F) • F.cores i) α s β := by
  funext α s β
  have hmat : leftEnvGram F i * Matrix.of (fun α' β' ↦ F.cores i α' s β') * rightEnvGram F i =
      Matrix.of (fun α' β' ↦ F.cores i α' s β') := by
    rw [leftEnvGram_eq_one ha0 F i hmix.1, rightEnvGram_eq_one han F i hmix.2,
      Matrix.one_mul, Matrix.mul_one]
  simp only [mpsNLLCoreGrad, hmat, Matrix.of_apply, Pi.smul_apply, Complex.real_smul]

private def clmMulLeft (c : ℂ) : ℂ →L[ℝ] ℂ where
  toFun z := c * z
  map_add' _ _ := mul_add _ _ _
  map_smul' r z := by simp [Complex.real_smul, mul_left_comm]
  cont := continuous_const.mul continuous_id

private lemma hasFDerivAt_norm_sq_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℂ) (x : E) :
    HasFDerivAt (fun y ↦ ‖L y‖ ^ 2)
      ((2 : ℝ) • Complex.reCLM.comp ((clmMulLeft (star (L x))).comp L)) x := by
  let g₁ : E →L[ℝ] ℝ := Complex.reCLM.comp L
  let g₂ : E →L[ℝ] ℝ := Complex.imCLM.comp L
  have heq : (fun y ↦ ‖L y‖ ^ 2) = fun y ↦ g₁ y * g₁ y + g₂ y * g₂ y := funext fun y ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; rfl
  rw [heq]
  refine ((g₁.hasFDerivAt.mul g₁.hasFDerivAt).add
    (g₂.hasFDerivAt.mul g₂.hasFDerivAt)).congr_fderiv ?_
  ext h
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, clmMulLeft, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, g₁, g₂, smul_eq_mul, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im]
  ring

private noncomputable def bornAmpCLM {n : ℕ} {a : Fin (n + 1) → ℕ}
    [NeZero (a 0)] [NeZero (a (Fin.last n))]
    (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (b : Fin n → Fin 2)
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (i : Fin n) :
    (Fin (a i.castSucc) → Fin 2 → Fin (a i.succ) → ℂ) →L[ℝ] ℂ where
  toFun C := ∑ α : Fin (a i.castSucc), ∑ s : Fin 2, ∑ β : Fin (a i.succ),
    mpsBornSiteEnv U b F i α s β * C α s β
  map_add' C₁ C₂ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r C := by
    simp only [Pi.smul_apply, Complex.real_smul, RingHom.id_apply]
    simp_rw [mul_left_comm (mpsBornSiteEnv _ _ _ _ _ _ _) (r : ℂ), ← Finset.mul_sum]
  cont := by
    refine continuous_finsetSum _ fun α _ ↦ continuous_finsetSum _ fun s _ ↦
      continuous_finsetSum _ fun β _ ↦ continuous_const.mul
        ((continuous_apply β).comp ((continuous_apply s).comp (continuous_apply α)))

private def evalSiteCLM {n : ℕ} {a : Fin (n + 1) → ℕ} [NeZero (a 0)] [NeZero (a (Fin.last n))]
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (i : Fin n)
    (x : Fin n → Fin 2) :
    (Fin (a i.castSucc) → Fin 2 → Fin (a i.succ) → ℂ) →L[ℝ] ℂ where
  toFun C := ∑ α : Fin (a i.castSucc), ∑ β : Fin (a i.succ),
    F.prefixMat i.1 i.2.le x
      ⟨0, (by exact NeZero.pos (a 0) : 0 < a ⟨0, Nat.zero_lt_succ n⟩)⟩ α * C α (x i) β *
      F.suffixMat (i.1 + 1) i.2 x β
        ⟨0, (by exact NeZero.pos (a (Fin.last n)) : 0 < a ⟨n, Nat.lt_succ_self n⟩)⟩
  map_add' C₁ C₂ := by simp [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' r C := by
    simp only [Pi.smul_apply, Complex.real_smul, RingHom.id_apply]
    have hm : ∀ α β, F.prefixMat i.1 i.2.le x
        ⟨0, (by exact NeZero.pos (a 0) : 0 < a ⟨0, Nat.zero_lt_succ n⟩)⟩ α *
        ((r : ℂ) * C α (x i) β) * F.suffixMat (i.1 + 1) i.2 x β
        ⟨0, (by exact NeZero.pos (a (Fin.last n)) : 0 < a ⟨n, Nat.lt_succ_self n⟩)⟩ =
        (r : ℂ) * (F.prefixMat i.1 i.2.le x
          ⟨0, (by exact NeZero.pos (a 0) : 0 < a ⟨0, Nat.zero_lt_succ n⟩)⟩ α *
          C α (x i) β * F.suffixMat (i.1 + 1) i.2 x β
          ⟨0, (by exact NeZero.pos (a (Fin.last n)) : 0 < a ⟨n, Nat.lt_succ_self n⟩)⟩) :=
      fun _ _ ↦ by ring
    simp_rw [hm, ← Finset.mul_sum]
  cont := by
    refine continuous_finsetSum _ fun α _ ↦ continuous_finsetSum _ fun β _ ↦ ?_
    have hc : Continuous (fun C : Fin (a i.castSucc) → Fin 2 → Fin (a i.succ) → ℂ ↦
        C α (x i) β) :=
      (continuous_apply β).comp ((continuous_apply (x i)).comp (continuous_apply α))
    exact (continuous_const.mul hc).mul continuous_const

private lemma evalSiteCLM_apply_eq {n : ℕ} {a : Fin (n + 1) → ℕ}
    [NeZero (a 0)] [NeZero (a (Fin.last n))]
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (i : Fin n)
    (C : Fin (a i.castSucc) → Fin 2 → Fin (a i.succ) → ℂ) (x : Fin n → Fin 2) :
    evalSiteCLM F i x C = (replaceSiteCore F i C).eval x := by
  symm
  rw [TensorTrain.TTDecomposition.eval_eq_sum_prefix_slice_suffix _ i x,
    prefixMat_replaceSiteCore_of_le F i C i.1 i.2.le le_rfl x,
    suffixMat_replaceSiteCore_of_gt F i C (i.1 + 1) i.2 (Nat.lt_succ_self i.1)]
  simp only [evalSiteCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, replaceSiteCore_cores_eq]
  rfl

/-- Exact Fréchet derivative of `C' ↦ mpsNLL U_samples b_samples (replaceSiteCore F i C')` at
`C`, represented via
`siteCoreRealInnerCLM i (mpsNLLCoreGrad U_samples b_samples (replaceSiteCore F i C) i)`. -/
theorem hasFDerivAt_mpsNLL_replaceSiteCore {n B : ℕ} {a : Fin (n + 1) → ℕ}
    [NeZero (a 0)] [NeZero (a (Fin.last n))]
    (U_samples : Fin B → Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (b_samples : Fin B → Fin n → Fin 2)
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (i : Fin n)
    (C : Fin (a i.castSucc) → Fin 2 → Fin (a i.succ) → ℂ)
    (hamp : ∀ j, mpsBornAmplitude (U_samples j) (b_samples j) (replaceSiteCore F i C) ≠ 0)
    (hZ : 0 < mpsNormalization (replaceSiteCore F i C)) :
    HasFDerivAt (fun C' ↦ mpsNLL U_samples b_samples (replaceSiteCore F i C'))
      (siteCoreRealInnerCLM i
        (mpsNLLCoreGrad U_samples b_samples (replaceSiteCore F i C) i)) C := by
  have hlog_amp : ∀ j : Fin B,
      HasFDerivAt (fun C' ↦
        Real.log (‖mpsBornAmplitude (U_samples j) (b_samples j) (replaceSiteCore F i C')‖ ^ 2))
        ((‖mpsBornAmplitude (U_samples j) (b_samples j) (replaceSiteCore F i C)‖ ^ 2)⁻¹ •
          ((2 : ℝ) • Complex.reCLM.comp ((clmMulLeft (star (bornAmpCLM (U_samples j)
            (b_samples j) F i C))).comp (bornAmpCLM (U_samples j) (b_samples j) F i)))) C :=
    fun j ↦ by
      let L := bornAmpCLM (U_samples j) (b_samples j) F i
      have hfun : (fun C' ↦
          Real.log (‖mpsBornAmplitude (U_samples j) (b_samples j) (replaceSiteCore F i C')‖ ^ 2)) =
          Real.log ∘ (fun C' ↦ ‖L C'‖ ^ 2) := funext fun C' ↦ by
        simp [L, bornAmpCLM, mpsBornAmplitude_replaceSiteCore]
      have hLc : L C = mpsBornAmplitude (U_samples j) (b_samples j) (replaceSiteCore F i C) := by
        simp [L, bornAmpCLM, mpsBornAmplitude_replaceSiteCore]
      have hne : ‖L C‖ ^ 2 ≠ 0 := by rw [hLc]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hamp j))
      rw [hfun, ← hLc]
      exact (Real.hasDerivAt_log hne).comp_hasFDerivAt C (hasFDerivAt_norm_sq_clm L C)
  have hZ_sum : HasFDerivAt (fun C' ↦ mpsNormalization (replaceSiteCore F i C'))
      (∑ x : Fin n → Fin 2, (2 : ℝ) • Complex.reCLM.comp
        ((clmMulLeft (star (evalSiteCLM F i x C))).comp (evalSiteCLM F i x))) C := by
    have hfun : (fun C' ↦ mpsNormalization (replaceSiteCore F i C')) =
        fun C' ↦ ∑ x : Fin n → Fin 2, ‖evalSiteCLM F i x C'‖ ^ 2 := funext fun C' ↦ by
      simp [mpsNormalization_def, evalSiteCLM_apply_eq]
    rw [hfun]
    exact HasFDerivAt.fun_sum fun x _ ↦ hasFDerivAt_norm_sq_clm (evalSiteCLM F i x) C
  have hlog_Z := (Real.hasDerivAt_log hZ.ne').comp_hasFDerivAt C hZ_sum
  have hNLL_fun : (fun C' ↦ mpsNLL U_samples b_samples (replaceSiteCore F i C')) =
      (fun C' ↦ -(1 / (B : ℝ)) * ∑ j : Fin B,
        Real.log (‖mpsBornAmplitude (U_samples j) (b_samples j) (replaceSiteCore F i C')‖ ^ 2)) +
      (fun C' ↦ Real.log (mpsNormalization (replaceSiteCore F i C'))) := funext fun C' ↦ by
    rw [mpsNLL_def]; rfl
  rw [hNLL_fun]
  refine (((HasFDerivAt.fun_sum fun j _ ↦ hlog_amp j).const_mul
    (-(1 / (B : ℝ)))).add hlog_Z).congr_fderiv ?_
  ext H
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
    clmMulLeft, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul,
    siteCoreRealInnerCLM_apply, mpsNLLCoreGrad, leftEnvGram_replaceSiteCore,
    rightEnvGram_replaceSiteCore, mpsBornSiteEnv_replaceSiteCore, replaceSiteCore_cores_eq]
  simp_rw [star_add, add_mul, Complex.add_re, Finset.sum_add_distrib]
  congr 1
  · have hterm : ∀ α s β,
        (star (-((1 / (B : ℝ) : ℝ) : ℂ) * ∑ j : Fin B,
          ((2 / ‖mpsBornAmplitude (U_samples j) (b_samples j) (replaceSiteCore F i C)‖ ^ 2 :
              ℝ) : ℂ) *
            mpsBornAmplitude (U_samples j) (b_samples j) (replaceSiteCore F i C) *
            star (mpsBornSiteEnv (U_samples j) (b_samples j) F i α s β)) * H α s β).re =
        ∑ j : Fin B, -(1 / (B : ℝ)) *
          (2 / ‖mpsBornAmplitude (U_samples j) (b_samples j) (replaceSiteCore F i C)‖ ^ 2) *
          (star (mpsBornAmplitude (U_samples j) (b_samples j) (replaceSiteCore F i C)) *
            (mpsBornSiteEnv (U_samples j) (b_samples j) F i α s β * H α s β)).re := fun α s β ↦ by
      simp only [star_mul', star_neg, star_sum, Complex.star_def, Complex.conj_ofReal,
        Finset.mul_sum, Finset.sum_mul, neg_mul, Complex.neg_re, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      simp only [mul_assoc]
      rw [Complex.conj_conj, ← mul_assoc ((1 / (B : ℝ) : ℝ) : ℂ), ← Complex.ofReal_mul,
        Complex.re_ofReal_mul, mul_assoc]
    simp_rw [hterm]
    rw [sum_pull4, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [mul_assoc (-(1 / (B : ℝ))), ← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum]
    simp only [bornAmpCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      mpsBornAmplitude_replaceSiteCore]
    ring
  · have htermZ : ∀ α s β,
        (star (((2 / mpsNormalization (replaceSiteCore F i C) : ℝ) : ℂ) *
          (leftEnvGram F i * Matrix.of (fun α' β' ↦ C α' s β') * rightEnvGram F i) α β) *
          H α s β).re =
        (2 / mpsNormalization (replaceSiteCore F i C)) *
          (star ((leftEnvGram F i * Matrix.of (fun α' β' ↦ C α' s β') * rightEnvGram F i) α β) *
            H α s β).re := fun α s β ↦ by
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul,
        ← Complex.star_def]
    have hZ_eq1 : (∑ α : Fin (a i.castSucc), ∑ s : Fin 2, ∑ β : Fin (a i.succ),
        (star (((2 / mpsNormalization (replaceSiteCore F i C) : ℝ) : ℂ) *
          (leftEnvGram F i * Matrix.of (fun α' β' ↦ C α' s β') * rightEnvGram F i) α β) *
          H α s β).re) =
        ∑ α : Fin (a i.castSucc), ∑ s : Fin 2, ∑ β : Fin (a i.succ),
          (2 / mpsNormalization (replaceSiteCore F i C)) *
            (star ((leftEnvGram F i * Matrix.of (fun α' β' ↦ C α' s β') * rightEnvGram F i) α β) *
              H α s β).re :=
      Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun s _ ↦
        Finset.sum_congr rfl fun β _ ↦ htermZ α s β
    rw [hZ_eq1]
    simp_rw [← Finset.mul_sum, ← Complex.re_sum, ← sum_star_eval_mul_eval F i C H,
      evalSiteCLM_apply_eq, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring

/-- Specialization of `hasFDerivAt_mpsNLL_replaceSiteCore` at `C = F.cores i`. -/
theorem hasFDerivAt_mpsNLL_replaceSiteCore_self {n B : ℕ} {a : Fin (n + 1) → ℕ}
    [NeZero (a 0)] [NeZero (a (Fin.last n))]
    (U_samples : Fin B → Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (b_samples : Fin B → Fin n → Fin 2)
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (i : Fin n)
    (hamp : ∀ j, mpsBornAmplitude (U_samples j) (b_samples j) F ≠ 0)
    (hZ : 0 < mpsNormalization F) :
    HasFDerivAt (fun C' ↦ mpsNLL U_samples b_samples (replaceSiteCore F i C'))
      (siteCoreRealInnerCLM i (mpsNLLCoreGrad U_samples b_samples F i)) (F.cores i) := by
  simpa [replaceSiteCore_self] using
    hasFDerivAt_mpsNLL_replaceSiteCore U_samples b_samples F i (F.cores i)
      (by simpa [replaceSiteCore_self] using hamp) (by simpa [replaceSiteCore_self] using hZ)

/-- Under mixed-canonical gauge at site `i` with unit boundary bond ranks, the Fréchet derivative
of `mpsNLL` at `F.cores i` has the simplified `log Z` gradient term
`(2 / mpsNormalization F) • F.cores i`. -/
theorem hasFDerivAt_mpsNLL_replaceSiteCore_of_mixedCanonical {n B : ℕ} {a : Fin (n + 1) → ℕ}
    [NeZero (a 0)] [NeZero (a (Fin.last n))] (ha0 : a 0 = 1) (han : a (Fin.last n) = 1)
    (U_samples : Fin B → Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (b_samples : Fin B → Fin n → Fin 2)
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (i : Fin n)
    (hmix : IsMixedCanonicalAt F i)
    (hamp : ∀ j, mpsBornAmplitude (U_samples j) (b_samples j) F ≠ 0)
    (hZ : 0 < mpsNormalization F) :
    HasFDerivAt (fun C' ↦ mpsNLL U_samples b_samples (replaceSiteCore F i C'))
      (siteCoreRealInnerCLM i fun α s β ↦
        -((1 / (B : ℝ) : ℝ) : ℂ) * ∑ j : Fin B,
          ((2 / ‖mpsBornAmplitude (U_samples j) (b_samples j) F‖ ^ 2 : ℝ) : ℂ) *
            mpsBornAmplitude (U_samples j) (b_samples j) F *
            star (mpsBornSiteEnv (U_samples j) (b_samples j) F i α s β) +
        ((2 / mpsNormalization F) • F.cores i) α s β) (F.cores i) := by
  rw [← mpsNLLCoreGrad_eq_of_mixedCanonical ha0 han U_samples b_samples F i hmix]
  exact hasFDerivAt_mpsNLL_replaceSiteCore_self U_samples b_samples F i hamp hZ

end EnvGramsAndGrad

/-! ### 4. One-site DMRG sweeps, descent, and rank-`2` witness -/

section DMRGAlgorithm

/-- Single-site DMRG gradient descent update at site `i` with learning rate `η`
(`sn-article.tex:1063`). -/
noncomputable def dmrgCoreStep {n B : ℕ} {a : Fin (n + 1) → ℕ}
    [NeZero (a 0)] [NeZero (a (Fin.last n))]
    (U_samples : Fin B → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (b_samples : Fin B → Fin n → Fin 2)
    (η : ℝ) (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (i : Fin n) :
    TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ :=
  replaceSiteCore F i (F.cores i - (η : ℂ) • mpsNLLCoreGrad U_samples b_samples F i)

@[simp] theorem dmrgCoreStep_zero_lr {n B : ℕ} {a : Fin (n + 1) → ℕ}
    [NeZero (a 0)] [NeZero (a (Fin.last n))]
    (U_samples : Fin B → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (b_samples : Fin B → Fin n → Fin 2)
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (i : Fin n) :
    dmrgCoreStep U_samples b_samples 0 F i = F := by
  simp [dmrgCoreStep]

/-- One forward-and-backward one-site DMRG sweep (`0, ..., n - 1` then `n - 1, ..., 0`)
parameterized by a per-site canonicalization map `canon` (`\label{alg:DMRG}`,
`sn-article.tex:1061–1064`). -/
noncomputable def dmrgSweepWithGauge {n B : ℕ} {a : Fin (n + 1) → ℕ}
    [NeZero (a 0)] [NeZero (a (Fin.last n))]
    (canon : Fin n → TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ →
      TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ)
    (U_samples : Fin B → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (b_samples : Fin B → Fin n → Fin 2)
    (η : ℝ) (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) :
    TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ :=
  let step := fun acc i ↦ dmrgCoreStep U_samples b_samples η (canon i acc) i
  let fwd := (List.finRange n).foldl step F
  (List.finRange n).foldr (fun i acc ↦ step acc i) fwd

/-- Direct one-site DMRG sweep (`0, ..., n - 1` then `n - 1, ..., 0`) without intermediate gauge
re-canonicalization. -/
noncomputable def dmrgSweep {n B : ℕ} {a : Fin (n + 1) → ℕ}
    [NeZero (a 0)] [NeZero (a (Fin.last n))]
    (U_samples : Fin B → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (b_samples : Fin B → Fin n → Fin 2)
    (η : ℝ) (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) :
    TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ :=
  dmrgSweepWithGauge (fun _ G ↦ G) U_samples b_samples η F

@[simp] theorem dmrgSweep_zero_lr {n B : ℕ} {a : Fin (n + 1) → ℕ}
    [NeZero (a 0)] [NeZero (a (Fin.last n))]
    (U_samples : Fin B → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (b_samples : Fin B → Fin n → Fin 2)
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) :
    dmrgSweep U_samples b_samples 0 F = F := by
  simp [dmrgSweep, dmrgSweepWithGauge]

/-- When every site canonicalization `canon i` preserves `eval`, a zero-learning-rate
`dmrgSweepWithGauge` leaves the state vector `eval` invariant. -/
theorem dmrgSweepWithGauge_zero_lr_eval {n B : ℕ} {a : Fin (n + 1) → ℕ}
    [NeZero (a 0)] [NeZero (a (Fin.last n))]
    (canon : Fin n → TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ →
      TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ)
    (hcanon : ∀ i G, (canon i G).eval = G.eval)
    (U_samples : Fin B → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (b_samples : Fin B → Fin n → Fin 2)
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) :
    (dmrgSweepWithGauge canon U_samples b_samples 0 F).eval = F.eval := by
  have hfoldl : ∀ (l : List (Fin n)) (G : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ),
      (l.foldl (fun acc i ↦ canon i acc) G).eval = G.eval := fun l ↦ by
    induction l with
    | nil => intro G; rfl
    | cons i l ih => intro G; rw [List.foldl_cons, ih (canon i G), hcanon i G]
  have hfoldr : ∀ (l : List (Fin n)) (G : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ),
      (l.foldr (fun i acc ↦ canon i acc) G).eval = G.eval := fun l ↦ by
    induction l with
    | nil => intro G; rfl
    | cons i l ih => intro G; rw [List.foldr_cons, hcanon, ih G]
  simpa [dmrgSweepWithGauge] using
    (hfoldr (List.finRange n) ((List.finRange n).foldl (fun acc i ↦ canon i acc) F)).trans
      (hfoldl (List.finRange n) F)

private lemma exists_descent_of_hasFDerivAt {n : ℕ} {a : Fin (n + 1) → ℕ} (i : Fin n)
    (f : (Fin (a i.castSucc) → Fin 2 → Fin (a i.succ) → ℂ) → ℝ)
    (C G : Fin (a i.castSucc) → Fin 2 → Fin (a i.succ) → ℂ)
    (hf : HasFDerivAt f (siteCoreRealInnerCLM i G) C) (hG : G ≠ 0) :
    ∃ η₀ > 0, ∀ η ∈ Set.Ioo (0 : ℝ) η₀, f (C - (η : ℂ) • G) < f C := by
  let φ : ℝ → ℝ := fun η ↦ f (C - (η : ℂ) • G)
  have hline : HasDerivAt (fun η : ℝ ↦ C - (η : ℂ) • G) (-G) 0 := by
    rw [hasDerivAt_pi]; intro α
    rw [hasDerivAt_pi]; intro s
    rw [hasDerivAt_pi]; intro β
    simpa [Complex.real_smul, one_mul] using
      (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const (G α s β)).const_sub (C α s β)
  have hder : HasDerivAt φ (siteCoreRealInnerCLM i G (-G)) 0 :=
    hf.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hneg : siteCoreRealInnerCLM i G (-G) < 0 := by
    obtain ⟨α₀, s₀, β₀, hne⟩ : ∃ α s β, G α s β ≠ 0 := by
      by_contra h; push Not at h
      exact hG (funext fun α ↦ funext fun s ↦ funext fun β ↦ h α s β)
    have hval : siteCoreRealInnerCLM i G (-G) =
        -(∑ α : Fin (a i.castSucc), ∑ s : Fin 2, ∑ β : Fin (a i.succ), ‖G α s β‖ ^ 2) := by
      simp only [siteCoreRealInnerCLM_apply, Pi.neg_apply, mul_neg, Complex.neg_re,
        Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun s _ ↦
        Finset.sum_congr rfl fun β _ ↦ ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re]
    rw [hval]
    have hle1 : ‖G α₀ s₀ β₀‖ ^ 2 ≤ ∑ β : Fin (a i.succ), ‖G α₀ s₀ β‖ ^ 2 :=
      Finset.single_le_sum (fun β _ ↦ sq_nonneg ‖G α₀ s₀ β‖) (Finset.mem_univ β₀)
    have hle2 : ∑ β : Fin (a i.succ), ‖G α₀ s₀ β‖ ^ 2 ≤
        ∑ s : Fin 2, ∑ β : Fin (a i.succ), ‖G α₀ s β‖ ^ 2 :=
      Finset.single_le_sum (fun s _ ↦ Finset.sum_nonneg fun β _ ↦ sq_nonneg ‖G α₀ s β‖)
        (Finset.mem_univ s₀)
    have hle3 : ∑ s : Fin 2, ∑ β : Fin (a i.succ), ‖G α₀ s β‖ ^ 2 ≤
        ∑ α : Fin (a i.castSucc), ∑ s : Fin 2, ∑ β : Fin (a i.succ), ‖G α s β‖ ^ 2 :=
      Finset.single_le_sum (fun α _ ↦ Finset.sum_nonneg fun s _ ↦
        Finset.sum_nonneg fun β _ ↦ sq_nonneg ‖G α s β‖) (Finset.mem_univ α₀)
    have hpos : 0 < ‖G α₀ s₀ β₀‖ ^ 2 := pow_pos (norm_pos_iff.mpr hne) 2
    linarith
  obtain ⟨η₀, hη₀, hprop⟩ := (Metric.nhdsWithin_basis_ball.eventually_iff).mp
    ((hasDerivAt_iff_tendsto_slope.mp hder).eventually (gt_mem_nhds hneg))
  refine ⟨η₀, hη₀, fun η ⟨h0η, hηη₀⟩ ↦ ?_⟩
  have hmem : η ∈ Metric.ball (0 : ℝ) η₀ ∩ ({0} : Set ℝ)ᶜ :=
    ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos h0η] using hηη₀, h0η.ne'⟩
  have hslope : slope φ 0 η < 0 := hprop hmem
  rw [slope_def_field, sub_zero, div_neg_iff] at hslope
  rcases hslope with ⟨_, hden⟩ | ⟨hnum, _⟩
  · exact absurd hden (not_lt.mpr h0η.le)
  · have hφ0 : φ 0 = f C := by simp [φ]
    linarith

/-- Strict first-order NLL descent: whenever `mpsNLLCoreGrad U_samples b_samples F i ≠ 0` and
`F` has nonzero sample amplitudes and positive normalization, `dmrgCoreStep` strictly decreases
`mpsNLL` for all sufficiently small positive learning rates `η`. -/
theorem exists_dmrgCoreStep_strict_descent {n B : ℕ} {a : Fin (n + 1) → ℕ}
    [NeZero (a 0)] [NeZero (a (Fin.last n))]
    (U_samples : Fin B → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (b_samples : Fin B → Fin n → Fin 2)
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) (i : Fin n)
    (hamp : ∀ j, mpsBornAmplitude (U_samples j) (b_samples j) F ≠ 0)
    (hZ : 0 < mpsNormalization F)
    (hgrad : mpsNLLCoreGrad U_samples b_samples F i ≠ 0) :
    ∃ η₀ > 0, ∀ η ∈ Set.Ioo (0 : ℝ) η₀,
      mpsNLL U_samples b_samples (dmrgCoreStep U_samples b_samples η F i) <
        mpsNLL U_samples b_samples F := by
  simpa only [dmrgCoreStep, replaceSiteCore_self] using
    exists_descent_of_hasFDerivAt i (fun C' ↦ mpsNLL U_samples b_samples (replaceSiteCore F i C'))
      (F.cores i) (mpsNLLCoreGrad U_samples b_samples F i)
      (hasFDerivAt_mpsNLL_replaceSiteCore_self U_samples b_samples F i hamp hZ) hgrad

/-- Joint `n = 2` non-vacuity witness: there exists a nontrivial rank-`2` entangled MPS `F`
centered in mixed-canonical form at site `1` (plus a right-isometric partner at site `0`),
satisfying `mpsNormalization_eq_core_normSq_of_mixedCanonical`, nonzero amplitudes, nonzero core
gradient, and strict first-order NLL descent under `dmrgCoreStep`. -/
theorem exists_mixedCanonical_dmrg_witness_fin_two :
    ∃ (a : Fin 3 → ℕ) (_ : NeZero (a 0)) (_ : NeZero (a (Fin.last 2)))
      (_ : a 0 = 1) (_ : a (Fin.last 2) = 1)
      (F F_right : TensorTrain.TTDecomposition 2 (fun _ ↦ 2) a ℂ)
      (U_samples : Fin 1 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (b_samples : Fin 1 → Fin 2 → Fin 2),
      IsMixedCanonicalAt F 1 ∧ IsMixedCanonicalAt F_right 0 ∧
      mpsNormalization F = 5 ∧
      mpsNLLCoreGrad U_samples b_samples F 1 ≠ 0 ∧
      ∃ η₀ > 0, ∀ η ∈ Set.Ioo (0 : ℝ) η₀,
        mpsNLL U_samples b_samples (dmrgCoreStep U_samples b_samples η F 1) <
          mpsNLL U_samples b_samples F := by
  let a : Fin 3 → ℕ := ![1, 2, 1]
  have ha0_pos : 0 < a 0 := by decide
  have ha2_pos : 0 < a (Fin.last 2) := by decide
  have : NeZero (a 0) := ⟨ha0_pos.ne'⟩
  have : NeZero (a (Fin.last 2)) := ⟨ha2_pos.ne'⟩
  let F : TensorTrain.TTDecomposition 2 (fun _ ↦ 2) a ℂ :=
    { cores := fun k α s β ↦
        if k.1 = 0 then (if s.1 = β.1 then 1 else 0)
        else (if α.1 = s.1 then (if α.1 = 0 then 1 else 2) else 0) }
  let F_right : TensorTrain.TTDecomposition 2 (fun _ ↦ 2) a ℂ :=
    { cores := fun k α s _ ↦ if k.1 = 1 then (if α.1 = s.1 then 1 else 0) else 0 }
  let U_samples : Fin 1 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ _ ↦ 1
  let b_samples : Fin 1 → Fin 2 → Fin 2 := fun _ _ ↦ 0
  have hmix : IsMixedCanonicalAt F 1 := by
    refine ⟨fun p hp ↦ ?_, fun p hp ↦ by exfalso; omega⟩
    have hp0 : p = 0 := Fin.ext (by omega)
    subst hp0
    rw [isLeftIsoAt_iff]
    ext α β
    have hα : α.1 = 0 ∨ α.1 = 1 := by have := α.2; simp [a] at this; omega
    have hβ : β.1 = 0 ∨ β.1 = 1 := by have := β.2; simp [a] at this; omega
    have hγ0 : ∀ γ : Fin (a ⟨(0 : Fin 2).1, Nat.lt_succ_of_le (0 : Fin 2).2.le⟩),
        γ = ⟨0, ha0_pos⟩ := fun γ ↦
      Fin.ext (by have := γ.2; simp [a] at this; omega)
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      TensorTrain.TTDecomposition.slice_apply, Matrix.one_apply, Fin.ext_iff]
    rw [Fin.sum_univ_two]
    rw [Fintype.sum_eq_single ⟨0, ha0_pos⟩ fun γ hγ ↦ False.elim (hγ (hγ0 γ))]
    rw [Fintype.sum_eq_single ⟨0, ha0_pos⟩ fun γ hγ ↦ False.elim (hγ (hγ0 γ))]
    simp only [F]
    rcases hα with h | h <;> rcases hβ with h' | h' <;> simp [h, h']
  have hmixR : IsMixedCanonicalAt F_right 0 := by
    refine ⟨fun p hp ↦ by exfalso; omega, fun p hp ↦ ?_⟩
    have hp1 : p = 1 := Fin.ext (by omega)
    subst hp1
    rw [isRightIsoAt_iff]
    ext α β
    have hα : α.1 = 0 ∨ α.1 = 1 := by have := α.2; simp [a] at this; omega
    have hβ : β.1 = 0 ∨ β.1 = 1 := by have := β.2; simp [a] at this; omega
    have hγ2 : ∀ γ : Fin (a ⟨(1 : Fin 2).1 + 1, Nat.succ_lt_succ (1 : Fin 2).2⟩),
        γ = ⟨0, ha2_pos⟩ := fun γ ↦
      Fin.ext (by have := γ.2; simp [a] at this; omega)
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      TensorTrain.TTDecomposition.slice_apply, Matrix.one_apply, Fin.ext_iff]
    rw [Fin.sum_univ_two]
    rw [Fintype.sum_eq_single ⟨0, ha2_pos⟩ fun γ hγ ↦ False.elim (hγ (hγ2 γ))]
    rw [Fintype.sum_eq_single ⟨0, ha2_pos⟩ fun γ hγ ↦ False.elim (hγ (hγ2 γ))]
    simp only [F_right]
    rcases hα with h | h <;> rcases hβ with h' | h' <;> simp [h, h']
  have hZ : mpsNormalization F = 5 := by
    rw [mpsNormalization_eq_core_normSq_of_mixedCanonical rfl rfl F 1 hmix]
    have hβ0 : ∀ β : Fin (a (1 : Fin 2).succ), β = ⟨0, ha2_pos⟩ := fun β ↦
      Fin.ext (by have := β.2; simp [a] at this; omega)
    let hαe : Fin (a (1 : Fin 2).castSucc) ≃ Fin 2 := finCongr (by decide)
    rw [← Equiv.sum_comp hαe.symm]
    simp only [Fin.sum_univ_two]
    simp_rw [Fintype.sum_eq_single ⟨0, ha2_pos⟩ (fun β hβ ↦ False.elim (hβ (hβ0 β)))]
    simp [F, hαe]; norm_num
  have hamp0 : mpsBornAmplitude (U_samples 0) (b_samples 0) F = 1 := by
    rw [mpsBornAmplitude_def, mpsBornPrefixMat_succ, mpsBornPrefixMat_succ,
      mpsBornPrefixMat_zero, Matrix.one_mul, Matrix.mul_apply]
    let hαe : Fin (a ⟨1, by decide⟩) ≃ Fin 2 := finCongr (by decide)
    rw [← Equiv.sum_comp hαe.symm, Fin.sum_univ_two]
    simp [mpsTransferMat_apply, U_samples, b_samples, F, Fin.sum_univ_two, hαe]
  have hamp : ∀ j : Fin 1, mpsBornAmplitude (U_samples j) (b_samples j) F ≠ 0 := fun j ↦ by
    have hj : j = 0 := Fin.ext (by omega)
    subst hj; rw [hamp0]; exact one_ne_zero
  have hgrad : mpsNLLCoreGrad U_samples b_samples F 1 ≠ 0 := by
    intro heq
    let α0 : Fin (a (1 : Fin 2).castSucc) := ⟨0, by simp [a]⟩
    let β0 : Fin (a (1 : Fin 2).succ) := ⟨0, ha2_pos⟩
    have h000 := congrFun (congrFun (congrFun heq α0) 0) β0
    have henv : mpsBornSiteEnv (U_samples 0) (b_samples 0) F 1 α0 0 β0 = 1 := by
      simp [mpsBornSiteEnv, mpsBornPrefixMat_succ, mpsBornPrefixMat_zero, mpsBornSuffixMat_last,
        mpsTransferMat_apply, U_samples, b_samples, F, α0, β0]
    rw [mpsNLLCoreGrad_eq_of_mixedCanonical rfl rfl U_samples b_samples F 1 hmix] at h000
    dsimp only at h000
    rw [Fin.sum_univ_one] at h000
    have hF1 : F.cores 1 α0 0 β0 = 1 := by simp [F, α0]
    simp only [hamp0, norm_one, one_pow, henv, hZ, hF1, Pi.zero_apply, Pi.smul_apply,
      Complex.real_smul, star_one, mul_one] at h000
    norm_num at h000
  exact ⟨a, inferInstance, inferInstance, rfl, rfl, F, F_right, U_samples, b_samples,
    hmix, hmixR, hZ, hgrad,
    exists_dmrgCoreStep_strict_descent U_samples b_samples F 1 hamp (by rw [hZ]; norm_num) hgrad⟩

end DMRGAlgorithm

end Papers.arxiv_2512_03333
