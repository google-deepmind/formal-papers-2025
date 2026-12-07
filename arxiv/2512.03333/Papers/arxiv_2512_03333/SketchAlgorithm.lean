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

public import Papers.arxiv_2512_03333.ClassicalShadow
public import Papers.arxiv_2512_03333.PauliDensityTT
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

/-!
# Sketch Tomography Algorithm, Exact Sketched Systems, and MPS-MLE

Formalizes sketch tomography, implicit sketch tensors, exact sketched systems, classical-shadow
accuracy, canonical-gauge least-squares core reconstruction, and MPS-MLE (`arXiv:2512.03333v2`,
`sn-article.tex` §2, §4.1–§4.2, §5 `sec: MLE`).

## Source correspondence

* `\label{eq: full equation for Gk}`, `\label{eqn: def of approximated density matrix}`
  (L172–178, L430–509).
* `\label{assumption: TT coeff}`,
  `\label{prop: classical shadow accuracy}` (L533–619).
* `\label{eqn: NLL}`, `\label{eqn: def of eval in phi}`
  (L1033–1049).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_03333

open Matrix Complex MeasureTheory ProbabilityTheory
open scoped ComplexOrder Kronecker Matrix.Norms.Frobenius InnerProductSpace

private lemma trace_mul_im_eq_zero {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : ((A * B).trace).im = 0 := by
  have him := congrArg Complex.im (show star (A * B).trace = (A * B).trace by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq, trace_mul_comm])
  simp only [Complex.star_def, Complex.conj_im] at him; linarith

private lemma embedOn_sum {n : ℕ} {ι : Type*} (S : Finset (Fin n)) (s : Finset ι)
    (f : ι → Matrix (S → Fin 2) (S → Fin 2) ℂ) :
    embedOn S (∑ i ∈ s, f i) = ∑ i ∈ s, embedOn S (f i) := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert _ _ h ih => simp [h, ih]

private lemma piKronecker_scaledPauli_isEmpty_eq_one {α : Type*} [IsEmpty α] [Fintype α]
    (i : α → Fin 4) : Matrix.piKronecker (fun l ↦ scaledPauli (i l)) = 1 := by
  ext x y; rw [Subsingleton.elim x y]; simp [Matrix.piKronecker_apply, Finset.univ_eq_empty]

/-! ### 1. TT coefficient assumption and prefix/suffix expansions -/

section TTCoeff

/-- Assumption that `coeffTensor ρ` admits a real TT representation with bond ranks `r` and
unit boundary ranks. -/
structure HasRealTTCoeff {n : ℕ} (ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (r : Fin (n + 1) → ℕ) [NeZero (r 0)] [NeZero (r (Fin.last n))] where
  /-- Left boundary bond rank equals `1`. -/
  hr0 : r 0 = 1
  /-- Right boundary bond rank equals `1`. -/
  hrn : r (Fin.last n) = 1
  /-- Real tensor-train cores representing `coeffTensor ρ`. -/
  G : TensorTrain.TTDecomposition n (fun _ ↦ 4) r ℝ
  /-- Contracting `G` recovers `coeffTensor ρ`. -/
  heq : ∀ i : Fin n → Fin 4, coeffTensor ρ i = G.eval i

/-- Pure MPS `F` with unit boundary ranks induces a `HasRealTTCoeff` witness for `ketbra F.eval`. -/
noncomputable def hasRealTTCoeff_ketbra_mps {n : ℕ} {a : Fin (n + 1) → ℕ}
    [NeZero (a 0)] [NeZero (a (Fin.last n))] (ha0 : a 0 = 1) (han : a (Fin.last n) = 1)
    (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ) :
    HasRealTTCoeff (ketbra F.eval) (fun k ↦ a k * a k) where
  hr0 := by simp [ha0]
  hrn := by simp [han]
  G := mpsRealTT F
  heq i := (mpsRealTT_eval ha0 han F i).symm

section
variable {n : ℕ} {r : Fin (n + 1) → ℕ} (G : TensorTrain.TTDecomposition n (fun _ ↦ 4) r ℝ)

/-- Prefix coefficient tensor `C_{<c}(i_{<c}, α)`. -/
def ttPrefixTensor [NeZero (r 0)] (c : ℕ) (hc : c ≤ n) (iL : prefixSites n c → Fin 4)
    (α : Fin (r ⟨c, Nat.lt_succ_of_le hc⟩)) : ℝ :=
  G.prefixMat c hc (fun l ↦ if h : l ∈ prefixSites n c then iL ⟨l, h⟩ else 0)
    ⟨0, NeZero.pos (r 0)⟩ α
theorem ttPrefixTensor_def [NeZero (r 0)] (c : ℕ) (hc : c ≤ n) (iL : prefixSites n c → Fin 4)
    (α : Fin (r ⟨c, Nat.lt_succ_of_le hc⟩)) : ttPrefixTensor G c hc iL α = G.prefixMat c hc
      (fun l ↦ if h : l ∈ prefixSites n c then iL ⟨l, h⟩ else 0) ⟨0, NeZero.pos (r 0)⟩ α := by
  rfl
theorem ttPrefixTensor_zero [NeZero (r 0)] (hc : 0 ≤ n) (iL : prefixSites n 0 → Fin 4)
    (α : Fin (r ⟨0, Nat.lt_succ_of_le hc⟩)) :
    ttPrefixTensor G 0 hc iL α = if α.1 = 0 then 1 else 0 := by
  rw [ttPrefixTensor_def, TensorTrain.TTDecomposition.prefixMat_zero, Matrix.one_apply]
  exact if_congr ⟨fun h ↦ (congrArg Fin.val h).symm, fun h ↦ Fin.ext h.symm⟩ rfl rfl
theorem ttPrefixTensor_eq_prefixMat [NeZero (r 0)] (c : ℕ) (hc : c ≤ n) (i : Fin n → Fin 4)
    (α : Fin (r ⟨c, Nat.lt_succ_of_le hc⟩)) :
    ttPrefixTensor G c hc (fun l ↦ i l.1) α = G.prefixMat c hc i ⟨0, NeZero.pos (r 0)⟩ α := by
  rw [ttPrefixTensor_def]; exact congrArg (fun M : Matrix _ _ ℝ ↦ M ⟨0, NeZero.pos (r 0)⟩ α)
    (G.prefixMat_eq_of_eq_lt c hc (i := fun l ↦ if h : l ∈ prefixSites n c then i l else 0)
      (j := i) fun q hq ↦ by simp [mem_prefixSites.mpr hq])

/-- Suffix coefficient tensor `C_{≥c}(α, i_{≥c})`. -/
def ttSuffixTensor [NeZero (r (Fin.last n))] (c : ℕ) (hc : c ≤ n)
    (α : Fin (r ⟨c, Nat.lt_succ_of_le hc⟩)) (iR : suffixSites n c → Fin 4) : ℝ :=
  G.suffixMat c hc (fun l ↦ if h : l ∈ suffixSites n c then iR ⟨l, h⟩ else 0)
    α ⟨0, NeZero.pos (r (Fin.last n))⟩
theorem ttSuffixTensor_def [NeZero (r (Fin.last n))] (c : ℕ) (hc : c ≤ n)
    (α : Fin (r ⟨c, Nat.lt_succ_of_le hc⟩)) (iR : suffixSites n c → Fin 4) :
    ttSuffixTensor G c hc α iR = G.suffixMat c hc
      (fun l ↦ if h : l ∈ suffixSites n c then iR ⟨l, h⟩ else 0)
      α ⟨0, NeZero.pos (r (Fin.last n))⟩ := by rfl
theorem ttSuffixTensor_last [NeZero (r (Fin.last n))] (hc : n ≤ n)
    (α : Fin (r ⟨n, Nat.lt_succ_of_le hc⟩)) (iR : suffixSites n n → Fin 4) :
    ttSuffixTensor G n hc α iR = if α.1 = 0 then 1 else 0 := by
  rw [ttSuffixTensor_def, TensorTrain.TTDecomposition.suffixMat_last, Matrix.one_apply]
  exact if_congr ⟨fun h ↦ congrArg Fin.val h, fun h ↦ Fin.ext h⟩ rfl rfl
theorem ttSuffixTensor_eq_suffixMat [NeZero (r (Fin.last n))] (c : ℕ) (hc : c ≤ n)
    (i : Fin n → Fin 4) (α : Fin (r ⟨c, Nat.lt_succ_of_le hc⟩)) :
    ttSuffixTensor G c hc α (fun l ↦ i l.1) =
      G.suffixMat c hc i α ⟨0, NeZero.pos (r (Fin.last n))⟩ := by
  rw [ttSuffixTensor_def]
  exact congrArg (fun M : Matrix _ _ ℝ ↦ M α ⟨0, NeZero.pos (r (Fin.last n))⟩)
    (G.suffixMat_eq_of_eq_ge c hc (i := fun l ↦ if h : l ∈ suffixSites n c then i l else 0)
      (j := i) fun q hq ↦ by simp [mem_suffixSites.mpr hq])

theorem ttEval_eq_sum_prefix_suffix [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (c : Fin (n + 1)) (i : Fin n → Fin 4) : G.eval i = ∑ α : Fin (r c),
      ttPrefixTensor G c.1 (Nat.le_of_lt_succ c.2) (fun l ↦ i l.1) α *
        ttSuffixTensor G c.1 (Nat.le_of_lt_succ c.2) α (fun l ↦ i l.1) := by
  rw [G.eval_eq_prefixMat_mul_suffixMat c.1 (Nat.le_of_lt_succ c.2) i, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun α _ ↦ congrArg₂ (· * ·)
    (ttPrefixTensor_eq_prefixMat G _ _ i α).symm (ttSuffixTensor_eq_suffixMat G _ _ i α).symm

theorem ttEval_eq_sum_prefix_core_suffix [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (k : Fin n) (i : Fin n → Fin 4) : G.eval i = ∑ α : Fin (r k.castSucc), ∑ β : Fin (r k.succ),
      ttPrefixTensor G k.1 k.2.le (fun l ↦ i l.1) α * G.cores k α (i k) β *
        ttSuffixTensor G (k.1 + 1) k.2 β (fun l ↦ i l.1) := by
  rw [G.eval_eq_sum_prefix_slice_suffix k i]
  exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by
    rw [ttPrefixTensor_eq_prefixMat, ttSuffixTensor_eq_suffixMat]

end

/-- Core-isolated TT coefficient expansion. -/
theorem ttCoeff_eq_sum_prefix_core_suffix {n : ℕ} {r : Fin (n + 1) → ℕ} [NeZero (r 0)]
    [NeZero (r (Fin.last n))] {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hTT : HasRealTTCoeff ρ r) (k : Fin n) (i : Fin n → Fin 4) :
    coeffTensor ρ i = ∑ α : Fin (r k.castSucc), ∑ β : Fin (r k.succ),
      ttPrefixTensor hTT.G k.1 k.2.le (fun l ↦ i l.1) α * hTT.G.cores k α (i k) β *
        ttSuffixTensor hTT.G (k.1 + 1) k.2 β (fun l ↦ i l.1) :=
  (hTT.heq i).trans (ttEval_eq_sum_prefix_core_suffix hTT.G k i)

end TTCoeff

/-! ### 2. Sketch operators, associated sketch tensors, and locality -/

section SketchOperators

/-- Hermitian left and right subsystem sketch operators indexed by cuts `c : Fin (n + 1)`. -/
structure SketchOps (n : ℕ) (rTilde : Fin (n + 1) → ℕ) where
  /-- Left boundary bond rank equals `1`. -/
  hr0 : rTilde 0 = 1
  /-- Right boundary bond rank equals `1`. -/
  hrn : rTilde (Fin.last n) = 1
  /-- Local left sketch observables on prefix sites `{0, ..., c - 1}`. -/
  leftLocal : (c : Fin (n + 1)) → Fin (rTilde c) →
    Matrix (prefixSites n c.1 → Fin 2) (prefixSites n c.1 → Fin 2) ℂ
  /-- Local right sketch observables on suffix sites `{c, ..., n - 1}`. -/
  rightLocal : (c : Fin (n + 1)) → Fin (rTilde c) →
    Matrix (suffixSites n c.1 → Fin 2) (suffixSites n c.1 → Fin 2) ℂ
  /-- Every left sketch observable is Hermitian. -/
  leftLocal_hermitian : ∀ c ζ, (leftLocal c ζ).IsHermitian
  /-- Every right sketch observable is Hermitian. -/
  rightLocal_hermitian : ∀ c μ, (rightLocal c μ).IsHermitian
  /-- At cut `0`, left sketch observables reduce to the `1 × 1` identity. -/
  leftLocal_zero : ∀ ζ, leftLocal 0 ζ = 1
  /-- At cut `n`, right sketch observables reduce to the `1 × 1` identity. -/
  rightLocal_last : ∀ μ, rightLocal (Fin.last n) μ = 1

section
variable {n : ℕ} {rTilde : Fin (n + 1) → ℕ} (sk : SketchOps n rTilde)

/-- Embedded full-system left sketch observable `L_{c+1}^ζ` acting on sites `< c.1`. -/
def leftObs (c : Fin (n + 1)) (ζ : Fin (rTilde c)) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  embedOn (prefixSites n c.1) (sk.leftLocal c ζ)
theorem leftObs_def (c : Fin (n + 1)) (ζ : Fin (rTilde c)) :
    leftObs sk c ζ = embedOn (prefixSites n c.1) (sk.leftLocal c ζ) := by rfl
@[simp] theorem leftObs_zero (ζ : Fin (rTilde 0)) : leftObs sk 0 ζ = 1 := by
  rw [leftObs_def, sk.leftLocal_zero, embedOn_one]
theorem isHermitian_leftObs (c : Fin (n + 1)) (ζ : Fin (rTilde c)) :
    (leftObs sk c ζ).IsHermitian := (isHermitian_embedOn_iff _ _).mpr (sk.leftLocal_hermitian c ζ)

/-- Embedded full-system right sketch observable `R_c^μ` acting on sites `≥ c.1`. -/
def rightObs (c : Fin (n + 1)) (μ : Fin (rTilde c)) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  embedOn (suffixSites n c.1) (sk.rightLocal c μ)
theorem rightObs_def (c : Fin (n + 1)) (μ : Fin (rTilde c)) :
    rightObs sk c μ = embedOn (suffixSites n c.1) (sk.rightLocal c μ) := by rfl
@[simp] theorem rightObs_last (μ : Fin (rTilde (Fin.last n))) :
    rightObs sk (Fin.last n) μ = 1 := by rw [rightObs_def, sk.rightLocal_last, embedOn_one]
theorem isHermitian_rightObs (c : Fin (n + 1)) (μ : Fin (rTilde c)) :
    (rightObs sk c μ).IsHermitian := (isHermitian_embedOn_iff _ _).mpr (sk.rightLocal_hermitian c μ)

/-- Implicit left sketch tensor `S_{<(c+1)}(ζ, i_{<c})`. -/
noncomputable def sketchTensorLeft (c : Fin (n + 1)) (ζ : Fin (rTilde c))
    (iL : prefixSites n c.1 → Fin 4) : ℝ :=
  ((sk.leftLocal c ζ * Matrix.piKronecker fun l ↦ scaledPauli (iL l)).trace).re
@[simp, grind =] theorem sketchTensorLeft_apply (c : Fin (n + 1)) (ζ : Fin (rTilde c))
    (iL : prefixSites n c.1 → Fin 4) : sketchTensorLeft sk c ζ iL =
      ((sk.leftLocal c ζ * Matrix.piKronecker fun l ↦ scaledPauli (iL l)).trace).re := by rfl
theorem sketchTensorLeft_zero (ζ : Fin (rTilde 0))
    (iL : prefixSites n (0 : Fin (n + 1)).1 → Fin 4) : sketchTensorLeft sk 0 ζ iL = 1 := by
  have : IsEmpty (prefixSites n (0 : Fin (n + 1)).1) :=
    ⟨fun l ↦ by have := mem_prefixSites.mp l.2; simp at this⟩
  rw [sketchTensorLeft_apply, sk.leftLocal_zero, piKronecker_scaledPauli_isEmpty_eq_one,
    Matrix.mul_one, Matrix.trace, Fintype.sum_unique]
  simp only [Matrix.diag_apply, Matrix.one_apply_eq, Complex.one_re]

/-- Implicit right sketch tensor `S_{>c}(i_{≥c}, μ)`. -/
noncomputable def sketchTensorRight (c : Fin (n + 1)) (iR : suffixSites n c.1 → Fin 4)
    (μ : Fin (rTilde c)) : ℝ :=
  ((sk.rightLocal c μ * Matrix.piKronecker fun l ↦ scaledPauli (iR l)).trace).re
@[simp, grind =] theorem sketchTensorRight_apply (c : Fin (n + 1)) (iR : suffixSites n c.1 → Fin 4)
    (μ : Fin (rTilde c)) : sketchTensorRight sk c iR μ =
      ((sk.rightLocal c μ * Matrix.piKronecker fun l ↦ scaledPauli (iR l)).trace).re := by rfl
theorem sketchTensorRight_last (iR : suffixSites n (Fin.last n).1 → Fin 4)
    (μ : Fin (rTilde (Fin.last n))) : sketchTensorRight sk (Fin.last n) iR μ = 1 := by
  have : IsEmpty (suffixSites n (Fin.last n).1) :=
    ⟨fun l ↦ by have hl := mem_suffixSites.mp l.2; simp only [Fin.val_last] at hl; omega⟩
  rw [sketchTensorRight_apply, sk.rightLocal_last, piKronecker_scaledPauli_isEmpty_eq_one,
    Matrix.mul_one, Matrix.trace, Fintype.sum_unique]
  simp only [Matrix.diag_apply, Matrix.one_apply_eq, Complex.one_re]

/-- Implicit Pauli expansion of `leftObs`. -/
theorem leftObs_eq_sum_sketchTensorLeft (c : Fin (n + 1)) (ζ : Fin (rTilde c)) :
    leftObs sk c ζ = embedOn (prefixSites n c.1) (∑ iL : prefixSites n c.1 → Fin 4,
      (sketchTensorLeft sk c ζ iL : ℂ) • Matrix.piKronecker fun l ↦ scaledPauli (iL l)) := by
  rw [leftObs_def]; congr 1
  conv_lhs => rw [← eq_sum_trace_mul_piKronecker_scaledPauli _ (sk.leftLocal c ζ)]
  exact Finset.sum_congr rfl fun iL _ ↦ congrArg (· • _) (Complex.ext rfl
    (trace_mul_im_eq_zero (sk.leftLocal_hermitian c ζ)
      (Matrix.IsHermitian.piKronecker fun l ↦ isHermitian_scaledPauli (iL l))))

/-- Implicit Pauli expansion of `rightObs`. -/
theorem rightObs_eq_sum_sketchTensorRight (c : Fin (n + 1)) (μ : Fin (rTilde c)) :
    rightObs sk c μ = embedOn (suffixSites n c.1) (∑ iR : suffixSites n c.1 → Fin 4,
      (sketchTensorRight sk c iR μ : ℂ) • Matrix.piKronecker fun l ↦ scaledPauli (iR l)) := by
  rw [rightObs_def]; congr 1
  conv_lhs => rw [← eq_sum_trace_mul_piKronecker_scaledPauli _ (sk.rightLocal c μ)]
  exact Finset.sum_congr rfl fun iR _ ↦ congrArg (· • _) (Complex.ext rfl
    (trace_mul_im_eq_zero (sk.rightLocal_hermitian c μ)
      (Matrix.IsHermitian.piKronecker fun l ↦ isHermitian_scaledPauli (iR l))))

/-- Locality assumption on sketch observables. -/
def IsLocalSketchOps (D₁ : ℕ) (D₂ : ℝ) : Prop :=
  (∀ c ζ, HasLocalDecomp (prefixSites n c.1) D₁ D₂ (leftObs sk c ζ)) ∧
  (∀ c μ, HasLocalDecomp (suffixSites n c.1) D₁ D₂ (rightObs sk c μ))
@[simp, grind =] theorem isLocalSketchOps_iff (D₁ : ℕ) (D₂ : ℝ) : IsLocalSketchOps sk D₁ D₂ ↔
    (∀ c ζ, HasLocalDecomp (prefixSites n c.1) D₁ D₂ (leftObs sk c ζ)) ∧
    (∀ c μ, HasLocalDecomp (suffixSites n c.1) D₁ D₂ (rightObs sk c μ)) := Iff.rfl

end

end SketchOperators

/-! ### 3. Sketched contractions, exact linear equations, and shadow accuracy -/

section SketchedEquations

variable {n : ℕ} {r rTilde : Fin (n + 1) → ℕ}

/-- Left sketched contraction `A_{<(c+1)}(ζ, α)`. -/
noncomputable def sketchALeft [NeZero (r 0)] (G : TensorTrain.TTDecomposition n (fun _ ↦ 4) r ℝ)
    (sk : SketchOps n rTilde) (c : Fin (n + 1)) : Matrix (Fin (rTilde c)) (Fin (r c)) ℝ :=
  Matrix.of fun ζ α ↦ ∑ iL : prefixSites n c.1 → Fin 4,
    sketchTensorLeft sk c ζ iL * ttPrefixTensor G c.1 (Nat.le_of_lt_succ c.2) iL α
@[simp, grind =] theorem sketchALeft_apply [NeZero (r 0)]
    (G : TensorTrain.TTDecomposition n (fun _ ↦ 4) r ℝ) (sk : SketchOps n rTilde)
    (c : Fin (n + 1)) (ζ : Fin (rTilde c)) (α : Fin (r c)) : sketchALeft G sk c ζ α =
      ∑ iL : prefixSites n c.1 → Fin 4,
        sketchTensorLeft sk c ζ iL * ttPrefixTensor G c.1 (Nat.le_of_lt_succ c.2) iL α := by rfl

theorem sketchALeft_zero_apply [NeZero (r 0)] (hr0 : r 0 = 1)
    (G : TensorTrain.TTDecomposition n (fun _ ↦ 4) r ℝ) (sk : SketchOps n rTilde)
    (ζ : Fin (rTilde 0)) (α : Fin (r 0)) : sketchALeft G sk 0 ζ α = 1 := by
  have : IsEmpty (prefixSites n (0 : Fin (n + 1)).1) :=
    ⟨fun l ↦ by have := mem_prefixSites.mp l.2; simp at this⟩
  rw [sketchALeft_apply, Fintype.sum_unique, sketchTensorLeft_zero, one_mul]
  exact (show ∀ (c : ℕ) (hc0 : c = 0) (hc : c ≤ n) iL (γ : Fin (r ⟨c, Nat.lt_succ_of_le hc⟩)),
    γ.1 = 0 → ttPrefixTensor G c hc iL γ = 1 from fun c hc0 hc iL γ hγ ↦ by
      subst hc0; rw [ttPrefixTensor_zero]; simp [hγ]) _ (Fin.val_zero _) _ _ α
    (by have := lt_of_lt_of_eq α.2 hr0; omega)

theorem sketchALeft_zero_eq_one [NeZero (r 0)] (hr0 : r 0 = 1)
    (G : TensorTrain.TTDecomposition n (fun _ ↦ 4) r ℝ) (sk : SketchOps n r) :
    sketchALeft G sk 0 = 1 := by
  ext ζ α; obtain rfl : ζ = α := Fin.ext (by
    have h1 := lt_of_lt_of_eq ζ.2 hr0; have h2 := lt_of_lt_of_eq α.2 hr0; omega)
  rw [Matrix.one_apply_eq, sketchALeft_zero_apply hr0 G sk ζ ζ]

/-- Right sketched contraction `A_{>c}(β, μ)`. -/
noncomputable def sketchARight [NeZero (r (Fin.last n))]
    (G : TensorTrain.TTDecomposition n (fun _ ↦ 4) r ℝ) (sk : SketchOps n rTilde)
    (c : Fin (n + 1)) : Matrix (Fin (r c)) (Fin (rTilde c)) ℝ :=
  Matrix.of fun β μ ↦ ∑ iR : suffixSites n c.1 → Fin 4,
    ttSuffixTensor G c.1 (Nat.le_of_lt_succ c.2) β iR * sketchTensorRight sk c iR μ
@[simp, grind =] theorem sketchARight_apply [NeZero (r (Fin.last n))]
    (G : TensorTrain.TTDecomposition n (fun _ ↦ 4) r ℝ) (sk : SketchOps n rTilde)
    (c : Fin (n + 1)) (β : Fin (r c)) (μ : Fin (rTilde c)) : sketchARight G sk c β μ =
      ∑ iR : suffixSites n c.1 → Fin 4,
        ttSuffixTensor G c.1 (Nat.le_of_lt_succ c.2) β iR * sketchTensorRight sk c iR μ := by rfl

theorem sketchARight_last_apply [NeZero (r (Fin.last n))] (hrn : r (Fin.last n) = 1)
    (G : TensorTrain.TTDecomposition n (fun _ ↦ 4) r ℝ) (sk : SketchOps n rTilde)
    (β : Fin (r (Fin.last n))) (μ : Fin (rTilde (Fin.last n))) :
    sketchARight G sk (Fin.last n) β μ = 1 := by
  have : IsEmpty (suffixSites n (Fin.last n).1) :=
    ⟨fun l ↦ by have hl := mem_suffixSites.mp l.2; simp only [Fin.val_last] at hl; omega⟩
  rw [sketchARight_apply, Fintype.sum_unique, sketchTensorRight_last, mul_one]
  exact (show ∀ (c : ℕ) (hc0 : c = n) (hc : c ≤ n) (γ : Fin (r ⟨c, Nat.lt_succ_of_le hc⟩))
    (iR : suffixSites n c → Fin 4), γ.1 = 0 → ttSuffixTensor G c hc γ iR = 1 from
      fun c hc0 hc γ iR hγ ↦ by subst hc0; rw [ttSuffixTensor_last]; simp [hγ])
    _ (Fin.val_last n) _ β _ (Nat.lt_one_iff.mp (lt_of_lt_of_eq β.2 (by convert hrn)))

theorem sketchARight_last_eq_one [NeZero (r (Fin.last n))] (hrn : r (Fin.last n) = 1)
    (G : TensorTrain.TTDecomposition n (fun _ ↦ 4) r ℝ) (sk : SketchOps n r) :
    sketchARight G sk (Fin.last n) = 1 := by
  ext β μ; obtain rfl : β = μ := Fin.ext (by
    have h1 := lt_of_lt_of_eq β.2 hrn; have h2 := lt_of_lt_of_eq μ.2 hrn; omega)
  rw [Matrix.one_apply_eq, sketchARight_last_apply hrn G sk β β]

/-- Exact sketch coupling matrix `Z` across cut `c`. -/
noncomputable def sketchZ (ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (sk : SketchOps n rTilde)
    (c : Fin (n + 1)) : Matrix (Fin (rTilde c)) (Fin (rTilde c)) ℝ :=
  Matrix.of fun ζ' μ ↦ ((ρ * (leftObs sk c ζ' * rightObs sk c μ)).trace).re
@[simp, grind =] theorem sketchZ_apply (ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (sk : SketchOps n rTilde) (c : Fin (n + 1)) (ζ' μ : Fin (rTilde c)) :
    sketchZ ρ sk c ζ' μ = ((ρ * (leftObs sk c ζ' * rightObs sk c μ)).trace).re := by rfl

/-- Exact sketched right-hand side `B_k(ζ, i_k, μ)`. -/
noncomputable def sketchB (ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (sk : SketchOps n rTilde)
    (k : Fin n) (ζ : Fin (rTilde k.castSucc)) (i_k : Fin 4) (μ : Fin (rTilde k.succ)) : ℝ :=
  ((ρ * (leftObs sk k.castSucc ζ * pauliLift k i_k * rightObs sk k.succ μ)).trace).re
@[simp, grind =] theorem sketchB_apply (ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (sk : SketchOps n rTilde) (k : Fin n) (ζ : Fin (rTilde k.castSucc)) (i_k : Fin 4)
    (μ : Fin (rTilde k.succ)) : sketchB ρ sk k ζ i_k μ =
      ((ρ * (leftObs sk k.castSucc ζ * pauliLift k i_k * rightObs sk k.succ μ)).trace).re := by rfl

private lemma re_trace_leftObs_mid_rightObs (ρ mid : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (sk : SketchOps n rTilde) (cL cR : Fin (n + 1)) (ζ : Fin (rTilde cL)) (μ : Fin (rTilde cR)) :
    ((ρ * (leftObs sk cL ζ * mid * rightObs sk cR μ)).trace).re =
      ∑ iL : prefixSites n cL.1 → Fin 4, ∑ iR : suffixSites n cR.1 → Fin 4,
        ((sketchTensorLeft sk cL ζ iL : ℂ) * ((sketchTensorRight sk cR iR μ : ℂ) *
          (ρ * (embedOn (prefixSites n cL.1) (Matrix.piKronecker fun l ↦ scaledPauli (iL l)) *
            mid * embedOn (suffixSites n cR.1)
              (Matrix.piKronecker fun l ↦ scaledPauli (iR l)))).trace)).re := by
  rw [leftObs_eq_sum_sketchTensorLeft, rightObs_eq_sum_sketchTensorRight, embedOn_sum, embedOn_sum]
  simp_rw [embedOn_smul, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    trace_sum, trace_smul, smul_eq_mul, Complex.re_sum]

/-- Exact factorization `sketchZ ρ sk c = sketchALeft hTT.G sk c * sketchARight hTT.G sk c`. -/
theorem sketchZ_eq_mul {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (hTT : HasRealTTCoeff ρ r) (sk : SketchOps n rTilde) (c : Fin (n + 1)) :
    sketchZ ρ sk c = sketchALeft hTT.G sk c * sketchARight hTT.G sk c := by
  ext ζ' μ
  rw [sketchZ_apply, show leftObs sk c ζ' * rightObs sk c μ = leftObs sk c ζ' * 1 * rightObs sk c μ
    by rw [Matrix.mul_one], re_trace_leftObs_mid_rightObs]
  trans ∑ iL : prefixSites n c.1 → Fin 4, ∑ iR : suffixSites n c.1 → Fin 4, ∑ α : Fin (r c),
    (sketchTensorLeft sk c ζ' iL * ttPrefixTensor hTT.G c.1 (Nat.le_of_lt_succ c.2) iL α) *
      (ttSuffixTensor hTT.G c.1 (Nat.le_of_lt_succ c.2) α iR * sketchTensorRight sk c iR μ)
  · refine Finset.sum_congr rfl fun iL _ ↦ Finset.sum_congr rfl fun iR _ ↦ ?_
    let join : Fin n → Fin 4 := fun l ↦ if hL : l ∈ prefixSites n c.1 then iL ⟨l, hL⟩
      else iR ⟨l, mem_suffixSites.mpr (Nat.le_of_not_lt (mem_prefixSites.not.mp hL))⟩
    rw [Matrix.mul_one, embedOn_prefix_mul_embedOn_suffix c.1 iL iR, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, ← coeffTensor_apply, hTT.heq join,
      ttEval_eq_sum_prefix_suffix hTT.G c join,
      show (fun l : prefixSites n c.1 ↦ join l.1) = iL from
        funext fun l ↦ dite_eq_left_of_eq_true (eq_true l.2),
      show (fun l : suffixSites n c.1 ↦ join l.1) = iR from funext fun l ↦
        dite_eq_right_of_eq_false
          (eq_false (Finset.disjoint_right.mp (disjoint_prefixSites_suffixSites le_rfl) l.2)),
      Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  · rw [← Fintype.sum_prod_type', Finset.sum_comm]; simp_rw [Fintype.sum_prod_type]
    rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [sketchALeft_apply, sketchARight_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun iL _ ↦ (Finset.mul_sum _ _ _).symm

/-- Exact sketched linear system for core `G_k`. -/
theorem sketchB_eq {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (hTT : HasRealTTCoeff ρ r) (sk : SketchOps n rTilde) (k : Fin n)
    (ζ : Fin (rTilde k.castSucc)) (i_k : Fin 4) (μ : Fin (rTilde k.succ)) :
    sketchB ρ sk k ζ i_k μ = ∑ α : Fin (r k.castSucc), ∑ β : Fin (r k.succ),
      sketchALeft hTT.G sk k.castSucc ζ α * hTT.G.cores k α i_k β *
        sketchARight hTT.G sk k.succ β μ := by
  rw [sketchB_apply, re_trace_leftObs_mid_rightObs]
  trans ∑ iL : prefixSites n k.castSucc.1 → Fin 4, ∑ iR : suffixSites n k.succ.1 → Fin 4,
    ∑ p : Fin (r k.castSucc) × Fin (r k.succ),
      (sketchTensorLeft sk k.castSucc ζ iL *
        ttPrefixTensor hTT.G k.castSucc.1 (Nat.le_of_lt_succ k.castSucc.2) iL p.1) *
        hTT.G.cores k p.1 i_k p.2 *
        (ttSuffixTensor hTT.G k.succ.1 (Nat.le_of_lt_succ k.succ.2) p.2 iR *
          sketchTensorRight sk k.succ iR μ)
  · refine Finset.sum_congr rfl fun iL _ ↦ Finset.sum_congr rfl fun iR _ ↦ ?_
    dsimp only [Fin.val_castSucc, Fin.val_succ] at iL iR ⊢
    let join : Fin n → Fin 4 := fun l ↦ if hL : l ∈ prefixSites n k.1 then iL ⟨l, hL⟩
      else if hR : l ∈ suffixSites n (k.1 + 1) then iR ⟨l, hR⟩ else i_k
    rw [embedOn_prefix_mul_pauliLift_mul_embedOn_suffix k iL i_k iR, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, ← coeffTensor_apply, ttCoeff_eq_sum_prefix_core_suffix hTT k join]
    have hjk : join k = i_k := by
      dsimp [join]; split_ifs with h1 h2
      · exact absurd (mem_prefixSites.mp h1) (lt_irrefl _)
      · exact absurd (mem_suffixSites.mp h2) (by omega)
      · rfl
    rw [hjk, show (fun l : prefixSites n k.1 ↦ join l.1) = iL from
        funext fun l ↦ dite_eq_left_of_eq_true (eq_true l.2),
      show (fun l : suffixSites n (k.1 + 1) ↦ join l.1) = iR from funext fun l ↦ by
        dsimp [join]; rw [dite_eq_right_of_eq_false (eq_false (Finset.disjoint_right.mp
          (disjoint_prefixSites_suffixSites (Nat.le_succ k.1)) l.2))]; simp [l.2],
      Finset.mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← Fintype.sum_prod_type']; exact Finset.sum_congr rfl fun p _ ↦ by ring
  · rw [← Fintype.sum_prod_type', Finset.sum_comm]; simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    rw [sketchALeft_apply, sketchARight_apply, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun iL _ ↦ ?_; rw [Finset.mul_sum]

/-- Empirical median-of-means estimate of `sketchZ`. -/
noncomputable def sketchZHat {W B : ℕ} [NeZero W] (sk : SketchOps n rTilde) (c : Fin (n + 1))
    (batches : Fin W → Fin B → (Fin n → Fin 3) × (Fin n → Fin 2)) :
    Matrix (Fin (rTilde c)) (Fin (rTilde c)) ℝ :=
  Matrix.of fun ζ' μ ↦ momObservableEst (leftObs sk c ζ' * rightObs sk c μ) batches
@[simp, grind =] theorem sketchZHat_apply {W B : ℕ} [NeZero W] (sk : SketchOps n rTilde)
    (c : Fin (n + 1)) (batches : Fin W → Fin B → (Fin n → Fin 3) × (Fin n → Fin 2))
    (ζ' μ : Fin (rTilde c)) : sketchZHat sk c batches ζ' μ =
      momObservableEst (leftObs sk c ζ' * rightObs sk c μ) batches := by rfl

/-- Empirical median-of-means estimate of `sketchB`. -/
noncomputable def sketchBHat {W B : ℕ} [NeZero W] (sk : SketchOps n rTilde) (k : Fin n)
    (ζ : Fin (rTilde k.castSucc)) (i_k : Fin 4) (μ : Fin (rTilde k.succ))
    (batches : Fin W → Fin B → (Fin n → Fin 3) × (Fin n → Fin 2)) : ℝ :=
  momObservableEst (leftObs sk k.castSucc ζ * pauliLift k i_k * rightObs sk k.succ μ) batches
@[simp, grind =] theorem sketchBHat_apply {W B : ℕ} [NeZero W] (sk : SketchOps n rTilde)
    (k : Fin n) (ζ : Fin (rTilde k.castSucc)) (i_k : Fin 4) (μ : Fin (rTilde k.succ))
    (batches : Fin W → Fin B → (Fin n → Fin 3) × (Fin n → Fin 2)) :
    sketchBHat sk k ζ i_k μ batches = momObservableEst
      (leftObs sk k.castSucc ζ * pauliLift k i_k * rightObs sk k.succ μ) batches := by rfl

/-- Uniform classical-shadow accuracy guarantee for `sketchZHat` and `sketchBHat`. -/
theorem sketch_accuracy {W B D₁ r_max : ℕ} [NeZero W] (hn : 1 ≤ n) (hr_max : 1 ≤ r_max)
    (hB : 1 ≤ B) {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hρ : ρ.IsDensityMatrix)
    (hr_le : ∀ c : Fin (n + 1), rTilde c ≤ r_max) (sk : SketchOps n rTilde) {D₂ ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hsk : IsLocalSketchOps sk D₁ D₂)
    (hW_ge : 2 * Real.log (12 * (n : ℝ) * (r_max : ℝ) ^ 2 / δ) ≤ (W : ℝ))
    (hB_ge : shadowConst D₁ D₂ / ε ^ 2 ≤ (B : ℝ)) :
    1 - δ ≤
      (Measure.pi fun _ : Fin W ↦ Measure.pi fun _ : Fin B ↦ (pauliOutcomePMF ρ hρ).toMeasure).real
        {batches |
          (∀ c : Fin (n + 1), 0 < c.1 → c.1 < n → ∀ ζ' μ : Fin (rTilde c),
            |sketchZ ρ sk c ζ' μ - sketchZHat sk c batches ζ' μ| ≤ ε) ∧
          (∀ (k : Fin n) (ζ : Fin (rTilde k.castSucc)) (i_k : Fin 4) (μ : Fin (rTilde k.succ)),
            |sketchB ρ sk k ζ i_k μ - sketchBHat sk k ζ i_k μ batches| ≤ ε)} := by
  simpa only [sketchZ_apply, sketchZHat_apply, sketchB_apply, sketchBHat_apply] using
    classical_shadow_accuracy hn hr_max hB hρ rTilde hr_le (leftObs sk) (rightObs sk)
      hε hδ hsk.1 hsk.2 hW_ge hB_ge

end SketchedEquations

/-! ### 4. Canonical gauge, least-squares core reconstruction, and tomography output -/

section SketchTomography

section Gauge
variable {n : ℕ} {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} {r : Fin (n + 1) → ℕ}
  [NeZero (r 0)] [NeZero (r (Fin.last n))]

/-- Canonical gauge choice: at internal cuts `0 < c < n`,
`sketchALeft hTT.G sk c = 1`, forcing `sketchARight hTT.G sk c = sketchZ ρ sk c`. -/
def IsCanonicalSketchGauge (hTT : HasRealTTCoeff ρ r) (sk : SketchOps n r) : Prop :=
  ∀ c : Fin (n + 1), 0 < c.1 → c.1 < n → sketchALeft hTT.G sk c = 1
@[simp, grind =] theorem isCanonicalSketchGauge_iff (hTT : HasRealTTCoeff ρ r)
    (sk : SketchOps n r) : IsCanonicalSketchGauge hTT sk ↔
      ∀ c : Fin (n + 1), 0 < c.1 → c.1 < n → sketchALeft hTT.G sk c = 1 := Iff.rfl

theorem sketchALeft_eq_one_of_castSucc {hTT : HasRealTTCoeff ρ r} {sk : SketchOps n r}
    (hg : IsCanonicalSketchGauge hTT sk) (k : Fin n) : sketchALeft hTT.G sk k.castSucc = 1 := by
  by_cases hk0 : k.1 = 0
  · rw [show k.castSucc = 0 from Fin.ext hk0]; exact sketchALeft_zero_eq_one hTT.hr0 hTT.G sk
  · exact hg k.castSucc (Nat.pos_of_ne_zero hk0) k.2

theorem sketchARight_eq_sketchZ {hTT : HasRealTTCoeff ρ r} {sk : SketchOps n r}
    (hg : IsCanonicalSketchGauge hTT sk) {c : Fin (n + 1)} (hc0 : 0 < c.1) (hcn : c.1 < n) :
    sketchARight hTT.G sk c = sketchZ ρ sk c := by
  rw [sketchZ_eq_mul hTT sk c, hg c hc0 hcn, Matrix.one_mul]

theorem sketchB_eq_core_mul_sketchZ {hTT : HasRealTTCoeff ρ r} {sk : SketchOps n r}
    (hg : IsCanonicalSketchGauge hTT sk) {k : Fin n} (hk : k.1 + 1 < n)
    (α : Fin (r k.castSucc)) (i_k : Fin 4) (μ : Fin (r k.succ)) :
    sketchB ρ sk k α i_k μ = ((sketchZ ρ sk k.succ)ᵀ *ᵥ fun β ↦ hTT.G.cores k α i_k β) μ := by
  rw [sketchB_eq hTT sk k α i_k μ, sketchALeft_eq_one_of_castSucc hg k,
    sketchARight_eq_sketchZ hg (Nat.succ_pos k.1) hk, Finset.sum_eq_single α]
  · simp only [Matrix.one_apply_eq, one_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun β _ ↦ mul_comm _ _
  · intro α' _ hα'; simp [Matrix.one_apply_ne hα'.symm]
  · intro h; exact False.elim (h (Finset.mem_univ _))

omit [NeZero (r 0)] in
private lemma sketchARight_eq_one_of_eq_last (hrn : r (Fin.last n) = 1)
    (G : TensorTrain.TTDecomposition n (fun _ ↦ 4) r ℝ) (sk : SketchOps n r)
    (c : Fin (n + 1)) (hc : c = Fin.last n) : sketchARight G sk c = 1 := by
  subst hc; exact sketchARight_last_eq_one hrn G sk

theorem sketchB_eq_core_last {hTT : HasRealTTCoeff ρ r} {sk : SketchOps n r}
    (hg : IsCanonicalSketchGauge hTT sk) {k : Fin n} (hk : ¬ k.1 + 1 < n)
    (α : Fin (r k.castSucc)) (i_k : Fin 4) (μ : Fin (r k.succ)) :
    sketchB ρ sk k α i_k μ = hTT.G.cores k α i_k μ := by
  have hlast : k.succ = Fin.last n := Fin.ext (by simp; omega)
  rw [sketchB_eq hTT sk k α i_k μ, sketchALeft_eq_one_of_castSucc hg k,
    sketchARight_eq_one_of_eq_last hTT.hrn hTT.G sk k.succ hlast]; simp [Matrix.one_apply]

end Gauge

/-- Minimum-norm least-squares core slice solver for `Aᵀ x = b` (`sn-article.tex:717`). -/
noncomputable def solveCoreRows {r' m : ℕ} (A : Matrix (Fin r') (Fin m) ℝ)
    (Bslice : Fin 4 → Fin m → ℝ) : Fin 4 → Fin r' → ℝ :=
  fun i α ↦ (Aᵀ.pinv *ᵥ fun μ ↦ Bslice i μ) α
@[simp, grind =] theorem solveCoreRows_apply {r' m : ℕ} (A : Matrix (Fin r') (Fin m) ℝ)
    (Bslice : Fin 4 → Fin m → ℝ) (i : Fin 4) (α : Fin r') :
    solveCoreRows A Bslice i α = (Aᵀ.pinv *ᵥ fun μ ↦ Bslice i μ) α := by rfl
@[simp] theorem solveCoreRows_one {m : ℕ} (Bslice : Fin 4 → Fin m → ℝ) :
    solveCoreRows (1 : Matrix (Fin m) (Fin m) ℝ) Bslice = Bslice := by
  ext i α; simp [solveCoreRows_apply, Matrix.pinv_one]

/-- `solveCoreRows A Bslice i` is the canonical `Matrix.pinv` Euclidean least-squares minimizer
for `Aᵀ x = Bslice i`. -/
theorem isLeastSquaresSol_solveCoreRows {r' m : ℕ} (A : Matrix (Fin r') (Fin m) ℝ)
    (Bslice : Fin 4 → Fin m → ℝ) (i : Fin 4) :
    Aᵀ.IsLeastSquaresSol (WithLp.toLp 2 fun μ ↦ Bslice i μ)
      (WithLp.toLp 2 (solveCoreRows A Bslice i)) := by
  have heq : WithLp.toLp 2 (solveCoreRows A Bslice i) =
      Aᵀ.pinv.toEuclideanLin (WithLp.toLp 2 fun μ ↦ Bslice i μ) := by
    apply WithLp.ofLp_injective 2; ext α; exact solveCoreRows_apply A Bslice i α
  rw [heq]; exact Matrix.isLeastSquaresSol_pinv Aᵀ _

theorem solveCoreRows_sketchZ_sketchB {n : ℕ} {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    {r : Fin (n + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last n))] {hTT : HasRealTTCoeff ρ r}
    {sk : SketchOps n r} (hg : IsCanonicalSketchGauge hTT sk) {k : Fin n} (hk : k.1 + 1 < n)
    (hinj : Function.Injective (sketchZ ρ sk k.succ)ᵀ.mulVec)
    (α : Fin (r k.castSucc)) (i_k : Fin 4) (β : Fin (r k.succ)) :
    solveCoreRows (sketchZ ρ sk k.succ) (fun i μ ↦ sketchB ρ sk k α i μ) i_k β =
      hTT.G.cores k α i_k β := by
  rw [solveCoreRows_apply,
    show (fun μ ↦ sketchB ρ sk k α i_k μ) = (sketchZ ρ sk k.succ)ᵀ *ᵥ fun γ ↦ hTT.G.cores k α i_k γ
      from funext fun μ ↦ sketchB_eq_core_mul_sketchZ hg hk α i_k μ]
  exact congrFun (hinj (by rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_pinv_mul_self])) β

section Output
variable {n W B : ℕ} [NeZero W] {r : Fin (n + 1) → ℕ} (sk : SketchOps n r)
  (batches : Fin W → Fin B → (Fin n → Fin 3) × (Fin n → Fin 2))

/-- Reconstructed tensor train `\hat{G}` output by Sketch Tomography under the canonical gauge. -/
noncomputable def sketchTomographyTT : TensorTrain.TTDecomposition n (fun _ ↦ 4) r ℝ where
  cores k α i_k β := if k.1 + 1 < n then
    solveCoreRows (sketchZHat sk k.succ batches) (fun i μ ↦ sketchBHat sk k α i μ batches) i_k β
    else sketchBHat sk k α i_k β batches
theorem sketchTomographyTT_cores_lt {k : Fin n} (hk : k.1 + 1 < n) (α : Fin (r k.castSucc))
    (i_k : Fin 4) (β : Fin (r k.succ)) : (sketchTomographyTT sk batches).cores k α i_k β =
      solveCoreRows (sketchZHat sk k.succ batches)
        (fun i μ ↦ sketchBHat sk k α i μ batches) i_k β := by simp [sketchTomographyTT, hk]
theorem sketchTomographyTT_cores_last {k : Fin n} (hk : ¬ k.1 + 1 < n) (α : Fin (r k.castSucc))
    (i_k : Fin 4) (β : Fin (r k.succ)) :
    (sketchTomographyTT sk batches).cores k α i_k β = sketchBHat sk k α i_k β batches := by
  simp [sketchTomographyTT, hk]

/-- Reconstructed approximate density operator `\tilde{ρ}` from Sketch Tomography. -/
noncomputable def sketchTomographyState [NeZero (r 0)] [NeZero (r (Fin.last n))] :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  ∑ i : Fin n → Fin 4, ((sketchTomographyTT sk batches).eval i : ℂ) • pauliString n i
theorem sketchTomographyState_def [NeZero (r 0)] [NeZero (r (Fin.last n))] :
    sketchTomographyState sk batches =
      ∑ i : Fin n → Fin 4, ((sketchTomographyTT sk batches).eval i : ℂ) • pauliString n i := by
  rfl
theorem isHermitian_sketchTomographyState [NeZero (r 0)] [NeZero (r (Fin.last n))] :
    (sketchTomographyState sk batches).IsHermitian := by
  rw [sketchTomographyState_def]; exact isHermitian_sum_real_smul_pauliString _
theorem coeffTensor_sketchTomographyState [NeZero (r 0)] [NeZero (r (Fin.last n))] :
    coeffTensor (sketchTomographyState sk batches) = (sketchTomographyTT sk batches).eval := by
  rw [sketchTomographyState_def]; exact coeffTensor_sum_real_smul_pauliString _

/-- Exact recovery guarantee: when empirical sketches coincide with true sketches and every
internal `Z_kᵀ` has full column rank, `sketchTomographyState` recovers `ρ`. -/
theorem sketchTomographyState_eq_of_exact {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hρ : ρ.IsHermitian) [NeZero (r 0)] [NeZero (r (Fin.last n))] (hTT : HasRealTTCoeff ρ r)
    (hg : IsCanonicalSketchGauge hTT sk)
    (hinj : ∀ k : Fin n, k.1 + 1 < n → Function.Injective (sketchZ ρ sk k.succ)ᵀ.mulVec)
    (hZ : ∀ k : Fin n, k.1 + 1 < n → sketchZHat sk k.succ batches = sketchZ ρ sk k.succ)
    (hB : ∀ (k : Fin n) (α : Fin (r k.castSucc)) (i : Fin 4) (μ : Fin (r k.succ)),
      sketchBHat sk k α i μ batches = sketchB ρ sk k α i μ) :
    sketchTomographyState sk batches = ρ := by
  have hTT_eq : sketchTomographyTT sk batches = hTT.G := by
    ext k α i β; by_cases hk : k.1 + 1 < n
    · rw [sketchTomographyTT_cores_lt sk batches hk, hZ k hk,
        show (fun j μ ↦ sketchBHat sk k α j μ batches) = fun j μ ↦ sketchB ρ sk k α j μ from
          funext fun j ↦ funext fun μ ↦ hB k α j μ]
      exact solveCoreRows_sketchZ_sketchB hg hk (hinj k hk) α i β
    · rw [sketchTomographyTT_cores_last sk batches hk, hB k α i β]
      exact sketchB_eq_core_last hg hk α i β
  rw [sketchTomographyState_def, hTT_eq]
  exact (Finset.sum_congr rfl fun i _ ↦ by rw [hTT.heq i]).trans
    (eq_sum_coeffTensor_smul_pauliString hρ)

end Output

/-- Joint non-vacuity witness: for any `n : ℕ`, `|0...0⟩⟨0...0|` admits a rank-`1` real TT and
`1`-local identity sketch operators satisfying `IsLocalSketchOps`, `IsCanonicalSketchGauge`, and
injective `Z_kᵀ`. -/
theorem exists_canonicalSketch_ketbra (n : ℕ) :
    ∃ (ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (r : Fin (n + 1) → ℕ)
      (_ : NeZero (r 0)) (_ : NeZero (r (Fin.last n))) (hTT : HasRealTTCoeff ρ r)
      (sk : SketchOps n r), ρ.IsDensityMatrix ∧ IsLocalSketchOps sk 1 1 ∧
        IsCanonicalSketchGauge hTT sk ∧
        (∀ c : Fin (n + 1), Function.Injective (sketchZ ρ sk c)ᵀ.mulVec) := by
  let ψ : (Fin n → Fin 2) → ℂ := fun x ↦ if x = 0 then 1 else 0
  let ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ := ketbra ψ
  have hρ : ρ.IsDensityMatrix := isDensityMatrix_ketbra (by
    rw [Finset.sum_eq_single 0 (fun x _ hx ↦ by simp [ψ, hx]) (by simp)]; simp [ψ])
  let r : Fin (n + 1) → ℕ := fun _ ↦ 1
  let G : TensorTrain.TTDecomposition n (fun _ ↦ 4) r ℝ := TensorTrain.TTDecomposition.ofOuterProd
    (fun _ i ↦ if i = 0 ∨ i = 3 then 1 / Real.sqrt 2 else 0)
  have hcoeff : ∀ i : Fin n → Fin 4, coeffTensor ρ i = G.eval i := fun i ↦ by
    rw [TensorTrain.TTDecomposition.eval_ofOuterProd, Matrix.outerProd_apply, coeffTensor_apply]
    have hprod : (ρ * pauliString n i).trace = ∏ l : Fin n, scaledPauli (i l) 0 0 := by
      simp only [Matrix.trace, diag_apply, Matrix.mul_apply, ρ, ketbra_apply, ψ, pauliString_apply]
      rw [Finset.sum_eq_single 0 (fun x _ hx ↦ by simp [hx]) (by simp),
        Finset.sum_eq_single 0 (fun y _ hy ↦ by simp [hy]) (by simp)]; simp
    have hsite : ∀ j : Fin 4, scaledPauli j 0 0 =
        ((if j = 0 ∨ j = 3 then 1 / Real.sqrt 2 else (0 : ℝ) : ℝ) : ℂ) := fun j ↦ by
      fin_cases j <;> simp [scaledPauli_apply]
    rw [hprod]; simp_rw [hsite, ← Complex.ofReal_prod, Complex.ofReal_re]
  let hTT : HasRealTTCoeff ρ r := ⟨rfl, rfl, G, hcoeff⟩
  let sk : SketchOps n r :=
    { hr0 := rfl, hrn := rfl, leftLocal := fun _ _ ↦ 1, rightLocal := fun _ _ ↦ 1,
      leftLocal_hermitian := fun _ _ ↦ isHermitian_one,
      rightLocal_hermitian := fun _ _ ↦ isHermitian_one,
      leftLocal_zero := fun _ ↦ rfl, rightLocal_last := fun _ ↦ rfl }
  have hloc : IsLocalSketchOps sk 1 1 :=
    ⟨fun c _ ↦ by simpa [leftObs_def, sk] using hasLocalDecomp_one (prefixSites n c.1) 1 le_rfl,
     fun c _ ↦ by simpa [rightObs_def, sk] using hasLocalDecomp_one (suffixSites n c.1) 1 le_rfl⟩
  have hgauge : IsCanonicalSketchGauge hTT sk := fun c _ _ ↦ by
    ext ζ α; rw [Subsingleton.elim ζ 0, Subsingleton.elim α 0, sketchALeft_apply, one_apply_eq]
    have htr : ∀ j : Fin 4, (scaledPauli j).trace = if j = 0 then (Real.sqrt 2 : ℂ) else 0 :=
      fun j ↦ by
        fin_cases j
        · simp only [Matrix.trace_fin_two, scaledPauli_apply, Fin.zero_eta, Fin.isValue, ↓reduceIte,
            pauliUnscaled_zero, one_apply_eq, mul_one]
          rw [← Complex.ofReal_add]; norm_cast
          field_simp; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
        · simp [Matrix.trace_fin_two, scaledPauli_apply]
        · simp [Matrix.trace_fin_two, scaledPauli_apply]
        · simp [Matrix.trace_fin_two, scaledPauli_apply]
    have hst : ∀ iL : prefixSites n c.1 → Fin 4, sketchTensorLeft sk c 0 iL =
        if iL = 0 then (Real.sqrt 2) ^ (prefixSites n c.1).card else 0 := fun iL ↦ by
      rw [sketchTensorLeft_apply]; dsimp [sk]; rw [Matrix.one_mul, Matrix.trace_piKronecker]
      by_cases hi : iL = 0
      · subst hi; simp [htr, ← Complex.ofReal_pow]
      · obtain ⟨l₀, hl₀⟩ := Function.ne_iff.mp hi
        have hne : iL l₀ ≠ 0 := hl₀
        rw [Finset.prod_eq_zero (Finset.mem_univ l₀) (by simp [htr, hne]), Complex.zero_re,
          ite_eq_right_iff.mpr fun h ↦ absurd h hi]
    rw [Finset.sum_eq_single 0
      (fun iL _ hiL ↦ by rw [hst iL, ite_eq_right_iff.mpr fun h ↦ absurd h hiL, zero_mul])
      (by simp)]
    simp only [hst, ↓reduceIte, ttPrefixTensor_def, Pi.zero_apply]
    have hpref : ∀ (m : ℕ) (hm : m ≤ n),
        G.prefixMat m hm (fun _ ↦ 0) 0 0 = (1 / Real.sqrt 2) ^ m := fun m hm ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [TensorTrain.TTDecomposition.prefixMat_succ, Matrix.mul_apply, Fin.sum_univ_one,
          ih (Nat.le_of_succ_le hm), TensorTrain.TTDecomposition.slice_apply]; simp [G, pow_succ]
    have hpm : hTT.G.prefixMat c.1 (Nat.le_of_lt_succ c.2)
        (fun l ↦ if h : l ∈ prefixSites n c.1 then (0 : Fin 4) else 0) ⟨0, by decide⟩ 0 =
        (1 / Real.sqrt 2) ^ c.1 := by
      convert hpref c.1 (Nat.le_of_lt_succ c.2) using 2; ext l; split_ifs <;> rfl
    have hcard : (prefixSites n c.1).card = c.1 :=
      Finset.card_eq_of_bijective (fun a ha ↦ (⟨a, by omega⟩ : Fin n))
        (fun ⟨b, hb⟩ hm ↦ ⟨b, mem_prefixSites.mp hm, rfl⟩)
        (fun a ha ↦ mem_prefixSites.mpr ha) (fun _ _ _ _ h ↦ congrArg Fin.val h)
    rw [hpm, hcard, ← mul_pow, mul_one_div_cancel (by positivity), one_pow]
  have hinj : ∀ c : Fin (n + 1), Function.Injective (sketchZ ρ sk c)ᵀ.mulVec := fun c ↦ by
    have hZ1 : sketchZ ρ sk c = 1 := by
      ext ζ' μ; rw [Subsingleton.elim ζ' 0, Subsingleton.elim μ 0]
      simp [sketchZ_apply, leftObs_def, rightObs_def, sk, hρ.trace]
    rw [hZ1, Matrix.transpose_one]; exact fun x y h ↦ by simpa using h
  exact ⟨ρ, r, inferInstance, inferInstance, hTT, sk, hρ, hloc, hgauge, hinj⟩

end SketchTomography

/-! ### 5. Maximum likelihood estimation with MPS (`sec: MLE`) -/

section MPSMLE

section BornAmplitude
variable {n : ℕ} {a : Fin (n + 1) → ℕ} (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
  (b : Fin n → Fin 2) (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ)

/-- Site-`k` transfer matrix contracting physical leg `j` of `F_k` against row `U_k(b_k, ·)`. -/
def mpsTransferMat (k : Fin n) : Matrix (Fin (a ⟨k.1, Nat.lt_succ_of_le k.2.le⟩))
    (Fin (a ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩)) ℂ :=
  Matrix.of fun α β ↦ ∑ j : Fin 2, U k (b k) j * F.cores k α j β
@[simp, grind =] theorem mpsTransferMat_apply (k : Fin n)
    (α : Fin (a ⟨k.1, Nat.lt_succ_of_le k.2.le⟩)) (β : Fin (a ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩)) :
    mpsTransferMat U b F k α β = ∑ j : Fin 2, U k (b k) j * F.cores k α j β := by rfl

/-- Prefix product of contracted MPS transfer matrices up to site `c ≤ n`. -/
def mpsBornPrefixMat : (c : ℕ) → (hc : c ≤ n) →
    Matrix (Fin (a ⟨0, Nat.zero_lt_succ n⟩)) (Fin (a ⟨c, Nat.lt_succ_of_le hc⟩)) ℂ
  | 0, _ => 1
  | c + 1, hc => mpsBornPrefixMat c (Nat.le_of_succ_le hc) * mpsTransferMat U b F ⟨c, hc⟩
@[simp, grind =] theorem mpsBornPrefixMat_zero (h0 : 0 ≤ n) :
    mpsBornPrefixMat U b F 0 h0 = 1 := by rfl
@[simp, grind =] theorem mpsBornPrefixMat_succ (c : ℕ) (hc : c + 1 ≤ n) :
    mpsBornPrefixMat U b F (c + 1) hc =
      mpsBornPrefixMat U b F c (Nat.le_of_succ_le hc) * mpsTransferMat U b F ⟨c, hc⟩ := by rfl

/-- MPS Born-rule amplitude `⟨b | (⊗_k U_k) | φ⟩` computed by tensor-network contraction. -/
def mpsBornAmplitude [NeZero (a 0)] [NeZero (a (Fin.last n))] : ℂ :=
  mpsBornPrefixMat U b F n le_rfl ⟨0, NeZero.pos (a 0)⟩ ⟨0, NeZero.pos (a (Fin.last n))⟩
theorem mpsBornAmplitude_def [NeZero (a 0)] [NeZero (a (Fin.last n))] :
    mpsBornAmplitude U b F = mpsBornPrefixMat U b F n le_rfl ⟨0, NeZero.pos (a 0)⟩
      ⟨0, NeZero.pos (a (Fin.last n))⟩ := by rfl

private lemma mpsBornPrefixMat_eq_sum (c : ℕ) (hc : c ≤ n)
    (α : Fin (a ⟨0, Nat.zero_lt_succ n⟩)) (β : Fin (a ⟨c, Nat.lt_succ_of_le hc⟩)) :
    mpsBornPrefixMat U b F c hc α β = ∑ x : Fin c → Fin 2,
      (∏ l : Fin c, U ⟨l.1, lt_of_lt_of_le l.2 hc⟩ (b ⟨l.1, lt_of_lt_of_le l.2 hc⟩) (x l)) *
        F.prefixMat c hc (fun l ↦ if h : l.1 < c then x ⟨l.1, h⟩ else 0) α β := by
  induction c with
  | zero =>
    rw [mpsBornPrefixMat_zero, Fintype.sum_unique, Fin.prod_univ_zero, one_mul,
      TensorTrain.TTDecomposition.prefixMat_zero]
  | succ c ih =>
    have hc_le : c ≤ n := Nat.le_of_succ_le hc
    rw [mpsBornPrefixMat_succ, Matrix.mul_apply]
    simp_rw [ih hc_le, mpsTransferMat_apply, TensorTrain.TTDecomposition.prefixMat_succ,
      Matrix.mul_apply, TensorTrain.TTDecomposition.slice_apply]; symm
    rw [← Equiv.sum_comp (Fin.snocEquiv fun _ : Fin (c + 1) ↦ Fin 2), Fintype.sum_prod_type]
    have hpre : ∀ (j : Fin 2) (x' : Fin c → Fin 2), F.prefixMat c hc_le
        (fun l ↦ if h : l.1 < c + 1 then (Fin.snoc (α := fun _ ↦ Fin 2) x' j) ⟨l.1, h⟩ else 0) =
        F.prefixMat c hc_le (fun l ↦ if h : l.1 < c then x' ⟨l.1, h⟩ else 0) :=
      fun j x' ↦ F.prefixMat_eq_of_eq_lt c hc_le fun q hq ↦ by
        rw [dite_eq_left_of_eq_true (eq_true (Nat.lt_succ_of_lt hq)),
          dite_eq_left_of_eq_true (eq_true hq)]
        exact Fin.snoc_castSucc (α := fun _ ↦ Fin 2) j x' ⟨q.1, hq⟩
    have hsplit : ∀ (j : Fin 2) (x' : Fin c → Fin 2), (∏ l : Fin (c + 1),
        U ⟨l.1, lt_of_lt_of_le l.2 hc⟩ (b ⟨l.1, lt_of_lt_of_le l.2 hc⟩)
          ((Fin.snoc (α := fun _ ↦ Fin 2) x' j) l)) =
        (∏ l : Fin c, U ⟨l.1, lt_of_lt_of_le l.2 hc_le⟩ (b ⟨l.1, lt_of_lt_of_le l.2 hc_le⟩)
          (x' l)) * U ⟨c, hc⟩ (b ⟨c, hc⟩) j := fun j x' ↦ by
      rw [Fin.prod_univ_castSucc]; congr 1
      · exact Finset.prod_congr rfl fun l _ ↦ by rw [Fin.snoc_castSucc]; rfl
      · rw [Fin.snoc_last]; rfl
    simp_rw [Fin.snocEquiv_apply, hpre, hsplit,
      show ∀ (j : Fin 2) (x' : Fin c → Fin 2),
        (if h : c < c + 1 then (Fin.snoc (α := fun _ ↦ Fin 2) x' j) ⟨c, h⟩ else 0) = j from
        fun j x' ↦ by simp [show (⟨c, Nat.lt_succ_self c⟩ : Fin (c + 1)) = Fin.last c from rfl]]
    simp_rw [Finset.mul_sum]; conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; conv_lhs => arg 2; ext γ; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun x' _ ↦ by ring

/-- Contracted MPS Born amplitude equals `(Matrix.piKronecker U *ᵥ F.eval) b`. -/
theorem mpsBornAmplitude_eq_piKronecker_mulVec [NeZero (a 0)] [NeZero (a (Fin.last n))] :
    mpsBornAmplitude U b F = (Matrix.piKronecker U *ᵥ F.eval) b := by
  rw [mpsBornAmplitude_def, mpsBornPrefixMat_eq_sum, Matrix.mulVec]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [show (fun l : Fin n ↦ if h : l.1 < n then x ⟨l.1, h⟩ else 0) = x from
      funext fun l ↦ dite_eq_left_of_eq_true (eq_true l.2),
    TensorTrain.TTDecomposition.eval_def]
  simp [Matrix.piKronecker_apply]

end BornAmplitude

section Objective
variable {n B : ℕ} {a : Fin (n + 1) → ℕ} [NeZero (a 0)] [NeZero (a (Fin.last n))]
  (U_samples : Fin B → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (b_samples : Fin B → Fin n → Fin 2)
  (F : TensorTrain.TTDecomposition n (fun _ ↦ 2) a ℂ)

/-- Squared Euclidean normalization constant `Z = ⟨φ | φ⟩ = ∑ x, ‖F.eval x‖²` of an MPS. -/
noncomputable def mpsNormalization : ℝ := ∑ x : Fin n → Fin 2, ‖F.eval x‖ ^ 2
theorem mpsNormalization_def : mpsNormalization F = ∑ x : Fin n → Fin 2, ‖F.eval x‖ ^ 2 := by rfl

/-- MPS normalization matches `Re tr(|φ⟩⟨φ|)`. -/
theorem mpsNormalization_eq_re_trace_ketbra : mpsNormalization F = ((ketbra F.eval).trace).re := by
  simp [mpsNormalization_def, trace_ketbra, Complex.re_sum, -Complex.ofReal_pow]

/-- Negative log-likelihood (NLL) loss for MPS maximum likelihood estimation:
`L(|φ⟩) = - (1 / B) ∑_j log(|⟨b^{(j)} | U^{(j)} | φ⟩|²) + log(⟨φ | φ⟩)`. -/
noncomputable def mpsNLL : ℝ :=
  -(1 / (B : ℝ)) * ∑ j : Fin B,
    Real.log (‖mpsBornAmplitude (U_samples j) (b_samples j) F‖ ^ 2) + Real.log (mpsNormalization F)
theorem mpsNLL_def : mpsNLL U_samples b_samples F = -(1 / (B : ℝ)) * ∑ j : Fin B,
    Real.log (‖mpsBornAmplitude (U_samples j) (b_samples j) F‖ ^ 2) +
    Real.log (mpsNormalization F) := by rfl

/-- Rewriting `mpsNLL` via `Matrix.piKronecker *ᵥ F.eval` and `Re tr(|φ⟩⟨φ|)`. -/
theorem mpsNLL_eq : mpsNLL U_samples b_samples F = -(1 / (B : ℝ)) * ∑ j : Fin B,
      Real.log (‖(Matrix.piKronecker (U_samples j) *ᵥ F.eval) (b_samples j)‖ ^ 2) +
    Real.log ((ketbra F.eval).trace.re) := by
  simp_rw [mpsNLL_def, mpsBornAmplitude_eq_piKronecker_mulVec, mpsNormalization_eq_re_trace_ketbra]

/-- When every sample amplitude and `mpsNormalization F` are nonzero (`1 ≤ B`), `mpsNLL` equals
the empirical negative log-likelihood of the normalized Born probabilities. -/
theorem mpsNLL_eq_neg_avg_log_bornProb (hB : 1 ≤ B)
    (hamp : ∀ j : Fin B, mpsBornAmplitude (U_samples j) (b_samples j) F ≠ 0)
    (hZ : 0 < mpsNormalization F) : mpsNLL U_samples b_samples F = -(1 / (B : ℝ)) * ∑ j : Fin B,
      Real.log (‖mpsBornAmplitude (U_samples j) (b_samples j) F‖ ^ 2 / mpsNormalization F) := by
  have hB0 : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ j : Fin B,
      Real.log (‖mpsBornAmplitude (U_samples j) (b_samples j) F‖ ^ 2 / mpsNormalization F) =
        Real.log (‖mpsBornAmplitude (U_samples j) (b_samples j) F‖ ^ 2) -
          Real.log (mpsNormalization F) := fun j ↦
    Real.log_div (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hamp j))) hZ.ne'
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [mpsNLL_def]; field_simp [hB0]; ring

end Objective

end MPSMLE

end Papers.arxiv_2512_03333
