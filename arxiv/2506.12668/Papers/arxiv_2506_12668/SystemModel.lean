module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sibo Zhang, Bruno Clerckx, David Vargas,
"SIC-Free Rate-Splitting Multiple Access: Constellation-Constrained Optimization and Application
to Large-Scale Systems", arXiv:2506.12668 (v2), https://arxiv.org/abs/2506.12668v2.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2506_12668.Defs
public import PaperLib.InformationTheory.Entropy.ConstellationChannel

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Downlink RSMA System Model and Constellation-Constrained Entropy Prerequisites

Formalization of Section II (`\label{Section_system_model}`, Eqs. (1)–(2)) and Section III-A
(Eqs. (3)–(6)) of Sibo Zhang, Bruno Clerckx,
and David Vargas, *SIC-Free Rate-Splitting Multiple Access: Constellation-Constrained Optimization
and Application to Large-Scale Systems* (`arXiv:2506.12668v2`,
`main.tex`). All results are proved under standard Lean axioms on
top of `Papers.arxiv_2506_12668.Defs` and
`PaperLib.InformationTheory.Entropy.ConstellationChannel`.

## Main declarations and source correspondence

- **Section II** (`\label{Section_system_model}`, Eqs. (1)–(2), `main.tex` lines 108–142):
  `rxSignal_eq_common_add_private`, `rxSignalAfterSIC_eq_private`,
  `rxSignal_eq_rxSignalAfterSIC_of_isSDMA`, `jointEffSignal_of_pc_eq_zero`,
  `RSMAPrecoder.toMatrix`, `RSMAPrecoder.ofMatrix`, `RSMAPrecoder.txSignal_eq_mulVec`,
  `RSMAPrecoder.frobNormSq_eq_sum_normSq_toMatrix`, `IsNormalizedConstellation`,
  `isNormalizedConstellation_bpsk`, `isNormalizedConstellation_qpsk`,
  `avg_txSignal_normSq_eq_frobNormSq`.
- **Section III-A** (Eqs. (3)–(6), `main.tex`
  lines 148–169): `constellationCondEntropy_eq_paper_eq5`, `constellationMutualInfo_eq_paper_eq4`,
  `constellationCondEntropyApprox_eq_paper_eq6`, `constellationCondEntropy_bounds`,
  `constellationMutualInfo_bounds`, `constellationCondEntropy_jensen_approx`,
  `constellationCondEntropy_eq_posterior`, `constellationCondEntropyApprox_bounds`,
  `constellationMutualInfoApprox_bounds`, `constellationCondEntropy_const_signal`,
  `constellationMutualInfo_const_signal`, `constellationCondEntropyApprox_const_signal`,
  `constellationMutualInfoApprox_const_signal`.
- **Non-vacuity witness**: `rsma_system_model_witness`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open Finset

namespace Papers.arxiv_2506_12668

/-! ### Section II: Downlink RSMA System Model -/

section SystemModel

variable {nT K : ℕ}

/-- Decomposition of the received signal at user $k$ into the common-stream component, the sum of
all private-stream components, and additive receiver noise. -/
theorem rxSignal_eq_common_add_private (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ) (sc : ℂ)
    (s : Fin K → ℂ) (n : Fin K → ℂ) (k : Fin K) :
    P.rxSignal h sc s n k =
      misoInner (h k) P.pc * sc + (∑ a : Fin K, misoInner (h k) (P.p a) * s a) + n k := by
  rw [RSMAPrecoder.rxSignal_def, misoInner_def]
  congr 1
  simp_rw [RSMAPrecoder.txSignal_apply, mul_add, Finset.sum_add_distrib, ← mul_assoc,
    ← Finset.sum_mul, ← misoInner_def]
  congr 1
  simp_rw [misoInner_def, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- Under perfect common-stream cancellation, the post-SIC received signal at user $k$ contains
only the private streams and additive noise, with common-stream interference removed. -/
theorem rxSignalAfterSIC_eq_private (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ) (sc : ℂ)
    (s : Fin K → ℂ) (n : Fin K → ℂ) (k : Fin K) :
    P.rxSignalAfterSIC h sc s n k = (∑ a : Fin K, misoInner (h k) (P.p a) * s a) + n k := by
  rw [RSMAPrecoder.rxSignalAfterSIC_def, rxSignal_eq_common_add_private]; ring

/-- When an RSMA precoder specializes to SDMA ($\|\mathbf{p}_{\mathrm{c}}\|^2 = 0$), the raw
received signal coincides identically with the post-SIC received signal. -/
theorem rxSignal_eq_rxSignalAfterSIC_of_isSDMA {P : RSMAPrecoder nT K} (hSDMA : P.isSDMA)
    (h : Fin K → Fin nT → ℂ) (sc : ℂ) (s : Fin K → ℂ) (n : Fin K → ℂ) (k : Fin K) :
    P.rxSignal h sc s n k = P.rxSignalAfterSIC h sc s n k := by
  rw [RSMAPrecoder.isSDMA_iff] at hSDMA
  rw [RSMAPrecoder.rxSignalAfterSIC_def, hSDMA, misoInner_zero_right, zero_mul, sub_zero]

/-- When the common-stream precoder vanishes (`P.pc = 0`), the effective noiseless joint signal
reduces to the effective noiseless private signal. -/
theorem jointEffSignal_of_pc_eq_zero {P : RSMAPrecoder nT K} (hpc : P.pc = 0)
    (h : Fin K → Fin nT → ℂ) (M : Finset (Fin K)) (k : Fin K) (x : ℂ × (Fin K → ℂ)) :
    jointEffSignal P h M k x = privateEffSignal P h M k x.2 := by
  rw [jointEffSignal_def, hpc, misoInner_zero_right, zero_mul, zero_add]

/-! #### Matrix Bridge for `RSMAPrecoder` -/

/-- Matrix representation $\mathbf{P} = [\mathbf{p}_{\mathrm{c}}, \mathbf{p}_1, \dots,
\mathbf{p}_K] \in \mathbb{C}^{n_{\mathrm{T}} \times (1 + K)}$ of an `RSMAPrecoder nT K`, indexing
the common-stream column by `none` and private-stream column $k$ by `some k`. -/
def RSMAPrecoder.toMatrix (P : RSMAPrecoder nT K) : Matrix (Fin nT) (Option (Fin K)) ℂ :=
  fun i o ↦ match o with | none => P.pc i | some k => P.p k i

/-- Definitional unfolding of `RSMAPrecoder.toMatrix`. -/
theorem RSMAPrecoder.toMatrix_def (P : RSMAPrecoder nT K) :
    P.toMatrix = fun i o ↦ match o with | none => P.pc i | some k => P.p k i := by rfl

@[simp, grind =]
theorem RSMAPrecoder.toMatrix_apply_none (P : RSMAPrecoder nT K) (i : Fin nT) :
    P.toMatrix i none = P.pc i := by rfl

@[simp, grind =]
theorem RSMAPrecoder.toMatrix_apply_some (P : RSMAPrecoder nT K) (i : Fin nT) (k : Fin K) :
    P.toMatrix i (some k) = P.p k i := by rfl

/-- Inverse of `RSMAPrecoder.toMatrix`, constructing an `RSMAPrecoder nT K` from a complex matrix
indexed by `Fin nT` and `Option (Fin K)`. -/
def RSMAPrecoder.ofMatrix (M : Matrix (Fin nT) (Option (Fin K)) ℂ) : RSMAPrecoder nT K where
  pc i := M i none
  p k i := M i (some k)

@[simp, grind =]
theorem RSMAPrecoder.ofMatrix_pc (M : Matrix (Fin nT) (Option (Fin K)) ℂ) (i : Fin nT) :
    (RSMAPrecoder.ofMatrix M).pc i = M i none := by rfl

@[simp, grind =]
theorem RSMAPrecoder.ofMatrix_p (M : Matrix (Fin nT) (Option (Fin K)) ℂ) (k : Fin K)
    (i : Fin nT) : (RSMAPrecoder.ofMatrix M).p k i = M i (some k) := by rfl

@[simp]
theorem RSMAPrecoder.ofMatrix_toMatrix (P : RSMAPrecoder nT K) :
    RSMAPrecoder.ofMatrix P.toMatrix = P := by ext <;> rfl

@[simp]
theorem RSMAPrecoder.toMatrix_ofMatrix (M : Matrix (Fin nT) (Option (Fin K)) ℂ) :
    (RSMAPrecoder.ofMatrix M).toMatrix = M := by ext i o; cases o <;> rfl

/-- The transmitted baseband signal $\mathbf{x} = \mathbf{P}\mathbf{s}$ coincides with the matrix-
vector product `P.toMatrix.mulVec` applied to the stacked symbol vector
$[s_{\mathrm{c}}, s_1, \dots, s_K]^T$. -/
theorem RSMAPrecoder.txSignal_eq_mulVec (P : RSMAPrecoder nT K) (sc : ℂ) (s : Fin K → ℂ) :
    P.txSignal sc s = P.toMatrix.mulVec (fun o ↦ match o with | none => sc | some k => s k) := by
  ext i
  rw [RSMAPrecoder.txSignal_apply, Matrix.mulVec, dotProduct, Fintype.sum_option]; rfl

/-- The squared Frobenius norm of an `RSMAPrecoder` equals the sum of squared moduli of the entries
of `P.toMatrix`. -/
theorem RSMAPrecoder.frobNormSq_eq_sum_normSq_toMatrix (P : RSMAPrecoder nT K) :
    P.frobNormSq = ∑ i : Fin nT, ∑ o : Option (Fin K), Complex.normSq (P.toMatrix i o) := by
  rw [RSMAPrecoder.frobNormSq_def, vecNormSq_def]
  simp_rw [Fintype.sum_option, RSMAPrecoder.toMatrix_apply_none, RSMAPrecoder.toMatrix_apply_some,
    Finset.sum_add_distrib, vecNormSq_def]
  congr 1; exact Finset.sum_comm

/-! #### Unit-Power Zero-Mean Constellations and Expected Transmit Power -/

/-- A finite complex constellation $\mathcal{X} \subset \mathbb{C}$ is normalized if it is
non-empty, zero-mean ($\sum_{s \in \mathcal{X}} s = 0$), and has unit average symbol power
($\frac{1}{|\mathcal{X}|} \sum_{s \in \mathcal{X}} |s|^2 = 1$). -/
def IsNormalizedConstellation (X : Finset ℂ) : Prop :=
  X.Nonempty ∧ (∑ s ∈ X, s) = 0 ∧ (1 / (X.card : ℝ)) * ∑ s ∈ X, Complex.normSq s = 1

/-- Definitional unfolding of `IsNormalizedConstellation`. -/
theorem isNormalizedConstellation_def (X : Finset ℂ) :
    IsNormalizedConstellation X =
      (X.Nonempty ∧ (∑ s ∈ X, s) = 0 ∧ (1 / (X.card : ℝ)) * ∑ s ∈ X, Complex.normSq s = 1) := by rfl

/-- Characterization of `IsNormalizedConstellation`. -/
@[simp, grind =]
theorem isNormalizedConstellation_iff {X : Finset ℂ} :
    IsNormalizedConstellation X ↔
      X.Nonempty ∧ (∑ s ∈ X, s) = 0 ∧ (1 / (X.card : ℝ)) * ∑ s ∈ X, Complex.normSq s = 1 := by
  exact Iff.rfl

/-- The BPSK constellation $\{1, -1\}$ is normalized (zero-mean and unit average power). -/
theorem isNormalizedConstellation_bpsk : IsNormalizedConstellation ({1, -1} : Finset ℂ) := by
  have hne : (1 : ℂ) ≠ -1 := by norm_num
  refine ⟨⟨1, by simp⟩, by rw [Finset.sum_pair hne]; ring, ?_⟩
  rw [Finset.card_pair hne, Finset.sum_pair hne]; norm_num

/-- The unit-energy QPSK constellation $\{1, i, -1, -i\}$ is normalized. -/
theorem isNormalizedConstellation_qpsk :
    IsNormalizedConstellation ({1, Complex.I, -1, -Complex.I} : Finset ℂ) := by
  have h1 : (1 : ℂ) ∉ ({Complex.I, -1, -Complex.I} : Finset ℂ) := by
    simp [Complex.ext_iff]; norm_num
  have h2 : (Complex.I : ℂ) ∉ ({-1, -Complex.I} : Finset ℂ) := by simp [Complex.ext_iff]; norm_num
  have h3 : (-1 : ℂ) ≠ -Complex.I := by simp [Complex.ext_iff]
  refine ⟨⟨1, by simp⟩, ?_, ?_⟩
  · rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_pair h3]; ring
  · rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_pair h3,
      Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_pair h3,
      Complex.normSq_neg, Complex.normSq_neg, Complex.normSq_one, Complex.normSq_I]
    norm_num

private lemma sum_piFinset_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y : ι → Finset ℂ) (f : ι → ℂ → ℂ) :
    (∑ s ∈ Fintype.piFinset Y, ∏ m : ι, f m (s m)) = ∏ m : ι, ∑ z ∈ Y m, f m z := by
  have hbij : (∑ s ∈ Fintype.piFinset Y, ∏ m : ι, f m (s m)) =
      ∑ t : (m : ι) → ↥(Y m), ∏ m : ι, f m (t m).1 := by
    refine (Finset.sum_nbij (fun (t : (m : ι) → ↥(Y m)) m ↦ (t m).1) ?_ ?_ ?_ ?_).symm
    · intro t _; rw [Fintype.mem_piFinset]; exact fun m ↦ (t m).2
    · intro t₁ _ t₂ _ h; ext m; exact congrFun h m
    · intro s hs; rw [Finset.mem_coe, Fintype.mem_piFinset] at hs
      exact ⟨fun m ↦ ⟨s m, hs m⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
    · intro _ _; rfl
  rw [hbij, ← Fintype.prod_sum (fun m (z : ↥(Y m)) ↦ f m z.1)]
  exact Finset.prod_congr rfl fun m _ ↦ Finset.sum_coe_sort (Y m) (f m)

private lemma sum_piFinset_mul_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Y : ι → Finset ℂ} (hY : ∀ m, IsNormalizedConstellation (Y m)) (j k : ι) :
    (∑ s ∈ Fintype.piFinset Y, s j * star (s k)) =
      if j = k then ((Fintype.piFinset Y).card : ℂ) else 0 := by
  split_ifs with hjk
  · subst hjk
    simp_rw [show ∀ s : ι → ℂ, s j * star (s j) =
      ∏ m : ι, (if m = j then s m * star (s m) else (1 : ℂ)) from fun s ↦ by simp]
    rw [sum_piFinset_prod Y (fun m z ↦ if m = j then z * star z else (1 : ℂ)),
      Fintype.card_piFinset, Nat.cast_prod]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    split_ifs with hmj
    · subst hmj
      rcases hY m with ⟨hne, _, hpow⟩
      have hcard_ne : ((Y m).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_ne_zero
      have hsum_real : (∑ z ∈ Y m, Complex.normSq z) = ((Y m).card : ℝ) := by
        have h := congrArg (fun r : ℝ ↦ ((Y m).card : ℝ) * r) hpow
        rwa [← mul_assoc, mul_one_div_cancel hcard_ne, one_mul, mul_one] at h
      simp_rw [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_sum, hsum_real]
      exact Complex.ofReal_natCast (Y m).card
    · simp
  · have hprod : ∀ s : ι → ℂ, s j * star (s k) =
        ∏ m : ι, (if m = j then s m else if m = k then star (s m) else (1 : ℂ)) := fun s ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase (Finset.univ.erase j) _
          (Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_univ k⟩)]
      simp only [ite_true, Ne.symm hjk, ite_false]
      rw [Finset.prod_eq_one fun x hx ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hx; simp [hx.1, hx.2.1], mul_one]
    simp_rw [hprod]
    rw [sum_piFinset_prod Y (fun m z ↦ if m = j then z else if m = k then star z else (1 : ℂ))]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [(hY j).2.1])

private lemma sum_piFinset_normSq_linear {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Y : ι → Finset ℂ} (hY : ∀ m, IsNormalizedConstellation (Y m)) (w : ι → ℂ) :
    (∑ s ∈ Fintype.piFinset Y, Complex.normSq (∑ j : ι, w j * s j)) =
      ((Fintype.piFinset Y).card : ℝ) * ∑ j : ι, Complex.normSq (w j) := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj, map_sum, map_mul, ← Complex.star_def, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ j : ι,
      (∑ x ∈ Fintype.piFinset Y, ∑ k : ι, w j * x j * (star (w k) * star (x k))) =
        ((Fintype.piFinset Y).card : ℂ) * (w j * star (w j)) := fun j ↦ by
    rw [Finset.sum_comm]
    have hstep : ∀ k : ι,
        (∑ x ∈ Fintype.piFinset Y, w j * x j * (star (w k) * star (x k))) =
          w j * star (w k) * ∑ x ∈ Fintype.piFinset Y, x j * star (x k) := fun k ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    simp_rw [hstep, sum_piFinset_mul_conj hY j, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    ring
  simp_rw [hinner]

/-- Expected transmit power identity $\mathbb{E}[\|\mathbf{P}\mathbf{s}\|^2] =
\|\mathbf{P}\|_{\mathrm{F}}^2$ for independent uniform symbols drawn from zero-mean, unit-power
constellations ($\mathbb{E}\{\mathbf{s}\mathbf{s}^H\} = \mathbf{I}_{K+1}$). -/
theorem avg_txSignal_normSq_eq_frobNormSq (P : RSMAPrecoder nT K) (Xc : Finset ℂ)
    (Xp : Fin K → Finset ℂ) (hXc : IsNormalizedConstellation Xc)
    (hXp : ∀ a : Fin K, IsNormalizedConstellation (Xp a)) :
    (1 / ((Xc ×ˢ piConstellation Finset.univ Xp).card : ℝ)) *
      ∑ x ∈ Xc ×ˢ piConstellation Finset.univ Xp, vecNormSq (P.txSignal x.1 x.2) =
      P.frobNormSq := by
  let Y : Option (Fin K) → Finset ℂ := Option.elim' Xc Xp
  have hY : ∀ o : Option (Fin K), IsNormalizedConstellation (Y o) := fun o ↦ by
    cases o with | none => exact hXc | some a => exact hXp a
  have hcard_eq : (Xc ×ˢ piConstellation Finset.univ Xp).card = (Fintype.piFinset Y).card := by
    rw [Finset.card_product, card_piConstellation, Fintype.card_piFinset, Fintype.prod_option]; rfl
  have hcard_pos : (0 : ℝ) < (Fintype.piFinset Y).card := by
    rw [Fintype.card_piFinset, Nat.cast_prod]
    exact Finset.prod_pos fun o _ ↦ Nat.cast_pos.mpr (hY o).1.card_pos
  have hsum_bij :
      (∑ x ∈ Xc ×ˢ piConstellation Finset.univ Xp, vecNormSq (P.txSignal x.1 x.2)) =
        ∑ t ∈ Fintype.piFinset Y,
          ∑ i : Fin nT, Complex.normSq (∑ o : Option (Fin K), P.toMatrix i o * t o) := by
    refine Finset.sum_nbij (fun x ↦ Option.elim' x.1 x.2) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_product, mem_piConstellation] at hx; rw [Fintype.mem_piFinset]
      rintro (_ | a)
      · exact hx.1
      · simpa [Y] using hx.2 a
    · intro x₁ _ x₂ _ heq
      ext
      · exact congrFun heq none
      · rename_i a; exact congrFun heq (some a)
    · intro t ht
      rw [Finset.mem_coe, Fintype.mem_piFinset] at ht
      refine ⟨(t none, fun a ↦ t (some a)), ?_, by ext o; cases o <;> rfl⟩
      rw [Finset.mem_coe, Finset.mem_product, mem_piConstellation]
      exact ⟨ht none, fun a ↦ by simpa [Y] using ht (some a)⟩
    · intro x _
      rw [vecNormSq_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RSMAPrecoder.txSignal_apply, Fintype.sum_option]; rfl
  rw [hcard_eq, hsum_bij, Finset.sum_comm]
  simp_rw [sum_piFinset_normSq_linear hY]
  rw [← Finset.mul_sum, ← mul_assoc, one_div_mul_cancel hcard_pos.ne', one_mul,
    RSMAPrecoder.frobNormSq_eq_sum_normSq_toMatrix]

end SystemModel

/-! ### Section III-A: Constellation-Constrained Conditional Entropy and Mutual Information -/

section ConstellationEntropy

variable {ι : Type*}

/-- Exact conditional entropy in bits written with `log2` and `symDiff`. -/
theorem constellationCondEntropy_eq_paper_eq5 (X : Finset ι) (eff : ι → ℂ) (σ : ℝ) :
    InformationTheory.constellationCondEntropy X eff σ =
      1 / Real.log 2 + (1 / (X.card : ℝ)) * ∑ m ∈ X,
        InformationTheory.complexGaussianExpect σ (fun n ↦
          log2 (∑ l ∈ X, Real.exp (-Complex.normSq (symDiff (eff m) (eff l) + n) / σ ^ 2))) := by
  simp only [InformationTheory.constellationCondEntropy_def, log2_eq_logb, symDiff_apply]

/-- Constellation-constrained mutual information $\log_2 |\mathcal{X}| - H(\mathbf{s} \mid y)$. -/
theorem constellationMutualInfo_eq_paper_eq4 (X : Finset ι) (eff : ι → ℂ) (σ : ℝ) :
    InformationTheory.constellationMutualInfo X eff σ =
      log2 (X.card : ℝ) - InformationTheory.constellationCondEntropy X eff σ := by
  rw [InformationTheory.constellationMutualInfo_def, log2_eq_logb]

/-- Closed-form Jensen-approximated conditional entropy in bits with `log2` and `symDiff`. -/
theorem constellationCondEntropyApprox_eq_paper_eq6 (X : Finset ι) (eff : ι → ℂ) (σ : ℝ) :
    InformationTheory.constellationCondEntropyApprox X eff σ =
      (1 / (X.card : ℝ)) * ∑ m ∈ X,
        log2 (∑ l ∈ X, Real.exp (-Complex.normSq (symDiff (eff m) (eff l)) / (2 * σ ^ 2))) := by
  simp only [InformationTheory.constellationCondEntropyApprox_def, log2_eq_logb, symDiff_apply]

/-- Exact conditional entropy lies in $[0, \log_2 |\mathcal{X}|]$ for $\sigma > 0$. -/
theorem constellationCondEntropy_bounds {X : Finset ι} (hX : X.Nonempty) (eff : ι → ℂ) {σ : ℝ}
    (hσ : 0 < σ) :
    0 ≤ InformationTheory.constellationCondEntropy X eff σ ∧
      InformationTheory.constellationCondEntropy X eff σ ≤ log2 (X.card : ℝ) :=
  ⟨InformationTheory.constellationCondEntropy_nonneg hX eff hσ,
    (log2_eq_logb _).symm ▸ InformationTheory.constellationCondEntropy_le_logb_card hX eff hσ⟩

/-- Exact constellation-constrained mutual information lies in $[0, \log_2 |\mathcal{X}|]$. -/
theorem constellationMutualInfo_bounds {X : Finset ι} (hX : X.Nonempty) (eff : ι → ℂ) {σ : ℝ}
    (hσ : 0 < σ) :
    0 ≤ InformationTheory.constellationMutualInfo X eff σ ∧
      InformationTheory.constellationMutualInfo X eff σ ≤ log2 (X.card : ℝ) :=
  ⟨InformationTheory.constellationMutualInfo_nonneg hX eff hσ,
    (log2_eq_logb _).symm ▸ InformationTheory.constellationMutualInfo_le_logb_card hX eff hσ⟩

/-- Jensen upper bound: exact conditional entropy is bounded above by the shifted approximation. -/
theorem constellationCondEntropy_jensen_approx {X : Finset ι} (hX : X.Nonempty) (eff : ι → ℂ)
    {σ : ℝ} (hσ : 0 < σ) :
    InformationTheory.constellationCondEntropy X eff σ ≤
      (1 / Real.log 2 - 1) + InformationTheory.constellationCondEntropyApprox X eff σ :=
  InformationTheory.constellationCondEntropy_le_constellationCondEntropyApprox_add hX eff hσ

/-- Exact conditional entropy equals the average expected binary posterior cross-entropy. -/
theorem constellationCondEntropy_eq_posterior {X : Finset ι} (hX : X.Nonempty) (eff : ι → ℂ)
    {σ : ℝ} (hσ : 0 < σ) :
    InformationTheory.constellationCondEntropy X eff σ =
      -(1 / (X.card : ℝ)) * ∑ m ∈ X,
        InformationTheory.complexGaussianExpect σ (fun n ↦
          log2 (InformationTheory.constellationPosterior X eff σ m (eff m + n))) := by
  simp_rw [log2_eq_logb]; exact InformationTheory.constellationCondEntropy_eq_posterior hX eff hσ

/-- Approximate conditional entropy lies in $[0, \log_2 |\mathcal{X}|]$. -/
theorem constellationCondEntropyApprox_bounds (X : Finset ι) (eff : ι → ℂ) (σ : ℝ) :
    0 ≤ InformationTheory.constellationCondEntropyApprox X eff σ ∧
      InformationTheory.constellationCondEntropyApprox X eff σ ≤ log2 (X.card : ℝ) :=
  ⟨InformationTheory.constellationCondEntropyApprox_nonneg X eff σ,
    (log2_eq_logb _).symm ▸ InformationTheory.constellationCondEntropyApprox_le_logb_card X eff σ⟩

/-- Approximate mutual information lies in $[0, \log_2 |\mathcal{X}|]$. -/
theorem constellationMutualInfoApprox_bounds (X : Finset ι) (eff : ι → ℂ) (σ : ℝ) :
    0 ≤ InformationTheory.constellationMutualInfoApprox X eff σ ∧
      InformationTheory.constellationMutualInfoApprox X eff σ ≤ log2 (X.card : ℝ) :=
  ⟨InformationTheory.constellationMutualInfoApprox_nonneg X eff σ,
    (log2_eq_logb _).symm ▸ InformationTheory.constellationMutualInfoApprox_le_logb_card X eff σ⟩

/-- Exact conditional entropy under a constant noiseless signal equals $\log_2 |\mathcal{X}|$. -/
theorem constellationCondEntropy_const_signal {X : Finset ι} (hX : X.Nonempty) (c : ℂ) {σ : ℝ}
    (hσ : 0 < σ) :
    InformationTheory.constellationCondEntropy X (fun _ ↦ c) σ = log2 (X.card : ℝ) := by
  rw [log2_eq_logb]; exact InformationTheory.constellationCondEntropy_const hX c hσ

/-- Exact mutual information under a constant noiseless signal vanishes for $\sigma > 0$. -/
theorem constellationMutualInfo_const_signal {X : Finset ι} (hX : X.Nonempty) (c : ℂ) {σ : ℝ}
    (hσ : 0 < σ) :
    InformationTheory.constellationMutualInfo X (fun _ ↦ c) σ = 0 :=
  InformationTheory.constellationMutualInfo_const hX c hσ

/-- Approximate conditional entropy under a constant noiseless signal equals
$\log_2 |\mathcal{X}|$. -/
theorem constellationCondEntropyApprox_const_signal {X : Finset ι} (hX : X.Nonempty) (c : ℂ)
    (σ : ℝ) :
    InformationTheory.constellationCondEntropyApprox X (fun _ ↦ c) σ = log2 (X.card : ℝ) := by
  rw [log2_eq_logb]; exact InformationTheory.constellationCondEntropyApprox_const hX c σ

/-- Approximate mutual information under a constant noiseless signal vanishes. -/
theorem constellationMutualInfoApprox_const_signal {X : Finset ι} (hX : X.Nonempty) (c : ℂ)
    (σ : ℝ) :
    InformationTheory.constellationMutualInfoApprox X (fun _ ↦ c) σ = 0 := by
  rw [InformationTheory.constellationMutualInfoApprox_def,
    InformationTheory.constellationCondEntropyApprox_const hX c σ, sub_self]

end ConstellationEntropy

/-! ### Non-Vacuity Witness -/

/-- Concrete 2-antenna, 2-user RSMA vs. SDMA witness with unit-energy QPSK constellations. -/
theorem rsma_system_model_witness :
    ∃ (Xqpsk : Finset ℂ) (P Psdma : RSMAPrecoder 2 2),
      IsNormalizedConstellation Xqpsk ∧ ¬P.isSDMA ∧ Psdma.isSDMA ∧ P.frobNormSq = 3 ∧
      (1 / ((Xqpsk ×ˢ piConstellation Finset.univ (fun _ : Fin 2 ↦ Xqpsk)).card : ℝ)) *
        ∑ x ∈ Xqpsk ×ˢ piConstellation Finset.univ (fun _ : Fin 2 ↦ Xqpsk),
          vecNormSq (P.txSignal x.1 x.2) = P.frobNormSq ∧
      (∀ (h : Fin 2 → Fin 2 → ℂ) (sc : ℂ) (s n : Fin 2 → ℂ) (k : Fin 2),
        Psdma.rxSignal h sc s n k = Psdma.rxSignalAfterSIC h sc s n k) := by
  let Xqpsk : Finset ℂ := {1, Complex.I, -1, -Complex.I}
  let P : RSMAPrecoder 2 2 := { pc := ![1, 0], p := ![![1, 0], ![0, 1]] }
  let Psdma : RSMAPrecoder 2 2 := { pc := 0, p := ![![1, 0], ![0, 1]] }
  have hQ : IsNormalizedConstellation Xqpsk := isNormalizedConstellation_qpsk
  have hNotSDMA : ¬P.isSDMA := by
    rw [RSMAPrecoder.isSDMA_iff]; intro h0; have h00 := congrFun h0 0; simp [P] at h00
  have hSDMA : Psdma.isSDMA := RSMAPrecoder.isSDMA_iff.mpr rfl
  have hfrob : P.frobNormSq = 3 := by
    simp only [RSMAPrecoder.frobNormSq_def, vecNormSq_def, Fin.sum_univ_two, P,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.normSq_one, Complex.normSq_zero]
    norm_num
  refine ⟨Xqpsk, P, Psdma, hQ, hNotSDMA, hSDMA, hfrob,
    avg_txSignal_normSq_eq_frobNormSq P Xqpsk (fun _ ↦ Xqpsk) hQ (fun _ ↦ hQ),
    fun h sc s n k ↦ rxSignal_eq_rxSignalAfterSIC_of_isSDMA hSDMA h sc s n k⟩

end Papers.arxiv_2506_12668

end
