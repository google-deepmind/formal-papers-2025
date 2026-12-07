module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Westphal, Stephen Hailes, Mirco
   Musolesi, "A Generalized Information Bottleneck Theory of Deep Learning", arXiv:2509.26327
   (v3), https://arxiv.org/abs/2509.26327v3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26327.Defs

import PaperLib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Upper Bound on the Standard Information Bottleneck by GIB (Theorem 1)

This module formalizes Theorem 1 (Section 4, Eq. 6) and its step-by-step derivation (Appendix B,
Eqs. 7–16) from:
Charles Westphal, Stephen Hailes, and Mirco Musolesi,
*A Generalized Information Bottleneck Theory of Deep Learning*, `arXiv:2509.26327v3` (2026).

## Main declarations

- `mutualInfoRV_le_of_condMutualInfoRV_eq_zero`: Data Processing Inequality along a Markov chain
  $A - B - C$ ($I(A; C \mid B) = 0 \implies I(A; C) \le I(A; B)$).
- `gibObjectiveReal_ge_ibObjectiveReal_ae`: almost-everywhere form of **Theorem 1**
  ($Z =_{\mathrm{a.e.}} Y$, $Q =_{\mathrm{a.e.}} Z$).
- `gibObjectiveReal_ge_ibObjectiveReal`: **Theorem 1** (Section 4, Eq. 6 & Appendix B):
  under perfect training accuracy ($Q = Z = Y$), deterministic prediction given input
  ($H(Z \mid \mathcal{X}) = 0$), and the Markov chain $\mathcal{X} - \mathcal{T} - Z$
  ($I(\mathcal{X}; Z \mid \mathcal{T}) = 0$), for any $\beta > 0$ and $N = n + 1 \ge 1$,
  $I(\mathcal{T}; Y) - \beta^{-1} I(\mathcal{X}; \mathcal{T}) \le
  I(Z; Y) - \frac{1}{2\beta N} \sum_{i=1}^N (I(\mathcal{X}^{-i}; Q) + I(X^i; Q))$.
  Neither the reverse Markov chain $Y - \mathcal{X} - \mathcal{T}$ nor finiteness of $\tau$ is
  required, since $I(\mathcal{T}; Y) \le H(Y)$ holds unconditionally for finite target alphabets.
- `gibObjectiveEReal_ge_ibObjectiveEReal`: extended-real form of **Theorem 1** for all
  $\beta \in (0, \infty]$.
- `gibObjectiveReal_ge_ibObjectiveReal_of_comp`: corollary when $\mathcal{T} = f(\mathcal{X})$
  and $Z = g(\mathcal{T})$ are deterministic feed-forward layers.
- `uninverted_beta_ib_gt_gib_counterexample`: explicit Bernoulli witness demonstrating why the
  left-hand side requires $\beta^{-1}$ (as in Eq. 1 and Appendix B) rather than the un-inverted
  $\beta$ printed in Eq. 6.
- `reversed_markov_chain_dpi_counterexample`: explicit Bernoulli witness demonstrating why
  $\mathcal{X} \to \mathcal{T} \to Y$ ($I(\mathcal{X}; Y \mid \mathcal{T}) = 0$) does not imply
  $I(\mathcal{T}; Y) \le I(\mathcal{X}; Y)$ (Appendix B, line 348).

## Source correspondence

- `main_paper2.tex` lines 200–205 (Theorem 1, Eq. 6) and lines 329–355 (Appendix B, Eqs. 7–16):
  `gibObjectiveReal_ge_ibObjectiveReal_ae`, `gibObjectiveReal_ge_ibObjectiveReal`,
  `gibObjectiveEReal_ge_ibObjectiveEReal`, `gibObjectiveReal_ge_ibObjectiveReal_of_comp`.

## Formalization notes

- In `main_paper2.tex` line 203 (Theorem 1, Eq. 6), the left-hand side is printed as
  $I(\mathcal{T}; Y) - \beta I(\mathcal{X}; \mathcal{T})$ instead of
  $I(\mathcal{T}; Y) - \beta^{-1} I(\mathcal{X}; \mathcal{T})$ (used in Eq. 1, line 112, and
  throughout the proof in Appendix B, lines 346–352). For $\beta \in (0, 1)$ (for example
  $\beta = 1/2$ on a fair Bernoulli variable with $N = 1$), the un-inverted expression
  $I(\mathcal{T}; Y) - \beta I(\mathcal{X}; \mathcal{T})$ strictly exceeds
  $\mathcal{L}_{\mathrm{GIB}}$ (`uninverted_beta_ib_gt_gib_counterexample`).
- In `main_paper2.tex` line 348 (Appendix B), the step $I(\mathcal{T}; Y) \le I(\mathcal{X}; Y)$
  is attributed to $\mathcal{X} \to \mathcal{T} \to Y$; it holds along the standard IB encoder
  Markov chain $Y - \mathcal{X} - \mathcal{T}$ ($I(Y; \mathcal{T} \mid \mathcal{X}) = 0$),
  whereas $\mathcal{X} \to \mathcal{T} \to Y$ allows $I(\mathcal{X}; Y) = 0 < \log 2 =
  I(\mathcal{T}; Y)$ (`reversed_markov_chain_dpi_counterexample`).
-/

public section

namespace Papers.arxiv_2509_26327

open MeasureTheory InformationTheory
open scoped ENNReal ProbabilityTheory

section DataProcessing

variable {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace γ]

/-- **Data Processing Inequality from conditional independence**:
if $A - B - C$ forms a Markov chain ($I(A; C \mid B) = 0$), then $I(A; C) \le I(A; B)$. -/
theorem mutualInfoRV_le_of_condMutualInfoRV_eq_zero
    [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace γ] [Nonempty γ]
    {A : Ω → α} {B : Ω → β} {C : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hC : AEMeasurable C P)
    (hmarkov : condMutualInfoRV A C B P = 0) :
    mutualInfoRV A C P ≤ mutualInfoRV A B P := by
  have hcomm : condMutualInfoRV C A B P = 0 := by
    rw [condMutualInfoRV_comm hC hA hB, hmarkov]
  have hle := InformationTheory.mutualInfoRV_le_left_of_condMutualInfoRV_eq_zero hB hC hA hcomm
  rwa [mutualInfoRV_comm hB hA] at hle

end DataProcessing

section IBUpperBound

variable {Ω τ η : Type*} [MeasurableSpace Ω]
  [MeasurableSpace τ] [StandardBorelSpace τ] [Nonempty τ]
  [MeasurableSpace η] [Fintype η] [MeasurableSingletonClass η] [StandardBorelSpace η] [Nonempty η]

/-- **Theorem 1 (almost-everywhere form, Section 4, Eq. 6)**:
under almost-everywhere perfect training accuracy ($Z =_{\mathrm{a.e.}} Y$ and
$Q =_{\mathrm{a.e.}} Z$), deterministic prediction given the input ($H(Z \mid \mathcal{X}) = 0$),
and the Markov chain $\mathcal{X} - \mathcal{T} - Z$ ($I(\mathcal{X}; Z \mid \mathcal{T}) = 0$),
for every $\beta > 0$ and $N = n + 1 \ge 1$ the standard Information Bottleneck objective is
upper bounded by the Generalized Information Bottleneck objective:
$$I(\mathcal{T}; Y) - \beta^{-1} I(\mathcal{X}; \mathcal{T}) \le
I(Z; Y) - \frac{1}{2\beta N}\sum_{i=1}^N \left(I(\mathcal{X}^{-i}; Q) + I(X^i; Q)\right).$$ -/
theorem gibObjectiveReal_ge_ibObjectiveReal_ae
    {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, Fintype (α i)] [∀ i, MeasurableSingletonClass (α i)]
    [∀ i, StandardBorelSpace (α i)] [∀ i, Nonempty (α i)]
    (X : ∀ i : Fin (n + 1), Ω → α i) (T : Ω → τ) (Y Z Q : Ω → η)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hT : AEMeasurable T P) (hY : AEMeasurable Y P)
    (hZY : Z =ᵐ[P] Y) (hQZ : Q =ᵐ[P] Z)
    (hDet : condEntropyRVReal Z (fun ω i ↦ X i ω) P = 0)
    (hMarkovXTZ : condMutualInfoRV (fun ω i ↦ X i ω) Z T P = 0)
    {β : ℝ} (hβ : 0 < β) :
    ibObjectiveReal (fun ω i ↦ X i ω) T Y P β ≤ gibObjectiveReal X Z Y Q P β :=
  PaperLib.InformationTheory.gibObjectiveReal_ge_ibObjectiveReal_ae
    hX hT hY hZY hQZ hDet hMarkovXTZ hβ

/-- **Theorem 1** (Section 4, Eq. 6 & Appendix B, Eqs. 7–16):
under perfect training accuracy ($Q = Z = Y$), deterministic prediction given the input
($H(Z \mid \mathcal{X}) = 0$), and the Markov chain $\mathcal{X} - \mathcal{T} - Z$
($I(\mathcal{X}; Z \mid \mathcal{T}) = 0$), for every $\beta > 0$ and $N = n + 1 \ge 1$
the standard Information Bottleneck objective is upper bounded by the Generalized Information
Bottleneck objective:
$$I(\mathcal{T}; Y) - \beta^{-1} I(\mathcal{X}; \mathcal{T}) \le
I(Z; Y) - \frac{1}{2\beta N}\sum_{i=1}^N \left(I(\mathcal{X}^{-i}; Q) + I(X^i; Q)\right).$$
Unlike the heuristic step in Appendix B (`main_paper2.tex:348`), neither the reverse Markov chain
$Y - \mathcal{X} - \mathcal{T}$ nor finiteness of $\tau$ is needed because
$I(\mathcal{T}; Y) \le H(Y)$ holds unconditionally for finite target alphabets. -/
theorem gibObjectiveReal_ge_ibObjectiveReal
    {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, Fintype (α i)] [∀ i, MeasurableSingletonClass (α i)]
    [∀ i, StandardBorelSpace (α i)] [∀ i, Nonempty (α i)]
    (X : ∀ i : Fin (n + 1), Ω → α i) (T : Ω → τ) (Y Z Q : Ω → η)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hT : AEMeasurable T P) (hY : AEMeasurable Y P)
    (hZY : Z = Y) (hQZ : Q = Z)
    (hDet : condEntropyRVReal Z (fun ω i ↦ X i ω) P = 0)
    (hMarkovXTZ : condMutualInfoRV (fun ω i ↦ X i ω) Z T P = 0)
    {β : ℝ} (hβ : 0 < β) :
    ibObjectiveReal (fun ω i ↦ X i ω) T Y P β ≤ gibObjectiveReal X Z Y Q P β :=
  gibObjectiveReal_ge_ibObjectiveReal_ae
    X T Y Z Q P hX hT hY (.of_eq hZY) (.of_eq hQZ) hDet hMarkovXTZ hβ

/-- **Theorem 1 (extended-real form for $\beta \in (0, \infty]$)**:
under almost-everywhere perfect training accuracy ($Z =_{\mathrm{a.e.}} Y$ and
$Q =_{\mathrm{a.e.}} Z$), deterministic prediction given the input ($H(Z \mid \mathcal{X}) = 0$),
and the Markov chain $\mathcal{X} - \mathcal{T} - Z$ ($I(\mathcal{X}; Z \mid \mathcal{T}) = 0$),
for every $\beta \in (0, \infty]$ and $N = n + 1 \ge 1$ the extended-real IB objective is upper
bounded by the extended-real GIB objective:
$$\mathcal{L}_{\mathrm{IB}}(\mathcal{X}, \mathcal{T}, Y, P, \beta) \le
\mathcal{L}_{\mathrm{GIB}}(\mathcal{X}, Z, Y, Q, P, \beta).$$ -/
theorem gibObjectiveEReal_ge_ibObjectiveEReal
    {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, Fintype (α i)] [∀ i, MeasurableSingletonClass (α i)]
    [∀ i, StandardBorelSpace (α i)] [∀ i, Nonempty (α i)]
    (X : ∀ i : Fin (n + 1), Ω → α i) (T : Ω → τ) (Y Z Q : Ω → η)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hT : AEMeasurable T P) (hY : AEMeasurable Y P)
    (hZY : Z =ᵐ[P] Y) (hQZ : Q =ᵐ[P] Z)
    (hDet : condEntropyRVReal Z (fun ω i ↦ X i ω) P = 0)
    (hMarkovXTZ : condMutualInfoRV (fun ω i ↦ X i ω) Z T P = 0)
    {β : ℝ≥0∞} (hβ0 : β ≠ 0) :
    ibObjectiveEReal (fun ω i ↦ X i ω) T Y P β ≤ gibObjectiveEReal X Z Y Q P β :=
  PaperLib.InformationTheory.gibObjectiveEReal_ge_ibObjectiveEReal
    hX hT hY hZY hQZ hDet hMarkovXTZ hβ0

end IBUpperBound

section IBUpperBoundComp

variable {Ω τ η : Type*} [MeasurableSpace Ω]
  [MeasurableSpace τ] [StandardBorelSpace τ] [Nonempty τ]
  [MeasurableSpace η] [Finite η] [MeasurableSingletonClass η] [StandardBorelSpace η] [Nonempty η]

/-- **Corollary of Theorem 1 for deterministic feed-forward layers**:
if $\mathcal{T} = f(\mathcal{X})$ and $Z = g(\mathcal{T})$ are deterministic measurable functions
of the input and latent representation respectively, and $Q = Z = Y$, then
$\mathcal{L}_{\mathrm{IB}} \le \mathcal{L}_{\mathrm{GIB}}$ for every $\beta > 0$. -/
theorem gibObjectiveReal_ge_ibObjectiveReal_of_comp
    {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, Finite (α i)] [∀ i, MeasurableSingletonClass (α i)]
    [∀ i, StandardBorelSpace (α i)] [∀ i, Nonempty (α i)]
    (X : ∀ i : Fin (n + 1), Ω → α i) (f : (∀ i : Fin (n + 1), α i) → τ) (g : τ → η)
    (Y Q : Ω → η) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hf : Measurable f) (hg : Measurable g)
    (hY : AEMeasurable Y P)
    (hZY : g ∘ (f ∘ fun ω i ↦ X i ω) = Y) (hQZ : Q = g ∘ (f ∘ fun ω i ↦ X i ω))
    {β : ℝ} (hβ : 0 < β) :
    ibObjectiveReal (fun ω i ↦ X i ω) (f ∘ fun ω i ↦ X i ω) Y P β ≤
      gibObjectiveReal X (g ∘ (f ∘ fun ω i ↦ X i ω)) Y Q P β := by
  classical
  have : ∀ i, Fintype (α i) := fun i ↦ Fintype.ofFinite (α i)
  have : Fintype η := Fintype.ofFinite η
  have hXall : AEMeasurable (fun ω i ↦ X i ω) P := aemeasurable_pi_iff.mpr hX
  have hT : AEMeasurable (f ∘ fun ω i ↦ X i ω) P := hf.comp_aemeasurable hXall
  have hDet : condEntropyRVReal (g ∘ (f ∘ fun ω i ↦ X i ω)) (fun ω i ↦ X i ω) P = 0 := by
    have hcomp : (g ∘ f) ∘ (fun ω i ↦ X i ω) = g ∘ (f ∘ fun ω i ↦ X i ω) := rfl
    rw [← hcomp]
    exact condEntropyRVReal_comp_self (hg.comp hf) hXall
  have hMarkovXTZ : condMutualInfoRV (fun ω i ↦ X i ω) (g ∘ (f ∘ fun ω i ↦ X i ω))
      (f ∘ fun ω i ↦ X i ω) P = 0 := by
    rw [condMutualInfoRV_comm hXall (hg.comp_aemeasurable hT) hT]
    exact condMutualInfoRV_comp_eq_zero hT hg hXall
  exact gibObjectiveReal_ge_ibObjectiveReal X (f ∘ fun ω i ↦ X i ω) Y
    (g ∘ (f ∘ fun ω i ↦ X i ω)) Q P hX hT hY hZY hQZ hDet hMarkovXTZ hβ

/-- **Sharpness witness for the $\beta^{-1}$ exponent in Theorem 1**:
on a single fair Bernoulli feature ($N = 1$, $X^0 = T = Z = Y = Q \sim \mathrm{Bernoulli}(1/2)$)
with $\beta = 1/2$, we have $\mathcal{L}_{\mathrm{GIB}} = 0$ and
$\mathcal{L}_{\mathrm{IB}} = -\log 2$ (using $\beta^{-1} = 2$), whereas the
un-inverted expression $I(T; Y) - \beta I(X; T) = \frac{1}{2} \log 2 > 0 =
\mathcal{L}_{\mathrm{GIB}}$. -/
theorem uninverted_beta_ib_gt_gib_counterexample :
    let X : Fin 1 → Bool → Bool := fun _ b ↦ b
    let β : ℝ := 2⁻¹
    condEntropyRVReal (id : Bool → Bool) (fun b i ↦ X i b) uniformBoolMeasure = 0 ∧
      condMutualInfoRV (fun b i ↦ X i b) (id : Bool → Bool) id uniformBoolMeasure = 0 ∧
      condMutualInfoRV (id : Bool → Bool) id (fun b i ↦ X i b) uniformBoolMeasure = 0 ∧
      gibObjectiveReal X id id id uniformBoolMeasure β = 0 ∧
      gibObjectiveReal X id id id uniformBoolMeasure β <
        (mutualInfoRV (id : Bool → Bool) id uniformBoolMeasure).toReal -
          β * (mutualInfoRV (fun b (_ : Fin 1) ↦ b) id uniformBoolMeasure).toReal := by
  intro X β
  let e : (Fin 1 → Bool) ≃ᵐ Bool := MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ Bool)
  have hXall : AEMeasurable (fun b i ↦ X i b) uniformBoolMeasure :=
    aemeasurable_pi_iff.mpr fun _ ↦ measurable_id.aemeasurable
  have hcomp_e : (e : (Fin 1 → Bool) → Bool) ∘ (fun b i ↦ X i b) = id := rfl
  have hDet : condEntropyRVReal (id : Bool → Bool) (fun b i ↦ X i b) uniformBoolMeasure = 0 := by
    rw [← hcomp_e]
    exact condEntropyRVReal_comp_self e.measurable hXall
  have hMarkovXTZ :
      condMutualInfoRV (fun b i ↦ X i b) (id : Bool → Bool) id uniformBoolMeasure = 0 := by
    rw [condMutualInfoRV_comm hXall measurable_id.aemeasurable measurable_id.aemeasurable]
    exact condMutualInfoRV_comp_eq_zero measurable_id.aemeasurable measurable_id hXall
  have hMarkovYTX :
      condMutualInfoRV (id : Bool → Bool) id (fun b i ↦ X i b) uniformBoolMeasure = 0 := by
    have hcomp_id : (id : Bool → Bool) = e ∘ (fun b i ↦ X i b) := rfl
    rw [hcomp_id]
    exact condMutualInfoRV_comp_eq_zero hXall e.measurable (e.measurable.comp_aemeasurable hXall)
  have hIid : mutualInfoRV (id : Bool → Bool) id uniformBoolMeasure =
      ENNReal.ofReal (Real.log 2) := by
    have heq : (fun ω : Bool ↦ (id ω, id ω)) = fun b ↦ (b, b) := rfl
    rw [mutualInfoRV_def, heq, ← diagonalBoolMeasure_def]
    exact mutualInfo_diagonalBoolMeasure
  have hIid_real : (mutualInfoRV (id : Bool → Bool) id uniformBoolMeasure).toReal = Real.log 2 := by
    rw [hIid, ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]
  have hIrem : mutualInfoRV (fun b j ↦ X ((0 : Fin 1).succAbove j) b)
      (id : Bool → Bool) uniformBoolMeasure = 0 := by
    have hconst : (fun b j ↦ X ((0 : Fin 1).succAbove j) b) =
        fun _ : Bool ↦ (fun j : Fin 0 ↦ Fin.elim0 j) := by
      ext b j
      exact Fin.elim0 j
    rw [hconst]
    exact (mutualInfoRV_eq_zero_iff_indepFun aemeasurable_const aemeasurable_id).mpr
      (ProbabilityTheory.indepFun_const_left _ _)
  have hIpi : mutualInfoRV (fun b (_ : Fin 1) ↦ b) (id : Bool → Bool) uniformBoolMeasure =
      mutualInfoRV (id : Bool → Bool) id uniformBoolMeasure := by
    have hcomp2 : (e.symm : Bool → Fin 1 → Bool) ∘ id = fun b (_ : Fin 1) ↦ b := by
      ext b j
      fin_cases j
      rfl
    refine le_antisymm ?_ ?_
    · have hle := mutualInfoRV_comp_le (P := uniformBoolMeasure)
        aemeasurable_id aemeasurable_id e.symm.measurable measurable_id
      rwa [hcomp2, Function.id_comp] at hle
    · have hle := mutualInfoRV_comp_le (P := uniformBoolMeasure)
        (aemeasurable_pi_iff.mpr fun _ ↦ aemeasurable_id) aemeasurable_id
        e.measurable measurable_id
      exact hle
  have hgib : gibObjectiveReal X id id id uniformBoolMeasure β = 0 := by
    have hX0 : X 0 = id := rfl
    rw [gibObjectiveReal_def, Fin.sum_univ_one, hIrem, hX0, hIid_real]
    simp [β]
  refine ⟨hDet, hMarkovXTZ, hMarkovYTX, hgib, ?_⟩
  rw [hgib, hIpi, hIid_real]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  dsimp only [β]
  linarith

/-- **Counterexample for the reversed Markov chain in Appendix B (`main_paper2.tex:348`)**:
along the Markov chain $X \to T \to Y$ ($I(X; Y \mid T) = 0$) with trivial $X = ()$ and
$T = Y \sim \mathrm{Bernoulli}(1/2)$, we have $I(X; Y \mid T) = 0$ and
$I(X; Y) = 0 < \log 2 = I(T; Y)$, so $X \to T \to Y$ does not imply
$I(T; Y) \le I(X; Y)$ (which instead requires $Y - X - T$). -/
theorem reversed_markov_chain_dpi_counterexample :
    let P : Measure Bool := uniformBoolMeasure
    let X : Bool → Unit := fun _ ↦ ()
    let T : Bool → Bool := id
    let Y : Bool → Bool := id
    condMutualInfoRV X Y T P = 0 ∧
      mutualInfoRV X Y P < mutualInfoRV T Y P := by
  intro P X T Y
  have hmarkov : condMutualInfoRV X Y T P = 0 :=
    condMutualInfoRV_eq_zero_of_indepFun aemeasurable_const measurable_id.aemeasurable
      measurable_id.aemeasurable (ProbabilityTheory.indepFun_const_left () fun b ↦ (Y b, T b))
  have hIXY : mutualInfoRV X Y P = 0 :=
    (mutualInfoRV_eq_zero_iff_indepFun aemeasurable_const measurable_id.aemeasurable).mpr
      (ProbabilityTheory.indepFun_const_left () Y)
  have hITY : mutualInfoRV T Y P = ENNReal.ofReal (Real.log 2) := by
    have heq : (fun b : Bool ↦ (T b, Y b)) = fun b ↦ (b, b) := rfl
    rw [mutualInfoRV_def, heq, ← diagonalBoolMeasure_def]
    exact mutualInfo_diagonalBoolMeasure
  refine ⟨hmarkov, ?_⟩
  rw [hIXY, hITY]
  exact ENNReal.ofReal_pos.mpr (Real.log_pos (by norm_num))

end IBUpperBoundComp

end Papers.arxiv_2509_26327
