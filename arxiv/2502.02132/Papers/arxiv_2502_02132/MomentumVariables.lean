module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias D. Cattaneo, Boris Shigida, "How
   Memory in Optimization Algorithms Implicitly Modifies the Loss", arXiv:2502.02132 (v3),
   https://arxiv.org/abs/2502.02132v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02132.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Momentum-Variable Representation and Exponential Memory Decay

Formalization of Appendix C (`ass:fn-as-a-func-of-mom-vars`, correction-term formulas, and
full-batch asymptotic limit), repaired Lemma H.1 (`lem:memory-dec`) together with an explicit
counterexample to the literal second-derivative rate at `momentum.tex:1072`, and Lemma H.2
(`lem:decaying-sums`) under standard Lean axioms.

## Main declarations

- `momVar`, `momFun`, `HasMomentumVarForm`: momentum-variable representation of `F^{(n)}`
  (`ass:fn-as-a-func-of-mom-vars`).
- `lagPartial_momFun`, `lagPartial2_momFun`: exact first and second lag partial derivatives
  of `momFun`, exhibiting both the off-diagonal `β_{ℓ₁}^{k₁} β_{ℓ₂}^{k₂}` terms and the
  diagonal `k₁ = k₂` term `β_ℓ^{k₁}`.
- `momFun_hasMemoryDecayBounds`, `momFun_hasMemoryDecayBounds_max`, `momFun_isMemoryDecaying`:
  repaired Lemma H.1 proving `IsMemoryDecaying` with `γ₁ k = C_γ * ρ ^ k` and
  `γ₂ k₁ k₂ = C_γ * (Real.sqrt ρ) ^ (k₁ + k₂)` for `ρ ∈ (max_ℓ β_ℓ, 1)` (or `ρ = max_ℓ β_ℓ`
  when `0 < max_ℓ β_ℓ`).
- `lem_memory_dec_literal_counterexample`: explicit `d = 1`, `L = 1` counterexample refuting
  the literal `C_γ * (max_ℓ β_ℓ) ^ (k₁ + k₂)` second-derivative bound along `k₁ = k₂ = n`.
- `tendsto_sum_sum_sub_zero`, `tendsto_sum_sum_sub_zero'`: Lemma H.2 (`lem:decaying-sums`).
- `correctionTerm_momFun`, `fullBatch_correctionTerm_tendsto`: finite-`n` and full-batch
  asymptotic correction-term formulas (`momentum.tex:888-900`).

## Source correspondence

- `momentum.tex:856-863`: `momVar`, `momFun`,
  `HasMomentumVarForm`.
- `momentum.tex:884-902`: `lagPartial_momFun`, `correctionTerm_momFun`,
  `fullBatch_correctionTerm_tendsto`.
- `momentum.tex:1061-1086`: `momFun_hasMemoryDecayBounds`,
  `momFun_isMemoryDecaying`, `lem_memory_dec_literal_counterexample`.
- `momentum.tex:1088-1101`: `tendsto_sum_sum_sub_zero`.

## Formalization Notes

- `momentum.tex:1072` (`lem:memory-dec`): the paper claims second-derivative decay
  `γ_{k₁, k₂} = C_γ (max_ℓ β_ℓ)^{k₁ + k₂}`, which fails along the diagonal `k₁ = k₂` when
  `∇² g_ℓ^{(n - k₁)}` is nonzero (`lem_memory_dec_literal_counterexample`). The repaired rate
  `(Real.sqrt ρ)^{k₁ + k₂}` (for `ρ ∈ (max_ℓ β_ℓ, 1)`, or `ρ = max_ℓ β_ℓ` when `0 < max_ℓ β_ℓ`)
  restores Lemma H.1 while preserving weighted summability.
-/

public section

namespace Papers.arxiv_2502_02132

open Filter Set Topology

/-! ### Momentum-variable representation (`ass:fn-as-a-func-of-mom-vars`) -/

section MomentumForm

variable {d L : ℕ}

/-- Momentum variable `m_ℓ^{(n+1)} = b_ℓ^{(n+1)} ∑_{k=0}^n β_ℓ^k g_ℓ^{(n-k)}(u_k)`
(`eq:cor-general-momentum-methods-defs`). -/
def momVar (g : Fin L → ℕ → (Fin d → ℝ) → (Fin d → ℝ)) (β : Fin L → ℝ)
    (b : Fin L → ℕ → ℝ) (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ) (ℓ : Fin L) : Fin d → ℝ :=
  b ℓ (n + 1) • ∑ k : Fin (n + 1), (β ℓ ^ k.1) • g ℓ (n - k.1) (u k)

/-- Definitional unfolding of `momVar`. -/
theorem momVar_def (g : Fin L → ℕ → (Fin d → ℝ) → (Fin d → ℝ)) (β : Fin L → ℝ)
    (b : Fin L → ℕ → ℝ) (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ) :
    momVar g β b n u =
      fun ℓ ↦ b ℓ (n + 1) • ∑ k : Fin (n + 1), (β ℓ ^ k.1) • g ℓ (n - k.1) (u k) := by
  ext ℓ r; rw [momVar]

/-- Component evaluation of `momVar`. -/
@[simp, grind =]
theorem momVar_apply (g : Fin L → ℕ → (Fin d → ℝ) → (Fin d → ℝ)) (β : Fin L → ℝ)
    (b : Fin L → ℕ → ℝ) (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ) (ℓ : Fin L) :
    momVar g β b n u ℓ =
      b ℓ (n + 1) • ∑ k : Fin (n + 1), (β ℓ ^ k.1) • g ℓ (n - k.1) (u k) := by
  rw [momVar]

/-- Single-step update map `F^{(n)}(u) = Φ(m_1^{(n+1)}, …, m_L^{(n+1)})`
(`eq:cor-general-momentum-methods-defs`). -/
def momFun (Φ : (Fin L → Fin d → ℝ) → (Fin d → ℝ))
    (g : Fin L → ℕ → (Fin d → ℝ) → (Fin d → ℝ)) (β : Fin L → ℝ) (b : Fin L → ℕ → ℝ)
    (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ) : Fin d → ℝ :=
  Φ (momVar g β b n u)

/-- Definitional unfolding of `momFun`. -/
theorem momFun_def (Φ : (Fin L → Fin d → ℝ) → (Fin d → ℝ))
    (g : Fin L → ℕ → (Fin d → ℝ) → (Fin d → ℝ)) (β : Fin L → ℝ) (b : Fin L → ℕ → ℝ)
    (n : ℕ) :
    momFun Φ g β b n = fun u ↦ Φ (momVar g β b n u) := by
  ext u r; rw [momFun]

/-- Evaluation of `momFun`. -/
@[simp, grind =]
theorem momFun_apply (Φ : (Fin L → Fin d → ℝ) → (Fin d → ℝ))
    (g : Fin L → ℕ → (Fin d → ℝ) → (Fin d → ℝ)) (β : Fin L → ℝ) (b : Fin L → ℕ → ℝ)
    (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ) :
    momFun Φ g β b n u = Φ (momVar g β b n u) := by
  rw [momFun]

/-- Assumption `ass:fn-as-a-func-of-mom-vars`: `F^{(n)}` factors through bounded `C^2`
momentum variables `m_ℓ^{(n+1)} ∈ M` with `0 ≤ β_ℓ < 1` and bounded nonnegative `b_ℓ^{(n+1)}`.
-/
def HasMomentumVarForm (D M : Set (Fin d → ℝ))
    (Φ : (Fin L → Fin d → ℝ) → (Fin d → ℝ))
    (g : Fin L → ℕ → (Fin d → ℝ) → (Fin d → ℝ))
    (β : Fin L → ℝ) (b : Fin L → ℕ → ℝ) : Prop :=
  IsOpen D ∧ Convex ℝ D ∧ IsOpen M ∧ Bornology.IsBounded M ∧
    (∀ ℓ n, ContDiffOn ℝ 2 (g ℓ n) D) ∧
    (∀ ℓ, 0 ≤ β ℓ ∧ β ℓ < 1) ∧
    (∀ (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ),
      u ∈ historyDomain D n → ∀ ℓ, momVar g β b n u ℓ ∈ M) ∧
    ContDiffOn ℝ 2 Φ (Set.pi Set.univ fun _ : Fin L ↦ M) ∧
    ∃ B Mg₀ Mg₁ Mg₂ MΦ₀ MΦ₁ MΦ₂ : ℝ,
      0 ≤ B ∧ 0 ≤ Mg₀ ∧ 0 ≤ Mg₁ ∧ 0 ≤ Mg₂ ∧ 0 ≤ MΦ₀ ∧ 0 ≤ MΦ₁ ∧ 0 ≤ MΦ₂ ∧
      (∀ ℓ n, 0 ≤ b ℓ (n + 1) ∧ b ℓ (n + 1) ≤ B) ∧
      (∀ ℓ n θ r, θ ∈ D → |g ℓ n θ r| ≤ Mg₀) ∧
      (∀ ℓ n θ r i, θ ∈ D → |coordPartial (fun x ↦ g ℓ n x r) θ i| ≤ Mg₁) ∧
      (∀ ℓ n θ r i j, θ ∈ D → |coordHess (fun x ↦ g ℓ n x r) θ i j| ≤ Mg₂) ∧
      (∀ m, (∀ ℓ, m ℓ ∈ M) → ∀ r, |Φ m r| ≤ MΦ₀) ∧
      (∀ m, (∀ ℓ, m ℓ ∈ M) → ∀ r ℓ i,
        |fderiv ℝ (fun z ↦ Φ z r) m (Pi.single ℓ (coordBasis i))| ≤ MΦ₁) ∧
      (∀ m, (∀ ℓ, m ℓ ∈ M) → ∀ r ℓ₁ i₁ ℓ₂ i₂,
        |fderiv ℝ (fderiv ℝ (fun z ↦ Φ z r)) m
          (Pi.single ℓ₁ (coordBasis i₁)) (Pi.single ℓ₂ (coordBasis i₂))| ≤ MΦ₂)

/-- Definitional unfolding of `HasMomentumVarForm`. -/
theorem hasMomentumVarForm_def (D M : Set (Fin d → ℝ))
    (Φ : (Fin L → Fin d → ℝ) → (Fin d → ℝ))
    (g : Fin L → ℕ → (Fin d → ℝ) → (Fin d → ℝ))
    (β : Fin L → ℝ) (b : Fin L → ℕ → ℝ) :
    HasMomentumVarForm D M Φ g β b ↔
      IsOpen D ∧ Convex ℝ D ∧ IsOpen M ∧ Bornology.IsBounded M ∧
      (∀ ℓ n, ContDiffOn ℝ 2 (g ℓ n) D) ∧
      (∀ ℓ, 0 ≤ β ℓ ∧ β ℓ < 1) ∧
      (∀ (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ),
        u ∈ historyDomain D n → ∀ ℓ, momVar g β b n u ℓ ∈ M) ∧
      ContDiffOn ℝ 2 Φ (Set.pi Set.univ fun _ : Fin L ↦ M) ∧
      ∃ B Mg₀ Mg₁ Mg₂ MΦ₀ MΦ₁ MΦ₂ : ℝ,
        0 ≤ B ∧ 0 ≤ Mg₀ ∧ 0 ≤ Mg₁ ∧ 0 ≤ Mg₂ ∧ 0 ≤ MΦ₀ ∧ 0 ≤ MΦ₁ ∧ 0 ≤ MΦ₂ ∧
        (∀ ℓ n, 0 ≤ b ℓ (n + 1) ∧ b ℓ (n + 1) ≤ B) ∧
        (∀ ℓ n θ r, θ ∈ D → |g ℓ n θ r| ≤ Mg₀) ∧
        (∀ ℓ n θ r i, θ ∈ D → |coordPartial (fun x ↦ g ℓ n x r) θ i| ≤ Mg₁) ∧
        (∀ ℓ n θ r i j, θ ∈ D → |coordHess (fun x ↦ g ℓ n x r) θ i j| ≤ Mg₂) ∧
        (∀ m, (∀ ℓ, m ℓ ∈ M) → ∀ r, |Φ m r| ≤ MΦ₀) ∧
        (∀ m, (∀ ℓ, m ℓ ∈ M) → ∀ r ℓ i,
          |fderiv ℝ (fun z ↦ Φ z r) m (Pi.single ℓ (coordBasis i))| ≤ MΦ₁) ∧
        (∀ m, (∀ ℓ, m ℓ ∈ M) → ∀ r ℓ₁ i₁ ℓ₂ i₂,
          |fderiv ℝ (fderiv ℝ (fun z ↦ Φ z r)) m
            (Pi.single ℓ₁ (coordBasis i₁)) (Pi.single ℓ₂ (coordBasis i₂))| ≤ MΦ₂) := by
  rw [HasMomentumVarForm]

end MomentumForm

/-! ### Smoothness and exact first and second lag partial derivatives -/

section Derivatives

variable {d L : ℕ}

private theorem sum_smul_pi_coordBasis (w : Fin L → Fin d → ℝ) :
    ∑ ℓ : Fin L, ∑ p : Fin d, w ℓ p • Pi.single ℓ (coordBasis p) = w := by
  ext ℓ' q
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single ℓ']
  · simp [coordBasis_apply]
  · intro ℓ _ hℓ; simp [Pi.single_eq_of_ne hℓ.symm]
  · intro h; exact False.elim (h (Finset.mem_univ ℓ'))

private theorem clm_apply_eq_sum_pi_coordBasis
    (T : (Fin L → Fin d → ℝ) →L[ℝ] ℝ) (w : Fin L → Fin d → ℝ) :
    T w = ∑ ℓ : Fin L, ∑ p : Fin d, w ℓ p * T (Pi.single ℓ (coordBasis p)) := by
  conv_lhs => rw [← sum_smul_pi_coordBasis w]
  simp only [map_sum, ContinuousLinearMap.map_smul, smul_eq_mul]

/-- Each momentum variable `momVar` is `C^2` on `historyDomain D n`. -/
theorem contDiffOn_momVar {D : Set (Fin d → ℝ)}
    (g : Fin L → ℕ → (Fin d → ℝ) → (Fin d → ℝ)) (β : Fin L → ℝ) (b : Fin L → ℕ → ℝ)
    (hg : ∀ ℓ s, ContDiffOn ℝ 2 (g ℓ s) D) (n : ℕ) :
    ContDiffOn ℝ 2 (momVar g β b n) (historyDomain D n) := by
  rw [contDiffOn_pi]
  intro ℓ
  have heq : (fun u ↦ momVar g β b n u ℓ) =
      fun u ↦ b ℓ (n + 1) • ∑ k : Fin (n + 1), (β ℓ ^ k.1) • g ℓ (n - k.1) (u k) := by
    ext u r; simp [momVar_apply]
  rw [heq]
  refine (ContDiffOn.sum fun k _ ↦ ?_).const_smul (b ℓ (n + 1))
  refine ((hg ℓ (n - k.1)).comp (ContinuousLinearMap.proj (R := ℝ) k).contDiff.contDiffOn
    fun u hu ↦ (mem_historyDomain_iff D n u).mp hu k).const_smul (β ℓ ^ k.1)

/-- Under `C^2` regularity of `g` and `Φ`, `momFun` is `C^2` on `historyDomain D n`. -/
theorem contDiffOn_momFun {D M : Set (Fin d → ℝ)}
    (Φ : (Fin L → Fin d → ℝ) → (Fin d → ℝ))
    (g : Fin L → ℕ → (Fin d → ℝ) → (Fin d → ℝ)) (β : Fin L → ℝ) (b : Fin L → ℕ → ℝ)
    (hg : ∀ ℓ s, ContDiffOn ℝ 2 (g ℓ s) D)
    (hΦ : ContDiffOn ℝ 2 Φ (Set.pi Set.univ fun _ : Fin L ↦ M))
    (hm : ∀ (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ),
      u ∈ historyDomain D n → ∀ ℓ, momVar g β b n u ℓ ∈ M)
    (n : ℕ) :
    ContDiffOn ℝ 2 (momFun Φ g β b n) (historyDomain D n) := by
  rw [momFun_def]
  exact hΦ.comp (contDiffOn_momVar g β b hg n) fun u hu ℓ _ ↦ hm n u hu ℓ

private noncomputable def momVarDeriv
    (g : Fin L → ℕ → (Fin d → ℝ) → (Fin d → ℝ)) (β : Fin L → ℝ) (b : Fin L → ℕ → ℝ)
    (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ) :
    (Fin (n + 1) → Fin d → ℝ) →L[ℝ] (Fin L → Fin d → ℝ) :=
  ContinuousLinearMap.pi fun ℓ ↦
    b ℓ (n + 1) • ∑ k : Fin (n + 1),
      (β ℓ ^ k.1) • ((fderiv ℝ (g ℓ (n - k.1)) (u k)).comp (ContinuousLinearMap.proj (R := ℝ) k))

private theorem hasFDerivAt_momVar {D : Set (Fin d → ℝ)}
    (g : Fin L → ℕ → (Fin d → ℝ) → (Fin d → ℝ)) (β : Fin L → ℝ) (b : Fin L → ℕ → ℝ)
    (hD : IsOpen D) (hg : ∀ ℓ s, ContDiffOn ℝ 2 (g ℓ s) D) {n : ℕ}
    {u : Fin (n + 1) → Fin d → ℝ} (hu : u ∈ historyDomain D n) :
    HasFDerivAt (momVar g β b n) (momVarDeriv g β b n u) u := by
  have hpi : HasFDerivAt (fun v ℓ ↦ momVar g β b n v ℓ) (momVarDeriv g β b n u) u := by
    dsimp only [momVarDeriv]
    rw [hasFDerivAt_pi]
    intro ℓ
    have heq : (fun v ↦ momVar g β b n v ℓ) =
        fun v ↦ b ℓ (n + 1) • ∑ k : Fin (n + 1), (β ℓ ^ k.1) • g ℓ (n - k.1) (v k) := by
      ext v r; simp [momVar_apply]
    rw [heq]
    have hsum : HasFDerivAt
        (fun v ↦ ∑ k : Fin (n + 1), (β ℓ ^ k.1) • g ℓ (n - k.1) (v k))
        (∑ k : Fin (n + 1), (β ℓ ^ k.1) •
          ((fderiv ℝ (g ℓ (n - k.1)) (u k)).comp (ContinuousLinearMap.proj (R := ℝ) k))) u := by
      refine HasFDerivAt.fun_sum fun k _ ↦ ?_
      have huk : u k ∈ D := (mem_historyDomain_iff D n u).mp hu k
      have hdiff : DifferentiableAt ℝ (g ℓ (n - k.1)) (u k) :=
        ((hg ℓ (n - k.1)).contDiffAt (hD.mem_nhds huk)).differentiableAt (by simp)
      have hcomp := hdiff.hasFDerivAt.comp u (ContinuousLinearMap.proj (R := ℝ) k).hasFDerivAt
      exact hcomp.const_smul (β ℓ ^ k.1)
    exact hsum.const_smul (b ℓ (n + 1))
  exact hpi

private theorem fderiv_component_apply
    (g : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hg : DifferentiableAt ℝ g x) (i p : Fin d) :
    fderiv ℝ g x (coordBasis i) p = coordPartial (fun y ↦ g y p) x i := by
  have hfn : (fun y ↦ g y p) = (ContinuousLinearMap.proj (R := ℝ) p) ∘ g := rfl
  have hproj : HasFDerivAt ((ContinuousLinearMap.proj (R := ℝ) p : (Fin d → ℝ) →L[ℝ] ℝ) ∘ g)
      ((ContinuousLinearMap.proj (R := ℝ) p : (Fin d → ℝ) →L[ℝ] ℝ).comp (fderiv ℝ g x)) x :=
    (ContinuousLinearMap.proj (R := ℝ) p : (Fin d → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp x
      hg.hasFDerivAt
  rw [coordPartial_def, hfn, hproj.fderiv]
  rfl

private theorem momVarDeriv_lagBasis {D : Set (Fin d → ℝ)}
    (g : Fin L → ℕ → (Fin d → ℝ) → (Fin d → ℝ)) (β : Fin L → ℝ) (b : Fin L → ℕ → ℝ)
    (hD : IsOpen D) (hg : ∀ ℓ s, ContDiffOn ℝ 2 (g ℓ s) D) {n : ℕ}
    {u : Fin (n + 1) → Fin d → ℝ} (hu : u ∈ historyDomain D n)
    (k : Fin (n + 1)) (i : Fin d) (ℓ : Fin L) (p : Fin d) :
    momVarDeriv g β b n u (lagBasis k i) ℓ p =
      b ℓ (n + 1) * β ℓ ^ k.1 * coordPartial (fun x ↦ g ℓ (n - k.1) x p) (u k) i := by
  dsimp only [momVarDeriv]
  simp only [ContinuousLinearMap.coe_pi', smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_assoc (b ℓ (n + 1))]; congr 1
  rw [Finset.sum_eq_single k]
  · have hdiag : lagBasis k i k = coordBasis i := by rw [lagBasis_def, Pi.single_eq_same]
    have huk : u k ∈ D := (mem_historyDomain_iff D n u).mp hu k
    have hdiff : DifferentiableAt ℝ (g ℓ (n - k.1)) (u k) :=
      ((hg ℓ (n - k.1)).contDiffAt (hD.mem_nhds huk)).differentiableAt (by simp)
    rw [hdiag, fderiv_component_apply (g ℓ (n - k.1)) (u k) hdiff i p]
  · intro s _ hs
    have hzero : lagBasis k i s = 0 := by rw [lagBasis_def, Pi.single_eq_of_ne hs]
    simp [hzero]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

/-- Exact first lag partial derivative of `momFun` (`momentum.tex:884, 1082-1083`). -/
theorem lagPartial_momFun {D M : Set (Fin d → ℝ)}
    (Φ : (Fin L → Fin d → ℝ) → (Fin d → ℝ))
    (g : Fin L → ℕ → (Fin d → ℝ) → (Fin d → ℝ)) (β : Fin L → ℝ) (b : Fin L → ℕ → ℝ)
    (hD : IsOpen D) (hM : IsOpen M) (hg : ∀ ℓ s, ContDiffOn ℝ 2 (g ℓ s) D)
    (hΦ : ContDiffOn ℝ 2 Φ (Set.pi Set.univ fun _ : Fin L ↦ M))
    {n : ℕ} {u : Fin (n + 1) → Fin d → ℝ} (hu : u ∈ historyDomain D n)
    (hm : ∀ ℓ, momVar g β b n u ℓ ∈ M) (r : Fin d) (k : Fin (n + 1)) (i : Fin d) :
    lagPartial (momFun Φ g β b n) u r k i =
      ∑ ℓ : Fin L, ∑ p : Fin d,
        b ℓ (n + 1) * β ℓ ^ k.1 *
          coordPartial (fun x ↦ g ℓ (n - k.1) x p) (u k) i *
          fderiv ℝ (fun z ↦ Φ z r) (momVar g β b n u) (Pi.single ℓ (coordBasis p)) := by
  have hmU : momVar g β b n u ∈ Set.pi Set.univ fun _ : Fin L ↦ M := fun ℓ _ ↦ hm ℓ
  have hMpi : IsOpen (Set.pi Set.univ fun _ : Fin L ↦ M) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ hM
  have hΦr : ContDiffAt ℝ 2 (fun z ↦ Φ z r) (momVar g β b n u) :=
    contDiffAt_component_of_contDiffOn hMpi hΦ hmU r
  have hcomp : HasFDerivAt (fun v ↦ momFun Φ g β b n v r)
      ((fderiv ℝ (fun z ↦ Φ z r) (momVar g β b n u)).comp (momVarDeriv g β b n u)) u := by
    have hfun : (fun v ↦ momFun Φ g β b n v r) = fun v ↦ (fun z ↦ Φ z r) (momVar g β b n v) := by
      ext v; simp [momFun_apply]
    rw [hfun]
    exact (hΦr.differentiableAt (by simp)).hasFDerivAt.comp u (hasFDerivAt_momVar g β b hD hg hu)
  rw [lagPartial_def, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    clm_apply_eq_sum_pi_coordBasis]
  refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  rw [momVarDeriv_lagBasis g β b hD hg hu k i ℓ p]

private theorem hasFDerivAt_coordPartial_comp {D : Set (Fin d → ℝ)}
    (g : Fin L → ℕ → (Fin d → ℝ) → (Fin d → ℝ)) (hD : IsOpen D)
    (hg : ∀ ℓ s, ContDiffOn ℝ 2 (g ℓ s) D) {n : ℕ}
    {u : Fin (n + 1) → Fin d → ℝ} (hu : u ∈ historyDomain D n)
    (ℓ : Fin L) (k₁ : Fin (n + 1)) (i p : Fin d) :
    HasFDerivAt (fun v : Fin (n + 1) → Fin d → ℝ ↦
      coordPartial (fun x ↦ g ℓ (n - k₁.1) x p) (v k₁) i)
      (((ContinuousLinearMap.apply ℝ ℝ (coordBasis i)).comp
        (fderiv ℝ (fderiv ℝ (fun x ↦ g ℓ (n - k₁.1) x p)) (u k₁))).comp
        (ContinuousLinearMap.proj (R := ℝ) k₁)) u := by
  have huk : u k₁ ∈ D := (mem_historyDomain_iff D n u).mp hu k₁
  have hg2 : ContDiffAt ℝ 2 (fun x ↦ g ℓ (n - k₁.1) x p) (u k₁) :=
    contDiffAt_component_of_contDiffOn hD (hg ℓ (n - k₁.1)) huk p
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (fun x ↦ g ℓ (n - k₁.1) x p)) (u k₁) :=
    (hg2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfn : (fun x ↦ coordPartial (fun y ↦ g ℓ (n - k₁.1) y p) x i) =
      fun x ↦ (ContinuousLinearMap.apply ℝ ℝ (coordBasis i))
        (fderiv ℝ (fun y ↦ g ℓ (n - k₁.1) y p) x) := by
    ext x; rw [coordPartial_def]; rfl
  have hcoord : HasFDerivAt (fun x ↦ coordPartial (fun y ↦ g ℓ (n - k₁.1) y p) x i)
      ((ContinuousLinearMap.apply ℝ ℝ (coordBasis i)).comp
        (fderiv ℝ (fderiv ℝ (fun x ↦ g ℓ (n - k₁.1) x p)) (u k₁))) (u k₁) := by
    rw [hfn]
    exact (ContinuousLinearMap.apply ℝ ℝ (coordBasis i)).hasFDerivAt.comp (u k₁) hdiff.hasFDerivAt
  exact hcoord.comp u (ContinuousLinearMap.proj (R := ℝ) k₁).hasFDerivAt

private theorem hasFDerivAt_fderiv_phi_comp {D M : Set (Fin d → ℝ)}
    (Φ : (Fin L → Fin d → ℝ) → (Fin d → ℝ))
    (g : Fin L → ℕ → (Fin d → ℝ) → (Fin d → ℝ)) (β : Fin L → ℝ) (b : Fin L → ℕ → ℝ)
    (hD : IsOpen D) (hM : IsOpen M) (hg : ∀ ℓ s, ContDiffOn ℝ 2 (g ℓ s) D)
    (hΦ : ContDiffOn ℝ 2 Φ (Set.pi Set.univ fun _ : Fin L ↦ M))
    {n : ℕ} {u : Fin (n + 1) → Fin d → ℝ} (hu : u ∈ historyDomain D n)
    (hm : ∀ ℓ, momVar g β b n u ℓ ∈ M) (r : Fin d) (ℓ : Fin L) (p : Fin d) :
    HasFDerivAt (fun v : Fin (n + 1) → Fin d → ℝ ↦
      fderiv ℝ (fun z ↦ Φ z r) (momVar g β b n v) (Pi.single ℓ (coordBasis p)))
      (((ContinuousLinearMap.apply ℝ ℝ (Pi.single ℓ (coordBasis p))).comp
        (fderiv ℝ (fderiv ℝ (fun z ↦ Φ z r)) (momVar g β b n u))).comp
        (momVarDeriv g β b n u)) u := by
  have hmU : momVar g β b n u ∈ Set.pi Set.univ fun _ : Fin L ↦ M := fun ℓ' _ ↦ hm ℓ'
  have hMpi : IsOpen (Set.pi Set.univ fun _ : Fin L ↦ M) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ hM
  have hΦr : ContDiffAt ℝ 2 (fun z ↦ Φ z r) (momVar g β b n u) :=
    contDiffAt_component_of_contDiffOn hMpi hΦ hmU r
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ Φ z r)) (momVar g β b n u) :=
    (hΦr.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let ev : ((Fin L → Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (Pi.single ℓ (coordBasis p))
  have hinner : HasFDerivAt
      (fun z ↦ fderiv ℝ (fun y ↦ Φ y r) z (Pi.single ℓ (coordBasis p)))
      (ev.comp (fderiv ℝ (fderiv ℝ (fun z ↦ Φ z r)) (momVar g β b n u)))
      (momVar g β b n u) :=
    ev.hasFDerivAt.comp (momVar g β b n u) hdiff.hasFDerivAt
  exact hinner.comp u (hasFDerivAt_momVar g β b hD hg hu)

/-- Exact second lag partial derivative of `momFun` (`momentum.tex:1068, 1085`), separating the
off-diagonal `β_{ℓ₁}^{k₁} β_{ℓ₂}^{k₂}` terms from the diagonal `k₁ = k₂` term `β_ℓ^{k₁}`. -/
theorem lagPartial2_momFun {D M : Set (Fin d → ℝ)}
    (Φ : (Fin L → Fin d → ℝ) → (Fin d → ℝ))
    (g : Fin L → ℕ → (Fin d → ℝ) → (Fin d → ℝ)) (β : Fin L → ℝ) (b : Fin L → ℕ → ℝ)
    (hD : IsOpen D) (hM : IsOpen M) (hg : ∀ ℓ s, ContDiffOn ℝ 2 (g ℓ s) D)
    (hΦ : ContDiffOn ℝ 2 Φ (Set.pi Set.univ fun _ : Fin L ↦ M))
    (hm : ∀ (s : ℕ) (v : Fin (s + 1) → Fin d → ℝ),
      v ∈ historyDomain D s → ∀ ℓ, momVar g β b s v ℓ ∈ M)
    {n : ℕ} {u : Fin (n + 1) → Fin d → ℝ} (hu : u ∈ historyDomain D n)
    (r : Fin d) (k₁ k₂ : Fin (n + 1)) (i j : Fin d) :
    lagPartial2 (momFun Φ g β b n) u r k₁ k₂ i j =
      (∑ ℓ₁ : Fin L, ∑ p₁ : Fin d, ∑ ℓ₂ : Fin L, ∑ p₂ : Fin d,
        b ℓ₁ (n + 1) * b ℓ₂ (n + 1) * β ℓ₁ ^ k₁.1 * β ℓ₂ ^ k₂.1 *
          coordPartial (fun x ↦ g ℓ₁ (n - k₁.1) x p₁) (u k₁) i *
          coordPartial (fun x ↦ g ℓ₂ (n - k₂.1) x p₂) (u k₂) j *
          fderiv ℝ (fderiv ℝ (fun z ↦ Φ z r)) (momVar g β b n u)
            (Pi.single ℓ₁ (coordBasis p₁)) (Pi.single ℓ₂ (coordBasis p₂))) +
      (if k₁ = k₂ then
        ∑ ℓ : Fin L, ∑ p : Fin d,
          b ℓ (n + 1) * β ℓ ^ k₁.1 *
            coordHess (fun x ↦ g ℓ (n - k₁.1) x p) (u k₁) i j *
            fderiv ℝ (fun z ↦ Φ z r) (momVar g β b n u) (Pi.single ℓ (coordBasis p))
      else 0) := by
  have hF : ContDiffAt ℝ 2 (fun v ↦ momFun Φ g β b n v r) u :=
    contDiffAt_component_of_contDiffOn (isOpen_historyDomain hD n)
      (contDiffOn_momFun Φ g β b hg hΦ hm n) hu r
  rw [← fderiv_lagPartial_eq_lagPartial2 hF k₁ k₂ i j]
  let rhs : (Fin (n + 1) → Fin d → ℝ) → ℝ := fun v ↦
    ∑ ℓ : Fin L, ∑ p : Fin d, b ℓ (n + 1) * β ℓ ^ k₁.1 *
      coordPartial (fun x ↦ g ℓ (n - k₁.1) x p) (v k₁) i *
      fderiv ℝ (fun z ↦ Φ z r) (momVar g β b n v) (Pi.single ℓ (coordBasis p))
  have heq : (fun v ↦ lagPartial (momFun Φ g β b n) v r k₁ i) =ᶠ[nhds u] rhs := by
    filter_upwards [(isOpen_historyDomain hD n).mem_nhds hu] with v hv
    exact lagPartial_momFun Φ g β b hD hM hg hΦ hv (hm n v hv) r k₁ i
  rw [heq.fderiv_eq]
  have hterm : ∀ (ℓ : Fin L) (p : Fin d), HasFDerivAt
      (fun v : Fin (n + 1) → Fin d → ℝ ↦
        b ℓ (n + 1) * β ℓ ^ k₁.1 *
          coordPartial (fun x ↦ g ℓ (n - k₁.1) x p) (v k₁) i *
          fderiv ℝ (fun z ↦ Φ z r) (momVar g β b n v) (Pi.single ℓ (coordBasis p)))
      ((b ℓ (n + 1) * β ℓ ^ k₁.1) •
        (coordPartial (fun x ↦ g ℓ (n - k₁.1) x p) (u k₁) i •
          (((ContinuousLinearMap.apply ℝ ℝ (Pi.single ℓ (coordBasis p))).comp
            (fderiv ℝ (fderiv ℝ (fun z ↦ Φ z r)) (momVar g β b n u))).comp
            (momVarDeriv g β b n u)) +
        fderiv ℝ (fun z ↦ Φ z r) (momVar g β b n u) (Pi.single ℓ (coordBasis p)) •
          (((ContinuousLinearMap.apply ℝ ℝ (coordBasis i)).comp
            (fderiv ℝ (fderiv ℝ (fun x ↦ g ℓ (n - k₁.1) x p)) (u k₁))).comp
            (ContinuousLinearMap.proj (R := ℝ) k₁)))) u := by
    intro ℓ p
    have h1 := hasFDerivAt_coordPartial_comp g hD hg hu ℓ k₁ i p
    have h2 := hasFDerivAt_fderiv_phi_comp Φ g β b hD hM hg hΦ hu (hm n u hu) r ℓ p
    have hfn : (fun v : Fin (n + 1) → Fin d → ℝ ↦
        b ℓ (n + 1) * β ℓ ^ k₁.1 *
          coordPartial (fun x ↦ g ℓ (n - k₁.1) x p) (v k₁) i *
          fderiv ℝ (fun z ↦ Φ z r) (momVar g β b n v) (Pi.single ℓ (coordBasis p))) =
        (b ℓ (n + 1) * β ℓ ^ k₁.1) •
          ((fun v ↦ coordPartial (fun x ↦ g ℓ (n - k₁.1) x p) (v k₁) i) *
            fun v ↦ fderiv ℝ (fun z ↦ Φ z r) (momVar g β b n v)
              (Pi.single ℓ (coordBasis p))) := by
      ext v; simp [mul_assoc]
    rw [hfn]
    exact (h1.mul h2).const_smul (b ℓ (n + 1) * β ℓ ^ k₁.1)
  have hsum : HasFDerivAt rhs
      (∑ ℓ : Fin L, ∑ p : Fin d, (b ℓ (n + 1) * β ℓ ^ k₁.1) • _) u :=
    HasFDerivAt.fun_sum fun ℓ _ ↦ HasFDerivAt.fun_sum fun p _ ↦ hterm ℓ p
  rw [hsum.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hmU : momVar g β b n u ∈ Set.pi Set.univ fun _ : Fin L ↦ M := fun ℓ _ ↦ hm n u hu ℓ
  have hMpi : IsOpen (Set.pi Set.univ fun _ : Fin L ↦ M) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ hM
  have hΦr : ContDiffAt ℝ 2 (fun z ↦ Φ z r) (momVar g β b n u) :=
    contDiffAt_component_of_contDiffOn hMpi hΦ hmU r
  have hsymm : IsSymmSndFDerivAt ℝ (fun z ↦ Φ z r) (momVar g β b n u) :=
    hΦr.isSymmSndFDerivAt (by simp)
  have hleft : ∀ ℓ₁ p₁,
      b ℓ₁ (n + 1) * β ℓ₁ ^ k₁.1 *
        (coordPartial (fun x ↦ g ℓ₁ (n - k₁.1) x p₁) (u k₁) i *
          fderiv ℝ (fderiv ℝ (fun z ↦ Φ z r)) (momVar g β b n u)
            (momVarDeriv g β b n u (lagBasis k₂ j)) (Pi.single ℓ₁ (coordBasis p₁))) =
      ∑ ℓ₂ : Fin L, ∑ p₂ : Fin d,
        b ℓ₁ (n + 1) * b ℓ₂ (n + 1) * β ℓ₁ ^ k₁.1 * β ℓ₂ ^ k₂.1 *
          coordPartial (fun x ↦ g ℓ₁ (n - k₁.1) x p₁) (u k₁) i *
          coordPartial (fun x ↦ g ℓ₂ (n - k₂.1) x p₂) (u k₂) j *
          fderiv ℝ (fderiv ℝ (fun z ↦ Φ z r)) (momVar g β b n u)
            (Pi.single ℓ₁ (coordBasis p₁)) (Pi.single ℓ₂ (coordBasis p₂)) := by
    intro ℓ₁ p₁
    rw [hsymm.eq (momVarDeriv g β b n u (lagBasis k₂ j)) (Pi.single ℓ₁ (coordBasis p₁)),
      clm_apply_eq_sum_pi_coordBasis]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ₂ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
    rw [momVarDeriv_lagBasis g β b hD hg hu k₂ j ℓ₂ p₂]
    ring
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun ℓ₁ _ ↦ Finset.sum_congr rfl fun p₁ _ ↦ hleft ℓ₁ p₁
  · by_cases hkk : k₁ = k₂
    · subst hkk
      have hdiag : lagBasis k₁ j k₁ = coordBasis j := by rw [lagBasis_def, Pi.single_eq_same]
      have huk : u k₁ ∈ D := (mem_historyDomain_iff D n u).mp hu k₁
      simp only [ite_true]
      refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
      have hg2 : ContDiffAt ℝ 2 (fun x ↦ g ℓ (n - k₁.1) x p) (u k₁) :=
        contDiffAt_component_of_contDiffOn hD (hg ℓ (n - k₁.1)) huk p
      have hsymmg : IsSymmSndFDerivAt ℝ (fun x ↦ g ℓ (n - k₁.1) x p) (u k₁) :=
        hg2.isSymmSndFDerivAt (by simp)
      rw [hdiag, hsymmg.eq (coordBasis j) (coordBasis i), ← coordHess_def]
      ring
    · have hzero : lagBasis k₂ j k₁ = 0 := by rw [lagBasis_def, Pi.single_eq_of_ne hkk]
      simp [hkk, hzero]

end Derivatives

/-! ### Repaired Lemma H.1 (`lem:memory-dec`) and literal counterexample -/

section MemoryDecay

variable {d L : ℕ}

private theorem summable_pow_mul_sq {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    Summable fun k : ℕ ↦ ρ ^ k * (k : ℝ) ^ 2 := by
  have hnorm : ‖ρ‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hρ₀] using hρ₁
  simpa [mul_comm] using summable_pow_mul_geometric_of_norm_lt_one 2 hnorm

private theorem summable_sqrt_pow_prod {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    Summable fun p : ℕ × ℕ ↦ (Real.sqrt ρ) ^ (p.1 + p.2) * (p.1 : ℝ) * (p.2 : ℝ) := by
  have hs₀ : 0 ≤ Real.sqrt ρ := Real.sqrt_nonneg ρ
  have hs₁ : Real.sqrt ρ < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hρ₀ hρ₁
  have hnorm : ‖Real.sqrt ρ‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hs₀] using hs₁
  have h1 : Summable fun k : ℕ ↦ ‖(k : ℝ) * (Real.sqrt ρ) ^ k‖ := by
    refine (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    simp [Real.norm_eq_abs, abs_of_nonneg hs₀]
  exact (summable_mul_of_summable_norm h1 h1).congr fun p ↦ by rw [pow_add]; ring

private theorem abs_sum2_le_const {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : ι → κ → ℝ} {c : ℝ} (hf : ∀ i j, |f i j| ≤ c) :
    |∑ i : ι, ∑ j : κ, f i j| ≤ (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * c := by
  calc
    |∑ i : ι, ∑ j : κ, f i j| ≤ ∑ i : ι, ∑ j : κ, |f i j| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : ι, ∑ _j : κ, c := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hf i j
    _ = (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * c := by simp; ring

/-- Repaired Lemma H.1 (`lem:memory-dec`, `momentum.tex:1061-1086`): for any `ρ ∈ (max_ℓ β_ℓ, 1)`
(or `ρ = max_ℓ β_ℓ` when `max_ℓ β_ℓ > 0`), `momFun` satisfies `HasMemoryDecayBounds` with
first-derivative decay `Cγ * ρ ^ k` and repaired second-derivative decay
`Cγ * (Real.sqrt ρ) ^ (k₁ + k₂)`. -/
theorem momFun_hasMemoryDecayBounds {D M : Set (Fin d → ℝ)}
    {Φ : (Fin L → Fin d → ℝ) → (Fin d → ℝ)}
    {g : Fin L → ℕ → (Fin d → ℝ) → (Fin d → ℝ)}
    {β : Fin L → ℝ} {b : Fin L → ℕ → ℝ}
    (hForm : HasMomentumVarForm D M Φ g β b)
    {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hβρ : ∀ ℓ, β ℓ ≤ ρ) :
    ∃ Cγ : ℝ, 0 < Cγ ∧
      HasMemoryDecayBounds D (momFun Φ g β b) Cγ
        (fun k ↦ Cγ * ρ ^ k)
        (fun k₁ k₂ ↦ Cγ * (Real.sqrt ρ) ^ (k₁ + k₂)) := by
  rcases hForm with ⟨hD, _, hM, _, hg, hβ, hm, hΦ,
    B, Mg₀, Mg₁, Mg₂, MΦ₀, MΦ₁, MΦ₂, hB₀, hMg₀, hMg₁, hMg₂, hMΦ₀, hMΦ₁, hMΦ₂,
    hb, hg₀, hg₁, hg₂, hΦ₀, hΦ₁, hΦ₂⟩
  let C₁ : ℝ := (L : ℝ) * (d : ℝ) * B * Mg₁ * MΦ₁
  let C₂ : ℝ := (L : ℝ) * (d : ℝ) * ((L : ℝ) * (d : ℝ)) * (B * B * Mg₁ * Mg₁ * MΦ₂) +
    (L : ℝ) * (d : ℝ) * (B * Mg₂ * MΦ₁)
  let Cγ : ℝ := max MΦ₀ (max C₁ C₂) + 1
  have hCγ_pos : 0 < Cγ := by
    have : 0 ≤ max MΦ₀ (max C₁ C₂) := le_max_of_le_left hMΦ₀; linarith
  have hMΦ₀_le : MΦ₀ ≤ Cγ := by have := le_max_left MΦ₀ (max C₁ C₂); linarith
  have hC₁_le : C₁ ≤ Cγ := by
    have := le_trans (le_max_left C₁ C₂) (le_max_right MΦ₀ (max C₁ C₂)); linarith
  have hC₂_le : C₂ ≤ Cγ := by
    have := le_trans (le_max_right C₁ C₂) (le_max_right MΦ₀ (max C₁ C₂)); linarith
  have hs_pos : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ₀
  have hs_lt : Real.sqrt ρ < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hρ₀.le hρ₁
  refine ⟨Cγ, hCγ_pos, ?_⟩
  rw [hasMemoryDecayBounds_def]
  refine ⟨hCγ_pos, fun k ↦ mul_pos hCγ_pos (pow_pos hρ₀ k),
    fun k₁ k₂ ↦ mul_pos hCγ_pos (pow_pos hs_pos (k₁ + k₂)), ?_, ?_, ?_⟩
  · intro n u hu
    have hb_bd : ∀ ℓ, |b ℓ (n + 1)| ≤ B := fun ℓ ↦ by
      rw [abs_of_nonneg (hb ℓ n).1]; exact (hb ℓ n).2
    have hβ_bd : ∀ ℓ (k : Fin (n + 1)), |β ℓ ^ k.1| ≤ ρ ^ k.1 := fun ℓ k ↦ by
      rw [abs_of_nonneg (pow_nonneg (hβ ℓ).1 k.1)]
      exact pow_le_pow_left₀ (hβ ℓ).1 (hβρ ℓ) k.1
    refine ⟨?_, ?_, ?_⟩
    · intro r
      rw [momFun_apply]
      exact (hΦ₀ (momVar g β b n u) (hm n u hu) r).trans hMΦ₀_le
    · intro r k i
      rw [lagPartial_momFun Φ g β b hD hM hg hΦ hu (hm n u hu) r k i]
      have hterm : ∀ ℓ p, |b ℓ (n + 1) * β ℓ ^ k.1 *
          coordPartial (fun x ↦ g ℓ (n - k.1) x p) (u k) i *
          fderiv ℝ (fun z ↦ Φ z r) (momVar g β b n u) (Pi.single ℓ (coordBasis p))| ≤
          B * ρ ^ k.1 * Mg₁ * MΦ₁ := fun ℓ p ↦ by
        simp only [abs_mul]
        have := hb_bd ℓ; have := hβ_bd ℓ k
        have := hg₁ ℓ (n - k.1) (u k) p i ((mem_historyDomain_iff D n u).mp hu k)
        have := hΦ₁ (momVar g β b n u) (hm n u hu) r ℓ p
        gcongr
      have hbd := abs_sum2_le_const (ι := Fin L) (κ := Fin d) hterm
      simp only [Fintype.card_fin] at hbd
      have h1 : (L : ℝ) * (d : ℝ) * (B * ρ ^ k.1 * Mg₁ * MΦ₁) = C₁ * ρ ^ k.1 := by
        simp only [C₁]; ring
      exact hbd.trans (by
        rw [h1]
        exact mul_le_mul_of_nonneg_right hC₁_le (pow_nonneg hρ₀.le k.1))
    · intro r k₁ k₂ i j
      rw [lagPartial2_momFun Φ g β b hD hM hg hΦ hm hu r k₁ k₂ i j]
      have hρ_le_sq : ρ ≤ Real.sqrt ρ := by
        have h1 : Real.sqrt ρ * Real.sqrt ρ = ρ := Real.mul_self_sqrt hρ₀.le
        nlinarith [hs_lt, hs_pos]
      have hpow_le : ρ ^ (k₁.1 + k₂.1) ≤ (Real.sqrt ρ) ^ (k₁.1 + k₂.1) :=
        pow_le_pow_left₀ hρ₀.le hρ_le_sq (k₁.1 + k₂.1)
      have hinner1 : ∀ ℓ₁ p₁ ℓ₂ p₂,
          |b ℓ₁ (n + 1) * b ℓ₂ (n + 1) * β ℓ₁ ^ k₁.1 * β ℓ₂ ^ k₂.1 *
            coordPartial (fun x ↦ g ℓ₁ (n - k₁.1) x p₁) (u k₁) i *
            coordPartial (fun x ↦ g ℓ₂ (n - k₂.1) x p₂) (u k₂) j *
            fderiv ℝ (fderiv ℝ (fun z ↦ Φ z r)) (momVar g β b n u)
              (Pi.single ℓ₁ (coordBasis p₁)) (Pi.single ℓ₂ (coordBasis p₂))| ≤
          B * B * ρ ^ (k₁.1 + k₂.1) * Mg₁ * Mg₁ * MΦ₂ := fun ℓ₁ p₁ ℓ₂ p₂ ↦ by
        simp only [abs_mul]
        have := hb_bd ℓ₁; have := hb_bd ℓ₂
        have := hβ_bd ℓ₁ k₁; have := hβ_bd ℓ₂ k₂
        have := hg₁ ℓ₁ (n - k₁.1) (u k₁) p₁ i ((mem_historyDomain_iff D n u).mp hu k₁)
        have := hg₁ ℓ₂ (n - k₂.1) (u k₂) p₂ j ((mem_historyDomain_iff D n u).mp hu k₂)
        have := hΦ₂ (momVar g β b n u) (hm n u hu) r ℓ₁ p₁ ℓ₂ p₂
        have hle : |b ℓ₁ (n + 1)| * |b ℓ₂ (n + 1)| * |β ℓ₁ ^ k₁.1| * |β ℓ₂ ^ k₂.1| *
            |coordPartial (fun x ↦ g ℓ₁ (n - k₁.1) x p₁) (u k₁) i| *
            |coordPartial (fun x ↦ g ℓ₂ (n - k₂.1) x p₂) (u k₂) j| *
            |fderiv ℝ (fderiv ℝ (fun z ↦ Φ z r)) (momVar g β b n u)
              (Pi.single ℓ₁ (coordBasis p₁)) (Pi.single ℓ₂ (coordBasis p₂))| ≤
            B * B * ρ ^ k₁.1 * ρ ^ k₂.1 * Mg₁ * Mg₁ * MΦ₂ := by gcongr
        rw [pow_add]; linarith
      have hoff_raw := abs_sum2_le_const (ι := Fin L) (κ := Fin d) fun ℓ₁ p₁ ↦ by
        have hsub := abs_sum2_le_const (ι := Fin L) (κ := Fin d) (hinner1 ℓ₁ p₁)
        simp only [Fintype.card_fin] at hsub
        exact hsub
      simp only [Fintype.card_fin] at hoff_raw
      have hoff :
          |∑ ℓ₁ : Fin L, ∑ p₁ : Fin d, ∑ ℓ₂ : Fin L, ∑ p₂ : Fin d,
            b ℓ₁ (n + 1) * b ℓ₂ (n + 1) * β ℓ₁ ^ k₁.1 * β ℓ₂ ^ k₂.1 *
              coordPartial (fun x ↦ g ℓ₁ (n - k₁.1) x p₁) (u k₁) i *
              coordPartial (fun x ↦ g ℓ₂ (n - k₂.1) x p₂) (u k₂) j *
              fderiv ℝ (fderiv ℝ (fun z ↦ Φ z r)) (momVar g β b n u)
                (Pi.single ℓ₁ (coordBasis p₁)) (Pi.single ℓ₂ (coordBasis p₂))| ≤
          ((L : ℝ) * (d : ℝ) * ((L : ℝ) * (d : ℝ)) * (B * B * Mg₁ * Mg₁ * MΦ₂)) *
            (Real.sqrt ρ) ^ (k₁.1 + k₂.1) := by
        calc
          _ ≤ (L : ℝ) * (d : ℝ) * ((L : ℝ) * (d : ℝ) *
              (B * B * ρ ^ (k₁.1 + k₂.1) * Mg₁ * Mg₁ * MΦ₂)) := hoff_raw
          _ = (L : ℝ) * (d : ℝ) * ((L : ℝ) * (d : ℝ)) * (B * B * Mg₁ * Mg₁ * MΦ₂) *
              ρ ^ (k₁.1 + k₂.1) := by ring
          _ ≤ _ := by gcongr
      have hdiag :
          |if k₁ = k₂ then
            ∑ ℓ : Fin L, ∑ p : Fin d, b ℓ (n + 1) * β ℓ ^ k₁.1 *
              coordHess (fun x ↦ g ℓ (n - k₁.1) x p) (u k₁) i j *
              fderiv ℝ (fun z ↦ Φ z r) (momVar g β b n u) (Pi.single ℓ (coordBasis p))
          else 0| ≤
          ((L : ℝ) * (d : ℝ) * (B * Mg₂ * MΦ₁)) * (Real.sqrt ρ) ^ (k₁.1 + k₂.1) := by
        split_ifs with hkk
        · have hsq : ρ ^ k₁.1 = (Real.sqrt ρ) ^ (k₁.1 + k₂.1) := by
            rw [← hkk, ← two_mul, pow_mul, Real.sq_sqrt hρ₀.le]
          have hinner2 : ∀ ℓ p, |b ℓ (n + 1) * β ℓ ^ k₁.1 *
              coordHess (fun x ↦ g ℓ (n - k₁.1) x p) (u k₁) i j *
              fderiv ℝ (fun z ↦ Φ z r) (momVar g β b n u) (Pi.single ℓ (coordBasis p))| ≤
              B * ρ ^ k₁.1 * Mg₂ * MΦ₁ := fun ℓ p ↦ by
            simp only [abs_mul]
            have := hb_bd ℓ; have := hβ_bd ℓ k₁
            have := hg₂ ℓ (n - k₁.1) (u k₁) p i j ((mem_historyDomain_iff D n u).mp hu k₁)
            have := hΦ₁ (momVar g β b n u) (hm n u hu) r ℓ p
            gcongr
          have h2 := abs_sum2_le_const (ι := Fin L) (κ := Fin d) hinner2
          simp only [Fintype.card_fin] at h2
          calc
            _ ≤ (L : ℝ) * (d : ℝ) * (B * Mg₂ * MΦ₁) * ρ ^ k₁.1 := by linarith
            _ = _ := by rw [hsq]
        · rw [abs_zero]; positivity
      calc
        _ ≤ |∑ ℓ₁ : Fin L, _| + |if k₁ = k₂ then _ else 0| := abs_add_le _ _
        _ ≤ C₂ * (Real.sqrt ρ) ^ (k₁.1 + k₂.1) := by
          have := add_le_add hoff hdiag
          linarith [show C₂ * (Real.sqrt ρ) ^ (k₁.1 + k₂.1) =
            ((L : ℝ) * (d : ℝ) * ((L : ℝ) * (d : ℝ)) * (B * B * Mg₁ * Mg₁ * MΦ₂)) *
              (Real.sqrt ρ) ^ (k₁.1 + k₂.1) +
            ((L : ℝ) * (d : ℝ) * (B * Mg₂ * MΦ₁)) * (Real.sqrt ρ) ^ (k₁.1 + k₂.1) from by
              simp only [C₂]; ring]
        _ ≤ Cγ * (Real.sqrt ρ) ^ (k₁.1 + k₂.1) :=
          mul_le_mul_of_nonneg_right hC₂_le (pow_nonneg hs_pos.le _)
  · simpa [mul_assoc] using (summable_pow_mul_sq hρ₀.le hρ₁).mul_left Cγ
  · simpa [mul_assoc] using (summable_sqrt_pow_prod hρ₀.le hρ₁).mul_left Cγ

/-- Sharper form of repaired Lemma H.1 with `ρ = max_ℓ β_ℓ` whenever `L > 0` and
`0 < max_ℓ β_ℓ`. -/
theorem momFun_hasMemoryDecayBounds_max [NeZero L] {D M : Set (Fin d → ℝ)}
    {Φ : (Fin L → Fin d → ℝ) → (Fin d → ℝ)}
    {g : Fin L → ℕ → (Fin d → ℝ) → (Fin d → ℝ)}
    {β : Fin L → ℝ} {b : Fin L → ℕ → ℝ}
    (hForm : HasMomentumVarForm D M Φ g β b) (hβpos : ∃ ℓ, 0 < β ℓ) :
    let βMax : ℝ := Finset.univ.sup' Finset.univ_nonempty β
    ∃ Cγ : ℝ, 0 < Cγ ∧
      HasMemoryDecayBounds D (momFun Φ g β b) Cγ
        (fun k ↦ Cγ * βMax ^ k)
        (fun k₁ k₂ ↦ Cγ * (Real.sqrt βMax) ^ (k₁ + k₂)) := by
  intro βMax
  have hβ : ∀ ℓ, 0 ≤ β ℓ ∧ β ℓ < 1 := hForm.2.2.2.2.2.1
  rcases hβpos with ⟨ℓ₀, hℓ₀⟩
  have hρ₀ : 0 < βMax := lt_of_lt_of_le hℓ₀ (Finset.le_sup' β (Finset.mem_univ ℓ₀))
  have hρ₁ : βMax < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun ℓ _ ↦ (hβ ℓ).2
  exact momFun_hasMemoryDecayBounds hForm hρ₀ hρ₁ fun ℓ ↦ Finset.le_sup' β (Finset.mem_univ ℓ)

/-- Repaired Lemma H.1 (`lem:memory-dec`, `momentum.tex:1061-1086`): under `HasMomentumVarForm`,
`momFun` satisfies `IsMemoryDecaying` (`ass:form-of-fn`). -/
theorem momFun_isMemoryDecaying {D M : Set (Fin d → ℝ)}
    {Φ : (Fin L → Fin d → ℝ) → (Fin d → ℝ)}
    {g : Fin L → ℕ → (Fin d → ℝ) → (Fin d → ℝ)}
    {β : Fin L → ℝ} {b : Fin L → ℕ → ℝ}
    (hForm : HasMomentumVarForm D M Φ g β b) :
    IsMemoryDecaying D (momFun Φ g β b) := by
  rw [isMemoryDecaying_def]
  refine ⟨hForm.1, hForm.2.1,
    fun n ↦ contDiffOn_momFun Φ g β b hForm.2.2.2.2.1 hForm.2.2.2.2.2.2.2.1
      hForm.2.2.2.2.2.2.1 n, ?_⟩
  by_cases hL : 0 < L
  · have hβ : ∀ ℓ, 0 ≤ β ℓ ∧ β ℓ < 1 := hForm.2.2.2.2.2.1
    let ne : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, hL⟩, Finset.mem_univ _⟩
    let βMax : ℝ := Finset.univ.sup' ne β
    have hβMax₀ : 0 ≤ βMax := le_trans (hβ ⟨0, hL⟩).1 (Finset.le_sup' β (Finset.mem_univ ⟨0, hL⟩))
    have hβMax₁ : βMax < 1 := (Finset.sup'_lt_iff ne).mpr fun ℓ _ ↦ (hβ ℓ).2
    obtain ⟨Cγ, _, hb⟩ := momFun_hasMemoryDecayBounds hForm (ρ := (1 + βMax) / 2)
      (by linarith) (by linarith) fun ℓ ↦ by
        have := Finset.le_sup' β (Finset.mem_univ ℓ); linarith
    exact ⟨Cγ, _, _, hb⟩
  · have hL0 : L = 0 := by omega
    subst hL0
    obtain ⟨Cγ, _, hb⟩ := momFun_hasMemoryDecayBounds hForm (ρ := 1 / 2) (by norm_num)
      (by norm_num) fun ℓ ↦ Fin.elim0 ℓ
    exact ⟨Cγ, _, _, hb⟩

/-- Explicit counterexample refuting the literal second-derivative bound
`γ_{k₁, k₂} = C_γ (max_ℓ β_ℓ)^{k₁ + k₂}` in `lem:memory-dec` (`momentum.tex:1072`) along the
diagonal `k₁ = k₂ = n`. -/
theorem lem_memory_dec_literal_counterexample :
    let D : Set (Fin 1 → ℝ) := {θ | θ 0 ∈ Set.Ioo (-1 : ℝ) 1}
    let M : Set (Fin 1 → ℝ) := {m | m 0 ∈ Set.Ioo (-3 : ℝ) 3}
    let β : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let b : Fin 1 → ℕ → ℝ := fun _ _ ↦ 1
    let g : Fin 1 → ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ θ _ ↦ (θ 0) ^ 2
    let Φ : (Fin 1 → Fin 1 → ℝ) → (Fin 1 → ℝ) := fun m _ ↦ m 0 0
    HasMomentumVarForm D M Φ g β b ∧
      ∀ Cγ : ℝ, 0 < Cγ → ∃ n : ℕ, ∃ k₁ k₂ : Fin (n + 1),
        constHistory n (0 : Fin 1 → ℝ) ∈ historyDomain D n ∧
        Cγ * (1 / 2 : ℝ) ^ (k₁.1 + k₂.1) <
          |lagPartial2 (momFun Φ g β b n) (constHistory n 0) 0 k₁ k₂ 0 0| := by
  intro D M β b g Φ
  have hD : IsOpen D := isOpen_Ioo.preimage (continuous_apply 0)
  have hDconv : Convex ℝ D := fun x hx y hy a b ha hb hab ↦
    convex_Ioo (-1 : ℝ) 1 hx hy ha hb hab
  have hM : IsOpen M := isOpen_Ioo.preimage (continuous_apply 0)
  have hMbd : Bornology.IsBounded M := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 1 → ℝ)]
    refine ⟨3, fun m hm ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i; fin_cases i
    have hm0 : m 0 ∈ Set.Ioo (-3 : ℝ) 3 := hm
    rw [Real.norm_eq_abs, abs_le]; exact ⟨hm0.1.le, hm0.2.le⟩
  let gproj : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)
  let p0 : (Fin 1 → Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) :=
    ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)
  let Φproj : (Fin 1 → Fin 1 → ℝ) →L[ℝ] ℝ := gproj.comp p0
  have hg_smooth : ∀ ℓ n, ContDiffOn ℝ 2 (g ℓ n) D := fun _ _ ↦
    (contDiff_pi.mpr fun _ ↦ gproj.contDiff.pow 2).contDiffOn
  have hΦ_smooth : ContDiffOn ℝ 2 Φ (Set.pi Set.univ fun _ : Fin 1 ↦ M) :=
    (contDiff_pi.mpr fun _ ↦ Φproj.contDiff).contDiffOn
  have hm_mem : ∀ (n : ℕ) (u : Fin (n + 1) → Fin 1 → ℝ),
      u ∈ historyDomain D n → ∀ ℓ, momVar g β b n u ℓ ∈ M := by
    intro n u hu ℓ
    obtain rfl : ℓ = 0 := Subsingleton.elim ℓ 0
    have h0 : 0 ≤ momVar g β b n u 0 0 := by
      simp only [momVar_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, b, one_mul, β, g]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (sq_nonneg _)
    have hsum_le : momVar g β b n u 0 0 ≤ ∑ k : Fin (n + 1), (1 / 2 : ℝ) ^ k.1 := by
      simp only [momVar_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, b, one_mul, β, g]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have huk : u k 0 ∈ Set.Ioo (-1 : ℝ) 1 := (mem_historyDomain_iff D n u).mp hu k
      exact mul_le_of_le_one_right (by positivity) (by nlinarith [huk.1, huk.2])
    have hgeom : ∑ k : Fin (n + 1), (1 / 2 : ℝ) ^ k.1 < 2 := by
      have hfrac : ((1 / 2 : ℝ) ^ (n + 1) - 1) / (1 / 2 - 1) =
          2 - 2 * (1 / 2 : ℝ) ^ (n + 1) := by ring
      rw [Fin.sum_univ_eq_sum_range, geom_sum_eq (by norm_num), hfrac]
      have : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
      linarith
    exact ⟨by linarith, by linarith⟩
  have hg_fderiv : ∀ θ : Fin 1 → ℝ,
      HasFDerivAt (fun x : Fin 1 → ℝ ↦ (x 0) ^ 2) ((2 * θ 0) • gproj) θ := fun θ ↦ by
    have hsq : (fun x : Fin 1 → ℝ ↦ (x 0) ^ 2) = fun x ↦ gproj x * gproj x := by
      ext x; simp [gproj, sq]
    rw [hsq, two_mul, add_smul]
    exact gproj.hasFDerivAt.mul gproj.hasFDerivAt
  have hg_partial : ∀ ℓ n (θ : Fin 1 → ℝ) r i,
      coordPartial (fun x ↦ g ℓ n x r) θ i = 2 * θ 0 := fun ℓ n θ r i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [coordPartial_def, (hg_fderiv θ).fderiv]
    simp [gproj, coordBasis_apply]
  have hg_hess : ∀ ℓ n (θ : Fin 1 → ℝ) r i j, coordHess (fun x ↦ g ℓ n x r) θ i j = 2 := by
    intro ℓ n θ r i j
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : j = 0 := Subsingleton.elim j 0
    have hf : (fderiv ℝ fun x : Fin 1 → ℝ ↦ (x 0) ^ 2) = fun θ ↦ (2 * θ 0) • gproj :=
      funext fun θ ↦ (hg_fderiv θ).fderiv
    have hfn : (fun θ : Fin 1 → ℝ ↦ 2 * θ 0) = ⇑((2 : ℝ) • gproj) := by
      ext x; simp [gproj]
    have h0 : HasFDerivAt (fun θ : Fin 1 → ℝ ↦ 2 * θ 0) ((2 : ℝ) • gproj) θ := by
      rw [hfn]; exact ((2 : ℝ) • gproj).hasFDerivAt
    rw [coordHess_def, hf, (h0.smul_const gproj).fderiv]
    simp [gproj, coordBasis_apply]
  have hΦ_fderiv : ∀ m r, fderiv ℝ (fun z ↦ Φ z r) m = Φproj := fun m r ↦ by
    have hfn : (fun z ↦ Φ z r) = Φproj := rfl
    rw [hfn, Φproj.hasFDerivAt.fderiv]
  have hΦ_fderiv2 : ∀ m r, fderiv ℝ (fderiv ℝ (fun z ↦ Φ z r)) m = 0 := fun m r ↦ by
    have hfn : fderiv ℝ (fun z ↦ Φ z r) = fun _ ↦ Φproj := funext fun z ↦ hΦ_fderiv z r
    rw [hfn]; simp
  have hΦ_eval : Φproj (Pi.single 0 (coordBasis 0)) = 1 := by
    simp [Φproj, gproj, p0, coordBasis_apply]
  have hForm : HasMomentumVarForm D M Φ g β b := by
    refine ⟨hD, hDconv, hM, hMbd, hg_smooth, fun _ ↦ ⟨by norm_num, by norm_num⟩, hm_mem,
      hΦ_smooth, 1, 1, 2, 2, 3, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, fun _ _ ↦ ⟨by norm_num, by norm_num⟩,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ θ _ hθ
      have habs : |θ 0| < 1 := abs_lt.mpr hθ
      simp only [g, abs_pow]; nlinarith [abs_nonneg (θ 0)]
    · intro ℓ n θ r i hθ; have h0 : θ 0 ∈ Set.Ioo (-1 : ℝ) 1 := hθ
      rw [hg_partial ℓ n θ r i, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_lt.mpr h0]
    · intro ℓ n θ r i j _; rw [hg_hess ℓ n θ r i j]; norm_num
    · intro m hm r; simp only [Φ]; exact (abs_lt.mpr (hm 0)).le
    · intro m _ r ℓ i
      obtain rfl : ℓ = 0 := Subsingleton.elim ℓ 0
      obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [hΦ_fderiv m r, hΦ_eval]; norm_num
    · intro m _ r _ _ _ _; rw [hΦ_fderiv2 m r]; norm_num
  refine ⟨hForm, fun Cγ hCγ ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (by norm_num : (0 : ℝ) < 2) hCγ)
    (by norm_num : (1 / 2 : ℝ) < 1)
  let kn : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  have hmem0 : constHistory n (0 : Fin 1 → ℝ) ∈ historyDomain D n :=
    (constHistory_mem_historyDomain_iff D n 0).mpr ⟨by norm_num, by norm_num⟩
  refine ⟨n, kn, kn, hmem0, ?_⟩
  have hlag2 : lagPartial2 (momFun Φ g β b n) (constHistory n 0) 0 kn kn 0 0 =
      2 * (1 / 2 : ℝ) ^ n := by
    rw [lagPartial2_momFun Φ g β b hD hM hg_smooth hΦ_smooth hm_mem hmem0 0 kn kn 0 0]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ite_true,
      hΦ_fderiv2 _ 0, zero_apply, mul_zero, zero_add,
      hg_hess _ _ _ _ 0 0, hΦ_fderiv _ 0, hΦ_eval, b, β, kn]
    ring
  rw [hlag2, abs_of_pos (by positivity)]
  have hlt : Cγ * (1 / 2 : ℝ) ^ n < 2 := (lt_div_iff₀' hCγ).mp hn
  calc
    Cγ * (1 / 2 : ℝ) ^ (kn.1 + kn.1) = (Cγ * (1 / 2 : ℝ) ^ n) * (1 / 2 : ℝ) ^ n := by
      simp [kn, pow_add]; ring
    _ < 2 * (1 / 2 : ℝ) ^ n := mul_lt_mul_of_pos_right hlt (by positivity)

end MemoryDecay

/-! ### Lemma H.2 (`lem:decaying-sums`) -/

section DecayingSums

private theorem tendsto_tsum_tail_zero {f : ℕ → ℝ} (hf : Summable f) :
    Tendsto (fun N : ℕ ↦ ∑' m : ℕ, f (m + N)) atTop (nhds 0) := by
  have heq : (fun N : ℕ ↦ ∑' m : ℕ, f (m + N)) =
      fun N ↦ (∑' m : ℕ, f m) - ∑ m ∈ Finset.range N, f m := by
    ext N; linarith [hf.sum_add_tsum_nat_add N]
  rw [heq]
  simpa using (tendsto_const_nhds (x := ∑' m : ℕ, f m)).sub hf.hasSum.tendsto_sum_nat

private theorem sum_Ico_nonneg_le_tsum_tail {f : ℕ → ℝ} (hf_nonneg : ∀ k, 0 ≤ f k)
    (hf : Summable f) {a b n₀ : ℕ} (ha : n₀ ≤ a) :
    ∑ s ∈ Finset.Ico a b, f s ≤ ∑' m : ℕ, f (m + n₀) := by
  calc
    ∑ s ∈ Finset.Ico a b, f s ≤ ∑ s ∈ Finset.Ico n₀ (max a b), f s :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico ha (le_max_right a b))
        fun s _ _ ↦ hf_nonneg s
    _ = ∑ m ∈ Finset.range (max a b - n₀), f (m + n₀) := by
      rw [Finset.sum_Ico_eq_sum_range]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [add_comm]
    _ ≤ ∑' m : ℕ, f (m + n₀) :=
      ((summable_nat_add_iff n₀).mpr hf).sum_le_tsum _ fun m _ ↦ hf_nonneg (m + n₀)

/-- Lemma H.2 (`lem:decaying-sums`, `momentum.tex:1088-1101`): if `∑ |a_k| < ∞` and
`∑ |b_k| < ∞`, then `∑_{k=1}^n a_k ∑_{s = n - k}^{n - 1} b_s → 0` as `n → ∞`. -/
theorem tendsto_sum_sum_sub_zero {a b : ℕ → ℝ}
    (ha : Summable fun k ↦ |a k|) (hb : Summable fun k ↦ |b k|) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, a k * ∑ s ∈ Finset.Ico (n - k) n, b s)
      atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let S : ℝ := (∑' k : ℕ, |a k|) + (∑' k : ℕ, |b k|) + 1
  have ha_nn : 0 ≤ ∑' k : ℕ, |a k| := tsum_nonneg fun k ↦ abs_nonneg (a k)
  have hb_nn : 0 ≤ ∑' k : ℕ, |b k| := tsum_nonneg fun k ↦ abs_nonneg (b k)
  have hSa : ∑' k : ℕ, |a k| < S := by linarith
  have hSb : ∑' k : ℕ, |b k| < S := by linarith
  have hSpos : 0 < S := by linarith
  let δ : ℝ := ε / (2 * S)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (tendsto_tsum_tail_zero ha) δ hδ
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (tendsto_tsum_tail_zero hb) δ hδ
  let n₀ : ℕ := max N₁ N₂
  have ha_tail : ∑' m : ℕ, |a (m + n₀)| < δ := by
    have hnonneg : 0 ≤ ∑' m : ℕ, |a (m + n₀)| := tsum_nonneg (fun m : ℕ ↦ abs_nonneg (a (m + n₀)))
    have h := hN₁ n₀ (le_max_left N₁ N₂)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at h
    exact h
  have hb_tail : ∑' m : ℕ, |b (m + n₀)| < δ := by
    have hnonneg : 0 ≤ ∑' m : ℕ, |b (m + n₀)| := tsum_nonneg (fun m : ℕ ↦ abs_nonneg (b (m + n₀)))
    have h := hN₂ n₀ (le_max_right N₁ N₂)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at h
    exact h
  refine ⟨2 * n₀, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hIcc : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := rfl
  rw [hIcc, ← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ n - n₀ + 1)
    (by omega : n - n₀ + 1 ≤ n + 1)]
  have h1 : |∑ k ∈ Finset.Ico 1 (n - n₀ + 1), a k * ∑ s ∈ Finset.Ico (n - k) n, b s| ≤
      (∑' k : ℕ, |a k|) * δ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ k ∈ Finset.Ico 1 (n - n₀ + 1), |a k * ∑ s ∈ Finset.Ico (n - k) n, b s|
        ≤ ∑ k ∈ Finset.Ico 1 (n - n₀ + 1), |a k| * δ := Finset.sum_le_sum fun k hk ↦ by
          rw [abs_mul]
          have hnk : n₀ ≤ n - k := by have := (Finset.mem_Ico.mp hk).2; omega
          exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            ((sum_Ico_nonneg_le_tsum_tail (fun _ ↦ abs_nonneg _) hb hnk).trans hb_tail.le))
            (abs_nonneg _)
      _ = (∑ k ∈ Finset.Ico 1 (n - n₀ + 1), |a k|) * δ := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑' k : ℕ, |a k|) * δ := mul_le_mul_of_nonneg_right
          (by simpa using sum_Ico_nonneg_le_tsum_tail (fun _ ↦ abs_nonneg _) ha (Nat.zero_le 1))
          hδ.le
  have h2 : |∑ k ∈ Finset.Ico (n - n₀ + 1) (n + 1), a k * ∑ s ∈ Finset.Ico (n - k) n, b s| ≤
      δ * (∑' k : ℕ, |b k|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ k ∈ Finset.Ico (n - n₀ + 1) (n + 1), |a k * ∑ s ∈ Finset.Ico (n - k) n, b s|
        ≤ ∑ k ∈ Finset.Ico (n - n₀ + 1) (n + 1), |a k| * (∑' s : ℕ, |b s|) :=
          Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (by
              simpa using sum_Ico_nonneg_le_tsum_tail (fun _ ↦ abs_nonneg _) hb (Nat.zero_le _)))
              (abs_nonneg _)
      _ = (∑ k ∈ Finset.Ico (n - n₀ + 1) (n + 1), |a k|) * (∑' s : ℕ, |b s|) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ δ * (∑' s : ℕ, |b s|) := mul_le_mul_of_nonneg_right
          ((sum_Ico_nonneg_le_tsum_tail (fun _ ↦ abs_nonneg _) ha
            (by omega : n₀ ≤ n - n₀ + 1)).trans ha_tail.le)
          (tsum_nonneg (fun s : ℕ ↦ abs_nonneg (b s)))
  have h1' : (∑' k : ℕ, |a k|) * δ < S * δ := mul_lt_mul_of_pos_right hSa hδ
  have h2' : δ * (∑' k : ℕ, |b k|) < δ * S := mul_lt_mul_of_pos_left hSb hδ
  have hSδ : S * δ = ε / 2 := by dsimp [δ]; field_simp [hSpos.ne']
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- Index-shifted variant of Lemma H.2 requiring summability only for `k ≥ 1`
(`momentum.tex:1089`). -/
theorem tendsto_sum_sum_sub_zero' {a b : ℕ → ℝ}
    (ha : Summable fun k ↦ |a (k + 1)|) (hb : Summable fun k ↦ |b (k + 1)|) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, a k * ∑ s ∈ Finset.Ico (n - k) n, b s)
      atTop (nhds 0) :=
  tendsto_sum_sum_sub_zero ((summable_nat_add_iff 1).mp ha) ((summable_nat_add_iff 1).mp hb)

/-- Weighted variant of Lemma H.2 used when `b_s → 0` without assuming `∑ |b_s| < ∞`,
under `∑ k |a_k| < ∞`. -/
theorem tendsto_sum_sum_sub_zero_of_tendsto {a b : ℕ → ℝ}
    (ha : Summable fun k : ℕ ↦ (k : ℝ) * |a k|) (hb : Tendsto b atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, a k * ∑ s ∈ Finset.Ico (n - k) n, b s)
      atTop (nhds 0) := by
  have hb_bd : ∃ M : ℝ, 0 < M ∧ ∀ s, |b s| ≤ M := by
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hb 1 zero_lt_one
    refine ⟨1 + ∑ s ∈ Finset.range N₀, |b s|, by positivity, fun s ↦ ?_⟩
    by_cases hs : s < N₀
    · have := Finset.single_le_sum (fun t _ ↦ abs_nonneg (b t)) (Finset.mem_range.mpr hs)
      linarith
    · have hlt := hN₀ s (Nat.le_of_not_lt hs); rw [Real.dist_eq, sub_zero] at hlt
      have : 0 ≤ ∑ t ∈ Finset.range N₀, |b t| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
  rcases hb_bd with ⟨M, hM, hMb⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let S : ℝ := (∑' k : ℕ, (k : ℝ) * |a k|) + 1
  have hSlt : ∑' k : ℕ, (k : ℝ) * |a k| < S := by linarith
  have hSpos : 0 < S := by
    have hnn : 0 ≤ ∑' k : ℕ, (k : ℝ) * |a k| :=
      tsum_nonneg fun k ↦ mul_nonneg (Nat.cast_nonneg k) (abs_nonneg (a k))
    linarith
  let δ : ℝ := ε / (2 * S)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hb δ hδ
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
    (tendsto_tsum_tail_zero ha) (ε / (2 * M)) (div_pos hε (by positivity))
  have ha_tail : ∑' m : ℕ, ((m + N₂ : ℕ) : ℝ) * |a (m + N₂)| < ε / (2 * M) := by
    have hnonneg : 0 ≤ ∑' m : ℕ, ((m + N₂ : ℕ) : ℝ) * |a (m + N₂)| :=
      tsum_nonneg (fun m : ℕ ↦ mul_nonneg (Nat.cast_nonneg (m + N₂)) (abs_nonneg (a (m + N₂))))
    have h := hN₂ N₂ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at h
    exact h
  refine ⟨N₁ + N₂, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hIcc : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := rfl
  rw [hIcc, ← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ n - N₁ + 1)
    (by omega : n - N₁ + 1 ≤ n + 1)]
  have h1 : |∑ k ∈ Finset.Ico 1 (n - N₁ + 1), a k * ∑ s ∈ Finset.Ico (n - k) n, b s| ≤
      (∑' k : ℕ, (k : ℝ) * |a k|) * δ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ k ∈ Finset.Ico 1 (n - N₁ + 1), |a k * ∑ s ∈ Finset.Ico (n - k) n, b s|
        ≤ ∑ k ∈ Finset.Ico 1 (n - N₁ + 1), (k : ℝ) * |a k| * δ := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkn : k ≤ n := by have := (Finset.mem_Ico.mp hk).2; omega
          have hnk : N₁ ≤ n - k := by have := (Finset.mem_Ico.mp hk).2; omega
          have hbin : |∑ s ∈ Finset.Ico (n - k) n, b s| ≤ (k : ℝ) * δ :=
            (Finset.abs_sum_le_sum_abs _ _).trans <|
              (Finset.sum_le_sum fun s hs ↦ by
                have := hN₁ s (le_trans hnk (Finset.mem_Ico.mp hs).1)
                simpa [Real.dist_eq] using this.le).trans (by
                  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
                  rw [show n - (n - k) = k by omega])
          rw [abs_mul]; calc
            |a k| * |∑ s ∈ Finset.Ico (n - k) n, b s| ≤ |a k| * ((k : ℝ) * δ) :=
              mul_le_mul_of_nonneg_left hbin (abs_nonneg _)
            _ = (k : ℝ) * |a k| * δ := by ring
      _ = (∑ k ∈ Finset.Ico 1 (n - N₁ + 1), (k : ℝ) * |a k|) * δ :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (∑' k : ℕ, (k : ℝ) * |a k|) * δ := mul_le_mul_of_nonneg_right
          (ha.sum_le_tsum _ fun k _ ↦ mul_nonneg (Nat.cast_nonneg k) (abs_nonneg _)) hδ.le
  have h2 : |∑ k ∈ Finset.Ico (n - N₁ + 1) (n + 1), a k * ∑ s ∈ Finset.Ico (n - k) n, b s| ≤
      (∑' m : ℕ, ((m + N₂ : ℕ) : ℝ) * |a (m + N₂)|) * M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ k ∈ Finset.Ico (n - N₁ + 1) (n + 1), |a k * ∑ s ∈ Finset.Ico (n - k) n, b s|
        ≤ ∑ k ∈ Finset.Ico (n - N₁ + 1) (n + 1), (k : ℝ) * |a k| * M := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2
          have hbin : |∑ s ∈ Finset.Ico (n - k) n, b s| ≤ (k : ℝ) * M :=
            (Finset.abs_sum_le_sum_abs _ _).trans <|
              (Finset.sum_le_sum fun s _ ↦ hMb s).trans (by
                simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
                rw [show n - (n - k) = k by omega])
          rw [abs_mul]; calc
            |a k| * |∑ s ∈ Finset.Ico (n - k) n, b s| ≤ |a k| * ((k : ℝ) * M) :=
              mul_le_mul_of_nonneg_left hbin (abs_nonneg _)
            _ = (k : ℝ) * |a k| * M := by ring
      _ = (∑ k ∈ Finset.Ico (n - N₁ + 1) (n + 1), (k : ℝ) * |a k|) * M :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (∑' m : ℕ, ((m + N₂ : ℕ) : ℝ) * |a (m + N₂)|) * M :=
          mul_le_mul_of_nonneg_right
            (sum_Ico_nonneg_le_tsum_tail (fun k ↦ mul_nonneg (Nat.cast_nonneg k) (abs_nonneg _))
              ha (by omega : N₂ ≤ n - N₁ + 1)) hM.le
  have h1' : (∑' k : ℕ, (k : ℝ) * |a k|) * δ < S * δ := mul_lt_mul_of_pos_right hSlt hδ
  have h2' : (∑' m : ℕ, ((m + N₂ : ℕ) : ℝ) * |a (m + N₂)|) * M < (ε / (2 * M)) * M :=
    mul_lt_mul_of_pos_right ha_tail hM
  have hSδ : S * δ = ε / 2 := by dsimp [δ]; field_simp [hSpos.ne']
  have hMε : (ε / (2 * M)) * M = ε / 2 := by field_simp [hM.ne']
  exact (abs_add_le _ _).trans_lt (by linarith)

end DecayingSums

/-! ### Appendix C correction-term formulas and full-batch asymptotic limit -/

section CorrectionLimit

variable {d L : ℕ}

private theorem sum_fin_succ_eq_sum_Icc {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    ∑ k : Fin n, f k.succ.1 = ∑ k ∈ Finset.Icc 1 n, f k := by
  refine Finset.sum_bij (fun (k : Fin n) _ ↦ k.1 + 1)
    (fun k _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, k.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
    (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
  rcases Finset.mem_Icc.mp hm with ⟨hm1, hmn⟩
  refine ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, ?_⟩
  dsimp; omega

private theorem tendsto_finset_sum' {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ}
    {g : ι → ℝ} {F : Filter α} (hf : ∀ i ∈ s, Tendsto (f i) F (nhds (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) F (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Exact finite-`n` formula for `correctionTerm` in the momentum-variable form
(`momentum.tex:888-889`). -/
theorem correctionTerm_momFun {D M : Set (Fin d → ℝ)}
    (Φ : (Fin L → Fin d → ℝ) → (Fin d → ℝ))
    (g : Fin L → ℕ → (Fin d → ℝ) → (Fin d → ℝ)) (β : Fin L → ℝ) (b : Fin L → ℕ → ℝ)
    (hD : IsOpen D) (hM : IsOpen M) (hg : ∀ ℓ s, ContDiffOn ℝ 2 (g ℓ s) D)
    (hΦ : ContDiffOn ℝ 2 Φ (Set.pi Set.univ fun _ : Fin L ↦ M))
    (hm : ∀ (s : ℕ) (v : Fin (s + 1) → Fin d → ℝ),
      v ∈ historyDomain D s → ∀ ℓ, momVar g β b s v ℓ ∈ M)
    (h : ℝ) (n : ℕ) {θ : Fin d → ℝ} (hθ : θ ∈ D) (r : Fin d) :
    correctionTerm (momFun Φ g β b) h n θ r =
      h * ∑ ℓ : Fin L, ∑ p : Fin d,
        b ℓ (n + 1) *
          fderiv ℝ (fun z ↦ Φ z r) (momVar g β b n (constHistory n θ))
            (Pi.single ℓ (coordBasis p)) *
          ∑ k ∈ Finset.Icc 1 n, β ℓ ^ k *
            ∑ j : Fin d,
              coordPartial (fun x ↦ g ℓ (n - k) x p) θ j *
                ∑ s ∈ Finset.Ico (n - k) n,
                  Φ (momVar g β b s (constHistory s θ)) j := by
  rw [correctionTerm_apply]
  congr 1
  have hconst : constHistory n θ ∈ historyDomain D n :=
    (constHistory_mem_historyDomain_iff D n θ).mpr hθ
  let term (k : Fin n) (j : Fin d) (ℓ : Fin L) (p : Fin d) : ℝ :=
    b ℓ (n + 1) *
      fderiv ℝ (fun z ↦ Φ z r) (momVar g β b n (constHistory n θ))
        (Pi.single ℓ (coordBasis p)) *
      (β ℓ ^ k.succ.1 *
        (coordPartial (fun x ↦ g ℓ (n - k.succ.1) x p) θ j *
          ∑ s ∈ Finset.Ico (n - k.succ.1) n, Φ (momVar g β b s (constHistory s θ)) j))
  calc
    ∑ k : Fin n, ∑ j : Fin d,
        lagPartial (momFun Φ g β b n) (constHistory n θ) r k.succ j *
          ∑ s ∈ Finset.Ico (n - k.succ.1) n, momFun Φ g β b s (constHistory s θ) j
      = ∑ k : Fin n, ∑ j : Fin d, ∑ ℓ : Fin L, ∑ p : Fin d, term k j ℓ p := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [lagPartial_momFun Φ g β b hD hM hg hΦ hconst (hm n _ hconst) r k.succ j,
          constHistory_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [term, momFun_apply]; ring
    _ = ∑ k : Fin n, ∑ ℓ : Fin L, ∑ j : Fin d, ∑ p : Fin d, term k j ℓ p :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ ℓ : Fin L, ∑ k : Fin n, ∑ j : Fin d, ∑ p : Fin d, term k j ℓ p := Finset.sum_comm
    _ = ∑ ℓ : Fin L, ∑ p : Fin d, ∑ k : Fin n, ∑ j : Fin d, term k j ℓ p := by
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        calc
          ∑ k : Fin n, ∑ j : Fin d, ∑ p : Fin d, term k j ℓ p
            = ∑ k : Fin n, ∑ p : Fin d, ∑ j : Fin d, term k j ℓ p :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ p : Fin d, ∑ k : Fin n, ∑ j : Fin d, term k j ℓ p := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [term, ← Finset.mul_sum]
        congr 1
        exact sum_fin_succ_eq_sum_Icc n fun k ↦ β ℓ ^ k *
          ∑ j : Fin d, coordPartial (fun x ↦ g ℓ (n - k) x p) θ j *
            ∑ s ∈ Finset.Ico (n - k) n, Φ (momVar g β b s (constHistory s θ)) j

/-- Asymptotic full-batch momentum variable `ḡ_ℓ(θ) = b_ℓ (1 - β_ℓ)⁻¹ • g_ℓ(θ)`
(`momentum.tex:893`). -/
noncomputable def fullBatchMomLim (g₀ : Fin L → (Fin d → ℝ) → (Fin d → ℝ))
    (β bLim : Fin L → ℝ) (θ : Fin d → ℝ) (ℓ : Fin L) : Fin d → ℝ :=
  (bLim ℓ * (1 - β ℓ)⁻¹) • g₀ ℓ θ

/-- Definitional unfolding of `fullBatchMomLim`. -/
theorem fullBatchMomLim_def (g₀ : Fin L → (Fin d → ℝ) → (Fin d → ℝ))
    (β bLim : Fin L → ℝ) (θ : Fin d → ℝ) :
    fullBatchMomLim g₀ β bLim θ = fun ℓ ↦ (bLim ℓ * (1 - β ℓ)⁻¹) • g₀ ℓ θ := by
  ext ℓ r; rw [fullBatchMomLim]

/-- Evaluation of `fullBatchMomLim`. -/
@[simp, grind =]
theorem fullBatchMomLim_apply (g₀ : Fin L → (Fin d → ℝ) → (Fin d → ℝ))
    (β bLim : Fin L → ℝ) (θ : Fin d → ℝ) (ℓ : Fin L) :
    fullBatchMomLim g₀ β bLim θ ℓ = (bLim ℓ * (1 - β ℓ)⁻¹) • g₀ ℓ θ := by
  rw [fullBatchMomLim]

/-- Asymptotic full-batch correction term (`momentum.tex:899-900`). -/
noncomputable def fullBatchCorrectionLim
    (Φ : (Fin L → Fin d → ℝ) → (Fin d → ℝ))
    (g₀ : Fin L → (Fin d → ℝ) → (Fin d → ℝ))
    (β bLim : Fin L → ℝ) (h : ℝ) (θ : Fin d → ℝ) (r : Fin d) : ℝ :=
  h * ∑ ℓ : Fin L, ∑ p : Fin d,
    (bLim ℓ * β ℓ / (1 - β ℓ) ^ 2) *
      fderiv ℝ (fun z ↦ Φ z r) (fullBatchMomLim g₀ β bLim θ) (Pi.single ℓ (coordBasis p)) *
      ∑ j : Fin d,
        coordPartial (fun x ↦ g₀ ℓ x p) θ j * Φ (fullBatchMomLim g₀ β bLim θ) j

/-- Definitional unfolding of `fullBatchCorrectionLim`. -/
theorem fullBatchCorrectionLim_def
    (Φ : (Fin L → Fin d → ℝ) → (Fin d → ℝ))
    (g₀ : Fin L → (Fin d → ℝ) → (Fin d → ℝ))
    (β bLim : Fin L → ℝ) (h : ℝ) (θ : Fin d → ℝ) :
    fullBatchCorrectionLim Φ g₀ β bLim h θ = fun r ↦
      h * ∑ ℓ : Fin L, ∑ p : Fin d,
        (bLim ℓ * β ℓ / (1 - β ℓ) ^ 2) *
          fderiv ℝ (fun z ↦ Φ z r) (fullBatchMomLim g₀ β bLim θ) (Pi.single ℓ (coordBasis p)) *
          ∑ j : Fin d,
            coordPartial (fun x ↦ g₀ ℓ x p) θ j * Φ (fullBatchMomLim g₀ β bLim θ) j := by
  ext r; rw [fullBatchCorrectionLim]

/-- Evaluation of `fullBatchCorrectionLim`. -/
@[simp, grind =]
theorem fullBatchCorrectionLim_apply
    (Φ : (Fin L → Fin d → ℝ) → (Fin d → ℝ))
    (g₀ : Fin L → (Fin d → ℝ) → (Fin d → ℝ))
    (β bLim : Fin L → ℝ) (h : ℝ) (θ : Fin d → ℝ) (r : Fin d) :
    fullBatchCorrectionLim Φ g₀ β bLim h θ r =
      h * ∑ ℓ : Fin L, ∑ p : Fin d,
        (bLim ℓ * β ℓ / (1 - β ℓ) ^ 2) *
          fderiv ℝ (fun z ↦ Φ z r) (fullBatchMomLim g₀ β bLim θ) (Pi.single ℓ (coordBasis p)) *
          ∑ j : Fin d,
            coordPartial (fun x ↦ g₀ ℓ x p) θ j * Φ (fullBatchMomLim g₀ β bLim θ) j := by
  rw [fullBatchCorrectionLim]

/-- In the full-batch case (`g_ℓ^{(n)} ≡ g₀ ℓ`) with `b_ℓ^{(n+1)} → b_ℓ`, the momentum
variables converge to `fullBatchMomLim` (`momentum.tex:893`). -/
theorem fullBatch_momVar_tendsto
    (g₀ : Fin L → (Fin d → ℝ) → (Fin d → ℝ)) (β bLim : Fin L → ℝ) (b : Fin L → ℕ → ℝ)
    (hβ : ∀ ℓ, 0 ≤ β ℓ ∧ β ℓ < 1)
    (hbLim : ∀ ℓ, Tendsto (fun n ↦ b ℓ (n + 1)) atTop (nhds (bLim ℓ)))
    (θ : Fin d → ℝ) :
    Tendsto (fun n ↦ momVar (fun ℓ _ ↦ g₀ ℓ) β b n (constHistory n θ))
      atTop (nhds (fullBatchMomLim g₀ β bLim θ)) := by
  rw [tendsto_pi_nhds]
  intro ℓ
  have heq : (fun n ↦ momVar (fun ℓ' _ ↦ g₀ ℓ') β b n (constHistory n θ) ℓ) =
      fun n ↦ (b ℓ (n + 1) * ∑ k ∈ Finset.range (n + 1), β ℓ ^ k) • g₀ ℓ θ := by
    ext n r
    simp only [momVar_apply, constHistory_apply]
    rw [← Finset.sum_smul, Fin.sum_univ_eq_sum_range, smul_smul]
  rw [heq, fullBatchMomLim_apply]
  have hgeom : Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), β ℓ ^ k)
      atTop (nhds (1 - β ℓ)⁻¹) :=
    ((hasSum_geometric_of_lt_one (hβ ℓ).1 (hβ ℓ).2).tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1))
  exact ((hbLim ℓ).mul hgeom).smul tendsto_const_nhds

/-- Full-batch correction-term limit (`momentum.tex:899-900`): when `g_ℓ^{(n)} ≡ g₀ ℓ` and
`b_ℓ^{(n+1)} → b_ℓ` with `fullBatchMomLim θ ℓ ∈ M`, `correctionTerm (momFun ...) h n θ r`
converges to `fullBatchCorrectionLim`. -/
theorem fullBatch_correctionTerm_tendsto {D M : Set (Fin d → ℝ)}
    (Φ : (Fin L → Fin d → ℝ) → (Fin d → ℝ))
    (g₀ : Fin L → (Fin d → ℝ) → (Fin d → ℝ))
    (β bLim : Fin L → ℝ) (b : Fin L → ℕ → ℝ)
    (hForm : HasMomentumVarForm D M Φ (fun ℓ _ ↦ g₀ ℓ) β b)
    (hbLim : ∀ ℓ, Tendsto (fun n ↦ b ℓ (n + 1)) atTop (nhds (bLim ℓ)))
    (h : ℝ) {θ : Fin d → ℝ} (hθ : θ ∈ D)
    (hmLim : ∀ ℓ, fullBatchMomLim g₀ β bLim θ ℓ ∈ M) (r : Fin d) :
    Tendsto (fun n ↦ correctionTerm (momFun Φ (fun ℓ _ ↦ g₀ ℓ) β b) h n θ r)
      atTop (nhds (fullBatchCorrectionLim Φ g₀ β bLim h θ r)) := by
  have hD := hForm.1; have hM := hForm.2.2.1; have hg := hForm.2.2.2.2.1
  have hβ := hForm.2.2.2.2.2.1; have hm := hForm.2.2.2.2.2.2.1
  have hΦ := hForm.2.2.2.2.2.2.2.1
  let m : ℕ → Fin L → Fin d → ℝ := fun s ↦ momVar (fun ℓ _ ↦ g₀ ℓ) β b s (constHistory s θ)
  let mLim : Fin L → Fin d → ℝ := fullBatchMomLim g₀ β bLim θ
  have hm_tendsto : Tendsto m atTop (nhds mLim) := fullBatch_momVar_tendsto g₀ β bLim b hβ hbLim θ
  have hMpi : IsOpen (Set.pi Set.univ fun _ : Fin L ↦ M) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ hM
  have hmLimU : mLim ∈ Set.pi Set.univ fun _ : Fin L ↦ M := fun ℓ _ ↦ hmLim ℓ
  have hΦ_cont : ContinuousAt Φ mLim := (hΦ.contDiffAt (hMpi.mem_nhds hmLimU)).continuousAt
  have hΦr_at : ContDiffAt ℝ 2 (fun z ↦ Φ z r) mLim :=
    contDiffAt_component_of_contDiffOn hMpi hΦ hmLimU r
  have hDΦ_cont : ContinuousAt (fderiv ℝ (fun z ↦ Φ z r)) mLim :=
    (hΦr_at.fderiv_right (m := 1) (by norm_num)).continuousAt
  have heq : (fun n ↦ correctionTerm (momFun Φ (fun ℓ _ ↦ g₀ ℓ) β b) h n θ r) =
      fun n ↦ h * ∑ ℓ : Fin L, ∑ p : Fin d,
        b ℓ (n + 1) *
          fderiv ℝ (fun z ↦ Φ z r) (m n) (Pi.single ℓ (coordBasis p)) *
          ∑ j : Fin d, coordPartial (fun x ↦ g₀ ℓ x p) θ j *
            ((∑ k ∈ Finset.Icc 1 n, (k : ℝ) * β ℓ ^ k) * Φ mLim j +
              ∑ k ∈ Finset.Icc 1 n, β ℓ ^ k *
                ∑ s ∈ Finset.Ico (n - k) n, (Φ (m s) j - Φ mLim j)) := by
    ext n
    rw [correctionTerm_momFun Φ (fun ℓ _ ↦ g₀ ℓ) β b hD hM hg hΦ hm h n hθ r]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    calc
      ∑ k ∈ Finset.Icc 1 n, β ℓ ^ k *
          ∑ j : Fin d, coordPartial (fun x ↦ g₀ ℓ x p) θ j *
            ∑ s ∈ Finset.Ico (n - k) n, Φ (m s) j
        = ∑ k ∈ Finset.Icc 1 n, ∑ j : Fin d,
            coordPartial (fun x ↦ g₀ ℓ x p) θ j *
              (β ℓ ^ k * ∑ s ∈ Finset.Ico (n - k) n, Φ (m s) j) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : Fin d, coordPartial (fun x ↦ g₀ ℓ x p) θ j *
            ∑ k ∈ Finset.Icc 1 n, β ℓ ^ k * ∑ s ∈ Finset.Ico (n - k) n, Φ (m s) j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 1
          have hsplit : ∀ k ∈ Finset.Icc 1 n,
              β ℓ ^ k * ∑ s ∈ Finset.Ico (n - k) n, Φ (m s) j =
                (k : ℝ) * β ℓ ^ k * Φ mLim j +
                  β ℓ ^ k * ∑ s ∈ Finset.Ico (n - k) n, (Φ (m s) j - Φ mLim j) := by
            intro k hk
            have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
            have hconst : ∑ _s ∈ Finset.Ico (n - k) n, Φ mLim j = (k : ℝ) * Φ mLim j := by
              simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
              rw [show n - (n - k) = k by omega]
            have hsub : ∑ s ∈ Finset.Ico (n - k) n, Φ (m s) j =
                (k : ℝ) * Φ mLim j + ∑ s ∈ Finset.Ico (n - k) n, (Φ (m s) j - Φ mLim j) := by
              rw [← hconst, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun s _ ↦ by ring
            rw [hsub]; ring
          rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_mul]
  rw [heq, fullBatchCorrectionLim_apply]
  refine tendsto_const_nhds.mul
    (tendsto_finset_sum' _ fun ℓ _ ↦ tendsto_finset_sum' _ fun p _ ↦ ?_)
  have hnorm : ‖β ℓ‖ < 1 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (hβ ℓ).1] using (hβ ℓ).2
  have hgeom_k : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * β ℓ ^ k)
      atTop (nhds (β ℓ / (1 - β ℓ) ^ 2)) := by
    have hshift : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * β ℓ ^ k =
        ∑ k ∈ Finset.range (n + 1), (k : ℝ) * β ℓ ^ k := fun n ↦ by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
      simp only [Nat.cast_zero, zero_mul, zero_add]
      rfl
    simp_rw [hshift]
    exact ((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1))
  have ha_summable : Summable fun k : ℕ ↦ (k : ℝ) * |β ℓ ^ k| := by
    simpa [abs_of_nonneg (pow_nonneg (hβ ℓ).1 _)] using
      summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  let ev : ((Fin L → Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (Pi.single ℓ (coordBasis p))
  have hDΦ : Tendsto (fun n ↦ fderiv ℝ (fun z ↦ Φ z r) (m n) (Pi.single ℓ (coordBasis p)))
      atTop (nhds (fderiv ℝ (fun z ↦ Φ z r) mLim (Pi.single ℓ (coordBasis p)))) :=
    (ev.continuous.continuousAt.comp hDΦ_cont).tendsto.comp hm_tendsto
  have hinner_sum : Tendsto (fun n : ℕ ↦ ∑ j : Fin d, coordPartial (fun x ↦ g₀ ℓ x p) θ j *
      ((∑ k ∈ Finset.Icc 1 n, (k : ℝ) * β ℓ ^ k) * Φ mLim j +
        ∑ k ∈ Finset.Icc 1 n, β ℓ ^ k * ∑ s ∈ Finset.Ico (n - k) n, (Φ (m s) j - Φ mLim j)))
      atTop (nhds (∑ j : Fin d, coordPartial (fun x ↦ g₀ ℓ x p) θ j *
        ((β ℓ / (1 - β ℓ) ^ 2) * Φ mLim j + 0))) := by
    refine tendsto_finset_sum' _ fun j _ ↦ tendsto_const_nhds.mul ?_
    have hΦj : Tendsto (fun s : ℕ ↦ Φ (m s) j - Φ mLim j) atTop (nhds 0) := by
      have hc : Tendsto (fun s : ℕ ↦ Φ (m s) j) atTop (nhds (Φ mLim j)) :=
        ((continuous_apply j).continuousAt.comp hΦ_cont).tendsto.comp hm_tendsto
      simpa using hc.sub (tendsto_const_nhds (x := Φ mLim j))
    exact (hgeom_k.mul tendsto_const_nhds).add
      (tendsto_sum_sum_sub_zero_of_tendsto ha_summable hΦj)
  have hprod := ((hbLim ℓ).mul hDΦ).mul hinner_sum
  convert hprod using 2
  simp only [add_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

end CorrectionLimit

end Papers.arxiv_2502_02132
