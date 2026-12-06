module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oğuz Alp Ağırbaş, Anıl Ata, Eren Demirci,
   Ilmar Gahramanov, Tuğba Hırlı, R. Semih Kanber, Ahmet Berk Kavruk, Mustafa Mullahasanoğlu,
   Zehra Özcan, Cansu Özdemir, Irmak Özgüç, Sinan Ulaş Öztürk, Uveys Turhan, Ali Mert T. Yetkin,
   Yunus Emre Yıldırım, Reyhan Yumuşak, "Ising 100: review of solutions", arXiv:2504.09661 (v1),
   https://arxiv.org/abs/2504.09661. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2504_09661.KaufmanSpinor
public import Papers.arxiv_2504_09661.LatticeIsing

import Papers.arxiv_2504_09661.OnsagerIdentities
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Vergeles's Dirac-Algebra Solution of the 2D Ising Model: Finite Lattice & Spinor Conjugation

Formalization of Subsections 8.1–8.2.3 (`chapter:7`, lines 5769–6076) of "Ising 100: review of
solutions" (`arXiv:2504.09661v1`) on `QuantumInformation.QubitSpace k` (continued in
`DiracAlgebraLimit.lean` for Subsections 8.2.4 and 8.3–8.4):

1. **Open-boundary 2D Ising model & closed-loop expansion** (Subsection 8.1): energy, partition
   function, hyperbolic bond identity, and exact high-temperature expansion
   $Z = (\cosh^2\theta)^{mn} 2^{(m+1)(n+1)} \sum_{E \text{ closed}} \tanh^{|E|}\theta$.
2. **Clifford–Dirac traces & Wick contractions** (Subsection 8.2.1): identity trace
   (`trace_one_qubitSpace`), odd-product and odd-multiplicity vanishing, 2-point trace, and
   4-point Wick trace.
3. **Vergeles parameters, loop factorization & exact finite-lattice trace theorem** (8.2.2):
   $\lambda, \mu, \psi$, unitarity, unit-plaquette and Fig. `fig:diag3` 6-bond loop identities,
   general sign-free closed-loop identity, and
   $Z = 2^{MN/2}(\cosh 2\theta)^{(M-1)(N-1)}\mathrm{Tr}\,\mathscr{U}$.
4. **Rotation operators & spinor conjugation** (8.2.3): orthogonality and reciprocal eigenvalue
   pairing for $e^A$ ($A^{\mathsf{T}} = -A$), infinitesimal commutator, and finite conjugation
   $e^{\theta\mathcal{A}}\gamma_z e^{-\theta\mathcal{A}} = \sum_x (e^{\theta A})_{xz}\gamma_x$.

## Formalization notes
- Eq. (5815) omits $\sum_{\{\sigma\}}$ and prints $(\cosh^2\theta)^{(M-1)(N-1)/2}$ instead of
  $(\cosh^2\theta)^{(M-1)(N-1)}$ (corrected by eq. 5848).
-/

public section

namespace Papers.arxiv_2504_09661

open Complex Real ProbabilityTheory QuantumInformation
open scoped InnerProductSpace Matrix

private lemma gamma_mul_cancel_left {k : ℕ} (a : Fin (2 * k))
    (X : QubitSpace k →ₗ[ℂ] QubitSpace k) : kaufmanGamma k a * (kaufmanGamma k a * X) = X := by
  rw [← mul_assoc, kaufmanGamma_mul_self, one_mul]

/-- Exponential of a sum of commuting bounded operators on `QubitSpace k`. -/
theorem clm_exp_add_of_commute {k : ℕ} {X Y : QubitSpace k →L[ℂ] QubitSpace k}
    (h : Commute X Y) : NormedSpace.exp (X + Y) = NormedSpace.exp X * NormedSpace.exp Y :=
  NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) h
    ((NormedSpace.expSeries_radius_eq_top ℂ (QubitSpace k →L[ℂ] QubitSpace k)).symm ▸
      edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℂ (QubitSpace k →L[ℂ] QubitSpace k)).symm ▸
      edist_lt_top _ _)

private lemma clm_mul_smul {k : ℕ} (c : ℂ) (X Y : QubitSpace k →L[ℂ] QubitSpace k) :
    X * (c • Y) = c • (X * Y) := ContinuousLinearMap.ext fun ψ ↦ map_smul X c (Y ψ)

private lemma clm_smul_mul {k : ℕ} (c : ℂ) (X Y : QubitSpace k →L[ℂ] QubitSpace k) :
    (c • X) * Y = c • (X * Y) := ContinuousLinearMap.ext fun _ ↦ rfl

private lemma hasDerivAt_exp_ofReal_smul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] (X : 𝔸) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • X))
      (X * NormedSpace.exp ((t : ℂ) • X)) t :=
  (((hasDerivAt_exp_smul_const' X (t : ℂ)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
    t (Complex.ofRealCLM.hasDerivAt (x := t))).congr_deriv (one_smul ℂ _)

/-! ### 1. Open-Boundary 2D Ising Model & Closed-Loop Expansion (Subsection 8.1) -/

/-- Open-boundary 2D Ising energy on `(m + 1) × (n + 1)` (eq. 5785 of `arXiv:2504.09661v1`). -/
def openLatticeEnergy (m n : ℕ) (J : ℝ) (σ : Fin (m + 1) × Fin (n + 1) → Bool) : ℝ :=
  -J * ∑ i : Fin m, ∑ j : Fin n,
    isingSpin (σ (i.castSucc, j.castSucc)) *
      (isingSpin (σ (i.succ, j.castSucc)) + isingSpin (σ (i.castSucc, j.succ)))

/-- Definitional formula for `openLatticeEnergy`. -/
theorem openLatticeEnergy_def (m n : ℕ) (J : ℝ) (σ : Fin (m + 1) × Fin (n + 1) → Bool) :
    openLatticeEnergy m n J σ = -J * ∑ i : Fin m, ∑ j : Fin n,
      isingSpin (σ (i.castSucc, j.castSucc)) *
        (isingSpin (σ (i.succ, j.castSucc)) + isingSpin (σ (i.castSucc, j.succ))) := by rfl

/-- Partition function of the open-boundary `(m + 1) × (n + 1)` 2D Ising model at coupling
$\theta = J/T$ (eq. 5793 of `arXiv:2504.09661v1`). -/
noncomputable def openLatticePartition (m n : ℕ) (θ : ℝ) : ℝ :=
  ∑ σ : Fin (m + 1) × Fin (n + 1) → Bool,
    Real.exp (θ * ∑ i : Fin m, ∑ j : Fin n,
      isingSpin (σ (i.castSucc, j.castSucc)) *
        (isingSpin (σ (i.succ, j.castSucc)) + isingSpin (σ (i.castSucc, j.succ))))

/-- Definitional formula for `openLatticePartition`. -/
theorem openLatticePartition_def (m n : ℕ) (θ : ℝ) :
    openLatticePartition m n θ = ∑ σ : Fin (m + 1) × Fin (n + 1) → Bool,
      Real.exp (θ * ∑ i : Fin m, ∑ j : Fin n,
        isingSpin (σ (i.castSucc, j.castSucc)) *
          (isingSpin (σ (i.succ, j.castSucc)) + isingSpin (σ (i.castSucc, j.succ)))) := by rfl

/-- Hyperbolic bond identity $\exp(\theta \sigma_1 \sigma_2) = \cosh\theta +
\sigma_1 \sigma_2 \sinh\theta$ (eq. 5810 of `arXiv:2504.09661v1`). -/
theorem exp_mul_isingSpin_mul_eq_cosh_add_sinh (θ : ℝ) (a b : Bool) :
    Real.exp (θ * (isingSpin a * isingSpin b)) =
      Real.cosh θ + (isingSpin a * isingSpin b) * Real.sinh θ := by
  rw [exp_mul_isingSpin_mul, Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh θ ≠ 0 := (Real.cosh_pos θ).ne'; field_simp [hc]

/-- Factored form of the open-boundary 2D Ising partition function (correcting the exponent typo
`(M-1)(N-1)/2` and missing spin sum in eq. 5815 of `arXiv:2504.09661v1`). -/
theorem openLatticePartition_eq_cosh_sq_prod (m n : ℕ) (θ : ℝ) :
    openLatticePartition m n θ =
      (Real.cosh θ ^ 2) ^ (m * n) * ∑ σ : Fin (m + 1) × Fin (n + 1) → Bool,
        ∏ i : Fin m, ∏ j : Fin n,
          ((1 + isingSpin (σ (i.castSucc, j.castSucc)) *
              isingSpin (σ (i.succ, j.castSucc)) * Real.tanh θ) *
            (1 + isingSpin (σ (i.castSucc, j.castSucc)) *
              isingSpin (σ (i.castSucc, j.succ)) * Real.tanh θ)) := by
  rw [openLatticePartition_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.mul_sum]; simp_rw [Finset.mul_sum, Real.exp_sum]
  have hterm : ∀ (i : Fin m) (j : Fin n),
      Real.exp (θ * (isingSpin (σ (i.castSucc, j.castSucc)) *
        (isingSpin (σ (i.succ, j.castSucc)) + isingSpin (σ (i.castSucc, j.succ))))) =
      Real.cosh θ ^ 2 *
        ((1 + isingSpin (σ (i.castSucc, j.castSucc)) *
            isingSpin (σ (i.succ, j.castSucc)) * Real.tanh θ) *
          (1 + isingSpin (σ (i.castSucc, j.castSucc)) *
            isingSpin (σ (i.castSucc, j.succ)) * Real.tanh θ)) := fun i j ↦ by
    rw [show θ * (isingSpin (σ (i.castSucc, j.castSucc)) *
          (isingSpin (σ (i.succ, j.castSucc)) + isingSpin (σ (i.castSucc, j.succ)))) =
        θ * (isingSpin (σ (i.castSucc, j.castSucc)) * isingSpin (σ (i.succ, j.castSucc))) +
        θ * (isingSpin (σ (i.castSucc, j.castSucc)) * isingSpin (σ (i.castSucc, j.succ))) by ring,
      Real.exp_add, exp_mul_isingSpin_mul, exp_mul_isingSpin_mul]; ring
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← pow_mul, mul_comm n m]

/-- Bond set of the open-boundary `(m + 1) × (n + 1)` grid: `inl` vertical, `inr` horizontal. -/
abbrev OpenLatticeEdge (m n : ℕ) : Type := (Fin m × Fin n) ⊕ (Fin m × Fin n)

/-- Ordered pair of lattice vertices incident to a bond of `OpenLatticeEdge m n`. -/
def openEdgeEndpoints {m n : ℕ} :
    OpenLatticeEdge m n → (Fin (m + 1) × Fin (n + 1)) × (Fin (m + 1) × Fin (n + 1))
  | Sum.inl (i, j) => ((i.castSucc, j.castSucc), (i.castSucc, j.succ))
  | Sum.inr (i, j) => ((i.castSucc, j.castSucc), (i.succ, j.castSucc))

/-- Row index of a bond in `OpenLatticeEdge m n`. -/
def openEdgeRow {m n : ℕ} : OpenLatticeEdge m n → Fin n
  | Sum.inl (_, j) => j
  | Sum.inr (_, j) => j

/-- Degree of vertex `v` in an open-lattice bond subset `E`. -/
def openVertexDeg {m n : ℕ} (E : Finset (OpenLatticeEdge m n))
    (v : Fin (m + 1) × Fin (n + 1)) : ℕ :=
  (E.filter fun e ↦ (openEdgeEndpoints e).1 = v).card +
  (E.filter fun e ↦ (openEdgeEndpoints e).2 = v).card

/-- Closed-loop predicate on the open-boundary `(m + 1) × (n + 1)` grid. -/
@[expose] def IsOpenClosedLoop {m n : ℕ} (E : Finset (OpenLatticeEdge m n)) : Prop :=
  ∀ v : Fin (m + 1) × Fin (n + 1), Even (openVertexDeg E v)

/-- Decidability of `IsOpenClosedLoop`. -/
instance instDecidableIsOpenClosedLoop {m n : ℕ} (E : Finset (OpenLatticeEdge m n)) :
    Decidable (IsOpenClosedLoop E) := by unfold IsOpenClosedLoop; infer_instance

private lemma openVertexDeg_eq_card_incident {m n : ℕ} (E : Finset (OpenLatticeEdge m n))
    (v : Fin (m + 1) × Fin (n + 1)) :
    openVertexDeg E v =
      (E.filter fun e ↦ (openEdgeEndpoints e).1 = v ∨ (openEdgeEndpoints e).2 = v).card := by
  unfold openVertexDeg; rw [← Finset.card_union_of_disjoint]
  · congr 1; ext e; simp [and_or_left]
  · rw [Finset.disjoint_left]; intro e h1 h2
    have hne : (openEdgeEndpoints e).1 ≠ (openEdgeEndpoints e).2 := by
      cases e with
      | inl _ => intro h; simpa [openEdgeEndpoints] using congrArg (fun x ↦ x.2.val) h
      | inr _ => intro h; simpa [openEdgeEndpoints] using congrArg (fun x ↦ x.1.val) h
    exact hne ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)

private lemma sum_prod_isingSpin_pow_open {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℕ) :
    (∑ σ : V → Bool, ∏ v : V, isingSpin (σ v) ^ d v) =
      if ∀ v : V, Even (d v) then (2 : ℝ) ^ Fintype.card V else 0 := by
  classical
  rw [← Fintype.prod_sum (fun (v : V) (b : Bool) ↦ isingSpin b ^ d v)]
  have hfac : ∀ v : V, ∑ b : Bool, isingSpin b ^ d v = if Even (d v) then 2 else 0 := fun v ↦ by
    rw [Fintype.sum_bool]; simp only [isingSpin_true, isingSpin_false, one_pow]
    by_cases he : Even (d v)
    · rw [he.neg_one_pow]; norm_num [he]
    · rw [(Nat.not_even_iff_odd.mp he).neg_one_pow]; norm_num [he]
  simp_rw [hfac]; by_cases hall : ∀ v : V, Even (d v)
  · simp [hall, Finset.prod_const]
  · simp only [hall, ↓reduceIte]; push Not at hall
    obtain ⟨v₀, hv₀⟩ := hall; exact Finset.prod_eq_zero (Finset.mem_univ v₀) (by simp [hv₀])

private lemma prod_openEdge_spins {m n : ℕ} (E : Finset (OpenLatticeEdge m n))
    (σ : Fin (m + 1) × Fin (n + 1) → Bool) :
    (∏ e ∈ E, isingSpin (σ (openEdgeEndpoints e).1) * isingSpin (σ (openEdgeEndpoints e).2)) =
      ∏ v : Fin (m + 1) × Fin (n + 1), isingSpin (σ v) ^ openVertexDeg E v := by
  have hfib : ∀ g : OpenLatticeEdge m n → Fin (m + 1) × Fin (n + 1),
      (∏ e ∈ E, isingSpin (σ (g e))) =
        ∏ v : Fin (m + 1) × Fin (n + 1), isingSpin (σ v) ^ (E.filter fun e ↦ g e = v).card := by
    intro g
    rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.univ) (g := g)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun v _ ↦ by
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2]
  rw [Finset.prod_mul_distrib, hfib (fun e ↦ (openEdgeEndpoints e).1),
    hfib (fun e ↦ (openEdgeEndpoints e).2), ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ ↦ by rw [← pow_add, openVertexDeg]

/-- Exact high-temperature closed-loop expansion of the open-boundary 2D Ising partition function
(eq. 5848 of `arXiv:2504.09661v1`):
$$Z = (\cosh^2\theta)^{mn} \, 2^{(m+1)(n+1)} \sum_{E \text{ closed}} (\tanh\theta)^{|E|}.$$ -/
theorem openLatticePartition_highTemp_expansion (m n : ℕ) (θ : ℝ) :
    openLatticePartition m n θ =
      (Real.cosh θ ^ 2) ^ (m * n) * (2 : ℝ) ^ ((m + 1) * (n + 1)) *
        ∑ E : Finset (OpenLatticeEdge m n),
          if IsOpenClosedLoop E then Real.tanh θ ^ E.card else 0 := by
  classical
  rw [openLatticePartition_eq_cosh_sq_prod]
  have hprod_eq : ∀ σ : Fin (m + 1) × Fin (n + 1) → Bool,
      (∏ i : Fin m, ∏ j : Fin n,
        ((1 + isingSpin (σ (i.castSucc, j.castSucc)) *
            isingSpin (σ (i.succ, j.castSucc)) * Real.tanh θ) *
          (1 + isingSpin (σ (i.castSucc, j.castSucc)) *
            isingSpin (σ (i.castSucc, j.succ)) * Real.tanh θ))) =
      ∑ E : Finset (OpenLatticeEdge m n), Real.tanh θ ^ E.card *
        ∏ v : Fin (m + 1) × Fin (n + 1), isingSpin (σ v) ^ openVertexDeg E v := fun σ ↦ by
    trans (∏ e : OpenLatticeEdge m n, (1 + Real.tanh θ *
        (isingSpin (σ (openEdgeEndpoints e).1) * isingSpin (σ (openEdgeEndpoints e).2))))
    · rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type, mul_comm,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by simp only [openEdgeEndpoints]; ring
    · rw [Finset.prod_one_add]
      exact Finset.sum_congr rfl fun E _ ↦ by
        rw [Finset.prod_mul_distrib, Finset.prod_const, prod_openEdge_spins]
  simp_rw [hprod_eq]; rw [Finset.sum_comm]
  have hinner : ∀ E : Finset (OpenLatticeEdge m n),
      (∑ σ : Fin (m + 1) × Fin (n + 1) → Bool, Real.tanh θ ^ E.card *
        ∏ v : Fin (m + 1) × Fin (n + 1), isingSpin (σ v) ^ openVertexDeg E v) =
      (2 : ℝ) ^ ((m + 1) * (n + 1)) *
        if IsOpenClosedLoop E then Real.tanh θ ^ E.card else 0 := fun E ↦ by
    rw [← Finset.mul_sum, sum_prod_isingSpin_pow_open, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    change _ = (2 : ℝ) ^ ((m + 1) * (n + 1)) *
      if ∀ v, Even (openVertexDeg E v) then Real.tanh θ ^ E.card else 0
    split_ifs <;> ring
  simp_rw [hinner, ← Finset.mul_sum]; ring

/-! ### 2. Clifford–Dirac Trace Identities & Wick Contractions (Subsection 8.2.1) -/

/-- The trace of the identity operator on `QubitSpace k` equals $2^k$. -/
theorem trace_one_qubitSpace (k : ℕ) :
    LinearMap.trace ℂ (QubitSpace k) (1 : QubitSpace k →ₗ[ℂ] QubitSpace k) = (2 : ℂ) ^ k := by
  rw [trace_qubitSpace_eq_sum_ket]; simp [ket_apply]

private lemma list_prod_gamma_rev_mul (k : ℕ) (l : List (Fin (2 * k))) :
    (l.map (kaufmanGamma k)).prod * (l.reverse.map (kaufmanGamma k)).prod = 1 := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append, List.prod_append,
      List.map_nil, List.prod_nil, mul_one]
    calc _ = kaufmanGamma k a *
              ((tl.map (kaufmanGamma k)).prod * (tl.reverse.map (kaufmanGamma k)).prod) *
              kaufmanGamma k a := by simp [mul_assoc]
      _ = 1 := by rw [ih, mul_one, kaufmanGamma_mul_self]

private lemma list_prod_gamma_comm_single (k : ℕ) (x : Fin (2 * k)) (l : List (Fin (2 * k))) :
    (l.map (kaufmanGamma k)).prod * kaufmanGamma k x =
      ((-1 : ℂ) ^ (l.length - l.count x)) • (kaufmanGamma k x * (l.map (kaufmanGamma k)).prod) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, List.count_cons, mul_assoc]
    rw [ih, mul_smul_comm]
    by_cases hax : a = x
    · subst hax; simp [Nat.add_sub_add_right]
    · have hle : tl.count x ≤ tl.length := List.count_le_length
      simp only [beq_false_of_ne hax, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
        show tl.length + 1 - tl.count x = (tl.length - tl.count x) + 1 by omega,
        pow_succ, mul_neg, mul_one, neg_smul]
      rw [← mul_assoc, kaufmanGamma_mul_of_ne hax, neg_mul, mul_assoc, smul_neg]

/-- The trace of any product of an odd number of Clifford–Dirac generators vanishes
(Subsection 8.2.1, L5877 of `arXiv:2504.09661v1`). -/
theorem trace_prod_odd_gamma_eq_zero (k : ℕ) (l : List (Fin (2 * k))) (hl : Odd l.length) :
    LinearMap.trace ℂ (QubitSpace k) (l.map (kaufmanGamma k)).prod = 0 := by
  let G := ((List.finRange (2 * k)).map (kaufmanGamma k)).prod
  let Ginv := ((List.finRange (2 * k)).reverse.map (kaufmanGamma k)).prod
  have hinv : G * Ginv = 1 := list_prod_gamma_rev_mul k (List.finRange (2 * k))
  have hinv' : Ginv * G = 1 := by
    simpa [G, Ginv] using list_prod_gamma_rev_mul k (List.finRange (2 * k)).reverse
  have hanti1 : ∀ x : Fin (2 * k), G * kaufmanGamma k x = -(kaufmanGamma k x * G) := fun x ↦ by
    have h := list_prod_gamma_comm_single k x (List.finRange (2 * k))
    have hcnt : (List.finRange (2 * k)).count x = 1 := by
      rw [(List.nodup_finRange (2 * k)).count]; simp
    have hodd : Odd (2 * k - 1) := ⟨k - 1, by have := x.isLt; omega⟩
    simpa [G, List.length_finRange, hcnt, hodd.neg_one_pow] using h
  have hmul : ∀ m : List (Fin (2 * k)), G * (m.map (kaufmanGamma k)).prod =
      ((-1 : ℂ) ^ m.length) • ((m.map (kaufmanGamma k)).prod * G) := fun m ↦ by
    induction m with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ, mul_neg, mul_one,
        neg_smul]
      rw [← mul_assoc, hanti1 a, neg_mul, mul_assoc, ih, mul_smul_comm, mul_assoc]
  let P := (l.map (kaufmanGamma k)).prod
  have hneg : G * P = -(P * G) := by simpa [P, hl.neg_one_pow] using hmul l
  have htr : LinearMap.trace ℂ (QubitSpace k) P = -LinearMap.trace ℂ (QubitSpace k) P := by
    calc LinearMap.trace ℂ (QubitSpace k) P
        = LinearMap.trace ℂ (QubitSpace k) (Ginv * (P * G)) := by
            rw [← LinearMap.trace_mul_comm ℂ (P * G) Ginv, mul_assoc, hinv, mul_one]
      _ = -LinearMap.trace ℂ (QubitSpace k) P := by
            rw [show P * G = -(G * P) by rw [hneg, neg_neg], mul_neg, map_neg,
              ← mul_assoc, hinv', one_mul]
  linear_combination (1 / 2 : ℂ) * htr

/-- If a product of an even number of Clifford–Dirac generators contains some generator $\gamma_x$
an odd number of times, its trace vanishes. -/
theorem trace_prod_gamma_eq_zero_of_odd_count (k : ℕ) (l : List (Fin (2 * k)))
    (x : Fin (2 * k)) (heven : Even l.length) (hodd : Odd (l.count x)) :
    LinearMap.trace ℂ (QubitSpace k) (l.map (kaufmanGamma k)).prod = 0 := by
  let P := (l.map (kaufmanGamma k)).prod
  have hodd_diff : Odd (l.length - l.count x) := by
    rcases heven with ⟨a, ha⟩; rcases hodd with ⟨b, hb⟩
    have := List.count_le_length (a := x) (l := l); exact ⟨a - b - 1, by omega⟩
  have hanti : P * kaufmanGamma k x = -(kaufmanGamma k x * P) := by
    simpa [P, hodd_diff.neg_one_pow] using list_prod_gamma_comm_single k x l
  have htr : LinearMap.trace ℂ (QubitSpace k) P = -LinearMap.trace ℂ (QubitSpace k) P := by
    calc LinearMap.trace ℂ (QubitSpace k) P
        = -LinearMap.trace ℂ (QubitSpace k) ((kaufmanGamma k x * P) * kaufmanGamma k x) := by
            rw [← map_neg, ← neg_mul, ← hanti, mul_assoc, kaufmanGamma_mul_self, mul_one]
      _ = -LinearMap.trace ℂ (QubitSpace k) P := by
            rw [LinearMap.trace_mul_comm ℂ (kaufmanGamma k x * P), gamma_mul_cancel_left]
  linear_combination (1 / 2 : ℂ) * htr

/-- 2-point Clifford–Dirac trace identity $\mathrm{Tr}(\gamma_x \gamma_y) = 2^k \delta_{xy}$
(eq. 5885 of `arXiv:2504.09661v1`). -/
theorem trace_kaufmanGamma_mul (k : ℕ) (x y : Fin (2 * k)) :
    LinearMap.trace ℂ (QubitSpace k) (kaufmanGamma k x * kaufmanGamma k y) =
      if x = y then (2 : ℂ) ^ k else 0 := by
  have hsum : LinearMap.trace ℂ (QubitSpace k) (kaufmanGamma k x * kaufmanGamma k y) +
      LinearMap.trace ℂ (QubitSpace k) (kaufmanGamma k y * kaufmanGamma k x) =
      if x = y then 2 * (2 : ℂ) ^ k else 0 := by
    rw [← map_add, kaufmanGamma_anticomm]; split_ifs <;> simp
  rw [LinearMap.trace_mul_comm ℂ (kaufmanGamma k y) (kaufmanGamma k x)] at hsum
  split_ifs at hsum ⊢ <;> linear_combination (1 / 2 : ℂ) * hsum

/-- 4-point Wick trace identity (eq. 5908 of `arXiv:2504.09661v1`):
$$\mathrm{Tr}(\gamma_x \gamma_y \gamma_z \gamma_v) =
  2^k (\delta_{zv}\delta_{xy} - \delta_{yv}\delta_{xz} + \delta_{xv}\delta_{yz}).$$ -/
theorem trace_kaufmanGamma_mul_four (k : ℕ) (x y z v : Fin (2 * k)) :
    LinearMap.trace ℂ (QubitSpace k)
        (kaufmanGamma k x * kaufmanGamma k y * kaufmanGamma k z * kaufmanGamma k v) =
      (2 : ℂ) ^ k * ((if z = v then (1 : ℂ) else 0) * (if x = y then 1 else 0) -
        (if y = v then 1 else 0) * (if x = z then 1 else 0) +
        (if x = v then 1 else 0) * (if y = z then 1 else 0)) := by
  have hsw : ∀ a b : Fin (2 * k), kaufmanGamma k a * kaufmanGamma k b =
      (if a = b then (2 : ℂ) • 1 else 0) - kaufmanGamma k b * kaufmanGamma k a :=
    fun a b ↦ eq_sub_of_add_eq (kaufmanGamma_anticomm k a b)
  have h1 : kaufmanGamma k x * kaufmanGamma k y * kaufmanGamma k z * kaufmanGamma k v +
      kaufmanGamma k v * kaufmanGamma k x * kaufmanGamma k y * kaufmanGamma k z =
      (if z = v then (2 : ℂ) • (kaufmanGamma k x * kaufmanGamma k y) else 0) -
      (if y = v then (2 : ℂ) • (kaufmanGamma k x * kaufmanGamma k z) else 0) +
      (if x = v then (2 : ℂ) • (kaufmanGamma k y * kaufmanGamma k z) else 0) := by
    have ha : kaufmanGamma k x * kaufmanGamma k y * kaufmanGamma k z * kaufmanGamma k v =
        (if z = v then (2 : ℂ) • (kaufmanGamma k x * kaufmanGamma k y) else 0) -
        kaufmanGamma k x * kaufmanGamma k y * kaufmanGamma k v * kaufmanGamma k z := by
      rw [mul_assoc (kaufmanGamma k x * kaufmanGamma k y), hsw z v, mul_sub]
      split_ifs <;> simp [mul_assoc]
    have hb : kaufmanGamma k x * kaufmanGamma k y * kaufmanGamma k v * kaufmanGamma k z =
        (if y = v then (2 : ℂ) • (kaufmanGamma k x * kaufmanGamma k z) else 0) -
        kaufmanGamma k x * kaufmanGamma k v * kaufmanGamma k y * kaufmanGamma k z := by
      rw [mul_assoc (kaufmanGamma k x) (kaufmanGamma k y) (kaufmanGamma k v), hsw y v,
        mul_sub, sub_mul]; split_ifs <;> simp [mul_assoc]
    have hc : kaufmanGamma k x * kaufmanGamma k v * kaufmanGamma k y * kaufmanGamma k z =
        (if x = v then (2 : ℂ) • (kaufmanGamma k y * kaufmanGamma k z) else 0) -
        kaufmanGamma k v * kaufmanGamma k x * kaufmanGamma k y * kaufmanGamma k z := by
      rw [mul_assoc (kaufmanGamma k x * kaufmanGamma k v), hsw x v, sub_mul]
      split_ifs <;> simp [mul_assoc]
    rw [ha, hb, hc]; abel
  have hcyc : LinearMap.trace ℂ (QubitSpace k)
      (kaufmanGamma k v * kaufmanGamma k x * kaufmanGamma k y * kaufmanGamma k z) =
      LinearMap.trace ℂ (QubitSpace k)
      (kaufmanGamma k x * kaufmanGamma k y * kaufmanGamma k z * kaufmanGamma k v) := by
    rw [mul_assoc (kaufmanGamma k v), mul_assoc (kaufmanGamma k v),
      LinearMap.trace_mul_comm ℂ (kaufmanGamma k v)]
  have htr := congrArg (LinearMap.trace ℂ (QubitSpace k)) h1
  simp only [map_add, map_sub, hcyc, apply_ite (LinearMap.trace ℂ (QubitSpace k)), map_smul,
    map_zero, smul_eq_mul, trace_kaufmanGamma_mul] at htr
  have hrhs : (if z = v then (2 : ℂ) * (if x = y then (2 : ℂ) ^ k else 0) else 0) -
      (if y = v then 2 * (if x = z then (2 : ℂ) ^ k else 0) else 0) +
      (if x = v then 2 * (if y = z then (2 : ℂ) ^ k else 0) else 0) =
      2 * ((2 : ℂ) ^ k * ((if z = v then (1 : ℂ) else 0) * (if x = y then 1 else 0) -
        (if y = v then 1 else 0) * (if x = z then 1 else 0) +
        (if x = v then 1 else 0) * (if y = z then 1 else 0))) := by
    by_cases hzv : z = v <;> by_cases hxy : x = y <;> by_cases hyv : y = v <;>
      by_cases hxz : x = z <;> by_cases hxv : x = v <;> by_cases hyz : y = z <;>
      simp [hzv, hxy, hyv, hxz, hxv, hyz]
  linear_combination (1 / 2 : ℂ) * (htr.trans hrhs)

/-! ### 3. Vergeles Parameters, Loop Identities & Finite-Lattice Trace Formula (Subsection 8.2.2) -/

/-- Vergeles spinor cosine parameter $\lambda(\theta) = \cosh\theta / \sqrt{\cosh(2\theta)}$. -/
noncomputable def vergelesLambda (θ : ℝ) : ℝ :=
  Real.cosh θ / Real.sqrt (Real.cosh (2 * θ))

/-- Vergeles spinor sine parameter $\mu(\theta) = \sinh\theta / \sqrt{\cosh(2\theta)}$. -/
noncomputable def vergelesMu (θ : ℝ) : ℝ :=
  Real.sinh θ / Real.sqrt (Real.cosh (2 * θ))

/-- Vergeles rotation angle $\psi(\theta) = 2 \arcsin(\mu(\theta))$. -/
noncomputable def vergelesPsi (θ : ℝ) : ℝ :=
  2 * Real.arcsin (vergelesMu θ)

/-- Definitional formula for `vergelesLambda`. -/
theorem vergelesLambda_def (θ : ℝ) :
    vergelesLambda θ = Real.cosh θ / Real.sqrt (Real.cosh (2 * θ)) := by rfl

/-- Definitional formula for `vergelesMu`. -/
theorem vergelesMu_def (θ : ℝ) :
    vergelesMu θ = Real.sinh θ / Real.sqrt (Real.cosh (2 * θ)) := by rfl

/-- Definitional formula for `vergelesPsi`. -/
theorem vergelesPsi_def (θ : ℝ) : vergelesPsi θ = 2 * Real.arcsin (vergelesMu θ) := by rfl

/-- Positivity of $\lambda(\theta)$. -/
theorem vergelesLambda_pos (θ : ℝ) : 0 < vergelesLambda θ :=
  div_pos (Real.cosh_pos θ) (Real.sqrt_pos.mpr (Real.cosh_pos (2 * θ)))

/-- Unit-circle identity $\lambda(\theta)^2 + \mu(\theta)^2 = 1$. -/
theorem vergelesLambda_sq_add_vergelesMu_sq (θ : ℝ) :
    vergelesLambda θ ^ 2 + vergelesMu θ ^ 2 = 1 := by
  rw [vergelesLambda_def, vergelesMu_def, div_pow, div_pow, ← add_div,
    Real.sq_sqrt (Real.cosh_pos (2 * θ)).le, ← Real.cosh_two_mul,
    div_self (Real.cosh_pos (2 * θ)).ne']

/-- Ratio identity $\mu(\theta) / \lambda(\theta) = \tanh\theta$. -/
theorem vergelesMu_div_vergelesLambda (θ : ℝ) :
    vergelesMu θ / vergelesLambda θ = Real.tanh θ := by
  rw [vergelesMu_def, vergelesLambda_def, Real.tanh_eq_sinh_div_cosh]
  have hs : Real.sqrt (Real.cosh (2 * θ)) ≠ 0 := (Real.sqrt_pos.mpr (Real.cosh_pos (2 * θ))).ne'
  have hc : Real.cosh θ ≠ 0 := (Real.cosh_pos θ).ne'
  field_simp [hs, hc]

/-- Bound $|\mu(\theta)| < 1$. -/
theorem abs_vergelesMu_lt_one (θ : ℝ) : |vergelesMu θ| < 1 := by
  have hm2 : vergelesMu θ ^ 2 < 1 := by
    linarith [vergelesLambda_sq_add_vergelesMu_sq θ, sq_pos_of_pos (vergelesLambda_pos θ)]
  rw [← sq_abs] at hm2; nlinarith [abs_nonneg (vergelesMu θ)]

/-- Half-angle sine identity $\sin(\psi(\theta)/2) = \mu(\theta)$. -/
theorem sin_half_vergelesPsi (θ : ℝ) : Real.sin (vergelesPsi θ / 2) = vergelesMu θ := by
  rw [vergelesPsi_def, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hlt := abs_lt.mp (abs_vergelesMu_lt_one θ)
  exact Real.sin_arcsin hlt.1.le hlt.2.le

/-- Half-angle cosine identity $\cos(\psi(\theta)/2) = \lambda(\theta)$. -/
theorem cos_half_vergelesPsi (θ : ℝ) : Real.cos (vergelesPsi θ / 2) = vergelesLambda θ := by
  rw [vergelesPsi_def, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.cos_arcsin]
  rw [show 1 - vergelesMu θ ^ 2 = vergelesLambda θ ^ 2 by
    linarith [vergelesLambda_sq_add_vergelesMu_sq θ], Real.sqrt_sq (vergelesLambda_pos θ).le]

/-- Rotation cosine identity $\cos\psi(\theta) = 1 / \cosh(2\theta)$. -/
theorem cos_vergelesPsi (θ : ℝ) : Real.cos (vergelesPsi θ) = 1 / Real.cosh (2 * θ) := by
  rw [show vergelesPsi θ = 2 * (vergelesPsi θ / 2) by ring, Real.cos_two_mul',
    cos_half_vergelesPsi, sin_half_vergelesPsi, vergelesLambda_def, vergelesMu_def, div_pow,
    div_pow, ← sub_div, Real.sq_sqrt (Real.cosh_pos (2 * θ)).le, Real.cosh_sq_sub_sinh_sq]

/-- Rotation sine identity $\sin\psi(\theta) = \sinh(2\theta) / \cosh(2\theta)$. -/
theorem sin_vergelesPsi (θ : ℝ) :
    Real.sin (vergelesPsi θ) = Real.sinh (2 * θ) / Real.cosh (2 * θ) := by
  rw [show vergelesPsi θ = 2 * (vergelesPsi θ / 2) by ring, Real.sin_two_mul,
    sin_half_vergelesPsi, cos_half_vergelesPsi, vergelesLambda_def, vergelesMu_def,
    Real.sinh_two_mul]
  have hc : Real.cosh (2 * θ) ≠ 0 := (Real.cosh_pos (2 * θ)).ne'
  have hs : Real.sqrt (Real.cosh (2 * θ)) ≠ 0 := (Real.sqrt_pos.mpr (Real.cosh_pos (2 * θ))).ne'
  field_simp [hc, hs]; rw [Real.sq_sqrt (Real.cosh_pos (2 * θ)).le]

/-- Double-angle sine identity $\sin(2\psi(\theta)) = 2 \sinh(2\theta) / \cosh^2(2\theta)$
(correcting the missing factor of $2$ in L6357 of `arXiv:2504.09661v1`). -/
theorem sin_two_vergelesPsi (θ : ℝ) :
    Real.sin (2 * vergelesPsi θ) = 2 * Real.sinh (2 * θ) / Real.cosh (2 * θ) ^ 2 := by
  rw [Real.sin_two_mul, sin_vergelesPsi, cos_vergelesPsi]; ring

/-- Half-angle tangent identity $(1 - \cos\psi(\theta)) / \sin\psi(\theta) = \tanh\theta$
for $\theta \ne 0$ (eq. 6377 of `arXiv:2504.09661v1`). -/
theorem one_sub_cos_div_sin_vergelesPsi {θ : ℝ} (hθ : θ ≠ 0) :
    (1 - Real.cos (vergelesPsi θ)) / Real.sin (vergelesPsi θ) = Real.tanh θ := by
  rw [cos_vergelesPsi, sin_vergelesPsi, Real.tanh_eq_sinh_div_cosh]
  have hc2 : Real.cosh (2 * θ) ≠ 0 := (Real.cosh_pos (2 * θ)).ne'
  have hs2 : Real.sinh (2 * θ) ≠ 0 := by
    intro h; have h0 := Real.sinh_strictMono.injective (h.trans Real.sinh_zero.symm)
    exact hθ (by linarith)
  have hc : Real.cosh θ ≠ 0 := (Real.cosh_pos θ).ne'
  have hch : Real.cosh (2 * θ) - 1 = 2 * Real.sinh θ ^ 2 := by
    rw [Real.cosh_two_mul]; linarith [Real.cosh_sq_sub_sinh_sq θ]
  field_simp [hc2, hs2, hc]; rw [hch, Real.sinh_two_mul]; ring

/-- Range $\psi(\theta) \in (0, \pi/2)$ for $\theta > 0$. -/
theorem vergelesPsi_mem_Ioo {θ : ℝ} (hθ : 0 < θ) :
    0 < vergelesPsi θ ∧ vergelesPsi θ < Real.pi / 2 := by
  have hmu0 : 0 < vergelesMu θ :=
    div_pos (Real.sinh_pos_iff.mpr hθ) (Real.sqrt_pos.mpr (Real.cosh_pos (2 * θ)))
  have hmu_lt : vergelesMu θ < Real.sqrt 2 / 2 := by
    have hsq : vergelesMu θ ^ 2 < 1 / 2 := by
      rw [vergelesMu_def, div_pow, Real.sq_sqrt (Real.cosh_pos (2 * θ)).le,
        div_lt_div_iff₀ (Real.cosh_pos (2 * θ)) two_pos, Real.cosh_two_mul]
      linarith [Real.cosh_sq_sub_sinh_sq θ]
    have hrt : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  refine ⟨by rw [vergelesPsi_def]; linarith [Real.arcsin_pos.mpr hmu0], ?_⟩
  have hlt := Real.arcsin_lt_arcsin (by linarith) hmu_lt
    (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2])
  have hpi4 : Real.arcsin (Real.sqrt 2 / 2) = Real.pi / 4 := by
    rw [← Real.sin_pi_div_four, Real.arcsin_sin] <;> linarith [Real.pi_pos]
  rw [vergelesPsi_def]; linarith

/-- Single-bond spinor rotation $\lambda(\theta) + \mu(\theta) \gamma_x \gamma_y$ on
`QubitSpace k` (eq. 5932 of `arXiv:2504.09661v1`). -/
noncomputable def vergelesBondRot (k : ℕ) (x y : Fin (2 * k)) (θ : ℝ) :
    QubitSpace k →ₗ[ℂ] QubitSpace k :=
  (vergelesLambda θ : ℂ) • 1 + (vergelesMu θ : ℂ) • (kaufmanGamma k x * kaufmanGamma k y)

/-- Definitional formula for `vergelesBondRot`. -/
theorem vergelesBondRot_def (k : ℕ) (x y : Fin (2 * k)) (θ : ℝ) :
    vergelesBondRot k x y θ =
      (vergelesLambda θ : ℂ) • 1 + (vergelesMu θ : ℂ) • (kaufmanGamma k x * kaufmanGamma k y) := by
  rfl

/-- `vergelesBondRot k x y θ` coincides identically with `kaufmanPlaneRot k x y (vergelesPsi θ)`. -/
theorem vergelesBondRot_eq_kaufmanPlaneRot (k : ℕ) (x y : Fin (2 * k)) (θ : ℝ) :
    vergelesBondRot k x y θ = kaufmanPlaneRot k x y (vergelesPsi θ : ℂ) := by
  rw [vergelesBondRot_def, kaufmanPlaneRot_def,
    show (vergelesPsi θ : ℂ) / 2 = ((vergelesPsi θ / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_half_vergelesPsi, sin_half_vergelesPsi]

/-- Adjoint identity for `vergelesBondRot` ($x \ne y$). -/
theorem inner_vergelesBondRot_left {k : ℕ} {x y : Fin (2 * k)} (hxy : x ≠ y) (θ : ℝ)
    (ψ φ : QubitSpace k) :
    ⟪vergelesBondRot k x y θ ψ, φ⟫_ℂ =
      ⟪ψ, kaufmanPlaneRot k x y (-(vergelesPsi θ : ℂ)) φ⟫_ℂ := by
  rw [vergelesBondRot_def, kaufmanPlaneRot_def,
    show -(vergelesPsi θ : ℂ) / 2 = -((vergelesPsi θ / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    cos_half_vergelesPsi, sin_half_vergelesPsi]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, neg_smul,
    LinearMap.neg_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_neg_right, Complex.conj_ofReal]
  congr 1
  have hmul : ⟪(kaufmanGamma k x * kaufmanGamma k y) ψ, φ⟫_ℂ =
      -⟪ψ, (kaufmanGamma k x * kaufmanGamma k y) φ⟫_ℂ := by
    calc ⟪kaufmanGamma k x (kaufmanGamma k y ψ), φ⟫_ℂ
        = ⟪ψ, (kaufmanGamma k y * kaufmanGamma k x) φ⟫_ℂ :=
            (inner_kaufmanGamma_left k x _ _).trans (inner_kaufmanGamma_left k y _ _)
      _ = -⟪ψ, (kaufmanGamma k x * kaufmanGamma k y) φ⟫_ℂ := by
            rw [kaufmanGamma_mul_of_ne hxy.symm, LinearMap.neg_apply, inner_neg_right]
  rw [hmul]; ring

/-- Unitarity of `vergelesBondRot k x y θ` for $x \ne y$ (L6009 of `arXiv:2504.09661v1`). -/
theorem vergelesBondRot_unitary {k : ℕ} {x y : Fin (2 * k)} (hxy : x ≠ y) (θ : ℝ)
    (ψ φ : QubitSpace k) :
    ⟪vergelesBondRot k x y θ ψ, vergelesBondRot k x y θ φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  rw [inner_vergelesBondRot_left hxy, vergelesBondRot_eq_kaufmanPlaneRot]
  have hinv : kaufmanPlaneRot k x y (-(vergelesPsi θ : ℂ)) *
      kaufmanPlaneRot k x y (vergelesPsi θ : ℂ) = 1 := by
    rw [kaufmanPlaneRot_mul_add hxy, neg_add_cancel, kaufmanPlaneRot_def]; simp
  simpa [one_apply_eq_self] using congrArg (⟪ψ, ·⟫_ℂ) (LinearMap.congr_fun hinv φ)

private lemma bivector_mul_share_left {k : ℕ} {a b c : Fin (2 * k)} (hac : a ≠ c) :
    (kaufmanGamma k a * kaufmanGamma k c) * (kaufmanGamma k a * kaufmanGamma k b) =
      -(kaufmanGamma k c * kaufmanGamma k b) := by
  rw [mul_assoc (kaufmanGamma k a) (kaufmanGamma k c), ← mul_assoc (kaufmanGamma k c),
    kaufmanGamma_mul_of_ne hac.symm]; simp [mul_assoc, gamma_mul_cancel_left]

private lemma bivector_mul_share_right {k : ℕ} {b c d : Fin (2 * k)} (hcd : c ≠ d) :
    (kaufmanGamma k b * kaufmanGamma k d) * (kaufmanGamma k c * kaufmanGamma k d) =
      -(kaufmanGamma k b * kaufmanGamma k c) := by
  rw [mul_assoc, ← mul_assoc (kaufmanGamma k d), kaufmanGamma_mul_of_ne hcd.symm]; simp [mul_assoc]

/-- Unit-plaquette Clifford loop identity (eq. 5979 of `arXiv:2504.09661v1`):
$(\gamma_a \gamma_c)(\gamma_a \gamma_b)(\gamma_b \gamma_d)(\gamma_c \gamma_d) = 1$. -/
theorem vergeles_unitPlaquette_eq_one {k : ℕ} {a b c d : Fin (2 * k)}
    (hac : a ≠ c) (hcd : c ≠ d) :
    (kaufmanGamma k a * kaufmanGamma k c) * (kaufmanGamma k a * kaufmanGamma k b) *
      (kaufmanGamma k b * kaufmanGamma k d) * (kaufmanGamma k c * kaufmanGamma k d) = 1 := by
  rw [bivector_mul_share_left hac, mul_assoc, bivector_mul_share_right hcd]
  simp [mul_assoc, gamma_mul_cancel_left]

/-- First 6-bond loop factorization identity from Fig. `fig:diag3` (eqs. 6000–6001). -/
theorem vergeles_fig3_loop1_eq {k : ℕ} {g₁ g₂ g₃ g₄ g₅ g₆ : Fin (2 * k)}
    (h14 : g₁ ≠ g₄) (h25 : g₂ ≠ g₅) (h45 : g₄ ≠ g₅) (h46 : g₄ ≠ g₆) (h56 : g₅ ≠ g₆) :
    (kaufmanGamma k g₁ * kaufmanGamma k g₄) * (kaufmanGamma k g₁ * kaufmanGamma k g₂) *
      (kaufmanGamma k g₂ * kaufmanGamma k g₃) * (kaufmanGamma k g₃ * kaufmanGamma k g₆) *
      (kaufmanGamma k g₄ * kaufmanGamma k g₅) * (kaufmanGamma k g₅ * kaufmanGamma k g₆) =
    ((kaufmanGamma k g₁ * kaufmanGamma k g₄) * (kaufmanGamma k g₁ * kaufmanGamma k g₂) *
      (kaufmanGamma k g₂ * kaufmanGamma k g₅) * (kaufmanGamma k g₄ * kaufmanGamma k g₅)) *
    ((kaufmanGamma k g₂ * kaufmanGamma k g₅) * (kaufmanGamma k g₂ * kaufmanGamma k g₃) *
      (kaufmanGamma k g₃ * kaufmanGamma k g₆) * (kaufmanGamma k g₅ * kaufmanGamma k g₆)) := by
  rw [vergeles_unitPlaquette_eq_one h14 h45, vergeles_unitPlaquette_eq_one h25 h56, mul_one,
    bivector_mul_share_left h14]
  calc _ = -(kaufmanGamma k g₄ * (kaufmanGamma k g₆ * kaufmanGamma k g₄) * kaufmanGamma k g₅ *
            (kaufmanGamma k g₅ * kaufmanGamma k g₆)) := by simp [mul_assoc, gamma_mul_cancel_left]
    _ = 1 := by rw [kaufmanGamma_mul_of_ne h46.symm]; simp [mul_assoc, gamma_mul_cancel_left]

/-- Second 6-bond loop factorization identity from Fig. `fig:diag3` (eqs. 6005–6007). -/
theorem vergeles_fig3_loop2_eq {k : ℕ} {g₇ g₈ g₉ g₁₀ g₁₁ g₁₂ : Fin (2 * k)}
    (h79 : g₇ ≠ g₉) (h910 : g₉ ≠ g₁₀) (h911 : g₉ ≠ g₁₁) (h1011 : g₁₀ ≠ g₁₁) (h1112 : g₁₁ ≠ g₁₂) :
    (kaufmanGamma k g₇ * kaufmanGamma k g₉) * (kaufmanGamma k g₇ * kaufmanGamma k g₈) *
      (kaufmanGamma k g₈ * kaufmanGamma k g₁₀) * (kaufmanGamma k g₉ * kaufmanGamma k g₁₁) *
      (kaufmanGamma k g₁₀ * kaufmanGamma k g₁₂) * (kaufmanGamma k g₁₁ * kaufmanGamma k g₁₂) =
    ((kaufmanGamma k g₇ * kaufmanGamma k g₉) * (kaufmanGamma k g₇ * kaufmanGamma k g₈) *
      (kaufmanGamma k g₈ * kaufmanGamma k g₁₀) * (kaufmanGamma k g₉ * kaufmanGamma k g₁₀)) *
    ((kaufmanGamma k g₉ * kaufmanGamma k g₁₁) * (kaufmanGamma k g₉ * kaufmanGamma k g₁₀) *
      (kaufmanGamma k g₁₀ * kaufmanGamma k g₁₂) * (kaufmanGamma k g₁₁ * kaufmanGamma k g₁₂)) := by
  rw [vergeles_unitPlaquette_eq_one h79 h910, vergeles_unitPlaquette_eq_one h911 h1112, mul_one,
    bivector_mul_share_left h79]
  calc _ = -(kaufmanGamma k g₉ * (kaufmanGamma k g₁₀ * kaufmanGamma k g₉) * kaufmanGamma k g₁₁ *
            (kaufmanGamma k g₁₀ * kaufmanGamma k g₁₂) *
            (kaufmanGamma k g₁₁ * kaufmanGamma k g₁₂)) := by simp [mul_assoc, gamma_mul_cancel_left]
    _ = kaufmanGamma k g₁₀ * (kaufmanGamma k g₁₁ * kaufmanGamma k g₁₀) * kaufmanGamma k g₁₂ *
          (kaufmanGamma k g₁₁ * kaufmanGamma k g₁₂) := by
          rw [kaufmanGamma_mul_of_ne h910.symm]; simp [mul_assoc, gamma_mul_cancel_left]
    _ = -(kaufmanGamma k g₁₁ * (kaufmanGamma k g₁₂ * kaufmanGamma k g₁₁) * kaufmanGamma k g₁₂) := by
          rw [kaufmanGamma_mul_of_ne h1011.symm]; simp [mul_assoc, gamma_mul_cancel_left]
    _ = 1 := by rw [kaufmanGamma_mul_of_ne h1112.symm]; simp [gamma_mul_cancel_left]

/-! #### Exact Finite-Lattice Vergeles Trace Theorem (eq. 5930) -/

/-- Global Vergeles bond rank on `OpenLatticeEdge m n`. -/
def openEdgeRank (m n : ℕ) : OpenLatticeEdge m n → ℕ
  | Sum.inl (i, j) => 2 * (m * j.val + i.val)
  | Sum.inr (i, j) => 2 * (m * j.val + i.val) + 1

/-- Ordered list of all `2 * m * n` bonds in Vergeles's row-by-row, left-to-right order. -/
def openEdgeOrderList (m n : ℕ) : List (OpenLatticeEdge m n) :=
  (List.finRange n).flatMap fun j ↦
    (List.finRange m).flatMap fun i ↦ [Sum.inl (i, j), Sum.inr (i, j)]

/-- Clifford bivector $\gamma_u \gamma_v$ attached to a bond $e = (u, v)$. -/
noncomputable def vergelesBondBivector {m n k : ℕ}
    (site : Fin (m + 1) × Fin (n + 1) ≃ Fin (2 * k))
    (e : OpenLatticeEdge m n) : QubitSpace k →ₗ[ℂ] QubitSpace k :=
  kaufmanGamma k (site (openEdgeEndpoints e).1) * kaufmanGamma k (site (openEdgeEndpoints e).2)

/-- Ordered Vergeles spinor product $\mathscr{U} = \prod_{n}^{\rightarrow} \prod_{m}^{\rightarrow}
U_{m,n}$ on `QubitSpace k` (eqs. 5930–5949 of `arXiv:2504.09661v1`). -/
noncomputable def vergelesOrderedProd {m n k : ℕ}
    (site : Fin (m + 1) × Fin (n + 1) ≃ Fin (2 * k)) (θ : ℝ) :
    QubitSpace k →ₗ[ℂ] QubitSpace k :=
  ((openEdgeOrderList m n).map fun e ↦
    (vergelesLambda θ : ℂ) • 1 + (vergelesMu θ : ℂ) • vergelesBondBivector site e).prod

/-- Ordered Clifford bivector product $\prod_{e \in E}^{\rightarrow} \Gamma(e)$ of a bond subset
`E` in Vergeles's order. -/
noncomputable def vergelesSubsetProd {m n k : ℕ}
    (site : Fin (m + 1) × Fin (n + 1) ≃ Fin (2 * k))
    (E : Finset (OpenLatticeEdge m n)) : QubitSpace k →ₗ[ℂ] QubitSpace k :=
  (((openEdgeOrderList m n).filter (· ∈ E)).map (vergelesBondBivector site)).prod

private lemma openEdgeRank_injective (m n : ℕ) : Function.Injective (openEdgeRank m n) := by
  have hpair : ∀ p₁ p₂ : Fin m × Fin n, m * p₁.2.val + p₁.1.val = m * p₂.2.val + p₂.1.val →
      p₁ = p₂ := fun p₁ p₂ h ↦ by
    have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 p₁.1)
    have hd := congrArg (· / m) h; have hr := congrArg (· % m) h
    simp only [Nat.mul_add_div hm, Nat.div_eq_of_lt p₁.1.isLt, Nat.div_eq_of_lt p₂.1.isLt,
      add_zero] at hd
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt p₁.1.isLt, Nat.mod_eq_of_lt p₂.1.isLt] at hr
    exact Prod.ext (Fin.ext hr) (Fin.ext hd)
  rintro (p₁ | p₁) (p₂ | p₂) h <;> simp only [openEdgeRank] at h <;>
    first | exact congrArg Sum.inl (hpair p₁ p₂ (by omega))
          | exact congrArg Sum.inr (hpair p₁ p₂ (by omega)) | omega

private lemma mem_openEdgeOrderList {m n : ℕ} (e : OpenLatticeEdge m n) :
    e ∈ openEdgeOrderList m n := by
  simp only [openEdgeOrderList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false]
  cases e with | inl p => exact ⟨p.2, p.1, Or.inl rfl⟩ | inr p => exact ⟨p.2, p.1, Or.inr rfl⟩

private lemma openEdgeOrderList_pairwise_rank (m n : ℕ) :
    (openEdgeOrderList m n).Pairwise fun a b ↦ openEdgeRank m n a < openEdgeRank m n b := by
  unfold openEdgeOrderList
  refine List.pairwise_flatMap.mpr ⟨fun j _ ↦ ?_, ?_⟩
  · refine List.pairwise_flatMap.mpr ⟨fun i _ ↦ by simp [openEdgeRank], ?_⟩
    refine (List.pairwise_lt_finRange m).imp_of_mem fun {i₁ i₂} _ _ hlt a ha b hb ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp only [openEdgeRank] <;> omega
  · refine (List.pairwise_lt_finRange n).imp_of_mem fun {j₁ j₂} _ _ hlt a ha b hb ↦ ?_
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil,
      or_false] at ha hb
    rcases ha with ⟨i₁, rfl | rfl⟩ <;> rcases hb with ⟨i₂, rfl | rfl⟩ <;>
      simp only [openEdgeRank] <;> nlinarith [i₁.isLt, i₂.isLt, Fin.lt_def.mp hlt]

private lemma openEdgeOrderList_nodup (m n : ℕ) : (openEdgeOrderList m n).Nodup :=
  (openEdgeOrderList_pairwise_rank m n).imp fun h heq ↦ (heq ▸ h).false

private lemma list_eq_of_pairwise_lt {α : Type*} (rk : α → ℕ) :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise (fun a b ↦ rk a < rk b) →
      l₂.Pairwise (fun a b ↦ rk a < rk b) → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => absurd ((h b).mpr List.mem_cons_self) List.not_mem_nil
  | a :: _, [], _, _, h => absurd ((h a).mp List.mem_cons_self) List.not_mem_nil
  | a :: t₁, b :: t₂, h₁, h₂, h => by
    rw [List.pairwise_cons] at h₁ h₂
    have hab : a = b := by
      rcases List.mem_cons.mp ((h a).mp List.mem_cons_self) with rfl | ha₂; · rfl
      rcases List.mem_cons.mp ((h b).mpr List.mem_cons_self) with rfl | hb₁; · rfl
      exact absurd (lt_trans (h₁.1 b hb₁) (h₂.1 a ha₂)) (lt_irrefl _)
    subst hab; congr 1
    refine list_eq_of_pairwise_lt rk h₁.2 h₂.2 fun x ↦ ⟨fun hx ↦
      (List.mem_cons.mp ((h x).mp (List.mem_cons_of_mem _ hx))).resolve_left
        fun h' ↦ (h' ▸ h₁.1 x hx).false, fun hx ↦
      (List.mem_cons.mp ((h x).mpr (List.mem_cons_of_mem _ hx))).resolve_left
        fun h' ↦ (h' ▸ h₂.1 x hx).false⟩

private lemma list_split_rank {α : Type*} (rk : α → ℕ) (r : ℕ) (l : List α)
    (hl : l.Pairwise (fun a b ↦ rk a < rk b)) :
    l = l.filter (fun e ↦ decide (rk e < r)) ++ l.filter (fun e ↦ decide (r ≤ rk e)) := by
  refine list_eq_of_pairwise_lt rk hl ?_ fun x ↦ by
    simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx ↦ (lt_or_ge (rk x) r).imp (⟨hx, ·⟩) (⟨hx, ·⟩), fun h ↦ h.elim And.left And.left⟩
  refine List.pairwise_append.mpr ⟨hl.filter _, hl.filter _, fun a ha b hb ↦ ?_⟩
  have h1 := (List.mem_filter.mp ha).2; have h2 := (List.mem_filter.mp hb).2
  simp only [decide_eq_true_eq] at h1 h2; omega

private lemma bondBivector_comm_of_disjoint {m n k : ℕ}
    (site : Fin (m + 1) × Fin (n + 1) ≃ Fin (2 * k)) {e₁ e₂ : OpenLatticeEdge m n}
    (h11 : (openEdgeEndpoints e₁).1 ≠ (openEdgeEndpoints e₂).1)
    (h12 : (openEdgeEndpoints e₁).1 ≠ (openEdgeEndpoints e₂).2)
    (h21 : (openEdgeEndpoints e₁).2 ≠ (openEdgeEndpoints e₂).1)
    (h22 : (openEdgeEndpoints e₁).2 ≠ (openEdgeEndpoints e₂).2) :
    Commute (vergelesBondBivector site e₁) (vergelesBondBivector site e₂) := by
  rw [Commute, SemiconjBy, vergelesBondBivector, vergelesBondBivector]
  set a := site (openEdgeEndpoints e₁).1; set b := site (openEdgeEndpoints e₁).2
  set c := site (openEdgeEndpoints e₂).1; set d := site (openEdgeEndpoints e₂).2
  have hac : a ≠ c := site.injective.ne h11; have had : a ≠ d := site.injective.ne h12
  have hbc : b ≠ c := site.injective.ne h21; have hbd : b ≠ d := site.injective.ne h22
  have h1 : kaufmanGamma k b * (kaufmanGamma k c * kaufmanGamma k d) =
      (kaufmanGamma k c * kaufmanGamma k d) * kaufmanGamma k b := by
    rw [← mul_assoc, kaufmanGamma_mul_of_ne hbc, neg_mul, mul_assoc, kaufmanGamma_mul_of_ne hbd]
    simp [mul_assoc]
  have h2 : kaufmanGamma k a * (kaufmanGamma k c * kaufmanGamma k d) =
      (kaufmanGamma k c * kaufmanGamma k d) * kaufmanGamma k a := by
    rw [← mul_assoc, kaufmanGamma_mul_of_ne hac, neg_mul, mul_assoc, kaufmanGamma_mul_of_ne had]
    simp [mul_assoc]
  rw [mul_assoc, h1, ← mul_assoc, h2, mul_assoc]

private lemma plaquette_four_cases {k : ℕ} {a b c d : Fin (2 * k)}
    (hac : a ≠ c) (hbc : b ≠ c) (hcd : c ≠ d) (bH bV : Bool) :
    ((kaufmanGamma k a * kaufmanGamma k c) *
      (if bH then kaufmanGamma k a * kaufmanGamma k b else 1) *
      (if bV then kaufmanGamma k b * kaufmanGamma k d else 1)) *
      (kaufmanGamma k c * kaufmanGamma k d) =
    (if !bH then kaufmanGamma k a * kaufmanGamma k b else 1) *
      (if !bV then kaufmanGamma k b * kaufmanGamma k d else 1) := by
  cases bH <;> cases bV
  · simp [mul_assoc, gamma_mul_cancel_left]
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, Bool.not_false, Bool.not_true]
    rw [mul_assoc (kaufmanGamma k a * kaufmanGamma k c), bivector_mul_share_right hcd, mul_neg,
      mul_assoc, kaufmanGamma_mul_of_ne hbc]; simp [gamma_mul_cancel_left]
  · simp only [↓reduceIte, mul_one, Bool.false_eq_true, Bool.not_true, Bool.not_false, one_mul]
    rw [bivector_mul_share_left hac, neg_mul, mul_assoc, ← mul_assoc (kaufmanGamma k b),
      kaufmanGamma_mul_of_ne hbc]; simp [mul_assoc, gamma_mul_cancel_left]
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, mul_one]
    exact vergeles_unitPlaquette_eq_one hac hcd

private lemma openVertexDeg_symmDiff_plaquette {m n : ℕ}
    (E : Finset (OpenLatticeEdge m n)) (i : Fin m) (hi : i.val + 1 < m)
    (j : Fin n) (hj : j.val + 1 < n) :
    let i' : Fin m := ⟨i.val + 1, hi⟩
    let j' : Fin n := ⟨j.val + 1, hj⟩
    let F : Finset (OpenLatticeEdge m n) :=
      {Sum.inl (i, j), Sum.inr (i, j), Sum.inl (i', j), Sum.inr (i, j')}
    IsOpenClosedLoop E → IsOpenClosedLoop (symmDiff E F) := by
  intro i' j' F hE v
  have hF_even : Even (openVertexDeg F v) := by
    let e1 : OpenLatticeEdge m n := Sum.inl (i, j); let e2 : OpenLatticeEdge m n := Sum.inr (i, j)
    let e3 : OpenLatticeEdge m n := Sum.inl (i', j); let e4 : OpenLatticeEdge m n := Sum.inr (i, j')
    have h13 : e1 ≠ e3 := fun h ↦ by simp [e1, e3, i', Fin.ext_iff] at h
    have h24 : e2 ≠ e4 := fun h ↦ by simp [e2, e4, j', Fin.ext_iff] at h
    have hi' : i'.castSucc = i.succ := Fin.ext (by simp [i'])
    have hj' : j'.castSucc = j.succ := Fin.ext (by simp [j'])
    rw [openVertexDeg, Finset.card_filter, Finset.card_filter]
    change Even ((∑ e ∈ ({e1, e2, e3, e4} : Finset _), _) + ∑ e ∈ ({e1, e2, e3, e4} : Finset _), _)
    rw [Finset.sum_insert (by simp [e1, e2, e4, h13]), Finset.sum_insert (by simp [e2, e3, h24]),
      Finset.sum_insert (by simp [e3, e4]), Finset.sum_singleton,
      Finset.sum_insert (by simp [e1, e2, e4, h13]), Finset.sum_insert (by simp [e2, e3, h24]),
      Finset.sum_insert (by simp [e3, e4]), Finset.sum_singleton]
    simp only [e1, e2, e3, e4, openEdgeEndpoints, hi', hj']
    by_cases h1 : (i.castSucc, j.castSucc) = v <;> by_cases h2 : (i.succ, j.castSucc) = v <;>
      by_cases h3 : (i.castSucc, j.succ) = v <;> by_cases h4 : (i.succ, j.succ) = v <;>
      (simp only [h1, h2, h3, h4, ↓reduceIte]; decide)
  rw [Nat.even_iff]
  have hEv := Nat.even_iff.mp (hE v); have hFv := Nat.even_iff.mp hF_even
  rw [openVertexDeg_eq_card_incident] at hEv hFv ⊢
  let P : OpenLatticeEdge m n → Prop :=
    fun e ↦ (openEdgeEndpoints e).1 = v ∨ (openEdgeEndpoints e).2 = v
  change (E.filter P).card % 2 = 0 at hEv; change (F.filter P).card % 2 = 0 at hFv
  have hsd : (symmDiff E F).filter P = (E.filter P \ F.filter P) ∪ (F.filter P \ E.filter P) := by
    ext x; simp [Finset.mem_symmDiff]; tauto
  have hcard : ((symmDiff E F).filter P).card % 2 =
      ((E.filter P).card + (F.filter P).card) % 2 := by
    rw [hsd, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
    have hc1 := Finset.card_sdiff_add_card_inter (E.filter P) (F.filter P)
    have hc2 := Finset.card_sdiff_add_card_inter (F.filter P) (E.filter P)
    rw [Finset.inter_comm] at hc2; omega
  change ((symmDiff E F).filter P).card % 2 = 0; omega

/-- **Exact Vergeles sign-free closed-loop theorem**: for any closed loop `E` on the open-boundary
`(m + 1) × (n + 1)` grid, the Vergeles-ordered product of Clifford bond bivectors equals `1`. -/
theorem vergeles_closedLoop_prod_eq_one {m n k : ℕ}
    (site : Fin (m + 1) × Fin (n + 1) ≃ Fin (2 * k))
    (E : Finset (OpenLatticeEdge m n)) (hE : IsOpenClosedLoop E) :
    vergelesSubsetProd site E = 1 := by
  classical
  suffices h : ∀ W : ℕ, ∀ E : Finset (OpenLatticeEdge m n),
      (∑ e ∈ E, 2 ^ openEdgeRank m n e) = W → IsOpenClosedLoop E →
      vergelesSubsetProd site E = 1 from h _ E rfl hE
  intro W; induction W using Nat.strongRecOn with
  | ind W ih =>
    intro E hW hcl
    by_cases hEmpty : E = ∅
    · subst hEmpty; simp [vergelesSubsetProd]
    obtain ⟨eMax, heMax_mem, heMax_max⟩ :=
      E.exists_max_image (openEdgeRank m n) (Finset.nonempty_iff_ne_empty.mpr hEmpty)
    let jMax : Fin n := openEdgeRow eMax
    have hno_above : ∀ e ∈ E, (openEdgeRow e).val ≤ jMax.val := fun e he ↦ by
      have hle := heMax_max e he
      cases eMax with | inl p | inr p => cases e with
        | inl q | inr q =>
          simp only [openEdgeRank, openEdgeRow, jMax] at hle ⊢
          by_contra hgt; push Not at hgt; nlinarith [p.1.isLt, q.1.isLt]
    have hnot_sing : ∀ (v : Fin (m + 1) × Fin (n + 1)) (e₀ : OpenLatticeEdge m n),
        (E.filter fun e ↦ (openEdgeEndpoints e).1 = v ∨ (openEdgeEndpoints e).2 = v) = {e₀} →
        False := fun v e₀ hsing ↦ by
      have hev := hcl v; rw [openVertexDeg_eq_card_incident, hsing, Finset.card_singleton] at hev
      exact absurd hev (by decide)
    have hno_vert_jMax : ∀ i₀ : Fin m, Sum.inl (i₀, jMax) ∉ E := fun i₀ hmem ↦
      hnot_sing (i₀.castSucc, jMax.succ) (Sum.inl (i₀, jMax)) (by
        ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun ⟨he, hor⟩ ↦ ?_, by rintro rfl; exact ⟨hmem, Or.inr rfl⟩⟩
        have hle := hno_above e he
        cases e with
        | inl p =>
          simp only [openEdgeRow] at hle
          rcases hor with h | h <;> simp only [openEdgeEndpoints, Prod.ext_iff, Fin.ext_iff,
            Fin.val_castSucc, Fin.val_succ] at h
          · omega
          · exact congrArg Sum.inl (Prod.ext (Fin.ext h.1) (Fin.ext (by dsimp only; omega)))
        | inr p =>
          simp only [openEdgeRow] at hle
          rcases hor with h | h <;> simp only [openEdgeEndpoints, Prod.ext_iff, Fin.ext_iff,
            Fin.val_castSucc, Fin.val_succ] at h <;> omega)
    have hrow_horiz : ∃ i₀ : Fin m, Sum.inr (i₀, jMax) ∈ E := by
      cases heq : eMax with
      | inl p =>
        exact absurd ((show jMax = p.2 by dsimp [jMax]; rw [heq]; rfl) ▸ heq ▸ heMax_mem)
          (hno_vert_jMax p.1)
      | inr p => exact ⟨p.1, (show jMax = p.2 by dsimp [jMax]; rw [heq]; rfl) ▸ heq ▸ heMax_mem⟩
    let Hrow : Finset (Fin m) := Finset.univ.filter fun i₀ ↦ Sum.inr (i₀, jMax) ∈ E
    have hHrow_ne : Hrow.Nonempty :=
      let ⟨i₀, hi₀⟩ := hrow_horiz; ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
    let iMin : Fin m := Hrow.min' hHrow_ne
    have hiMin_mem : Sum.inr (iMin, jMax) ∈ E := (Finset.mem_filter.mp (Hrow.min'_mem hHrow_ne)).2
    have hiMin_min : ∀ i₀ : Fin m, i₀.val < iMin.val → Sum.inr (i₀, jMax) ∉ E := fun i₀ hlt hm ↦
      absurd hlt (not_lt.mpr (Hrow.min'_le i₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)))
    have hcorner_bl : ∀ e ∈ E,
        (openEdgeEndpoints e).1 = (iMin.castSucc, jMax.castSucc) ∨
        (openEdgeEndpoints e).2 = (iMin.castSucc, jMax.castSucc) →
        e = Sum.inr (iMin, jMax) ∨
          (∃ jP : Fin n, jP.val + 1 = jMax.val ∧ e = Sum.inl (iMin, jP)) := fun e he hor ↦ by
      cases e with
      | inl p =>
        rcases hor with h | h <;> simp only [openEdgeEndpoints, Prod.ext_iff] at h
        · exact absurd (Fin.castSucc_injective _ h.2 ▸ he) (hno_vert_jMax p.1)
        · exact Or.inr ⟨p.2, by simpa [Fin.ext_iff] using h.2,
            congrArg Sum.inl (Prod.ext (Fin.castSucc_injective _ h.1) rfl)⟩
      | inr p =>
        rcases hor with h | h <;> simp only [openEdgeEndpoints, Prod.ext_iff] at h
        · exact Or.inl (congrArg Sum.inr
            (Prod.ext (Fin.castSucc_injective _ h.1) (Fin.castSucc_injective _ h.2)))
        · exact absurd (Fin.castSucc_injective _ h.2 ▸ he)
            (hiMin_min p.1 (by simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at h; omega))
    have hjMax_pos : 0 < jMax.val := by
      by_contra h0; refine hnot_sing (iMin.castSucc, jMax.castSucc) (Sum.inr (iMin, jMax)) ?_
      ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨he, hor⟩ ↦ (hcorner_bl e he hor).resolve_right (fun ⟨_, hjp, _⟩ ↦ by omega),
        by rintro rfl; exact ⟨hiMin_mem, Or.inl rfl⟩⟩
    have hiMin_lt : iMin.val + 1 < m := by
      by_contra hge; refine hnot_sing (iMin.succ, jMax.castSucc) (Sum.inr (iMin, jMax)) ?_
      ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨_, hor⟩ ↦ ?_, by rintro rfl; exact ⟨hiMin_mem, Or.inr rfl⟩⟩
      cases e with
      | inl p =>
        have := p.1.isLt; rcases hor with h | h <;> simp only [openEdgeEndpoints, Prod.ext_iff,
          Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h <;> omega
      | inr p =>
        have := p.1.isLt; rcases hor with h | h <;> simp only [openEdgeEndpoints, Prod.ext_iff] at h
        · simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h; omega
        · exact congrArg Sum.inr
            (Prod.ext (Fin.succ_injective _ h.1) (Fin.castSucc_injective _ h.2))
    let jPrev : Fin n := ⟨jMax.val - 1, by omega⟩; let iNext : Fin m := ⟨iMin.val + 1, hiMin_lt⟩
    have hjPrev_succ : jPrev.succ = jMax.castSucc := Fin.ext (by simp [jPrev]; omega)
    have hV_mem : Sum.inl (iMin, jPrev) ∈ E := by
      by_contra hnot; refine hnot_sing (iMin.castSucc, jMax.castSucc) (Sum.inr (iMin, jMax)) ?_
      ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨he, hor⟩ ↦ (hcorner_bl e he hor).resolve_right fun ⟨jP, hjp, hEq⟩ ↦ ?_,
        by rintro rfl; exact ⟨hiMin_mem, Or.inl rfl⟩⟩
      exact hnot ((show jP = jPrev from Fin.ext (by dsimp [jPrev]; omega)) ▸ hEq ▸ he)
    let F : Finset (OpenLatticeEdge m n) :=
      {Sum.inl (iMin, jPrev), Sum.inr (iMin, jPrev), Sum.inl (iNext, jPrev), Sum.inr (iMin, jMax)}
    let E' := symmDiff E F
    have hcl' : IsOpenClosedLoop E' := by
      have hjEq : (⟨jPrev.val + 1, by dsimp [jPrev]; omega⟩ : Fin n) = jMax :=
        Fin.ext (by dsimp [jPrev]; omega)
      simpa only [E', F, iNext, hjEq] using
        openVertexDeg_symmDiff_plaquette E iMin hiMin_lt jPrev (by dsimp [jPrev]; omega) hcl
    let r₀ := openEdgeRank m n (Sum.inl (iMin, jPrev))
    let r₁ := openEdgeRank m n (Sum.inr (iMin, jMax))
    have hrH : openEdgeRank m n (Sum.inr (iMin, jPrev)) = r₀ + 1 := rfl
    have hrV' : openEdgeRank m n (Sum.inl (iNext, jPrev)) = r₀ + 2 := by
      simp [r₀, openEdgeRank, iNext]; ring
    have hr1_ge : r₀ + 3 ≤ r₁ := by
      simp only [r₀, r₁, openEdgeRank, jPrev]
      have : m * (jMax.val - 1 + 1) = m * jMax.val := by congr 1; omega
      nlinarith
    have hW_lt : (∑ e ∈ E', 2 ^ openEdgeRank m n e) < W := by
      rw [← hW]
      have hsplit : ∀ S : Finset (OpenLatticeEdge m n), ∑ e ∈ S, 2 ^ openEdgeRank m n e =
          (∑ e ∈ S \ F, 2 ^ openEdgeRank m n e) + ∑ e ∈ S ∩ F, 2 ^ openEdgeRank m n e := fun S ↦ by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S F), Finset.sdiff_union_inter]
      rw [hsplit E', hsplit E, show E' \ F = E \ F by ext e; simp [E']]
      have hsub : E' ∩ F ⊆ {Sum.inr (iMin, jPrev), Sum.inl (iNext, jPrev)} := by
        intro e he; rcases Finset.mem_inter.mp he with ⟨he', heF⟩
        simp only [F, Finset.mem_insert, Finset.mem_singleton] at heF
        rcases heF with rfl | rfl | rfl | rfl
        · exact absurd he' (by simp [E', F, Finset.mem_symmDiff, hV_mem])
        · simp
        · simp
        · exact absurd he' (by simp [E', F, Finset.mem_symmDiff, hiMin_mem])
      have hF_E' : ∑ e ∈ E' ∩ F, 2 ^ openEdgeRank m n e ≤ 2 ^ (r₀ + 1) + 2 ^ (r₀ + 2) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _).trans_eq
          (by rw [Finset.sum_pair (by simp), hrH, hrV'])
      have hF_E : 2 ^ r₁ ≤ ∑ e ∈ E ∩ F, 2 ^ openEdgeRank m n e :=
        Finset.single_le_sum (f := fun e ↦ 2 ^ openEdgeRank m n e) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_inter.mpr ⟨hiMin_mem, by simp [F]⟩)
      have hpow : 2 ^ (r₀ + 1) + 2 ^ (r₀ + 2) < 2 ^ r₁ :=
        lt_of_lt_of_le (by have := Nat.two_pow_pos r₀; simp only [pow_add, pow_one]; omega)
          (Nat.pow_le_pow_right (by norm_num) hr1_ge)
      omega
    have hprod_eq : vergelesSubsetProd site E = vergelesSubsetProd site E' := by
      let L := openEdgeOrderList m n
      let L1 := L.filter fun e ↦ decide (openEdgeRank m n e < r₀)
      let M := L.filter fun e ↦ decide (r₀ ≤ openEdgeRank m n e ∧ openEdgeRank m n e < r₀ + 3)
      let L2 := L.filter fun e ↦ decide (r₀ + 3 ≤ openEdgeRank m n e ∧ openEdgeRank m n e < r₁)
      let S1 := L.filter fun e ↦ decide (openEdgeRank m n e = r₁)
      let L3 := L.filter fun e ↦ decide (r₁ < openEdgeRank m n e)
      have hpwL := openEdgeOrderList_pairwise_rank m n
      have hL_split : L = L1 ++ M ++ L2 ++ S1 ++ L3 := by
        have hstep : ∀ a b : ℕ, a ≤ b →
            L.filter (fun e ↦ decide (a ≤ openEdgeRank m n e)) =
            L.filter (fun e ↦ decide (a ≤ openEdgeRank m n e ∧ openEdgeRank m n e < b)) ++
            L.filter (fun e ↦ decide (b ≤ openEdgeRank m n e)) := fun a b hab ↦ by
          conv_lhs => rw [list_split_rank (openEdgeRank m n) b L hpwL]
          rw [List.filter_append, List.filter_filter, List.filter_filter]
          refine congrArg₂ (· ++ ·)
            (List.filter_congr fun e _ ↦ Bool.eq_iff_iff.mpr
              (by simp only [Bool.and_eq_true, decide_eq_true_eq]))
            (List.filter_congr fun e _ ↦ Bool.eq_iff_iff.mpr
              (by simp only [Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨And.right, fun h ↦ ⟨le_trans hab h, h⟩⟩))
        calc L = L1 ++ L.filter (fun e ↦ decide (r₀ ≤ openEdgeRank m n e)) :=
              list_split_rank (openEdgeRank m n) r₀ L hpwL
          _ = L1 ++ M ++ L2 ++ S1 ++ L3 := by
              rw [hstep r₀ (r₀ + 3) (by omega), hstep (r₀ + 3) r₁ hr1_ge,
                hstep r₁ (r₁ + 1) (by omega),
                show L.filter (fun e ↦ decide (r₁ ≤ openEdgeRank m n e ∧
                    openEdgeRank m n e < r₁ + 1)) = S1 from
                  List.filter_congr fun _ _ ↦ by simp only [decide_eq_decide]; omega,
                show L.filter (fun e ↦ decide (r₁ + 1 ≤ openEdgeRank m n e)) = L3 from
                  List.filter_congr fun _ _ ↦ by simp only [decide_eq_decide]; omega]
              simp only [M, L2, List.append_assoc]
      have hS1_val : S1 = [Sum.inr (iMin, jMax)] :=
        list_eq_of_pairwise_lt (openEdgeRank m n) (hpwL.filter _) (by simp) fun e ↦ by
          simp only [S1, L, List.mem_filter, mem_openEdgeOrderList, true_and, decide_eq_true_eq,
            List.mem_singleton]
          exact ⟨fun h ↦ openEdgeRank_injective m n h, fun h ↦ h ▸ rfl⟩
      have hM_val : M = [Sum.inl (iMin, jPrev), Sum.inr (iMin, jPrev), Sum.inl (iNext, jPrev)] := by
        refine list_eq_of_pairwise_lt (openEdgeRank m n) (hpwL.filter _) ?_ fun e ↦ ?_
        · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, hrH, hrV', IsEmpty.forall_iff, List.Pairwise.nil, and_true]
          exact ⟨⟨by dsimp [r₀]; omega, by dsimp [r₀]; omega⟩, by omega, fun _ ↦ trivial⟩
        simp only [M, L, List.mem_filter, mem_openEdgeOrderList, true_and, decide_eq_true_eq,
          List.mem_cons, List.not_mem_nil, or_false]
        refine ⟨fun hbd ↦ ?_, by
          rintro (rfl | rfl | rfl)
          · exact ⟨le_rfl, by omega⟩
          · rw [hrH]; omega
          · rw [hrV']; omega⟩
        rcases (by omega : openEdgeRank m n e = r₀ ∨ openEdgeRank m n e = r₀ + 1 ∨
            openEdgeRank m n e = r₀ + 2) with h | h | h
        · exact Or.inl (openEdgeRank_injective m n h)
        · exact Or.inr (Or.inl (openEdgeRank_injective m n (h.trans hrH.symm)))
        · exact Or.inr (Or.inr (openEdgeRank_injective m n (h.trans hrV'.symm)))
      have hF_rank : ∀ e ∈ F, r₀ ≤ openEdgeRank m n e ∧ openEdgeRank m n e ≤ r₁ ∧
          (openEdgeRank m n e < r₀ + 3 ∨ openEdgeRank m n e = r₁) := fun e he ↦ by
        simp only [F, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact ⟨le_rfl, by omega, Or.inl (by omega)⟩
        · rw [hrH]; exact ⟨by omega, by omega, Or.inl (by omega)⟩
        · rw [hrV']; exact ⟨by omega, by omega, Or.inl (by omega)⟩
        · exact ⟨by omega, le_rfl, Or.inr rfl⟩
      have hflt_eq : ∀ (K : List (OpenLatticeEdge m n)), (∀ e ∈ K, e ∉ F) →
          K.filter (· ∈ E) = K.filter (· ∈ E') := fun K hK ↦
        List.filter_congr fun e he ↦ by simp [E', Finset.mem_symmDiff, hK e he]
      have hL1_eq : L1.filter (· ∈ E) = L1.filter (· ∈ E') := hflt_eq L1 fun e he hF ↦ by
        have hlt : openEdgeRank m n e < r₀ := by simpa using (List.mem_filter.mp he).2
        have := (hF_rank e hF).1; omega
      have hL2_eq : L2.filter (· ∈ E) = L2.filter (· ∈ E') := hflt_eq L2 fun e he hF ↦ by
        have hbd := (List.mem_filter.mp he).2; simp only [decide_eq_true_eq] at hbd
        rcases (hF_rank e hF).2.2 with h | h <;> omega
      have hL3_eq : L3.filter (· ∈ E) = L3.filter (· ∈ E') := hflt_eq L3 fun e he hF ↦ by
        have hgt : r₁ < openEdgeRank m n e := by simpa using (List.mem_filter.mp he).2
        have := (hF_rank e hF).2.1; omega
      have hL2_comm : Commute (((L2.filter (· ∈ E)).map (vergelesBondBivector site)).prod)
          (vergelesBondBivector site (Sum.inr (iMin, jMax))) := by
        refine Commute.list_prod_left _ _ fun A hA ↦ ?_
        rcases List.mem_map.mp hA with ⟨e, he, rfl⟩
        rcases List.mem_filter.mp he with ⟨heL2, heE⟩
        have hbd := (List.mem_filter.mp heL2).2; simp only [decide_eq_true_eq] at hbd heE
        refine bondBivector_comm_of_disjoint site ?_ ?_ ?_ ?_ <;>
          (cases e with
          | inl p =>
            simp only [openEdgeEndpoints, openEdgeRank, r₀, r₁, jPrev] at hbd ⊢
            have hp_lt : p.2.val < jMax.val := lt_of_le_of_ne (hno_above _ heE)
              (Fin.val_ne_of_ne fun h ↦ hno_vert_jMax p.1 (h ▸ heE))
            have hp_ge : jMax.val - 1 ≤ p.2.val := by
              by_contra hlt; push Not at hlt; nlinarith [p.1.isLt, iMin.isLt]
            have hi_gt : iMin.val + 1 < p.1.val := by
              rw [show p.2.val = jMax.val - 1 by omega] at hbd; omega
            intro heq; have h1 := congrArg (fun x ↦ x.1.val) heq
            have h2 := congrArg (fun x ↦ x.2.val) heq
            simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2; omega
          | inr p =>
            simp only [openEdgeEndpoints, openEdgeRank, r₀, r₁, jPrev] at hbd ⊢
            have hp_le : p.2.val ≤ jMax.val := hno_above _ heE
            have hp_lt : p.2.val < jMax.val := by
              by_contra hge; have hpj : p.2 = jMax := Fin.ext (by omega)
              exact hiMin_min p.1 (by rw [hpj] at hbd; omega) (hpj ▸ heE)
            intro heq; have h2 := congrArg (fun x ↦ x.2.val) heq
            simp only [Fin.val_castSucc] at h2; omega)
      have hM_core :
          (((M.filter (· ∈ E)).map (vergelesBondBivector site)).prod) *
            vergelesBondBivector site (Sum.inr (iMin, jMax)) =
          (((M.filter (· ∈ E')).map (vergelesBondBivector site)).prod) := by
        rw [hM_val]
        let va := (iMin.castSucc, jPrev.castSucc); let vb := (iMin.succ, jPrev.castSucc)
        let vc := (iMin.castSucc, jPrev.succ); let vd := (iMin.succ, jPrev.succ)
        have hiNext_cs : iNext.castSucc = iMin.succ := Fin.ext (by simp [iNext])
        have hbc : vergelesBondBivector site (Sum.inl (iNext, jPrev)) =
            kaufmanGamma k (site vb) * kaufmanGamma k (site vd) := by
          simp [vergelesBondBivector, openEdgeEndpoints, vb, vd, hiNext_cs]
        have hbd : vergelesBondBivector site (Sum.inr (iMin, jMax)) =
            kaufmanGamma k (site vc) * kaufmanGamma k (site vd) := by
          simp [vergelesBondBivector, openEdgeEndpoints, vc, vd, hjPrev_succ]
        have hac : site va ≠ site vc := site.injective.ne fun h ↦ by
          simpa [va, vc] using congrArg (fun p ↦ p.2.val) h
        have hbc' : site vb ≠ site vc := site.injective.ne fun h ↦ by
          simpa [vb, vc] using congrArg (fun p ↦ p.1.val) h
        have hcd : site vc ≠ site vd := site.injective.ne fun h ↦ by
          simpa [vc, vd] using congrArg (fun p ↦ p.1.val) h
        have hV_notE' : Sum.inl (iMin, jPrev) ∉ E' := by simp [E', F, Finset.mem_symmDiff, hV_mem]
        have hH_iff : Sum.inr (iMin, jPrev) ∈ E' ↔ Sum.inr (iMin, jPrev) ∉ E := by
          simp [E', F, Finset.mem_symmDiff]
        have hV'_iff : Sum.inl (iNext, jPrev) ∈ E' ↔ Sum.inl (iNext, jPrev) ∉ E := by
          simp [E', F, Finset.mem_symmDiff]
        have hcore := plaquette_four_cases hac hbc' hcd
          (decide (Sum.inr (iMin, jPrev) ∈ E)) (decide (Sum.inl (iNext, jPrev) ∈ E))
        by_cases hH : Sum.inr (iMin, jPrev) ∈ E <;> by_cases hV' : Sum.inl (iNext, jPrev) ∈ E <;>
          simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, hV_mem, hV_notE',
            hH, hV', hH_iff, hV'_iff, not_true_eq_false, not_false_eq_true, ↓reduceIte,
            List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
            hbc, hbd] at hcore ⊢ <;>
          simpa [vergelesBondBivector, openEdgeEndpoints, va, vb, vc, mul_assoc] using hcore
      unfold vergelesSubsetProd
      change (((L.filter (· ∈ E)).map (vergelesBondBivector site)).prod) =
        (((L.filter (· ∈ E')).map (vergelesBondBivector site)).prod)
      rw [hL_split]
      simp only [List.filter_append, List.map_append, List.prod_append, hL1_eq, hL2_eq, hL3_eq]
      have hS1_E' : Sum.inr (iMin, jMax) ∉ E' := by simp [E', F, Finset.mem_symmDiff, hiMin_mem]
      rw [show (((S1.filter (· ∈ E)).map (vergelesBondBivector site)).prod) =
            vergelesBondBivector site (Sum.inr (iMin, jMax)) by simp [hS1_val, hiMin_mem],
        show (((S1.filter (· ∈ E')).map (vergelesBondBivector site)).prod) = 1 by
            simp [hS1_val, hS1_E'], mul_one]
      have hcommP2 : (((L2.filter (· ∈ E')).map (vergelesBondBivector site)).prod) *
          vergelesBondBivector site (Sum.inr (iMin, jMax)) =
          vergelesBondBivector site (Sum.inr (iMin, jMax)) *
          (((L2.filter (· ∈ E')).map (vergelesBondBivector site)).prod) := by
        simpa [hL2_eq] using hL2_comm.eq
      calc _ = (((L1.filter (· ∈ E')).map (vergelesBondBivector site)).prod) *
                ((((M.filter (· ∈ E)).map (vergelesBondBivector site)).prod) *
                  (((L2.filter (· ∈ E')).map (vergelesBondBivector site)).prod *
                    vergelesBondBivector site (Sum.inr (iMin, jMax))) *
                  (((L3.filter (· ∈ E')).map (vergelesBondBivector site)).prod)) := by
                simp only [mul_assoc]
        _ = _ := by rw [hcommP2, ← mul_assoc, ← mul_assoc _ (vergelesBondBivector site _), hM_core]
                    simp only [mul_assoc]
    rw [hprod_eq]; exact ih _ hW_lt E' rfl hcl'

/-- Subset expansion of an ordered product $\prod_{x \in l} (a_x \cdot 1 + b_x f_x)$ over a
duplicate-free list `l`. -/
theorem list_prod_add_smul {α R : Type*} [DecidableEq α] [Ring R] [Algebra ℂ R]
    (a b : α → ℂ) (f : α → R) :
    ∀ l : List α, l.Nodup →
      (l.map fun x ↦ a x • (1 : R) + b x • f x).prod =
        ∑ S ∈ l.toFinset.powerset,
          ((∏ x ∈ l.toFinset \ S, a x) * (∏ x ∈ S, b x)) • ((l.filter (· ∈ S)).map f).prod := by
  intro l; induction l with
  | nil => intro _; simp
  | cons x tl ih =>
    intro hnd; rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.prod_cons, ih hnd.2, List.toFinset_cons]
    have hx_not : x ∉ tl.toFinset := by simpa using hnd.1
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, Finset.mul_sum, Finset.smul_sum,
        Finset.smul_sum, Finset.sum_image]
      · congr 1
        · refine Finset.sum_congr rfl fun S hS ↦ ?_
          have hxS : x ∉ S := fun h ↦ hx_not (Finset.mem_powerset.mp hS h)
          rw [show insert x tl.toFinset \ S = insert x (tl.toFinset \ S) by
                ext y; by_cases hy : y = x <;> simp [hy, hxS],
            Finset.prod_insert (fun h ↦ hx_not (Finset.mem_sdiff.mp h).1), smul_smul,
            List.filter_cons_of_neg (by simpa using hxS)]; congr 1; ring
        · refine Finset.sum_congr rfl fun S hS ↦ ?_
          have hxS : x ∉ S := fun h ↦ hx_not (Finset.mem_powerset.mp hS h)
          have hflt : tl.filter (· ∈ insert x S) = tl.filter (· ∈ S) :=
            List.filter_congr fun y hy ↦ by simp [show y ≠ x from fun h ↦ hnd.1 (h ▸ hy)]
          simp only [show insert x tl.toFinset \ insert x S = tl.toFinset \ S by
              ext y; by_cases hy : y = x <;> simp [hy, hx_not],
            Finset.prod_insert hxS, List.filter_cons,
            decide_eq_true (Finset.mem_insert_self x S), ↓reduceIte, hflt, List.map_cons,
            List.prod_cons, mul_smul_comm, smul_smul]; congr 1; ring
      · intro S₁ hS₁ S₂ hS₂ hEq
        have := congrArg (Finset.erase · x) hEq
        rwa [Finset.erase_insert (fun h ↦ hx_not (Finset.mem_powerset.mp hS₁ h)),
          Finset.erase_insert (fun h ↦ hx_not (Finset.mem_powerset.mp hS₂ h))] at this
    · rw [Finset.disjoint_left]; intro S hS1 hS2
      rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
      exact hx_not (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self x T))

private lemma vergelesSubsetProd_eq_gammaList {m n k : ℕ}
    (site : Fin (m + 1) × Fin (n + 1) ≃ Fin (2 * k)) (E : Finset (OpenLatticeEdge m n)) :
    let γlist : List (Fin (2 * k)) :=
      ((openEdgeOrderList m n).filter (· ∈ E)).flatMap fun e ↦
        [site (openEdgeEndpoints e).1, site (openEdgeEndpoints e).2]
    vergelesSubsetProd site E = (γlist.map (kaufmanGamma k)).prod ∧ Even γlist.length ∧
      ∀ v : Fin (m + 1) × Fin (n + 1), γlist.count (site v) = openVertexDeg E v := by
  classical
  dsimp only; refine ⟨?_, ?_, ?_⟩
  · unfold vergelesSubsetProd
    induction ((openEdgeOrderList m n).filter (· ∈ E)) with
    | nil => simp
    | cons e tl ih =>
      simp only [List.map_cons, List.prod_cons, List.flatMap_cons, List.map_append,
        List.prod_append, List.map_nil, List.prod_nil, mul_one, vergelesBondBivector]
      rw [ih, mul_assoc]
  · simp only [List.length_flatMap, List.map_const', List.sum_replicate, List.length_cons,
      List.length_nil, smul_eq_mul]
    exact ⟨((openEdgeOrderList m n).filter (· ∈ E)).length, by ring⟩
  · intro v
    have hcount_flat : ∀ l : List (OpenLatticeEdge m n),
        (l.flatMap fun e ↦ [site (openEdgeEndpoints e).1, site (openEdgeEndpoints e).2]).count
          (site v) =
        (l.filter fun e ↦ decide ((openEdgeEndpoints e).1 = v)).length +
        (l.filter fun e ↦ decide ((openEdgeEndpoints e).2 = v)).length := fun l ↦ by
      induction l with
      | nil => simp
      | cons e tl ih =>
        simp only [List.flatMap_cons, List.count_append, ih, List.count_cons, List.count_nil,
          List.filter_cons, beq_iff_eq, site.injective.eq_iff]
        by_cases h1 : (openEdgeEndpoints e).1 = v <;>
          by_cases h2 : (openEdgeEndpoints e).2 = v <;> simp [h1, h2] <;> omega
    rw [hcount_flat, List.filter_filter, List.filter_filter]
    have hlen_card : ∀ (P : OpenLatticeEdge m n → Prop) [DecidablePred P],
        ((openEdgeOrderList m n).filter fun e ↦ decide (P e) && decide (e ∈ E)).length =
          (E.filter P).card := fun P _ ↦ by
      rw [← show ((openEdgeOrderList m n).filter fun e ↦
            decide (P e) && decide (e ∈ E)).toFinset = E.filter P by
          ext e; simp [mem_openEdgeOrderList, and_comm],
        List.toFinset_card_of_nodup ((openEdgeOrderList_nodup m n).filter _)]
    rw [hlen_card, hlen_card, openVertexDeg]

/-- **Vergeles's exact finite-lattice Dirac-trace theorem** (eq. 5930 of `arXiv:2504.09661v1`):
for any `(m + 1) × (n + 1)` grid with $(m + 1)(n + 1) = 2k$,
$$Z_{m+1,n+1}(\theta) = 2^k (\cosh 2\theta)^{mn} \, \mathrm{Tr}(\mathscr{U}).$$ -/
theorem openLatticePartition_eq_trace_vergelesOrderedProd {m n k : ℕ}
    (site : Fin (m + 1) × Fin (n + 1) ≃ Fin (2 * k)) (θ : ℝ) :
    (openLatticePartition m n θ : ℂ) =
      (2 : ℂ) ^ k * (Real.cosh (2 * θ) : ℂ) ^ (m * n) *
        LinearMap.trace ℂ (QubitSpace k) (vergelesOrderedProd site θ) := by
  classical
  have h2k : (m + 1) * (n + 1) = 2 * k := by simpa using Fintype.card_congr site
  rw [openLatticePartition_highTemp_expansion, h2k]; unfold vergelesOrderedProd
  rw [list_prod_add_smul (fun _ ↦ (vergelesLambda θ : ℂ)) (fun _ ↦ (vergelesMu θ : ℂ)) _
    (openEdgeOrderList m n) (openEdgeOrderList_nodup m n), map_sum,
    show (openEdgeOrderList m n).toFinset = Finset.univ by ext e; simp [mem_openEdgeOrderList],
    Finset.powerset_univ]
  have hcard_univ : (Finset.univ : Finset (OpenLatticeEdge m n)).card = 2 * (m * n) := by
    simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, two_mul]
  have hterm : ∀ E : Finset (OpenLatticeEdge m n),
      LinearMap.trace ℂ (QubitSpace k)
        (((∏ _ ∈ Finset.univ \ E, (vergelesLambda θ : ℂ)) * (∏ _ ∈ E, (vergelesMu θ : ℂ))) •
          (((openEdgeOrderList m n).filter (· ∈ E)).map (vergelesBondBivector site)).prod) =
      (2 : ℂ) ^ k * ((vergelesLambda θ : ℂ) ^ (2 * (m * n)) *
        if IsOpenClosedLoop E then (Real.tanh θ : ℂ) ^ E.card else 0) := fun E ↦ by
    rw [map_smul, smul_eq_mul, Finset.prod_const, Finset.prod_const, Finset.card_sdiff,
      Finset.inter_univ, hcard_univ]
    change _ * LinearMap.trace ℂ (QubitSpace k) (vergelesSubsetProd site E) = _
    by_cases hcl : IsOpenClosedLoop E
    · rw [vergeles_closedLoop_prod_eq_one site E hcl, trace_one_qubitSpace]
      simp only [hcl, ↓reduceIte]
      have hcard : E.card ≤ 2 * (m * n) := by rw [← hcard_univ]; exact Finset.card_le_univ E
      have hmu : (vergelesMu θ : ℂ) = (vergelesLambda θ : ℂ) * (Real.tanh θ : ℂ) := by
        rw [← Complex.ofReal_mul, ← vergelesMu_div_vergelesLambda,
          mul_div_cancel₀ _ (vergelesLambda_pos θ).ne']
      rw [hmu, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hcard]; ring
    · simp only [hcl, ↓reduceIte, mul_zero]
      obtain ⟨v, hv⟩ : ∃ v, ¬Even (openVertexDeg E v) := by simpa [IsOpenClosedLoop] using hcl
      obtain ⟨hprod, heven, hcnt⟩ := vergelesSubsetProd_eq_gammaList site E
      rw [hprod, trace_prod_gamma_eq_zero_of_odd_count k _ (site v) heven
        (by rw [hcnt v]; exact Nat.not_even_iff_odd.mp hv), mul_zero]
  simp_rw [hterm, ← Finset.mul_sum]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sum, Complex.ofReal_ofNat]
  rw [show (∑ x : Finset (OpenLatticeEdge m n),
      ((if IsOpenClosedLoop x then Real.tanh θ ^ x.card else 0 : ℝ) : ℂ)) =
      ∑ x : Finset (OpenLatticeEdge m n),
        if IsOpenClosedLoop x then (Real.tanh θ : ℂ) ^ x.card else 0 from
      Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp]
  have hlam2 : (vergelesLambda θ : ℂ) ^ 2 * (Real.cosh (2 * θ) : ℂ) = (Real.cosh θ : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_pow]
    congr 1; rw [vergelesLambda_def, div_pow, Real.sq_sqrt (Real.cosh_pos (2 * θ)).le,
      div_mul_cancel₀ _ (Real.cosh_pos (2 * θ)).ne']
  have hpow_lam : ((vergelesLambda θ : ℂ) ^ (2 * (m * n))) * (Real.cosh (2 * θ) : ℂ) ^ (m * n) =
      ((Real.cosh θ : ℂ) ^ 2) ^ (m * n) := by rw [pow_mul, ← mul_pow, hlam2]
  rw [show (2 : ℂ) ^ (2 * k) = (2 : ℂ) ^ k * (2 : ℂ) ^ k by rw [← pow_add, two_mul], ← hpow_lam]
  ring

/-! ### 4. Rotation Operators, Spinor Conjugation & All-Orders Trace (Subsections 8.2.3–8.2.4) -/

/-- For an antisymmetric matrix $A^{\mathsf{T}} = -A$, $\mathscr{O} = e^A$ is orthogonal
(L6016–6019 of `arXiv:2504.09661v1`). -/
theorem exp_antisymm_orthog {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : Aᵀ = -A) :
    (NormedSpace.exp A)ᵀ * NormedSpace.exp A = 1 ∧
      NormedSpace.exp A * (NormedSpace.exp A)ᵀ = 1 := by
  rw [← Matrix.exp_transpose, hA]
  have hcomm : Commute (-A) A := by rw [Commute, SemiconjBy]; simp
  exact ⟨by rw [← Matrix.exp_add_of_commute (-A) A hcomm, neg_add_cancel, NormedSpace.exp_zero],
    by rw [← Matrix.exp_add_of_commute A (-A) hcomm.symm, add_neg_cancel, NormedSpace.exp_zero]⟩

/-- Orthogonality of eigenvectors of an orthogonal matrix (eq. 6030 of `arXiv:2504.09661v1`):
$(1 - \lambda \mu) (v \cdot u) = 0$. -/
theorem orthog_eigenvector_dot_eq_zero {d : ℕ} {O : Matrix (Fin d) (Fin d) ℂ}
    (hO : Oᵀ * O = 1) {u v : Fin d → ℂ} {lam mu : ℂ}
    (hu : O *ᵥ u = lam • u) (hv : O *ᵥ v = mu • v) :
    (1 - lam * mu) * dotProduct v u = 0 := by
  have h1 : dotProduct v u = dotProduct (O *ᵥ v) (O *ᵥ u) := by
    calc dotProduct v u = dotProduct v ((Oᵀ * O) *ᵥ u) := by rw [hO, Matrix.one_mulVec]
      _ = dotProduct (O *ᵥ v) (O *ᵥ u) := by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hu, hv, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h1
  linear_combination h1

/-- Reciprocal eigenvalue pairing for orthogonal matrices (L6032 of `arXiv:2504.09661v1`). -/
theorem orthog_eigenvalue_inv {d : ℕ} {O : Matrix (Fin d) (Fin d) ℂ}
    (hO : Oᵀ * O = 1) {lam : ℂ} (hlam : ∃ u : Fin d → ℂ, u ≠ 0 ∧ O *ᵥ u = lam • u) :
    lam ≠ 0 ∧ ∃ w : Fin d → ℂ, w ≠ 0 ∧ O *ᵥ w = lam⁻¹ • w := by
  rcases hlam with ⟨u, hu0, hu⟩
  have hlam_ne : lam ≠ 0 := by
    rintro rfl; rw [zero_smul] at hu
    exact hu0 (by calc u = (Oᵀ * O) *ᵥ u := by rw [hO, Matrix.one_mulVec]
      _ = 0 := by rw [← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero])
  refine ⟨hlam_ne, ?_⟩
  have hdet_zero : (O - lam • (1 : Matrix (Fin d) (Fin d) ℂ)).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp
      ⟨u, hu0, by rw [Matrix.sub_mulVec, hu, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]⟩
  have hfactor : O - lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ) =
      (-lam⁻¹) • (O * (Oᵀ - lam • (1 : Matrix (Fin d) (Fin d) ℂ))) := by
    rw [mul_sub, mul_eq_one_comm.mp hO, mul_smul_comm, mul_one, smul_sub, smul_smul, neg_mul,
      inv_mul_cancel₀ hlam_ne, neg_smul, neg_smul, one_smul, sub_neg_eq_add, add_comm,
      sub_eq_add_neg]
  have hdet_inv : (O - lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)).det = 0 := by
    rw [hfactor, Matrix.det_smul, Matrix.det_mul,
      show Oᵀ - lam • (1 : Matrix (Fin d) (Fin d) ℂ) =
        (O - lam • (1 : Matrix (Fin d) (Fin d) ℂ))ᵀ by simp,
      Matrix.det_transpose, hdet_zero, mul_zero, mul_zero]
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_inv
  exact ⟨w, hw0, sub_eq_zero.mp (by simpa [Matrix.sub_mulVec, Matrix.smul_mulVec] using hw)⟩

/-- Spinor Lie-algebra generator $\mathcal{A}(A) = \frac{1}{4} \sum_{x, y} A_{xy} \gamma_x \gamma_y$
(eq. 6036 of `arXiv:2504.09661v1`). -/
noncomputable def vergelesSpinGen (k : ℕ) (A : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ) :
    QubitSpace k →ₗ[ℂ] QubitSpace k :=
  (1 / 4 : ℂ) • ∑ x : Fin (2 * k), ∑ y : Fin (2 * k),
    A x y • (kaufmanGamma k x * kaufmanGamma k y)

/-- Definitional formula for `vergelesSpinGen`. -/
theorem vergelesSpinGen_def (k : ℕ) (A : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ) :
    vergelesSpinGen k A =
      (1 / 4 : ℂ) • ∑ x : Fin (2 * k), ∑ y : Fin (2 * k),
        A x y • (kaufmanGamma k x * kaufmanGamma k y) := by rfl

/-- Infinitesimal spinor-vector commutator $[\mathcal{A}(A), \gamma_z] = \sum_x A_{xz}\gamma_x$
for antisymmetric $A^{\mathsf{T}} = -A$ (eqs. 6039–6044 of `arXiv:2504.09661v1`). -/
theorem vergelesSpinGen_commutator {k : ℕ} {A : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ}
    (hA : Aᵀ = -A) (z : Fin (2 * k)) :
    vergelesSpinGen k A * kaufmanGamma k z - kaufmanGamma k z * vergelesSpinGen k A =
      ∑ x : Fin (2 * k), A x z • kaufmanGamma k x := by
  rw [vergelesSpinGen_def, smul_mul_assoc, mul_smul_comm, ← smul_sub, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hinner : ∀ x : Fin (2 * k),
      (∑ y, A x y • (kaufmanGamma k x * kaufmanGamma k y)) * kaufmanGamma k z -
      kaufmanGamma k z * (∑ y, A x y • (kaufmanGamma k x * kaufmanGamma k y)) =
      (2 : ℂ) • (A x z • kaufmanGamma k x) -
      if x = z then ∑ y, (2 : ℂ) • (A z y • kaufmanGamma k y) else 0 := fun x ↦ by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hterm : ∀ y : Fin (2 * k),
        (A x y • (kaufmanGamma k x * kaufmanGamma k y)) * kaufmanGamma k z -
        kaufmanGamma k z * (A x y • (kaufmanGamma k x * kaufmanGamma k y)) =
        (if y = z then (2 : ℂ) • (A x y • kaufmanGamma k x) else 0) -
        (if x = z then (2 : ℂ) • (A x y • kaufmanGamma k y) else 0) := fun y ↦ by
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub,
        show (kaufmanGamma k x * kaufmanGamma k y) * kaufmanGamma k z -
            kaufmanGamma k z * (kaufmanGamma k x * kaufmanGamma k y) =
            kaufmanGamma k x * (kaufmanGamma k y * kaufmanGamma k z +
              kaufmanGamma k z * kaufmanGamma k y) -
            (kaufmanGamma k x * kaufmanGamma k z + kaufmanGamma k z * kaufmanGamma k x) *
              kaufmanGamma k y by rw [mul_add, add_mul, mul_assoc, mul_assoc, mul_assoc]; abel,
        kaufmanGamma_anticomm, kaufmanGamma_anticomm, smul_sub]
      congr 1 <;> (split_ifs <;> simp [smul_smul, mul_comm])
    simp_rw [hterm, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_ite_eq' Finset.univ z]; simp
    · split_ifs with hxz <;> [subst hxz; skip] <;> simp
  simp_rw [hinner, Finset.sum_sub_distrib]
  have hsum2 : (∑ x : Fin (2 * k),
      if x = z then ∑ y, (2 : ℂ) • (A z y • kaufmanGamma k y) else 0) =
      ∑ x : Fin (2 * k), (-2 : ℂ) • (A x z • kaufmanGamma k x) := by
    rw [Finset.sum_ite_eq' Finset.univ z]; simp only [Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hzx : A z x = -A x z := by simpa using congrArg (fun M : Matrix _ _ ℂ ↦ M x z) hA
    rw [hzx, neg_smul, smul_neg, neg_smul]
  rw [hsum2, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ by
    rw [neg_smul, sub_neg_eq_add, smul_smul, ← add_smul, smul_smul]; congr 1; ring

/-- Finite spinor-vector conjugation identity (eqs. 6053 and 6061 of `arXiv:2504.09661v1`):
for antisymmetric $A^{\mathsf{T}} = -A$ and any $\theta \in \mathbb{C}$,
$$e^{\theta \mathcal{A}(A)} \gamma_z e^{-\theta \mathcal{A}(A)} =
  \sum_x (e^{\theta A})_{xz} \gamma_x.$$ -/
theorem vergelesSpinGen_exp_conj {k : ℕ} {A : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ}
    (hA : Aᵀ = -A) (θ : ℂ) (z : Fin (2 * k)) :
    NormedSpace.exp (θ • (vergelesSpinGen k A).toContinuousLinearMap) *
      (kaufmanGamma k z).toContinuousLinearMap *
      NormedSpace.exp (-(θ • (vergelesSpinGen k A).toContinuousLinearMap)) =
      ∑ x : Fin (2 * k),
        (NormedSpace.exp (θ • A)) x z • (kaufmanGamma k x).toContinuousLinearMap := by
  suffices h1 : ∀ B : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ, Bᵀ = -B →
      NormedSpace.exp (vergelesSpinGen k B).toContinuousLinearMap *
        (kaufmanGamma k z).toContinuousLinearMap *
        NormedSpace.exp (-(vergelesSpinGen k B).toContinuousLinearMap) =
        ∑ x : Fin (2 * k), (NormedSpace.exp B) x z • (kaufmanGamma k x).toContinuousLinearMap by
    have hgen : vergelesSpinGen k (θ • A) = θ • vergelesSpinGen k A := by
      simp only [vergelesSpinGen_def, Matrix.smul_apply, smul_eq_mul]
      simp_rw [← smul_smul, ← Finset.smul_sum]; rw [smul_comm]
    simpa [hgen, map_smul] using h1 (θ • A) (by rw [Matrix.transpose_smul, hA, smul_neg])
  intro B hB
  open scoped Matrix.Norms.Operator in
  let 𝒜 : QubitSpace k →L[ℂ] QubitSpace k := (vergelesSpinGen k B).toContinuousLinearMap
  let γ : Fin (2 * k) → (QubitSpace k →L[ℂ] QubitSpace k) :=
    fun x ↦ (kaufmanGamma k x).toContinuousLinearMap
  let Emat : ℝ → Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ := fun t ↦ NormedSpace.exp ((t : ℂ) • B)
  let M : ℝ → QubitSpace k →L[ℂ] QubitSpace k := fun t ↦ ∑ x : Fin (2 * k), Emat t x z • γ x
  let f : ℝ → QubitSpace k →L[ℂ] QubitSpace k :=
    fun t ↦ NormedSpace.exp ((-(t : ℂ)) • 𝒜) * M t * NormedSpace.exp ((t : ℂ) • 𝒜)
  have hcomm : ∀ w : Fin (2 * k), 𝒜 * γ w - γ w * 𝒜 = ∑ x : Fin (2 * k), B x w • γ x := fun w ↦
    ContinuousLinearMap.ext fun ψ ↦ by
      simpa [𝒜, γ, LinearMap.sum_apply] using
        LinearMap.congr_fun (vergelesSpinGen_commutator hB w) ψ
  have hderiv_M : ∀ t : ℝ, HasDerivAt M (∑ x : Fin (2 * k), (B * Emat t) x z • γ x) t := fun t ↦ by
    refine HasDerivAt.fun_sum fun x _ ↦ ?_
    let ev : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ →L[ℝ] ℂ :=
      { toFun := fun P ↦ P x z, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ by simp,
        cont := continuous_apply_apply x z }
    exact (ev.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_ofReal_smul B t)).smul_const (γ x)
  have hderiv_f : ∀ t : ℝ, HasDerivAt f 0 t := fun t ↦ by
    have hL : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-(s : ℂ)) • 𝒜))
        ((-𝒜) * NormedSpace.exp ((-(t : ℂ)) • 𝒜)) t := by
      have h1 := hasDerivAt_exp_ofReal_smul (-𝒜) t
      simp_rw [show ∀ s : ℝ, ((s : ℂ) • (-𝒜)) = (-(s : ℂ)) • 𝒜 from
        fun s ↦ ContinuousLinearMap.ext fun ψ ↦ by simp [smul_neg, neg_smul]] at h1; exact h1
    have hLR : HasDerivAt f
        (((-𝒜) * NormedSpace.exp ((-(t : ℂ)) • 𝒜) * M t +
          NormedSpace.exp ((-(t : ℂ)) • 𝒜) * ∑ x, (B * Emat t) x z • γ x) *
          NormedSpace.exp ((t : ℂ) • 𝒜) +
        NormedSpace.exp ((-(t : ℂ)) • 𝒜) * M t * (𝒜 * NormedSpace.exp ((t : ℂ) • 𝒜))) t :=
      (hL.mul (hderiv_M t)).mul (hasDerivAt_exp_ofReal_smul 𝒜 t)
    have hcommL : (-𝒜) * NormedSpace.exp ((-(t : ℂ)) • 𝒜) =
        NormedSpace.exp ((-(t : ℂ)) • 𝒜) * (-𝒜) :=
      (show Commute (-𝒜) ((-(t : ℂ)) • 𝒜) by
        rw [Commute, SemiconjBy, clm_mul_smul, clm_smul_mul]
        exact congrArg ((-(t : ℂ)) • ·) (ContinuousLinearMap.ext fun ψ ↦ by simp)).exp_right.eq
    have hcommM : 𝒜 * M t - M t * 𝒜 = ∑ x, (B * Emat t) x z • γ x := by
      simp only [M, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      have hstep : ∀ w : Fin (2 * k), 𝒜 * (Emat t w z • γ w) - (Emat t w z • γ w) * 𝒜 =
          ∑ x, (B x w * Emat t w z) • γ x := fun w ↦ by
        rw [clm_mul_smul, clm_smul_mul,
          show Emat t w z • (𝒜 * γ w) - Emat t w z • (γ w * 𝒜) =
            Emat t w z • (𝒜 * γ w - γ w * 𝒜) from
            ContinuousLinearMap.ext fun ψ ↦ by simp [smul_sub],
          hcomm w, Finset.smul_sum]
        exact Finset.sum_congr rfl fun x _ ↦
          ContinuousLinearMap.ext fun ψ ↦ by simp [smul_smul, mul_comm]
      simp_rw [hstep]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.sum_smul, Matrix.mul_apply]
    have hzero : ((-𝒜) * NormedSpace.exp ((-(t : ℂ)) • 𝒜) * M t +
          NormedSpace.exp ((-(t : ℂ)) • 𝒜) * ∑ x, (B * Emat t) x z • γ x) *
          NormedSpace.exp ((t : ℂ) • 𝒜) +
        NormedSpace.exp ((-(t : ℂ)) • 𝒜) * M t * (𝒜 * NormedSpace.exp ((t : ℂ) • 𝒜)) = 0 := by
      rw [hcommL]
      calc _ = NormedSpace.exp ((-(t : ℂ)) • 𝒜) *
                ((-𝒜) * M t + M t * 𝒜 + ∑ x, (B * Emat t) x z • γ x) *
                NormedSpace.exp ((t : ℂ) • 𝒜) := by simp only [mul_add, add_mul, mul_assoc]; abel
        _ = 0 := by
            rw [← hcommM, show (-𝒜) * M t + M t * 𝒜 + (𝒜 * M t - M t * 𝒜) = 0 from
              ContinuousLinearMap.ext fun ψ ↦ by simp, mul_zero, zero_mul]
    rwa [hzero] at hLR
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hderiv_f t).differentiableAt)
    (fun t ↦ (hderiv_f t).deriv) 1 0
  have hf0 : f 0 = γ z := by
    simp only [f, M, Emat, Complex.ofReal_zero, neg_zero,
      show (0 : ℂ) • 𝒜 = 0 from ContinuousLinearMap.ext fun _ ↦ zero_smul ℂ _, zero_smul,
      NormedSpace.exp_zero, Matrix.one_apply, one_mul, mul_one]
    rw [Finset.sum_eq_single z]
    · exact ContinuousLinearMap.ext fun ψ ↦ by simp
    · intro x _ hxz; exact ContinuousLinearMap.ext fun ψ ↦ by simp [hxz]
    · intro h; exact absurd (Finset.mem_univ z) h
  have hf1 : NormedSpace.exp (-𝒜) * M 1 * NormedSpace.exp 𝒜 = γ z := by
    simpa only [f, Complex.ofReal_one,
      show (-(1 : ℂ)) • 𝒜 = -𝒜 from ContinuousLinearMap.ext fun ψ ↦ neg_one_smul ℂ (𝒜 ψ),
      show (1 : ℂ) • 𝒜 = 𝒜 from ContinuousLinearMap.ext fun ψ ↦ one_smul ℂ (𝒜 ψ)]
      using hconst.trans hf0
  have hinv : NormedSpace.exp 𝒜 * NormedSpace.exp (-𝒜) = 1 := by
    rw [← clm_exp_add_of_commute (Commute.refl 𝒜).neg_right, add_neg_cancel, NormedSpace.exp_zero]
  calc NormedSpace.exp 𝒜 * γ z * NormedSpace.exp (-𝒜)
      = (NormedSpace.exp 𝒜 * NormedSpace.exp (-𝒜)) * M 1 *
          (NormedSpace.exp 𝒜 * NormedSpace.exp (-𝒜)) := by rw [← hf1]; simp [mul_assoc]
    _ = ∑ x : Fin (2 * k), (NormedSpace.exp B) x z • γ x := by simp [hinv, M, Emat]

/-- Inverse spinor conjugation (eq. 6071 of `arXiv:2504.09661v1`):
$\mathscr{U}^{-1} \gamma_x \mathscr{U} = \sum_y (e^\omega)_{xy} \gamma_y$. -/
theorem vergelesSpinGen_inv_conj {k : ℕ} {ω : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ}
    (hω : ωᵀ = -ω) (x : Fin (2 * k)) :
    NormedSpace.exp (-(vergelesSpinGen k ω).toContinuousLinearMap) *
      (kaufmanGamma k x).toContinuousLinearMap *
      NormedSpace.exp (vergelesSpinGen k ω).toContinuousLinearMap =
      ∑ y : Fin (2 * k), (NormedSpace.exp ω) x y • (kaufmanGamma k y).toContinuousLinearMap := by
  have h := vergelesSpinGen_exp_conj hω (-1) x
  rw [show ((-1 : ℂ) • (vergelesSpinGen k ω).toContinuousLinearMap) =
        -(vergelesSpinGen k ω).toContinuousLinearMap from
      ContinuousLinearMap.ext fun ψ ↦ neg_one_smul ℂ _,
    neg_neg, neg_one_smul] at h
  rw [h, ← hω, Matrix.exp_transpose]; rfl

end Papers.arxiv_2504_09661
