module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demian Banakh, Lorenzo Ciardo, Marcin
   Kozik, Jan Tułowiecki, "Classical Simulation of Quantum CSP Strategies", arXiv:2503.23206
   (v1), https://arxiv.org/abs/2503.23206v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23206.BipartiteSimulation
public import TauCeti.Analysis.InnerProductSpace.Complexification

import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Real Hilbert-Space Quantum CSP Strategies and Complexification Simulation

This module formalizes projective measurements, quantum structures, and maximally entangled and
arbitrary-state bipartite quantum strategies over finite-dimensional real Hilbert spaces $H$,
proves the real quantum CSP homomorphism characterization under standard Lean axioms, embeds real
quantum strategies into complex quantum strategies of the same Hilbert-space dimension via the
Hilbert-space complexification $H \hookrightarrow H_{\mathbb{C}}$
(`WithLp 2 (TauCeti.Complexification H)`), and deduces the classical communication simulation
theorems for real quantum strategies.

## Main declarations

- `Papers.arxiv_2503_23206.RealPVM`, `Papers.arxiv_2503_23206.RealPVM.single`,
  `Papers.arxiv_2503_23206.RealPVM.map`
- `Papers.arxiv_2503_23206.realQuantumStructure`,
  `Papers.arxiv_2503_23206.RealQuantumStrategy`,
  `Papers.arxiv_2503_23206.RealQuantumStrategy.IsWinning`,
  `Papers.arxiv_2503_23206.realQuantumCSP`,
  `Papers.arxiv_2503_23206.thm_real_quantum_csp_is_csp`
- `Papers.arxiv_2503_23206.RealBipartiteQuantumStrategy`,
  `Papers.arxiv_2503_23206.RealBipartiteQuantumStrategy.IsWinning`,
  `Papers.arxiv_2503_23206.realBipartiteQuantumCSP`
- `Papers.arxiv_2503_23206.complexifyRealOp`,
  `Papers.arxiv_2503_23206.RealPVM.complexify`,
  `Papers.arxiv_2503_23206.hom_realQuantumStructure_to_complexification`,
  `Papers.arxiv_2503_23206.realQuantumCSP_subset_complexification`,
  `Papers.arxiv_2503_23206.realBipartiteQuantumCSP_subset_complexification`,
  `Papers.arxiv_2503_23206.finrank_complexification_eq`
- `Papers.arxiv_2503_23206.thm_real_main_alice_general`,
  `Papers.arxiv_2503_23206.thm_real_main_bob_general`,
  `Papers.arxiv_2503_23206.thm_real_main_digraphs`

## Source correspondence

- Section 2.2 (`\label{subsec_quantum_strategies}`, real Hilbert spaces $\mathbb{H} \cong
  \mathbb{R}^d$), Theorem 2, combined via
  $\dim_{\mathbb{C}}(H_{\mathbb{C}}) = \dim_{\mathbb{R}}(H)$ with
  `\label{thm_main_alice_general}`, and
  `\label{thm_main_digraphs}` (`arXiv:2503.23206v1`).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace TensorProduct

namespace Papers.arxiv_2503_23206

/-! ## Section 1: Real Projective Measurements (`RealPVM`) -/

section RealStarProjectionLemmas

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private lemma isStarProjection_real_symm {P : H →ₗ[ℝ] H} (hP : IsStarProjection P) (u v : H) :
    ⟪P u, v⟫_ℝ = ⟪u, P v⟫_ℝ := by
  have hadj : LinearMap.adjoint P = P := hP.isSelfAdjoint
  rw [← LinearMap.adjoint_inner_right, hadj]

private lemma isStarProjection_real_inner_apply_eq_norm_sq {P : H →ₗ[ℝ] H}
    (hP : IsStarProjection P) (v : H) : ⟪v, P v⟫_ℝ = ‖P v‖ ^ 2 := by
  calc
    ⟪v, P v⟫_ℝ = ⟪v, (P * P) v⟫_ℝ := by rw [hP.isIdempotentElem.eq]
    _ = ⟪P v, P v⟫_ℝ := (isStarProjection_real_symm hP v (P v)).symm
    _ = ‖P v‖ ^ 2 := real_inner_self_eq_norm_sq (P v)

/-- For two self-adjoint projections $P, Q : H \to_{\mathbb{R}} H$, $\mathrm{Tr}(P Q) = 0$ if and
only if $P Q = 0$. -/
theorem isStarProjection_real_trace_mul_eq_zero_iff {P Q : H →ₗ[ℝ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    LinearMap.trace ℝ H (P * Q) = 0 ↔ P * Q = 0 := by
  refine ⟨fun htr => ?_, fun h0 => by simp [h0]⟩
  have htr' : LinearMap.trace ℝ H (Q * (P * Q)) = 0 := by
    rw [LinearMap.trace_mul_comm ℝ Q (P * Q), mul_assoc, hQ.isIdempotentElem.eq, htr]
  let b := stdOrthonormalBasis ℝ H
  rw [LinearMap.trace_eq_sum_inner (Q * (P * Q)) b] at htr'
  have hsum : ∑ i, ‖P (Q (b i))‖ ^ 2 = 0 := by
    convert htr' using 2 with i
    exact (isStarProjection_real_inner_apply_eq_norm_sq hP (Q (b i))).symm.trans
      (isStarProjection_real_symm hQ (b i) ((P * Q) (b i)))
  have hall : ∀ i, (P * Q) (b i) = 0 := fun i =>
    norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hsum i (Finset.mem_univ i)))
  exact b.toBasis.ext fun i => by simp [hall i]

/-- The trace of a self-adjoint projection $P : H \to_{\mathbb{R}} H$ vanishes iff $P = 0$. -/
theorem isStarProjection_real_trace_eq_zero_iff {P : H →ₗ[ℝ] H} (hP : IsStarProjection P) :
    LinearMap.trace ℝ H P = 0 ↔ P = 0 := by
  simpa using isStarProjection_real_trace_mul_eq_zero_iff hP
    (by simp : IsStarProjection (1 : H →ₗ[ℝ] H))

end RealStarProjectionLemmas

/-- A projection-valued measurement $\mathcal{E} \in \mathrm{PVM}_H(U)$ on a finite-dimensional
real Hilbert space $H$ with finite outcome set $U$. -/
@[ext]
structure RealPVM (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (U : Type*) [Fintype U] where
  /-- The real projector family indexed by outcomes $u \in U$. -/
  E : U → (H →ₗ[ℝ] H)
  /-- Each outcome operator $E_u$ is a self-adjoint projection. -/
  isStarProjection : ∀ u : U, IsStarProjection (E u)
  /-- Distinct outcomes have mutually orthogonal projectors: $E_u E_v = 0$ for $u \neq v$. -/
  mul_eq_zero : ∀ ⦃u v : U⦄, u ≠ v → E u * E v = 0
  /-- The projectors sum over $U$ to the identity operator. -/
  sum_eq_one : ∑ u : U, E u = 1

namespace RealPVM

section Basic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable {U : Type*} [Fintype U] (P : RealPVM H U)

/-- Each projector $E_u$ of a real PVM is self-adjoint (`IsSelfAdjoint`). -/
theorem isSelfAdjoint (u : U) : IsSelfAdjoint (P.E u) := (P.isStarProjection u).isSelfAdjoint

/-- Each projector $E_u$ of a real PVM is idempotent ($E_u E_u = E_u$). -/
@[simp] theorem mul_self (u : U) : P.E u * P.E u = P.E u :=
  (P.isStarProjection u).isIdempotentElem.eq

/-- Product of two filtered sums of projectors from the same real PVM equals the sum over the
conjunction of the filters. -/
theorem sum_filter_mul_sum_filter (p q : U → Prop) [DecidablePred p] [DecidablePred q] :
    (∑ u with p u, P.E u) * (∑ v with q v, P.E v) = ∑ u with p u ∧ q u, P.E u := by
  classical
  rw [Finset.sum_mul]
  have h1 : ∀ u ∈ Finset.univ.filter p,
      P.E u * (∑ v with q v, P.E v) = if q u then P.E u else 0 := by
    intro u _; rw [Finset.mul_sum]; split_ifs with hqu
    · rw [Finset.sum_eq_single u (fun v _ hvu => P.mul_eq_zero hvu.symm)
        (fun hu => (hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hqu⟩)).elim)]
      exact P.mul_self u
    · refine Finset.sum_eq_zero fun v hv => P.mul_eq_zero fun h => ?_
      exact hqu (h ▸ (Finset.mem_filter.mp hv).2)
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.filter_filter]

end Basic

/-- The deterministic point-mass real PVM concentrated at a single outcome $u_0 \in U$. -/
def single (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {U : Type*} [Fintype U] [DecidableEq U] (u₀ : U) : RealPVM H U where
  E u := if u = u₀ then 1 else 0
  isStarProjection u := by split_ifs <;> simp
  mul_eq_zero u v huv := by split_ifs with hu hv <;> subst_vars <;> simp at huv ⊢
  sum_eq_one := by simp

@[simp] lemma single_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {U : Type*} [Fintype U] [DecidableEq U] (u₀ u : U) :
    (RealPVM.single H u₀).E u = if u = u₀ then 1 else 0 := by rfl

/-- Pushforward $f_*(\mathcal{E}) \in \mathrm{PVM}_H(V)$ of a real PVM along $f : U \to V$. -/
def map {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (f : U → V) (P : RealPVM H U) : RealPVM H V where
  E v := ∑ u : U with f u = v, P.E u
  isStarProjection v := by
    rw [isStarProjection_iff]; refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem, P.sum_filter_mul_sum_filter]
      exact Finset.sum_congr (by ext u; simp) fun _ _ => rfl
    · rw [IsSelfAdjoint, star_sum]; exact Finset.sum_congr rfl fun u _ => P.isSelfAdjoint u
  mul_eq_zero v₁ v₂ hv := by
    rw [P.sum_filter_mul_sum_filter]; refine Finset.sum_eq_zero fun u hu => ?_
    rcases (Finset.mem_filter.mp hu).2 with ⟨h₁, h₂⟩; exact (hv (h₁.symm.trans h₂)).elim
  sum_eq_one :=
    (Finset.sum_fiberwise_of_maps_to (fun u _ => Finset.mem_univ (f u)) P.E).trans P.sum_eq_one

@[simp] lemma map_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (f : U → V) (P : RealPVM H U) (v : V) :
    (P.map f).E v = ∑ u : U with f u = v, P.E u := by rfl

end RealPVM

/-! ## Section 2: Real Quantum Structures, Strategies, and CSP Characterization -/

section RealQuantumDefinitions

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- The real quantum structure $\mathbf{Y}^H$ associated with a finite $\sigma$-structure
$\mathbf{Y}$ and a finite-dimensional real Hilbert space $H$. -/
@[expose] def realQuantumStructure {σ : RelSignature} (Y : RelStructure σ)
    [Fintype Y.Carrier] [DecidableEq Y.Carrier] : RelStructure σ where
  Carrier := RealPVM H Y.Carrier
  rel R := { E_tuple : Fin (σ.arity R) → RealPVM H Y.Carrier |
    ∃ F : RealPVM H (Fin (σ.arity R) → Y.Carrier),
      (∀ y, y ∉ Y.rel R → F.E y = 0) ∧
      (∀ (i : Fin (σ.arity R)) (y : Y.Carrier),
        (E_tuple i).E y = ∑ z : Fin (σ.arity R) → Y.Carrier with z i = y, F.E z) }

@[simp] lemma realQuantumStructure_carrier {σ : RelSignature} (Y : RelStructure σ)
    [Fintype Y.Carrier] [DecidableEq Y.Carrier] :
    (realQuantumStructure H Y).Carrier = RealPVM H Y.Carrier := rfl

/-- A maximally entangled real quantum strategy for the $\mathbf{X}, \mathbf{Y}$ game over $H$. -/
structure RealQuantumStrategy {σ : RelSignature} (X Y : RelStructure σ) [Fintype Y.Carrier] where
  /-- Variable measurements $\mathcal{B}^{(x)} \in \mathrm{PVM}_H(Y)$. -/
  B : X.Carrier → RealPVM H Y.Carrier
  /-- Constraint-tuple measurements
  $\mathcal{A}^{(R, \mathbf{x})} \in \mathrm{PVM}_H(Y^{\mathrm{ar}(R)})$. -/
  A : (R : σ.Symbol) → (Fin (σ.arity R) → X.Carrier) → RealPVM H (Fin (σ.arity R) → Y.Carrier)

/-- An arbitrary-state bipartite real quantum strategy over $H$. -/
structure RealBipartiteQuantumStrategy {σ : RelSignature} (X Y : RelStructure σ)
    [Fintype Y.Carrier] where
  /-- Shared normalized bipartite real quantum state $\psi \in H \otimes_{\mathbb{R}} H$. -/
  psi : H ⊗[ℝ] H
  /-- Unit-norm condition $\|\psi\| = 1$. -/
  norm_psi : ‖psi‖ = 1
  /-- Bob's variable measurements $\mathcal{B}^{(x)} \in \mathrm{PVM}_H(Y)$. -/
  B : X.Carrier → RealPVM H Y.Carrier
  /-- Alice's constraint measurements
  $\mathcal{A}^{(R, \mathbf{x})} \in \mathrm{PVM}_H(Y^{\mathrm{ar}(R)})$. -/
  A : (R : σ.Symbol) → (Fin (σ.arity R) → X.Carrier) → RealPVM H (Fin (σ.arity R) → Y.Carrier)

end RealQuantumDefinitions

section RealQuantumWinning

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

@[simp, grind =]
lemma mem_realQuantumStructure_rel_iff {σ : RelSignature} (Y : RelStructure σ)
    [Fintype Y.Carrier] [DecidableEq Y.Carrier] (R : σ.Symbol)
    (E_tuple : Fin (σ.arity R) → (realQuantumStructure H Y).Carrier) :
    E_tuple ∈ (realQuantumStructure H Y).rel R ↔
      ∃ F : RealPVM H (Fin (σ.arity R) → Y.Carrier),
        (∀ y, y ∉ Y.rel R → F.E y = 0) ∧
        (∀ (i : Fin (σ.arity R)) (y : Y.Carrier),
          (E_tuple i).E y = ∑ z : Fin (σ.arity R) → Y.Carrier with z i = y, F.E z) := Iff.rfl

private theorem real_pvm_mul_eq_zero_iff_eq_sum_filter {Y : Type*} [Fintype Y] [DecidableEq Y]
    {r : ℕ} (E : RealPVM H Y) (F : RealPVM H (Fin r → Y)) (i : Fin r) :
    (∀ (y : Y) (z : Fin r → Y), z i ≠ y → E.E y * F.E z = 0) ↔
      (∀ y : Y, E.E y = ∑ z : Fin r → Y with z i = y, F.E z) := by
  refine ⟨fun horth y => ?_, fun hsum y z hzy => ?_⟩
  · have hFz : ∀ z : Fin r → Y, E.E (z i) * F.E z = F.E z := fun z => by
      have h1 : (∑ y' : Y, E.E y') * F.E z = F.E z := by rw [E.sum_eq_one, one_mul]
      rwa [Finset.sum_mul, Finset.sum_eq_single (z i) (fun y' _ hyz => horth y' z hyz.symm)
        (fun h => (h (Finset.mem_univ _)).elim)] at h1
    rw [← mul_one (E.E y), ← F.sum_eq_one, Finset.mul_sum,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : Fin r → Y => z i = y),
      Finset.sum_eq_zero fun z hz => horth y z (Finset.mem_filter.mp hz).2, add_zero]
    exact Finset.sum_congr rfl fun z hz => by rw [← (Finset.mem_filter.mp hz).2, hFz z]
  · rw [hsum y, Finset.sum_mul]
    refine Finset.sum_eq_zero fun w hw => F.mul_eq_zero fun h => ?_
    exact hzy (h ▸ (Finset.mem_filter.mp hw).2)

/-- Winning condition for a maximally entangled real quantum strategy via real operator traces. -/
def RealQuantumStrategy.IsWinning {σ : RelSignature} {X Y : RelStructure σ} [Fintype Y.Carrier]
    (S : RealQuantumStrategy H X Y) : Prop :=
  ∀ (R : σ.Symbol) (x : Fin (σ.arity R) → X.Carrier), x ∈ X.rel R →
    (∀ y : Fin (σ.arity R) → Y.Carrier, y ∉ Y.rel R → LinearMap.trace ℝ H ((S.A R x).E y) = 0) ∧
    (∀ (i : Fin (σ.arity R)) (y : Y.Carrier) (z : Fin (σ.arity R) → Y.Carrier),
      z i ≠ y → LinearMap.trace ℝ H (((S.B (x i)).E y) * ((S.A R x).E z)) = 0)

@[simp, grind =] lemma RealQuantumStrategy.isWinning_iff {σ : RelSignature} {X Y : RelStructure σ}
    [Fintype Y.Carrier] (S : RealQuantumStrategy H X Y) :
    S.IsWinning ↔
      ∀ (R : σ.Symbol) (x : Fin (σ.arity R) → X.Carrier), x ∈ X.rel R →
        (∀ y : Fin (σ.arity R) → Y.Carrier, y ∉ Y.rel R →
          LinearMap.trace ℝ H ((S.A R x).E y) = 0) ∧
        (∀ (i : Fin (σ.arity R)) (y : Y.Carrier) (z : Fin (σ.arity R) → Y.Carrier),
          z i ≠ y → LinearMap.trace ℝ H (((S.B (x i)).E y) * ((S.A R x).E z)) = 0) := by rfl

/-- Characterization of a winning real quantum strategy by support on $R^{\mathbf{Y}}$ and
marginal sum compatibility. -/
theorem RealQuantumStrategy.isWinning_iff_eq_sum {σ : RelSignature} {X Y : RelStructure σ}
    [Fintype Y.Carrier] [DecidableEq Y.Carrier] (S : RealQuantumStrategy H X Y) :
    S.IsWinning ↔
      ∀ (R : σ.Symbol) (x : Fin (σ.arity R) → X.Carrier), x ∈ X.rel R →
        (∀ y : Fin (σ.arity R) → Y.Carrier, y ∉ Y.rel R → (S.A R x).E y = 0) ∧
        (∀ (i : Fin (σ.arity R)) (y : Y.Carrier),
          (S.B (x i)).E y = ∑ z : Fin (σ.arity R) → Y.Carrier with z i = y, (S.A R x).E z) := by
  rw [RealQuantumStrategy.isWinning_iff]
  refine forall_congr' fun R => forall_congr' fun x => imp_congr_right fun _ => and_congr ?_ ?_
  · exact forall_congr' fun y => imp_congr_right fun _ =>
      isStarProjection_real_trace_eq_zero_iff ((S.A R x).isStarProjection y)
  · refine forall_congr' fun i => ?_
    rw [← real_pvm_mul_eq_zero_iff_eq_sum_filter (S.B (x i)) (S.A R x) i]
    exact forall_congr' fun y => forall_congr' fun z => imp_congr_right fun _ =>
      isStarProjection_real_trace_mul_eq_zero_iff
        ((S.B (x i)).isStarProjection y) ((S.A R x).isStarProjection z)

/-- Winning condition for an arbitrary-state bipartite real quantum strategy. -/
def RealBipartiteQuantumStrategy.IsWinning {σ : RelSignature} {X Y : RelStructure σ}
    [Fintype Y.Carrier] (S : RealBipartiteQuantumStrategy H X Y) : Prop :=
  ∀ (R : σ.Symbol) (x : Fin (σ.arity R) → X.Carrier), x ∈ X.rel R →
    (∀ y : Fin (σ.arity R) → Y.Carrier, y ∉ Y.rel R →
      ⟪S.psi, TensorProduct.map ((S.A R x).E y) LinearMap.id S.psi⟫_ℝ = 0) ∧
    (∀ (i : Fin (σ.arity R)) (y : Y.Carrier) (z : Fin (σ.arity R) → Y.Carrier),
      z i ≠ y →
      ⟪S.psi, TensorProduct.map ((S.A R x).E z) ((S.B (x i)).E y) S.psi⟫_ℝ = 0)

@[simp, grind =] lemma RealBipartiteQuantumStrategy.isWinning_iff {σ : RelSignature}
    {X Y : RelStructure σ} [Fintype Y.Carrier] (S : RealBipartiteQuantumStrategy H X Y) :
    S.IsWinning ↔
      ∀ (R : σ.Symbol) (x : Fin (σ.arity R) → X.Carrier), x ∈ X.rel R →
        (∀ y : Fin (σ.arity R) → Y.Carrier, y ∉ Y.rel R →
          ⟪S.psi, TensorProduct.map ((S.A R x).E y) LinearMap.id S.psi⟫_ℝ = 0) ∧
        (∀ (i : Fin (σ.arity R)) (y : Y.Carrier) (z : Fin (σ.arity R) → Y.Carrier),
          z i ≠ y →
          ⟪S.psi, TensorProduct.map ((S.A R x).E z) ((S.B (x i)).E y) S.psi⟫_ℝ = 0) := by rfl

private noncomputable def defaultRealTuplePVM {σ : RelSignature} {X Y : RelStructure σ}
    [Fintype Y.Carrier] [DecidableEq Y.Carrier]
    (B : X.Carrier → RealPVM H Y.Carrier) (R : σ.Symbol) (x : Fin (σ.arity R) → X.Carrier) :
    RealPVM H (Fin (σ.arity R) → Y.Carrier) := by
  classical
  by_cases hne : Nonempty (Fin (σ.arity R) → Y.Carrier)
  · exact RealPVM.single H (Classical.choice hne)
  · have hpos : 0 < σ.arity R := by
      by_contra h0; exact hne ⟨fun i => Fin.elim0 (Nat.eq_zero_of_not_pos h0 ▸ i)⟩
    have hY_empty : IsEmpty Y.Carrier := by
      by_contra hY; rw [not_isEmpty_iff] at hY; exact hne ⟨fun _ => Classical.choice hY⟩
    have h1_eq_0 : (0 : H →ₗ[ℝ] H) = 1 :=
      (Finset.sum_eq_zero fun u _ => (IsEmpty.false u).elim).symm.trans
        (B (x ⟨0, hpos⟩)).sum_eq_one
    exact ⟨fun _ => 0, fun _ => by simp, fun _ _ _ => by simp,
      Finset.sum_const_zero.trans h1_eq_0⟩

end RealQuantumWinning

/-- The maximally entangled real quantum CSP $\mathrm{CSP}^H(\mathbf{Y})$. -/
def realQuantumCSP (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {σ : RelSignature} (Y : RelStructure σ)
    [Fintype Y.Carrier] : Set (RelStructure σ) :=
  {X | ∃ S : RealQuantumStrategy H X Y, S.IsWinning}

@[simp, grind =] lemma mem_realQuantumCSP_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {σ : RelSignature} (X Y : RelStructure σ)
    [Fintype Y.Carrier] :
    X ∈ realQuantumCSP H Y ↔ ∃ S : RealQuantumStrategy H X Y, S.IsWinning := by rfl

/-- The arbitrary-state bipartite real quantum CSP $\mathrm{CSP}_{\mathrm{bip}}^H(\mathbf{Y})$. -/
def realBipartiteQuantumCSP (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {σ : RelSignature} (Y : RelStructure σ)
    [Fintype Y.Carrier] : Set (RelStructure σ) :=
  {X | ∃ S : RealBipartiteQuantumStrategy H X Y, S.IsWinning}

@[simp, grind =] lemma mem_realBipartiteQuantumCSP_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {σ : RelSignature} (X Y : RelStructure σ)
    [Fintype Y.Carrier] :
    X ∈ realBipartiteQuantumCSP H Y ↔ ∃ S : RealBipartiteQuantumStrategy H X Y, S.IsWinning := by
  rfl

/-- Homomorphism characterization of real quantum CSPs:
$\mathrm{CSP}^H(\mathbf{Y}) = \mathrm{CSP}(\mathbf{Y}^H)$ for every finite $\sigma$-structure
$\mathbf{Y}$ and finite-dimensional real Hilbert space $H$. -/
theorem thm_real_quantum_csp_is_csp (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {σ : RelSignature} (Y : RelStructure σ)
    [Fintype Y.Carrier] [DecidableEq Y.Carrier] :
    realQuantumCSP H Y = CSP (realQuantumStructure H Y) := by
  classical
  ext X; rw [mem_realQuantumCSP_iff, mem_CSP_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨S, hS⟩; rw [RealQuantumStrategy.isWinning_iff_eq_sum] at hS
    exact ⟨⟨S.B, fun R x hx => ⟨S.A R x, (hS R x hx).1, (hS R x hx).2⟩⟩⟩
  · rintro ⟨f⟩
    let A : (R : σ.Symbol) → (Fin (σ.arity R) → X.Carrier) →
        RealPVM H (Fin (σ.arity R) → Y.Carrier) := fun R x =>
      if hx : x ∈ X.rel R then Classical.choose (f.map_rel R hx)
      else defaultRealTuplePVM f.toFun R x
    refine ⟨⟨f.toFun, A⟩, (RealQuantumStrategy.isWinning_iff_eq_sum _).mpr fun R x hx => ?_⟩
    dsimp [A]; split_ifs; exact Classical.choose_spec (f.map_rel R hx)

/-! ## Section 3: Hilbert-Space Complexification Bridge -/

private noncomputable def complexificationEquivProdReal (H : Type*) [NormedAddCommGroup H]
    [NormedSpace ℝ H] : WithLp 2 (TauCeti.Complexification H) ≃ₗ[ℝ] H × H :=
  (WithLp.complexificationEquivProd H).toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (H × H))

/-- The $L^2$ Hilbert-space complexification of a finite-dimensional real Hilbert space $H$ is
finite-dimensional over $\mathbb{C}$. -/
scoped instance instFiniteDimensionalComplexificationL2 (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] :
    FiniteDimensional ℂ (WithLp 2 (TauCeti.Complexification H)) := by
  have _ : FiniteDimensional ℝ (WithLp 2 (TauCeti.Complexification H)) :=
    (complexificationEquivProdReal H).symm.finiteDimensional
  exact Module.Finite.of_restrictScalars_finite ℝ ℂ (WithLp 2 (TauCeti.Complexification H))

/-- The $L^2$ complexification of a nontrivial real space $H$ is nontrivial. -/
scoped instance instNontrivialComplexificationL2 (H : Type*) [Zero H] [Nontrivial H] :
    Nontrivial (WithLp 2 (TauCeti.Complexification H)) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne H
  refine ⟨WithLp.toLp 2 (TauCeti.Complexification.ofReal x),
    WithLp.toLp 2 (TauCeti.Complexification.ofReal y), fun h => hxy ?_⟩
  simpa using congrArg (fun z => z.ofLp.re) h

/-- Complexification preserves Hilbert-space dimension:
$\mathrm{finrank}_{\mathbb{C}}(H_{\mathbb{C}}) = \mathrm{finrank}_{\mathbb{R}}(H)$. -/
theorem finrank_complexification_eq (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] :
    Module.finrank ℂ (WithLp 2 (TauCeti.Complexification H)) = Module.finrank ℝ H := by
  have h1 := (complexificationEquivProdReal H).finrank_eq
  rw [Module.finrank_prod] at h1
  have h2 := finrank_real_of_complex (WithLp 2 (TauCeti.Complexification H))
  omega

/-- Complexification $T_{\mathbb{C}} : H_{\mathbb{C}} \to_{\mathbb{C}} H_{\mathbb{C}}$ of a linear
operator $T : H \to_{\mathbb{R}} H$ on a finite-dimensional real Hilbert space $H$. -/
noncomputable def complexifyRealOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (T : H →ₗ[ℝ] H) :
    WithLp 2 (TauCeti.Complexification H) →ₗ[ℂ] WithLp 2 (TauCeti.Complexification H) :=
  T.toContinuousLinearMap.complexifyL2.toLinearMap

section ComplexifyRealOp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

lemma complexifyRealOp_def (T : H →ₗ[ℝ] H) :
    complexifyRealOp T = T.toContinuousLinearMap.complexifyL2.toLinearMap := by rfl

@[simp] theorem complexifyRealOp_toLp_ofReal (T : H →ₗ[ℝ] H) (x : H) :
    complexifyRealOp T (WithLp.toLp 2 (TauCeti.Complexification.ofReal x)) =
      WithLp.toLp 2 (TauCeti.Complexification.ofReal (T x)) :=
  T.toContinuousLinearMap.complexifyL2_toLp_ofReal x

/-- Operator complexification preserves $0$. -/
@[simp] theorem complexifyRealOp_zero : complexifyRealOp (0 : H →ₗ[ℝ] H) = 0 := by
  ext z; simp [complexifyRealOp]

/-- Operator complexification preserves $1$. -/
@[simp] theorem complexifyRealOp_one : complexifyRealOp (1 : H →ₗ[ℝ] H) = 1 := by
  have hid : (1 : H →ₗ[ℝ] H).toContinuousLinearMap = ContinuousLinearMap.id ℝ H := by ext; rfl
  ext z; simp [complexifyRealOp, hid]

/-- Operator complexification preserves addition. -/
@[simp] theorem complexifyRealOp_add (S T : H →ₗ[ℝ] H) :
    complexifyRealOp (S + T) = complexifyRealOp S + complexifyRealOp T := by
  have hadd : (S + T).toContinuousLinearMap = S.toContinuousLinearMap + T.toContinuousLinearMap :=
    by ext; rfl
  ext z; simp [complexifyRealOp, hadd]

/-- Operator complexification preserves real scalar multiplication. -/
@[simp] theorem complexifyRealOp_smul (r : ℝ) (T : H →ₗ[ℝ] H) :
    complexifyRealOp (r • T) = r • complexifyRealOp T := by
  have hsmul : (r • T).toContinuousLinearMap = r • T.toContinuousLinearMap := by ext; rfl
  ext z; simp [complexifyRealOp, hsmul]

/-- Operator complexification preserves multiplication (composition). -/
@[simp] theorem complexifyRealOp_mul (S T : H →ₗ[ℝ] H) :
    complexifyRealOp (S * T) = complexifyRealOp S * complexifyRealOp T := by
  have hmul : (S * T).toContinuousLinearMap =
      S.toContinuousLinearMap.comp T.toContinuousLinearMap := by ext; rfl
  ext z; simp [complexifyRealOp, hmul]

/-- Operator complexification commutes with finite sums. -/
theorem complexifyRealOp_sum {ι : Type*} (s : Finset ι) (f : ι → (H →ₗ[ℝ] H)) :
    complexifyRealOp (∑ i ∈ s, f i) = ∑ i ∈ s, complexifyRealOp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, complexifyRealOp_add, ih, Finset.sum_insert ha]

/-- Operator complexification commutes with `LinearMap.adjoint`. -/
theorem complexifyRealOp_adjoint (T : H →ₗ[ℝ] H) :
    complexifyRealOp (LinearMap.adjoint T) = LinearMap.adjoint (complexifyRealOp T) := by
  have hadj : (LinearMap.adjoint T).toContinuousLinearMap =
      ContinuousLinearMap.adjoint T.toContinuousLinearMap :=
    (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y => LinearMap.adjoint_inner_left T y x
  refine (LinearMap.eq_adjoint_iff _ _).mpr fun z w => ?_
  change ⟪(LinearMap.adjoint T).toContinuousLinearMap.complexifyL2 z, w⟫_ℂ =
    ⟪z, T.toContinuousLinearMap.complexifyL2 w⟫_ℂ
  rw [hadj, ← ContinuousLinearMap.adjoint_complexifyL2]
  exact ContinuousLinearMap.adjoint_inner_left _ w z

/-- Operator complexification preserves `star`. -/
@[simp] theorem complexifyRealOp_star (T : H →ₗ[ℝ] H) :
    complexifyRealOp (star T) = star (complexifyRealOp T) :=
  complexifyRealOp_adjoint T

/-- Operator complexification preserves self-adjoint projections. -/
theorem isStarProjection_complexifyRealOp {T : H →ₗ[ℝ] H} (hT : IsStarProjection T) :
    IsStarProjection (complexifyRealOp T) := by
  rw [isStarProjection_iff]
  exact ⟨by rw [IsIdempotentElem, ← complexifyRealOp_mul, hT.isIdempotentElem.eq],
    by rw [IsSelfAdjoint, ← complexifyRealOp_star, hT.isSelfAdjoint.star_eq]⟩

end ComplexifyRealOp

/-- Lift a real PVM `P : RealPVM H U` to a complex PVM on the Hilbert-space complexification
`WithLp 2 (TauCeti.Complexification H)`. -/
noncomputable def RealPVM.complexify {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {U : Type*} [Fintype U]
    (P : RealPVM H U) : PVM (WithLp 2 (TauCeti.Complexification H)) U where
  E u := complexifyRealOp (P.E u)
  isStarProjection u := isStarProjection_complexifyRealOp (P.isStarProjection u)
  mul_eq_zero _ _ huv := by rw [← complexifyRealOp_mul, P.mul_eq_zero huv, complexifyRealOp_zero]
  sum_eq_one := by rw [← complexifyRealOp_sum, P.sum_eq_one, complexifyRealOp_one]

@[simp] lemma RealPVM.complexify_E {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {U : Type*} [Fintype U] (P : RealPVM H U) (u : U) :
    P.complexify.E u = complexifyRealOp (P.E u) := by rfl

/-- Canonical homomorphism $\mathbf{Y}^H \to \mathbf{Y}^{H_{\mathbb{C}}}$ embedding the real
quantum structure over $H$ into the complex quantum structure over $H_{\mathbb{C}}$. -/
noncomputable def hom_realQuantumStructure_to_complexification
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {σ : RelSignature} (Y : RelStructure σ) [Fintype Y.Carrier] [DecidableEq Y.Carrier] :
    Hom (realQuantumStructure H Y)
      (quantumStructure (WithLp 2 (TauCeti.Complexification H)) Y) where
  toFun P := P.complexify
  map_rel' R E_tuple hE := by
    let E_tuple' : Fin (σ.arity R) → RealPVM H Y.Carrier := E_tuple
    rcases hE with ⟨F, hsupp, hmarg⟩
    refine ⟨F.complexify, fun y hy => ?_, fun i y => ?_⟩
    · rw [RealPVM.complexify_E, hsupp y hy, complexifyRealOp_zero]
    · change (E_tuple' i).complexify.E y =
        ∑ z : Fin (σ.arity R) → Y.Carrier with z i = y, F.complexify.E z
      rw [RealPVM.complexify_E, hmarg i y, complexifyRealOp_sum]; rfl

@[simp] lemma hom_realQuantumStructure_to_complexification_apply
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {σ : RelSignature} (Y : RelStructure σ) [Fintype Y.Carrier] [DecidableEq Y.Carrier]
    (P : RealPVM H Y.Carrier) :
    hom_realQuantumStructure_to_complexification H Y P = P.complexify := by rfl

/-- Every maximally entangled real quantum CSP embeds into the complex quantum CSP over
$H_{\mathbb{C}}$:
$\mathrm{CSP}^H(\mathbf{Y}) \subseteq \mathrm{CSP}^{H_{\mathbb{C}}}(\mathbf{Y})$. -/
theorem realQuantumCSP_subset_complexification
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {σ : RelSignature} (Y : RelStructure σ) [Fintype Y.Carrier] :
    realQuantumCSP H Y ⊆ quantumCSP (WithLp 2 (TauCeti.Complexification H)) Y := by
  classical
  rw [thm_real_quantum_csp_is_csp, quantumCSP_eq_CSP_quantumStructure]
  exact CSP_mono ⟨hom_realQuantumStructure_to_complexification H Y⟩

section RealBipartiteComplexification

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def realToComplexificationL2 : H →ₗ[ℝ] WithLp 2 (TauCeti.Complexification H) where
  toFun x := WithLp.toLp 2 (TauCeti.Complexification.ofReal x)
  map_add' _ _ := by apply WithLp.ofLp_injective 2; ext <;> simp
  map_smul' _ _ := by apply WithLp.ofLp_injective 2; ext <;> simp

private lemma inner_realToComplexificationL2 (x y : H) :
    ⟪realToComplexificationL2 x, realToComplexificationL2 y⟫_ℂ = (⟪x, y⟫_ℝ : ℂ) := by
  apply Complex.ext <;> simp [realToComplexificationL2]

private noncomputable def complexifyTensorState :
    H ⊗[ℝ] H →ₗ[ℝ]
      (WithLp 2 (TauCeti.Complexification H) ⊗[ℂ] WithLp 2 (TauCeti.Complexification H)) :=
  TensorProduct.lift
    { toFun := fun x =>
        ((TensorProduct.mk ℂ (WithLp 2 (TauCeti.Complexification H))
          (WithLp 2 (TauCeti.Complexification H))
          (realToComplexificationL2 x)).restrictScalars ℝ).comp realToComplexificationL2
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp [realToComplexificationL2, TensorProduct.smul_tmul'] }

private lemma complexifyTensorState_tmul (x y : H) :
    complexifyTensorState (x ⊗ₜ[ℝ] y) =
      realToComplexificationL2 x ⊗ₜ[ℂ] realToComplexificationL2 y := rfl

private lemma inner_complexifyTensorState (u v : H ⊗[ℝ] H) :
    ⟪complexifyTensorState u, complexifyTensorState v⟫_ℂ = (⟪u, v⟫_ℝ : ℂ) := by
  induction u using TensorProduct.inductionOn with
  | tmul x₁ y₁ =>
    induction v using TensorProduct.inductionOn with
    | tmul x₂ y₂ =>
      rw [complexifyTensorState_tmul, complexifyTensorState_tmul, TensorProduct.inner_tmul,
        TensorProduct.inner_tmul, inner_realToComplexificationL2, inner_realToComplexificationL2]
      push_cast; rfl
    | add v₁ v₂ ih₁ ih₂ =>
      rw [map_add, inner_add_right, ih₁, ih₂, inner_add_right, Complex.ofReal_add]
  | add u₁ u₂ ih₁ ih₂ =>
    rw [map_add, inner_add_left, ih₁, ih₂, inner_add_left, Complex.ofReal_add]

private lemma norm_complexifyTensorState (u : H ⊗[ℝ] H) :
    ‖complexifyTensorState u‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have h := inner_complexifyTensorState u u
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (complexifyTensorState u), real_inner_self_eq_norm_sq u]
    at h
  exact Complex.ofReal_injective (by simpa using h)

private lemma map_complexifyRealOp_complexifyTensorState [FiniteDimensional ℝ H]
    (T₁ T₂ : H →ₗ[ℝ] H) (u : H ⊗[ℝ] H) :
    TensorProduct.map (complexifyRealOp T₁) (complexifyRealOp T₂) (complexifyTensorState u) =
      complexifyTensorState (TensorProduct.map T₁ T₂ u) := by
  induction u using TensorProduct.inductionOn with
  | tmul x y =>
    simp [complexifyTensorState_tmul, realToComplexificationL2, complexifyRealOp_toLp_ofReal]
  | add u₁ u₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]

end RealBipartiteComplexification

/-- Every arbitrary-state bipartite real quantum CSP embeds into the arbitrary-state bipartite
complex quantum CSP over $H_{\mathbb{C}}$:
$\mathrm{CSP}_{\mathrm{bip}}^H(\mathbf{Y}) \subseteq
\mathrm{CSP}_{\mathrm{bip}}^{H_{\mathbb{C}}}(\mathbf{Y})$. -/
theorem realBipartiteQuantumCSP_subset_complexification
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {σ : RelSignature} (Y : RelStructure σ) [Fintype Y.Carrier] :
    realBipartiteQuantumCSP H Y ⊆
      bipartiteQuantumCSP (WithLp 2 (TauCeti.Complexification H)) Y := by
  intro X hX; rw [mem_realBipartiteQuantumCSP_iff] at hX; rcases hX with ⟨S, hS⟩
  rw [mem_bipartiteQuantumCSP_iff]
  refine ⟨⟨complexifyTensorState S.psi, by rw [norm_complexifyTensorState, S.norm_psi],
    fun x => (S.B x).complexify, fun R x => (S.A R x).complexify⟩, ?_⟩
  rw [BipartiteQuantumStrategy.isWinning_iff]; intro R x hx
  obtain ⟨hsupp, hcons⟩ := (RealBipartiteQuantumStrategy.isWinning_iff S).mp hS R x hx
  refine ⟨fun y hy => ?_, fun i y z hzy => ?_⟩
  · have hid : (LinearMap.id : WithLp 2 (TauCeti.Complexification H) →ₗ[ℂ] _) =
        complexifyRealOp (1 : H →ₗ[ℝ] H) := complexifyRealOp_one.symm
    rw [RealPVM.complexify_E, hid, map_complexifyRealOp_complexifyTensorState,
      inner_complexifyTensorState]
    change (⟪S.psi, TensorProduct.map ((S.A R x).E y) LinearMap.id S.psi⟫_ℝ : ℂ) = 0
    rw [hsupp y hy, Complex.ofReal_zero]
  · rw [RealPVM.complexify_E, RealPVM.complexify_E, map_complexifyRealOp_complexifyTensorState,
      inner_complexifyTensorState, hcons i y z hzy, Complex.ofReal_zero]

/-! ## Section 4: Classical Simulation Theorems for Real Quantum Strategies -/

/-- **Alice-to-Bob Simulation for Real Quantum CSP Strategies**: for every finite
$\sigma$-structure $\mathbf{Y}$ over a finite signature $\sigma$ and every nontrivial
finite-dimensional real Hilbert space $H$, there exists $k \ge 1$ such that
$\mathbf{Y}^H \to \mathbf{Y}^{\to k}$ and
$\mathrm{CSP}^H(\mathbf{Y}) \subseteq \mathrm{CSP}^{\to k}(\mathbf{Y})$. -/
theorem thm_real_main_alice_general
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [Nontrivial H]
    {σ : RelSignature} [Finite σ.Symbol]
    (Y : RelStructure σ) [Fintype Y.Carrier] [DecidableEq Y.Carrier] :
    ∃ k : ℕ, 1 ≤ k ∧
      Homomorphic (realQuantumStructure H Y) (alicePower k Y) ∧
      realQuantumCSP H Y ⊆ GameAB k Y := by
  obtain ⟨k, hk1, hhom, hsub⟩ :=
    thm_main_alice_general (WithLp 2 (TauCeti.Complexification H)) Y
  exact ⟨k, hk1, Homomorphic.trans ⟨hom_realQuantumStructure_to_complexification H Y⟩ hhom,
    (realQuantumCSP_subset_complexification H Y).trans hsub⟩

/-- **Bob-to-Alice Simulation for Real Quantum CSP Strategies**: for every finite
$\sigma$-structure $\mathbf{Y}$ and every nontrivial finite-dimensional real Hilbert space $H$ of
dimension $d = \mathrm{finrank}_{\mathbb{R}}\,H$, there exists
$k \le |Y|^{d + 1} \cdot f(d)$ such that $\mathbf{Y}^H \to \mathbf{Y}^{\leftarrow k}$ and
$\mathrm{CSP}^H(\mathbf{Y}) \subseteq \mathrm{CSP}^{\leftarrow k}(\mathbf{Y})$. -/
theorem thm_real_main_bob_general
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [Nontrivial H]
    {σ : RelSignature} (Y : RelStructure σ) [Fintype Y.Carrier] [DecidableEq Y.Carrier] :
    ∃ k : ℕ, k ≤ (Fintype.card Y.Carrier) ^ (Module.finrank ℝ H + 1) *
        quColoringFactor (Module.finrank ℝ H) ∧
      Homomorphic (realQuantumStructure H Y) (bobPower k Y) ∧
      realQuantumCSP H Y ⊆ GameBA k Y := by
  obtain ⟨k, hkle, hhom, hsub⟩ :=
    thm_main_bob_general (WithLp 2 (TauCeti.Complexification H)) Y
  rw [finrank_complexification_eq H] at hkle
  exact ⟨k, hkle, Homomorphic.trans ⟨hom_realQuantumStructure_to_complexification H Y⟩ hhom,
    (realQuantumCSP_subset_complexification H Y).trans hsub⟩

/-- **Binary Digraph Simulation for Real Quantum CSP Strategies**: for every $\varepsilon > 0$,
for all sufficiently large real Hilbert-space dimensions $d = \mathrm{finrank}_{\mathbb{R}}\,H$
and every finite digraph $\mathbf{Y}$, there exist $k_A, k_B \ge 1$ with
$k_A \le (1 + \varepsilon)(d + \log_2 \chi(\mathbf{Y}))$ and
$k_B \le \chi(\mathbf{Y}) \cdot (2 + \varepsilon)^{d - 1}$ (when $\mathbf{Y}$ is loopless) such
that $\mathrm{CSP}^H(\mathbf{Y}) \subseteq \mathrm{CSP}^{\to k_A}(\mathbf{Y})$ and
$\mathrm{CSP}^H(\mathbf{Y}) \subseteq \mathrm{CSP}^{\leftarrow k_B}(\mathbf{Y})$. -/
theorem thm_real_main_digraphs {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in Filter.atTop,
      ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
        [Nontrivial H], Module.finrank ℝ H = d →
        ∀ (Y : RelStructure binarySig) [Fintype Y.Carrier],
          (∃ kA : ℕ, 1 ≤ kA ∧
            (IsLooplessDigraph Y →
              (kA : ℝ) ≤ (1 + ε) * ((d : ℝ) + Real.logb 2 (digraphChromaticNumber Y))) ∧
            realQuantumCSP H Y ⊆ GameAB kA Y) ∧
          (∃ kB : ℕ, 1 ≤ kB ∧
            (IsLooplessDigraph Y →
              (kB : ℝ) ≤ (digraphChromaticNumber Y : ℝ) * (2 + ε) ^ (d - 1)) ∧
            realQuantumCSP H Y ⊆ GameBA kB Y) := by
  filter_upwards [thm_main_digraphs hε] with d hd H _ _ _ _ hfin Y _
  classical
  have hfinC : Module.finrank ℂ (WithLp 2 (TauCeti.Complexification H)) = d :=
    (finrank_complexification_eq H).trans hfin
  obtain ⟨⟨kA, hkA1, hkAbnd, hkAsub⟩, ⟨kB, hkB1, hkBbnd, hkBsub⟩⟩ :=
    hd (WithLp 2 (TauCeti.Complexification H)) hfinC Y
  exact ⟨⟨kA, hkA1, hkAbnd, (realQuantumCSP_subset_complexification H Y).trans hkAsub⟩,
    ⟨kB, hkB1, hkBbnd, (realQuantumCSP_subset_complexification H Y).trans hkBsub⟩⟩

/-- **Arbitrary-State Alice-to-Bob Simulation for Real Bipartite Quantum Strategies**. -/
theorem thm_real_main_alice_general_bipartite
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [Nontrivial H]
    {σ : RelSignature} [Finite σ.Symbol]
    (Y : RelStructure σ) [Fintype Y.Carrier] :
    ∃ k : ℕ, 1 ≤ k ∧ realBipartiteQuantumCSP H Y ⊆ GameAB k Y := by
  obtain ⟨k, hk1, hsub⟩ :=
    thm_main_alice_general_bipartite (WithLp 2 (TauCeti.Complexification H)) Y
  exact ⟨k, hk1, (realBipartiteQuantumCSP_subset_complexification H Y).trans hsub⟩

/-- **Arbitrary-State Bob-to-Alice Simulation for Real Bipartite Quantum Strategies**. -/
theorem thm_real_main_bob_general_bipartite
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H]
    {σ : RelSignature} (Y : RelStructure σ) [Fintype Y.Carrier] :
    let d := Module.finrank ℝ H
    let k := (Finset.Icc 1 d).sup fun r =>
      (Fintype.card Y.Carrier) ^ (r + 1) * quColoringFactor r
    realBipartiteQuantumCSP H Y ⊆ GameBA k Y := by
  dsimp only
  have hsub := thm_main_bob_general_bipartite (WithLp 2 (TauCeti.Complexification H)) Y
  dsimp only at hsub; rw [finrank_complexification_eq H] at hsub
  exact (realBipartiteQuantumCSP_subset_complexification H Y).trans hsub

/-- **Arbitrary-State Binary Digraph Simulation for Real Bipartite Quantum Strategies**. -/
theorem thm_real_main_digraphs_bipartite {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in Filter.atTop,
      ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
        [Nontrivial H], Module.finrank ℝ H = d →
        ∀ (Y : RelStructure binarySig) [Fintype Y.Carrier],
          (∃ kA : ℕ, 1 ≤ kA ∧
            (IsLooplessDigraph Y →
              (kA : ℝ) ≤ (1 + ε) * ((d : ℝ) + Real.logb 2 (digraphChromaticNumber Y))) ∧
            realBipartiteQuantumCSP H Y ⊆ GameAB kA Y) ∧
          (∃ kB : ℕ, 1 ≤ kB ∧
            (IsLooplessDigraph Y →
              (kB : ℝ) ≤ (digraphChromaticNumber Y : ℝ) * (2 + ε) ^ (d - 1)) ∧
            realBipartiteQuantumCSP H Y ⊆ GameBA kB Y) := by
  filter_upwards [thm_main_digraphs_bipartite hε] with d hd H _ _ _ _ hfin Y _
  classical
  have hfinC : Module.finrank ℂ (WithLp 2 (TauCeti.Complexification H)) = d :=
    (finrank_complexification_eq H).trans hfin
  obtain ⟨⟨kA, hkA1, hkAbnd, hkAsub⟩, ⟨kB, hkB1, hkBbnd, hkBsub⟩⟩ :=
    hd (WithLp 2 (TauCeti.Complexification H)) hfinC Y
  exact ⟨⟨kA, hkA1, hkAbnd, (realBipartiteQuantumCSP_subset_complexification H Y).trans hkAsub⟩,
    ⟨kB, hkB1, hkBbnd, (realBipartiteQuantumCSP_subset_complexification H Y).trans hkBsub⟩⟩

end Papers.arxiv_2503_23206

end
