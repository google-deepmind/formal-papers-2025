module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pau Colomer, Christian Deppe, Holger Boche,
   Andreas Winter, "Quantum Hypothesis Testing Lemma for Deterministic Identification over
   Quantum Channels", arXiv:2504.20991 (v2), https://arxiv.org/abs/2504.20991v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2504_20991.CapacityTheorems

/-!
# Restricted Quantum Channel Capacity, Simultaneous DI Codes, and POVM Contraction

This module formalizes Section IV Corollary IV.3 and
Theorem IV.4 (Part 2), Section I Theorem I.3, and the Section VI POVM measurement dimension
contraction
inequalities of Colomer, Deppe, Boche, and Winter (`arXiv:2504.20991v2`).

## Main results

- `Papers.arxiv_2504_20991.restricted_quantum_channel_di_capacity_bounds` (Corollary IV.3):
  $$\frac{1}{4}\underline{d}_M\!\left(\sqrt{\widetilde{\mathcal{X}}}\right)
    \le \dot{C}_{\mathrm{DI}}(\mathcal{N}|_{\mathcal{X}})
    \le \liminf_{n \to \infty}
      \frac{\log_2 N_{\mathrm{DI}, \mathcal{X}}(n, \lambda_1, \lambda_2)}{n \log_2 n}
    \le \frac{1}{2}\underline{d}_M\!\left(\sqrt{\widetilde{\mathcal{X}}}\right).$$
- `Papers.arxiv_2504_20991.optimistic_restricted_quantum_di_capacity_bounds` (Theorem IV.4,
  Part 2):
  $$\frac{1}{4}\overline{d}_M\!\left(\sqrt{\widetilde{\mathcal{X}}}\right)
    \le \dot{C}_{\mathrm{DI}}^{\mathrm{opt}}(\mathcal{N}|_{\mathcal{X}})
    \le \frac{1}{2}\overline{d}_M\!\left(\sqrt{\widetilde{\mathcal{X}}}\right).$$
- `Papers.arxiv_2504_20991.IsCQChannel.superlinearSimDICapacity_le_superlinearDICapacity`,
  `Papers.arxiv_2504_20991.IsCQChannel.quarter_lowerMinkowskiDim_le_superlinearSimDICapacity`:
  simultaneous DI capacity upper and lower bounds
  $$\frac{1}{4}\underline{d}_M\!\left(\sqrt{\widehat{\mathcal{X}}}\right)
    \le \dot{C}_{\mathrm{DI}}^{\mathrm{sim}}(W)
    \le \dot{C}_{\mathrm{DI}}(W).$$
- `Papers.arxiv_2504_20991.IsCQChannel.lowerMinkowskiDim_sqrtConcatOutputProbSet_le`,
  `Papers.arxiv_2504_20991.IsCQChannel.upperMinkowskiDim_sqrtConcatOutputProbSet_le`:
  Section VI POVM measurement dimension inequalities
  $\underline{d}_M(\sqrt{\widehat{\mathcal{X}}}) \le
    \underline{d}_M(\sqrt{\widetilde{\mathcal{X}}})$ and
  $\overline{d}_M(\sqrt{\widehat{\mathcal{X}}}) \le
    \overline{d}_M(\sqrt{\widetilde{\mathcal{X}}})$.
- `Papers.arxiv_2504_20991.simultaneous_and_general_di_capacity_bounds` (Section I,
  Theorem I.3).

## Attribution

The mathematical content formalized in this file is due to Pau Colomer, Christian Deppe,
Holger Boche, and Andreas Winter, *"Quantum Hypothesis Testing Lemma for Deterministic
Identification over Quantum Channels"*, `arXiv:2504.20991v2` (2025), licensed under CC BY 4.0.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2504_20991

open Bornology Filter Matrix Set Topology
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace Kronecker MatrixOrder NNReal
open scoped Matrix.Norms.Frobenius

/-! ### 1. Section IV, Corollary IV.3 and Theorem IV.4 (Part 2): Restricted Quantum Channels -/

/-- The $n$-fold tensor power $\mathcal{N}^{\otimes n} :
\mathrm{Matrix}\,(\mathrm{Fin}\,n \to A)\,(\mathrm{Fin}\,n \to A)\,\mathbb{C} \to_{\mathbb{C}}
\mathrm{Matrix}\,(\mathrm{Fin}\,n \to B)\,(\mathrm{Fin}\,n \to B)\,\mathbb{C}$ of a linear map
$\mathcal{N} : \mathrm{Matrix}\,A\,A\,\mathbb{C} \to_{\mathbb{C}}
\mathrm{Matrix}\,B\,B\,\mathbb{C}$, uniquely characterized on elementary product matrices by
$\mathcal{N}^{\otimes n}(\bigotimes_{i=1}^n \rho_i) =
\bigotimes_{i=1}^n \mathcal{N}(\rho_i)$. -/
def channelTensorPower {A B : Type*} [Fintype A] [DecidableEq A]
    (𝒩 : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (n : ℕ) :
    Matrix (Fin n → A) (Fin n → A) ℂ →ₗ[ℂ] Matrix (Fin n → B) (Fin n → B) ℂ where
  toFun X :=
    ∑ f : Fin n → A, ∑ g : Fin n → A,
      X f g • Matrix.piKronecker (fun i : Fin n ↦ 𝒩 (Matrix.single (f i) (g i) (1 : ℂ)))
  map_add' X Y := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, ← Finset.smul_sum]

/-- On any $n$-fold product matrix $\bigotimes_{i=1}^n \rho_i$, the tensor power channel
`channelTensorPower 𝒩 n` acts factorwise:
$$\mathcal{N}^{\otimes n}\!\left(\bigotimes_{i=1}^n \rho_i\right)
  = \bigotimes_{i=1}^n \mathcal{N}(\rho_i).$$ -/
@[simp]
theorem channelTensorPower_piKronecker {A B : Type*} [Fintype A] [DecidableEq A]
    (𝒩 : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (n : ℕ) (ρ : Fin n → Matrix A A ℂ) :
    channelTensorPower 𝒩 n (Matrix.piKronecker ρ) =
      Matrix.piKronecker (fun i : Fin n ↦ 𝒩 (ρ i)) := by
  ext r s
  have hsingle (i : Fin n) :
      ρ i = ∑ a : A, ∑ b : A, ρ i a b • Matrix.single a b (1 : ℂ) := by
    ext a' b'
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single a']
    · rw [Finset.sum_eq_single b']
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact (h (Finset.mem_univ b')).elim
    · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
    · intro h; exact (h (Finset.mem_univ a')).elim
  have hN_apply (i : Fin n) :
      𝒩 (ρ i) (r i) (s i) =
        ∑ p : A × A, ρ i p.1 p.2 * 𝒩 (Matrix.single p.1 p.2 (1 : ℂ)) (r i) (s i) := by
    conv_lhs => rw [hsingle i]
    rw [Fintype.sum_prod_type]
    simp only [map_sum, LinearMap.map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  let e : (Fin n → A × A) ≃ (Fin n → A) × (Fin n → A) :=
    { toFun := fun h ↦ (fun i ↦ (h i).1, fun i ↦ (h i).2)
      invFun := fun fg i ↦ (fg.1 i, fg.2 i)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Matrix.piKronecker_apply]
  simp_rw [hN_apply]
  rw [Fintype.prod_sum
    (fun (i : Fin n) (p : A × A) ↦ ρ i p.1 p.2 * 𝒩 (Matrix.single p.1 p.2 (1 : ℂ)) (r i) (s i))]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  simp only [channelTensorPower, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.piKronecker_apply, smul_eq_mul, ← Finset.prod_mul_distrib, e]
  rfl

/-- An $(n, N, \lambda_1, \lambda_2)$-DI $\mathcal{X}$-code for a quantum channel
$\mathcal{N} : A \to B$ restricted to product-state encodings from a subset of input quantum states
$\mathcal{X} \subseteq \mathcal{S}(A)$ (Section I and Section IV, Corollary IV.3). -/
@[ext]
structure RestrictedQuantumDICode {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (𝒩 : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (𝒳 : Set (Matrix A A ℂ)) (n N : ℕ) (lam₁ lam₂ : ℝ) where
  /-- Product-state factors $\rho_j^{(i)} \in \mathcal{X}$ for message $j \in [N]$ and channel use
  $i \in [n]$. -/
  ρ : Fin N → Fin n → 𝒳
  /-- Decoding quantum effects $E_j$ on $B^n$. -/
  E : Fin N → Matrix (Fin n → B) (Fin n → B) ℂ
  /-- Each $E_j$ is a quantum effect $0 \le E_j \le \mathbf{1}$. -/
  effect : ∀ j, (E j).PosSemidef ∧ (1 - E j).PosSemidef
  /-- Type I error bound
  $\mathrm{Tr}(\mathcal{N}^{\otimes n}(\bigotimes_i \rho_j^{(i)}) E_j) \ge 1 - \lambda_1$. -/
  typeI_le : ∀ j,
    1 - lam₁ ≤ RCLike.re
      (channelTensorPower 𝒩 n (Matrix.piKronecker (fun i : Fin n ↦ (ρ j i).1)) * E j).trace
  /-- Type II error bound
  $\mathrm{Tr}(\mathcal{N}^{\otimes n}(\bigotimes_i \rho_j^{(i)}) E_k) \le \lambda_2$
  for $j \ne k$. -/
  typeII_le : ∀ j k, j ≠ k →
    RCLike.re
      (channelTensorPower 𝒩 n (Matrix.piKronecker (fun i : Fin n ↦ (ρ j i).1)) * E k).trace ≤
      lam₂

/-- The induced cq-channel $W_{\mathcal{N}, \mathcal{X}} : \mathcal{X} \to \mathcal{S}(B)$ sending
each input state $\sigma \in \mathcal{X}$ to $\mathcal{N}(\sigma)$. -/
def restrictedCQChannel {A B : Type*} (𝒩 : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (𝒳 : Set (Matrix A A ℂ)) : 𝒳 → Matrix B B ℂ :=
  fun σ ↦ 𝒩 σ.1

/-- Definitional expansion of `restrictedCQChannel`. -/
theorem restrictedCQChannel_def {A B : Type*} (𝒩 : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (𝒳 : Set (Matrix A A ℂ)) :
    restrictedCQChannel 𝒩 𝒳 = fun σ : 𝒳 ↦ 𝒩 σ.1 := rfl

/-- If $\mathcal{N}$ is a CPTP quantum channel (`QuantumInformation.IsQuantumChannel`) and
$\mathcal{X} \subseteq \mathcal{S}(A)$, then `restrictedCQChannel 𝒩 𝒳` is a valid cq-channel with
output state set $\widetilde{\mathcal{X}} = \mathcal{N}(\mathcal{X})$. -/
theorem isCQChannel_restrictedCQChannel {A B : Type*} [Fintype A] [Fintype B]
    {𝒩 : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (h𝒩 : QuantumInformation.IsQuantumChannel 𝒩)
    {𝒳 : Set (Matrix A A ℂ)} (h𝒳 : ∀ ρ ∈ 𝒳, ρ.IsDensityMatrix) :
    IsCQChannel (restrictedCQChannel 𝒩 𝒳) :=
  fun σ ↦ h𝒩.isDensityMatrix (h𝒳 σ.1 σ.2)

/-- The output state set of `restrictedCQChannel 𝒩 𝒳` is the image $\mathcal{N}(\mathcal{X})$. -/
@[simp]
theorem outputStateSet_restrictedCQChannel {A B : Type*}
    (𝒩 : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (𝒳 : Set (Matrix A A ℂ)) :
    outputStateSet (restrictedCQChannel 𝒩 𝒳) = 𝒩 '' 𝒳 := by
  rw [outputStateSet_def]
  ext σ
  simp [restrictedCQChannel]

/-- Equivalence between `RestrictedQuantumDICode 𝒩 𝒳 n N lam₁ lam₂` and
`DICode (restrictedCQChannel 𝒩 𝒳) n N lam₁ lam₂`, via the product-state identity
$\mathcal{N}^{\otimes n}(\bigotimes_i \rho_j^{(i)}) = \bigotimes_i \mathcal{N}(\rho_j^{(i)})$. -/
def restrictedQuantumDICodeEquiv {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (𝒩 : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (𝒳 : Set (Matrix A A ℂ)) (n N : ℕ) (lam₁ lam₂ : ℝ) :
    RestrictedQuantumDICode 𝒩 𝒳 n N lam₁ lam₂ ≃
      DICode (restrictedCQChannel 𝒩 𝒳) n N lam₁ lam₂ where
  toFun c :=
    { u := c.ρ
      E := c.E
      effect := c.effect
      typeI_le := fun j ↦ by
        simpa [cqChannelExtend_def, restrictedCQChannel_def] using c.typeI_le j
      typeII_le := fun j k hjk ↦ by
        simpa [cqChannelExtend_def, restrictedCQChannel_def] using c.typeII_le j k hjk }
  invFun c :=
    { ρ := c.u
      E := c.E
      effect := c.effect
      typeI_le := fun j ↦ by
        simpa [cqChannelExtend_def, restrictedCQChannel_def] using c.typeI_le j
      typeII_le := fun j k hjk ↦ by
        simpa [cqChannelExtend_def, restrictedCQChannel_def] using c.typeII_le j k hjk }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The maximum number $N_{\mathrm{DI}, \mathcal{X}}(n, \lambda_1, \lambda_2)$ of identifiable
messages for an $(n, N, \lambda_1, \lambda_2)$-DI $\mathcal{X}$-code over $\mathcal{N}$. -/
def maxRestrictedQuantumDICodeSize {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (𝒩 : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (𝒳 : Set (Matrix A A ℂ)) (n : ℕ) (lam₁ lam₂ : ℝ) : ℕ :=
  sSup {N : ℕ | Nonempty (RestrictedQuantumDICode 𝒩 𝒳 n N lam₁ lam₂)}

/-- Definitional expansion of `maxRestrictedQuantumDICodeSize`. -/
theorem maxRestrictedQuantumDICodeSize_def {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (𝒩 : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (𝒳 : Set (Matrix A A ℂ)) (n : ℕ) (lam₁ lam₂ : ℝ) :
    maxRestrictedQuantumDICodeSize 𝒩 𝒳 n lam₁ lam₂ =
      sSup {N : ℕ | Nonempty (RestrictedQuantumDICode 𝒩 𝒳 n N lam₁ lam₂)} := rfl

/-- `maxRestrictedQuantumDICodeSize 𝒩 𝒳` equals `maxDICodeSize (restrictedCQChannel 𝒩 𝒳)`. -/
@[simp]
theorem maxRestrictedQuantumDICodeSize_eq {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (𝒩 : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (𝒳 : Set (Matrix A A ℂ)) (n : ℕ) (lam₁ lam₂ : ℝ) :
    maxRestrictedQuantumDICodeSize 𝒩 𝒳 n lam₁ lam₂ =
      maxDICodeSize (restrictedCQChannel 𝒩 𝒳) n lam₁ lam₂ := by
  rw [maxRestrictedQuantumDICodeSize_def, maxDICodeSize_def]
  congr 1; ext N
  exact (restrictedQuantumDICodeEquiv 𝒩 𝒳 n N lam₁ lam₂).nonempty_congr

/-- The finite-blocklength superlinear DI rate for $\mathcal{N}|_{\mathcal{X}}$. -/
def restrictedQuantumDIRate {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (𝒩 : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (𝒳 : Set (Matrix A A ℂ)) (n : ℕ) (lam₁ lam₂ : ℝ) : ℝ :=
  Real.logb 2 (maxRestrictedQuantumDICodeSize 𝒩 𝒳 n lam₁ lam₂ : ℝ) /
    ((n : ℝ) * Real.logb 2 (n : ℝ))

/-- Definitional expansion of `restrictedQuantumDIRate`. -/
theorem restrictedQuantumDIRate_def {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (𝒩 : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (𝒳 : Set (Matrix A A ℂ)) (n : ℕ) (lam₁ lam₂ : ℝ) :
    restrictedQuantumDIRate 𝒩 𝒳 n lam₁ lam₂ =
      Real.logb 2 (maxRestrictedQuantumDICodeSize 𝒩 𝒳 n lam₁ lam₂ : ℝ) /
        ((n : ℝ) * Real.logb 2 (n : ℝ)) := rfl

/-- The slightly superlinear DI capacity $\dot{C}_{\mathrm{DI}}(\mathcal{N}|_{\mathcal{X}})$
(Section IV, Corollary IV.3):
$$\dot{C}_{\mathrm{DI}}(\mathcal{N}|_{\mathcal{X}}) :=
  \inf_{\substack{\lambda_1, \lambda_2 > 0 \\ \lambda_1 + \lambda_2 < 1}}
  \liminf_{n \to \infty}
  \frac{\log_2 N_{\mathrm{DI}, \mathcal{X}}(n, \lambda_1, \lambda_2)}{n \log_2 n}.$$ -/
def restrictedQuantumDICapacity {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (𝒩 : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (𝒳 : Set (Matrix A A ℂ)) : ℝ :=
  sInf {R : ℝ | ∃ lam₁ > 0, ∃ lam₂ > 0, lam₁ + lam₂ < 1 ∧
    R = liminf (fun n : ℕ ↦ restrictedQuantumDIRate 𝒩 𝒳 n lam₁ lam₂) atTop}

/-- Definitional expansion of `restrictedQuantumDICapacity`. -/
theorem restrictedQuantumDICapacity_def {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (𝒩 : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (𝒳 : Set (Matrix A A ℂ)) :
    restrictedQuantumDICapacity 𝒩 𝒳 =
      sInf {R : ℝ | ∃ lam₁ > 0, ∃ lam₂ > 0, lam₁ + lam₂ < 1 ∧
        R = liminf (fun n : ℕ ↦ restrictedQuantumDIRate 𝒩 𝒳 n lam₁ lam₂) atTop} := rfl

/-- `restrictedQuantumDICapacity 𝒩 𝒳` equals `superlinearDICapacity (restrictedCQChannel 𝒩 𝒳)`. -/
theorem restrictedQuantumDICapacity_eq_superlinearDICapacity {A B : Type*} [Fintype A]
    [DecidableEq A] [Fintype B] [DecidableEq B] (𝒩 : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (𝒳 : Set (Matrix A A ℂ)) :
    restrictedQuantumDICapacity 𝒩 𝒳 = superlinearDICapacity (restrictedCQChannel 𝒩 𝒳) := by
  rw [restrictedQuantumDICapacity_def, superlinearDICapacity_def]
  simp_rw [restrictedQuantumDIRate_def, diRate_def, maxRestrictedQuantumDICodeSize_eq]

/-- The slightly superlinear optimistic DI capacity
$\dot{C}_{\mathrm{DI}}^{\mathrm{opt}}(\mathcal{N}|_{\mathcal{X}})$ (Section IV, Theorem IV.4):
$$\dot{C}_{\mathrm{DI}}^{\mathrm{opt}}(\mathcal{N}|_{\mathcal{X}}) :=
  \inf_{\substack{\lambda_1, \lambda_2 > 0 \\ \lambda_1 + \lambda_2 < 1}}
  \limsup_{n \to \infty}
  \frac{\log_2 N_{\mathrm{DI}, \mathcal{X}}(n, \lambda_1, \lambda_2)}{n \log_2 n}.$$ -/
def restrictedOptimisticQuantumDICapacity {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (𝒩 : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (𝒳 : Set (Matrix A A ℂ)) : ℝ :=
  sInf {R : ℝ | ∃ lam₁ > 0, ∃ lam₂ > 0, lam₁ + lam₂ < 1 ∧
    R = limsup (fun n : ℕ ↦ restrictedQuantumDIRate 𝒩 𝒳 n lam₁ lam₂) atTop}

/-- Definitional expansion of `restrictedOptimisticQuantumDICapacity`. -/
theorem restrictedOptimisticQuantumDICapacity_def {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (𝒩 : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (𝒳 : Set (Matrix A A ℂ)) :
    restrictedOptimisticQuantumDICapacity 𝒩 𝒳 =
      sInf {R : ℝ | ∃ lam₁ > 0, ∃ lam₂ > 0, lam₁ + lam₂ < 1 ∧
        R = limsup (fun n : ℕ ↦ restrictedQuantumDIRate 𝒩 𝒳 n lam₁ lam₂) atTop} := rfl

/-- `restrictedOptimisticQuantumDICapacity 𝒩 𝒳` equals
`optimisticDICapacity (restrictedCQChannel 𝒩 𝒳)`. -/
theorem restrictedOptimisticQuantumDICapacity_eq_optimisticDICapacity {A B : Type*} [Fintype A]
    [DecidableEq A] [Fintype B] [DecidableEq B] (𝒩 : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (𝒳 : Set (Matrix A A ℂ)) :
    restrictedOptimisticQuantumDICapacity 𝒩 𝒳 =
      optimisticDICapacity (restrictedCQChannel 𝒩 𝒳) := by
  rw [restrictedOptimisticQuantumDICapacity_def, optimisticDICapacity_def]
  simp_rw [restrictedQuantumDIRate_def, diRate_def, maxRestrictedQuantumDICodeSize_eq]

/-- **Section IV, Corollary IV.3**: for a CPTP quantum channel
$\mathcal{N} : A \to B$ (`QuantumInformation.IsQuantumChannel 𝒩`) and a product-state restriction to
encodings in $\mathcal{X} \subseteq \mathcal{S}(A)$ with
$\widetilde{\mathcal{X}} = \mathcal{N}(\mathcal{X})$, for any $\lambda_1, \lambda_2 > 0$ with
$\lambda_1 + \lambda_2 < 1$,
$$\frac{1}{4}\underline{d}_M\!\left(\sqrt{\widetilde{\mathcal{X}}}\right)
  \le \dot{C}_{\mathrm{DI}}(\mathcal{N}|_{\mathcal{X}})
  \le \liminf_{n \to \infty}
    \frac{\log_2 N_{\mathrm{DI}, \mathcal{X}}(n, \lambda_1, \lambda_2)}{n \log_2 n}
  \le \frac{1}{2}\underline{d}_M\!\left(\sqrt{\widetilde{\mathcal{X}}}\right).$$ -/
theorem restricted_quantum_channel_di_capacity_bounds {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] {𝒩 : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    (h𝒩 : QuantumInformation.IsQuantumChannel 𝒩)
    {𝒳 : Set (Matrix A A ℂ)} (h𝒳 : ∀ ρ ∈ 𝒳, ρ.IsDensityMatrix) {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlam : lam₁ + lam₂ < 1) :
    (1 / 4 : ℝ) * lowerMinkowskiDim ((fun σ : Matrix B B ℂ ↦ CFC.sqrt σ) '' (𝒩 '' 𝒳)) ≤
      restrictedQuantumDICapacity 𝒩 𝒳 ∧
    restrictedQuantumDICapacity 𝒩 𝒳 ≤
      liminf (fun n : ℕ ↦ restrictedQuantumDIRate 𝒩 𝒳 n lam₁ lam₂) atTop ∧
    liminf (fun n : ℕ ↦ restrictedQuantumDIRate 𝒩 𝒳 n lam₁ lam₂) atTop ≤
      (1 / 2 : ℝ) * lowerMinkowskiDim ((fun σ : Matrix B B ℂ ↦ CFC.sqrt σ) '' (𝒩 '' 𝒳)) := by
  have hrate_eq :
      (fun n : ℕ ↦ restrictedQuantumDIRate 𝒩 𝒳 n lam₁ lam₂) =
        fun n : ℕ ↦ diRate (restrictedCQChannel 𝒩 𝒳) n lam₁ lam₂ := by
    ext n; rw [restrictedQuantumDIRate_def, diRate_def, maxRestrictedQuantumDICodeSize_eq]
  have hsqrt_eq :
      sqrtOutputStateSet (restrictedCQChannel 𝒩 𝒳) =
        (fun σ : Matrix B B ℂ ↦ CFC.sqrt σ) '' (𝒩 '' 𝒳) := by
    rw [sqrtOutputStateSet_def, outputStateSet_restrictedCQChannel]
  rw [hrate_eq, ← hsqrt_eq, restrictedQuantumDICapacity_eq_superlinearDICapacity]
  exact cq_di_capacity_bounds (isCQChannel_restrictedCQChannel h𝒩 h𝒳) hlam₁ hlam₂ hlam

/-- **Section IV, Theorem IV.4 (Part 2)**: for a CPTP quantum channel
$\mathcal{N} : A \to B$ (`QuantumInformation.IsQuantumChannel 𝒩`) and a product-state restriction to
encodings in $\mathcal{X} \subseteq \mathcal{S}(A)$ with
$\widetilde{\mathcal{X}} = \mathcal{N}(\mathcal{X})$,
$$\frac{1}{4}\overline{d}_M\!\left(\sqrt{\widetilde{\mathcal{X}}}\right)
  \le \dot{C}_{\mathrm{DI}}^{\mathrm{opt}}(\mathcal{N}|_{\mathcal{X}})
  \le \frac{1}{2}\overline{d}_M\!\left(\sqrt{\widetilde{\mathcal{X}}}\right).$$ -/
theorem optimistic_restricted_quantum_di_capacity_bounds {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] {𝒩 : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    (h𝒩 : QuantumInformation.IsQuantumChannel 𝒩)
    {𝒳 : Set (Matrix A A ℂ)} (h𝒳 : ∀ ρ ∈ 𝒳, ρ.IsDensityMatrix) :
    (1 / 4 : ℝ) * upperMinkowskiDim ((fun σ : Matrix B B ℂ ↦ CFC.sqrt σ) '' (𝒩 '' 𝒳)) ≤
      restrictedOptimisticQuantumDICapacity 𝒩 𝒳 ∧
    restrictedOptimisticQuantumDICapacity 𝒩 𝒳 ≤
      (1 / 2 : ℝ) * upperMinkowskiDim ((fun σ : Matrix B B ℂ ↦ CFC.sqrt σ) '' (𝒩 '' 𝒳)) := by
  have hsqrt_eq :
      sqrtOutputStateSet (restrictedCQChannel 𝒩 𝒳) =
        (fun σ : Matrix B B ℂ ↦ CFC.sqrt σ) '' (𝒩 '' 𝒳) := by
    rw [sqrtOutputStateSet_def, outputStateSet_restrictedCQChannel]
  rw [← hsqrt_eq, restrictedOptimisticQuantumDICapacity_eq_optimisticDICapacity]
  have h := optimistic_cq_di_capacity_bounds (isCQChannel_restrictedCQChannel h𝒩 h𝒳)
    (lam₁ := 1 / 3) (lam₂ := 1 / 3) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h.1, h.2.1.trans h.2.2⟩

/-! ### 2. Simultaneous vs. General DI Capacity and Section VI POVM Dimension Contraction -/

/-- The maximum simultaneous DI code size $N_{\mathrm{DI}}^{\mathrm{sim}}(n, \lambda_1, \lambda_2)$
is bounded above by the maximum general DI code size $N_{\mathrm{DI}}(n, \lambda_1, \lambda_2)$. -/
theorem IsCQChannel.maxSimDICodeSize_le_maxDICodeSize {X B : Type*} [Fintype B] [DecidableEq B]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) (n : ℕ)
    {lam₁ lam₂ : ℝ} (hlam : lam₁ + lam₂ < 1) :
    maxSimDICodeSize W n lam₁ lam₂ ≤ maxDICodeSize W n lam₁ lam₂ := by
  rw [maxSimDICodeSize_def, maxDICodeSize_def]
  have hsub :
      {N : ℕ | Nonempty (SimultaneousDICode W n N lam₁ lam₂)} ⊆
        {N : ℕ | Nonempty (DICode W n N lam₁ lam₂)} :=
    fun _ ⟨c⟩ ↦ ⟨c.toDICode⟩
  by_cases hne : {N : ℕ | Nonempty (SimultaneousDICode W n N lam₁ lam₂)}.Nonempty
  · exact csSup_le_csSup (hW.bddAbove_diCode_set n hlam) hne hsub
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le _

/-- For $n \ge 2$ and $\lambda_1 + \lambda_2 < 1$, the simultaneous DI rate is bounded above by the
general DI rate. -/
theorem IsCQChannel.simDIRate_le_diRate {X B : Type*} [Fintype B] [DecidableEq B]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) {n : ℕ}
    (hn : 2 ≤ n) {lam₁ lam₂ : ℝ} (hlam : lam₁ + lam₂ < 1) :
    simDIRate W n lam₁ lam₂ ≤ diRate W n lam₁ lam₂ := by
  rw [simDIRate_def, diRate_def]
  have hdenom_nonneg : 0 ≤ (n : ℝ) * Real.logb 2 (n : ℝ) :=
    mul_nonneg (Nat.cast_nonneg n)
      (Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ n)))
  refine div_le_div_of_nonneg_right ?_ hdenom_nonneg
  have hle := hW.maxSimDICodeSize_le_maxDICodeSize n hlam
  rcases Nat.eq_zero_or_pos (maxSimDICodeSize W n lam₁ lam₂) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.logb_zero]
    rcases Nat.eq_zero_or_pos (maxDICodeSize W n lam₁ lam₂) with h0' | hpos'
    · rw [h0', Nat.cast_zero, Real.logb_zero]
    · exact Real.logb_nonneg one_lt_two (by exact_mod_cast hpos')
  · exact Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr hpos) (by exact_mod_cast hle)

/-- The slightly superlinear simultaneous DI capacity is bounded above by the general superlinear
DI capacity: $\dot{C}_{\mathrm{DI}}^{\mathrm{sim}}(W) \le \dot{C}_{\mathrm{DI}}(W)$. -/
theorem IsCQChannel.superlinearSimDICapacity_le_superlinearDICapacity {X B : Type*}
    [Fintype B] [DecidableEq B] {W : X → Matrix B B ℂ} (hW : IsCQChannel W) :
    superlinearSimDICapacity W ≤ superlinearDICapacity W := by
  rw [superlinearSimDICapacity_def, superlinearDICapacity_def]
  have hbdd :
      BddBelow {R : ℝ | ∃ lam₁ > 0, ∃ lam₂ > 0, lam₁ + lam₂ < 1 ∧
        R = liminf (fun n : ℕ ↦ simDIRate W n lam₁ lam₂) atTop} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨lam₁, _, lam₂, _, hsum, rfl⟩
    have hbdd_sim : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ simDIRate W n lam₁ lam₂) :=
      (hW.isBoundedUnder_diRate hsum).mono_le
        ((eventually_ge_atTop 2).mono fun n hn ↦ hW.simDIRate_le_diRate hn hsum)
    exact le_liminf_of_le hbdd_sim.isCoboundedUnder_ge
      (Eventually.of_forall fun n ↦ simDIRate_nonneg W n lam₁ lam₂)
  have hne :
      {R : ℝ | ∃ lam₁ > 0, ∃ lam₂ > 0, lam₁ + lam₂ < 1 ∧
        R = liminf (fun n : ℕ ↦ diRate W n lam₁ lam₂) atTop}.Nonempty :=
    ⟨_, 1 / 3, by norm_num, 1 / 3, by norm_num, by norm_num, rfl⟩
  refine le_csInf hne ?_
  rintro _ ⟨lam₁, h1, lam₂, h2, hsum, rfl⟩
  refine (csInf_le hbdd ⟨lam₁, h1, lam₂, h2, hsum, rfl⟩).trans ?_
  exact liminf_le_liminf
    ((eventually_ge_atTop 2).mono fun n hn ↦ hW.simDIRate_le_diRate hn hsum)
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n ↦ simDIRate_nonneg W n lam₁ lam₂))
    (hW.isBoundedUnder_diRate hsum).isCoboundedUnder_ge

/-- The concatenated classical channel $\widehat{W}(y|x) = \mathrm{re}\,\mathrm{Tr}(W_x T_y)$
obtained by measuring the outputs of a cq-channel $W : X \to \mathcal{S}(B)$ with a single-system
POVM $T : Y \to \mathrm{Matrix}\,B\,B\,\mathbb{C}$ (Section I, Theorem I.3 and Section VI). -/
def concatClassicalChannel {X B Y : Type*} [Fintype B]
    (W : X → Matrix B B ℂ) (T : Y → Matrix B B ℂ) (x : X) (y : Y) : ℝ :=
  RCLike.re (W x * T y).trace

/-- Definitional expansion of `concatClassicalChannel`. -/
theorem concatClassicalChannel_def {X B Y : Type*} [Fintype B]
    (W : X → Matrix B B ℂ) (T : Y → Matrix B B ℂ) (x : X) (y : Y) :
    concatClassicalChannel W T x y = RCLike.re (W x * T y).trace := rfl

/-- The square-root output probability vector
$\sqrt{\widehat{W}(\cdot|x)} = (\sqrt{\mathrm{re}\,\mathrm{Tr}(W_x T_y)})_{y \in Y} \in
\mathrm{EuclideanSpace}\,\mathbb{R}\,Y$. -/
def sqrtConcatClassicalChannel {X B Y : Type*} [Fintype B]
    (W : X → Matrix B B ℂ) (T : Y → Matrix B B ℂ) (x : X) : EuclideanSpace ℝ Y :=
  (WithLp.equiv 2 (Y → ℝ)).symm (fun y ↦ Real.sqrt (concatClassicalChannel W T x y))

/-- Definitional expansion of `sqrtConcatClassicalChannel`. -/
theorem sqrtConcatClassicalChannel_def {X B Y : Type*} [Fintype B]
    (W : X → Matrix B B ℂ) (T : Y → Matrix B B ℂ) (x : X) :
    sqrtConcatClassicalChannel W T x =
      (WithLp.equiv 2 (Y → ℝ)).symm (fun y ↦ Real.sqrt (concatClassicalChannel W T x y)) := rfl

/-- The output probability distribution space $\widehat{\mathcal{X}} = \{\widehat{W}(\cdot|x) :
x \in X\}$ of the concatenated classical channel $\widehat{W} = T \circ W$. -/
def concatOutputProbSet {X B Y : Type*} [Fintype B]
    (W : X → Matrix B B ℂ) (T : Y → Matrix B B ℂ) : Set (Y → ℝ) :=
  Set.range (concatClassicalChannel W T)

/-- Definitional expansion of `concatOutputProbSet`. -/
theorem concatOutputProbSet_def {X B Y : Type*} [Fintype B]
    (W : X → Matrix B B ℂ) (T : Y → Matrix B B ℂ) :
    concatOutputProbSet W T = Set.range (concatClassicalChannel W T) := rfl

/-- The square-root output probability space
$\sqrt{\widehat{\mathcal{X}}} \subseteq \mathrm{EuclideanSpace}\,\mathbb{R}\,Y$ equipped with the
Euclidean $\ell_2$ metric (Section I, Theorem I.3 and Section VI). -/
def sqrtConcatOutputProbSet {X B Y : Type*} [Fintype B]
    (W : X → Matrix B B ℂ) (T : Y → Matrix B B ℂ) : Set (EuclideanSpace ℝ Y) :=
  Set.range (sqrtConcatClassicalChannel W T)

/-- Definitional expansion of `sqrtConcatOutputProbSet`. -/
theorem sqrtConcatOutputProbSet_def {X B Y : Type*} [Fintype B]
    (W : X → Matrix B B ℂ) (T : Y → Matrix B B ℂ) :
    sqrtConcatOutputProbSet W T = Set.range (sqrtConcatClassicalChannel W T) := rfl

/-- The measurement map $A \mapsto (\|A \sqrt{T_y}\|_2)_{y \in Y}$ from `Matrix B B ℂ` to
`EuclideanSpace ℝ Y` associated with a POVM $T$. -/
def povmSqrtMap {B Y : Type*} [Fintype B] [DecidableEq B]
    (T : Y → Matrix B B ℂ) (A : Matrix B B ℂ) : EuclideanSpace ℝ Y :=
  (WithLp.equiv 2 (Y → ℝ)).symm (fun y ↦ ‖A * CFC.sqrt (T y)‖)

/-- For any cq-channel $W$ and POVM $T$, `povmSqrtMap T` maps $\sqrt{W_x}$ to
`sqrtConcatClassicalChannel W T x`. -/
theorem IsCQChannel.povmSqrtMap_sqrt_eq {X B Y : Type*} [Fintype B] [DecidableEq B]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) {T : Y → Matrix B B ℂ}
    (hT : ∀ y, (T y).PosSemidef) (x : X) :
    povmSqrtMap T (CFC.sqrt (W x)) = sqrtConcatClassicalChannel W T x := by
  ext y
  change ‖CFC.sqrt (W x) * CFC.sqrt (T y)‖ = Real.sqrt (RCLike.re (W x * T y).trace)
  have hsqrt_W : (CFC.sqrt (W x)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (W x))
  have hsqrt_T : (CFC.sqrt (T y)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (T y))
  have hsq : ‖CFC.sqrt (W x) * CFC.sqrt (T y)‖ ^ 2 = RCLike.re (W x * T y).trace := by
    rw [← _root_.inner_self_eq_norm_sq (𝕜 := ℂ),
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_mul, hsqrt_W.isHermitian.eq, hsqrt_T.isHermitian.eq,
      Matrix.mul_assoc (CFC.sqrt (T y)) (CFC.sqrt (W x)) (CFC.sqrt (W x) * CFC.sqrt (T y)),
      ← Matrix.mul_assoc (CFC.sqrt (W x)) (CFC.sqrt (W x)) (CFC.sqrt (T y)),
      CFC.sqrt_mul_sqrt_self (W x) (hW.apply x).posSemidef.nonneg,
      Matrix.trace_mul_comm (CFC.sqrt (T y)) (W x * CFC.sqrt (T y)),
      Matrix.mul_assoc (W x) (CFC.sqrt (T y)) (CFC.sqrt (T y)),
      CFC.sqrt_mul_sqrt_self (T y) (hT y).nonneg]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Consequently, $\sqrt{\widehat{\mathcal{X}}}$ is the image of $\sqrt{\widetilde{\mathcal{X}}}$
under `povmSqrtMap T`. -/
theorem IsCQChannel.sqrtConcatOutputProbSet_eq_image {X B Y : Type*} [Fintype B] [DecidableEq B]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) {T : Y → Matrix B B ℂ}
    (hT : ∀ y, (T y).PosSemidef) :
    sqrtConcatOutputProbSet W T = povmSqrtMap T '' sqrtOutputStateSet W := by
  rw [sqrtConcatOutputProbSet_def, sqrtOutputStateSet_eq_range]
  ext v
  simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, (hW.povmSqrtMap_sqrt_eq hT x).trans hx⟩,
    fun ⟨x, hx⟩ ↦ ⟨x, (hW.povmSqrtMap_sqrt_eq hT x).symm.trans hx⟩⟩

/-- For any POVM $T : Y \to \mathrm{Matrix}\,B\,B\,\mathbb{C}$, `povmSqrtMap T` is $1$-Lipschitz
from the Frobenius metric on `Matrix B B ℂ` to the Euclidean $\ell_2$ metric on
`EuclideanSpace ℝ Y`:
$$\|\mathrm{povmSqrtMap}\,T\,A - \mathrm{povmSqrtMap}\,T\,C\|_2^2
  = \sum_{y \in Y} (\|A\sqrt{T_y}\|_2 - \|C\sqrt{T_y}\|_2)^2
  \le \sum_{y \in Y} \|(A - C)\sqrt{T_y}\|_2^2
  = \mathrm{re}\,\mathrm{Tr}\!\left((A - C)^H (A - C) \sum_{y \in Y} T_y\right)
  = \|A - C\|_2^2.$$ -/
theorem lipschitzWith_povmSqrtMap {B Y : Type*} [Fintype B] [DecidableEq B] [Fintype Y]
    {T : Y → Matrix B B ℂ} (hT : QuantumInformation.IsPOVM T) :
    LipschitzWith 1 (povmSqrtMap T) := by
  refine LipschitzWith.of_dist_le_mul fun A C ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq]
  have hsum_eq :
      ∑ y : Y, ‖(A - C) * CFC.sqrt (T y)‖ ^ 2 = ‖A - C‖ ^ 2 := by
    have hterm (y : Y) :
        ‖(A - C) * CFC.sqrt (T y)‖ ^ 2 = RCLike.re ((A - C)ᴴ * (A - C) * T y).trace := by
      have hsqrt_T : (CFC.sqrt (T y)).PosSemidef :=
        Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (T y))
      rw [← _root_.inner_self_eq_norm_sq (𝕜 := ℂ),
        Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        conjTranspose_mul, hsqrt_T.isHermitian.eq,
        Matrix.mul_assoc (CFC.sqrt (T y)) (A - C)ᴴ ((A - C) * CFC.sqrt (T y)),
        Matrix.trace_mul_comm (CFC.sqrt (T y)) ((A - C)ᴴ * ((A - C) * CFC.sqrt (T y))),
        ← Matrix.mul_assoc (A - C)ᴴ (A - C) (CFC.sqrt (T y)),
        Matrix.mul_assoc ((A - C)ᴴ * (A - C)) (CFC.sqrt (T y)) (CFC.sqrt (T y)),
        CFC.sqrt_mul_sqrt_self (T y) (hT.posSemidef y).nonneg]
    simp_rw [hterm]
    have htr_sum :
        (∑ y : Y, RCLike.re ((A - C)ᴴ * (A - C) * T y).trace) =
          RCLike.re (((A - C)ᴴ * (A - C) * ∑ y : Y, T y).trace) := by
      rw [Matrix.mul_sum, Matrix.trace_sum, map_sum]
    rw [htr_sum, hT.sum_eq_one, mul_one,
      ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      _root_.inner_self_eq_norm_sq (𝕜 := ℂ)]
  have hsum_le :
      ∑ y : Y, ‖(povmSqrtMap T A - povmSqrtMap T C) y‖ ^ 2 ≤ ‖A - C‖ ^ 2 := by
    rw [← hsum_eq]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    change |‖A * CFC.sqrt (T y)‖ - ‖C * CFC.sqrt (T y)‖| ^ 2 ≤ ‖(A - C) * CFC.sqrt (T y)‖ ^ 2
    rw [sq_abs]
    have hrev :
        |‖A * CFC.sqrt (T y)‖ - ‖C * CFC.sqrt (T y)‖| ≤ ‖(A - C) * CFC.sqrt (T y)‖ := by
      rw [sub_mul]
      exact abs_norm_sub_norm_le (A * CFC.sqrt (T y)) (C * CFC.sqrt (T y))
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hrev 2
    rwa [sq_abs] at hpow
  exact (Real.sqrt_le_sqrt hsum_le).trans_eq (Real.sqrt_sq (norm_nonneg _))

/-- **Section VI, POVM Lower Minkowski Dimension Inequality**: for any cq-channel
$W : X \to \mathcal{S}(B)$ and any single-system POVM $T : Y \to \mathrm{Matrix}\,B\,B\,\mathbb{C}$,
the square-root output probability space $\sqrt{\widehat{\mathcal{X}}}$ of the concatenated
classical channel $\widehat{W} = T \circ W$ satisfies
$$\underline{d}_M\!\left(\sqrt{\widehat{\mathcal{X}}}\right)
  \le \underline{d}_M\!\left(\sqrt{\widetilde{\mathcal{X}}}\right).$$ -/
theorem IsCQChannel.lowerMinkowskiDim_sqrtConcatOutputProbSet_le {X B Y : Type*}
    [Fintype B] [DecidableEq B] [Fintype Y]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) {T : Y → Matrix B B ℂ}
    (hT : QuantumInformation.IsPOVM T) :
    lowerMinkowskiDim (sqrtConcatOutputProbSet W T) ≤
      lowerMinkowskiDim (sqrtOutputStateSet W) := by
  rw [lowerMinkowskiDim_def, lowerMinkowskiDim_def,
    hW.sqrtConcatOutputProbSet_eq_image hT.posSemidef]
  exact ENNReal.toReal_mono hW.lowerBoxDim_sqrtOutputStateSet_lt_top.ne
    (lowerBoxDim_image_le_of_lipschitzOnWith (lipschitzWith_povmSqrtMap hT).lipschitzOnWith)

/-- **Section VI, POVM Upper Minkowski Dimension Inequality**: for any cq-channel
$W : X \to \mathcal{S}(B)$ and any single-system POVM $T : Y \to \mathrm{Matrix}\,B\,B\,\mathbb{C}$,
$$\overline{d}_M\!\left(\sqrt{\widehat{\mathcal{X}}}\right)
  \le \overline{d}_M\!\left(\sqrt{\widetilde{\mathcal{X}}}\right).$$ -/
theorem IsCQChannel.upperMinkowskiDim_sqrtConcatOutputProbSet_le {X B Y : Type*}
    [Fintype B] [DecidableEq B] [Fintype Y]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) {T : Y → Matrix B B ℂ}
    (hT : QuantumInformation.IsPOVM T) :
    upperMinkowskiDim (sqrtConcatOutputProbSet W T) ≤
      upperMinkowskiDim (sqrtOutputStateSet W) := by
  rw [upperMinkowskiDim_def, upperMinkowskiDim_def,
    hW.sqrtConcatOutputProbSet_eq_image hT.posSemidef]
  exact ENNReal.toReal_mono hW.upperBoxDim_sqrtOutputStateSet_lt_top.ne
    (upperBoxDim_image_le_of_lipschitzOnWith (lipschitzWith_povmSqrtMap hT).lipschitzOnWith)

/-- The diagonal cq-channel $x \mapsto \mathrm{diag}(\widehat{W}(\cdot|x))$ induced by
concatenating a cq-channel $W : X \to \mathcal{S}(B)$ with a POVM
$T : Y \to \mathrm{Matrix}\,B\,B\,\mathbb{C}$. -/
def concatDiagCQChannel {X B Y : Type*} [Fintype B] [DecidableEq Y]
    (W : X → Matrix B B ℂ) (T : Y → Matrix B B ℂ) (x : X) : Matrix Y Y ℂ :=
  Matrix.diagonal (fun y : Y ↦ (concatClassicalChannel W T x y : ℂ))

/-- Definitional expansion of `concatDiagCQChannel`. -/
theorem concatDiagCQChannel_def {X B Y : Type*} [Fintype B] [DecidableEq Y]
    (W : X → Matrix B B ℂ) (T : Y → Matrix B B ℂ) (x : X) :
    concatDiagCQChannel W T x =
      Matrix.diagonal (fun y : Y ↦ (concatClassicalChannel W T x y : ℂ)) := rfl

/-- For any cq-channel $W$ and POVM $T$, every entry $\widehat{W}(y|x)$ of `concatClassicalChannel`
is nonnegative. -/
theorem IsCQChannel.concatClassicalChannel_nonneg {X B Y : Type*} [Fintype B]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) {T : Y → Matrix B B ℂ}
    (hT : ∀ y, (T y).PosSemidef) (x : X) (y : Y) :
    0 ≤ concatClassicalChannel W T x y :=
  re_trace_mul_nonneg_of_posSemidef (hW.apply x).posSemidef (hT y)

/-- For any cq-channel $W$ and POVM $T$, $\sum_{y \in Y} \widehat{W}(y|x) = 1$. -/
theorem IsCQChannel.sum_concatClassicalChannel {X B Y : Type*} [Fintype B] [DecidableEq B]
    [Fintype Y] {W : X → Matrix B B ℂ} (hW : IsCQChannel W) {T : Y → Matrix B B ℂ}
    (hT : QuantumInformation.IsPOVM T) (x : X) :
    ∑ y : Y, concatClassicalChannel W T x y = 1 := by
  simp only [concatClassicalChannel_def]
  rw [← map_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, hT.sum_eq_one, mul_one]
  exact (hW.apply x).re_trace

/-- For any cq-channel $W$ and POVM $T$, `concatDiagCQChannel W T` is a valid cq-channel. -/
theorem IsCQChannel.isCQChannel_concatDiagCQChannel {X B Y : Type*} [Fintype B] [DecidableEq B]
    [Fintype Y] [DecidableEq Y] {W : X → Matrix B B ℂ} (hW : IsCQChannel W)
    {T : Y → Matrix B B ℂ} (hT : QuantumInformation.IsPOVM T) :
    IsCQChannel (concatDiagCQChannel W T) := by
  intro x
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨posSemidef_diagonal_of_nonneg _
    (hW.concatClassicalChannel_nonneg hT.posSemidef x), ?_⟩
  rw [concatDiagCQChannel_def, Matrix.trace_diagonal, ← Complex.ofReal_sum,
    hW.sum_concatClassicalChannel hT x, Complex.ofReal_one]

/-- Diagonal embedding of a real Euclidean vector $v \in \mathrm{EuclideanSpace}\,\mathbb{R}\,Y$
as a complex diagonal matrix $\mathrm{diag}(v) \in \mathrm{Matrix}\,Y\,Y\,\mathbb{C}$. -/
def diagRealMatrix {Y : Type*} [DecidableEq Y] (v : EuclideanSpace ℝ Y) : Matrix Y Y ℂ :=
  Matrix.diagonal (fun y : Y ↦ (v y : ℂ))

/-- `diagRealMatrix` preserves Frobenius/Euclidean distances:
$\|\mathrm{diag}(u) - \mathrm{diag}(v)\|_2 = \|u - v\|_2$. -/
theorem dist_diagRealMatrix {Y : Type*} [Fintype Y] [DecidableEq Y]
    (u v : EuclideanSpace ℝ Y) :
    dist (diagRealMatrix u) (diagRealMatrix v) = dist u v := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsub :
      diagRealMatrix u - diagRealMatrix v =
        Matrix.diagonal (fun y : Y ↦ (((u - v) y : ℝ) : ℂ)) := by
    ext i j
    simp only [diagRealMatrix, Matrix.sub_apply, Matrix.diagonal_apply, PiLp.sub_apply]
    by_cases hij : i = j <;> simp [hij]
  have hsq : ‖diagRealMatrix u - diagRealMatrix v‖ ^ 2 = ‖u - v‖ ^ 2 := by
    rw [← _root_.inner_self_eq_norm_sq (𝕜 := ℂ),
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hsub]
    have hconj :
        (Matrix.diagonal (fun y : Y ↦ (((u - v) y : ℝ) : ℂ)))ᴴ =
          Matrix.diagonal (fun y : Y ↦ (((u - v) y : ℝ) : ℂ)) := by
      ext i j
      rw [Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    rw [hconj, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, map_sum,
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq, ← Complex.ofReal_mul]
    rfl
  exact le_antisymm
    (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq.le)
    (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq.ge)

/-- `diagRealMatrix` is $(1, 1)$-bi-Lipschitz on any subset of `EuclideanSpace ℝ Y`. -/
theorem biLipschitzOnWith_diagRealMatrix {Y : Type*} [Fintype Y] [DecidableEq Y]
    (S : Set (EuclideanSpace ℝ Y)) :
    BiLipschitzOnWith 1 1 diagRealMatrix S := by
  rw [biLipschitzOnWith_iff_dist]
  intro u _ v _
  rw [NNReal.coe_one, one_mul, one_mul, dist_diagRealMatrix]
  exact ⟨le_rfl, le_rfl⟩

/-- `diagRealMatrix` maps `sqrtConcatOutputProbSet W T` onto
`sqrtOutputStateSet (concatDiagCQChannel W T)`. -/
theorem IsCQChannel.sqrtOutputStateSet_concatDiagCQChannel_eq_image {X B Y : Type*}
    [Fintype B] [Fintype Y] [DecidableEq Y]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) {T : Y → Matrix B B ℂ}
    (hT : ∀ y, (T y).PosSemidef) :
    sqrtOutputStateSet (concatDiagCQChannel W T) =
      diagRealMatrix '' sqrtConcatOutputProbSet W T := by
  rw [sqrtOutputStateSet_eq_range, sqrtConcatOutputProbSet_def]
  ext A
  simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨x, ?_⟩⟩
  · rw [← hx, concatDiagCQChannel_def,
      cfc_sqrt_diagonal_of_nonneg _ (hW.concatClassicalChannel_nonneg hT x)]
    rfl
  · rw [← hx, concatDiagCQChannel_def,
      cfc_sqrt_diagonal_of_nonneg _ (hW.concatClassicalChannel_nonneg hT x)]
    rfl

/-- The lower Minkowski dimension of `sqrtOutputStateSet (concatDiagCQChannel W T)` equals
`lowerMinkowskiDim (sqrtConcatOutputProbSet W T)`. -/
theorem IsCQChannel.lowerMinkowskiDim_sqrtOutputStateSet_concatDiagCQChannel {X B Y : Type*}
    [Fintype B] [Fintype Y] [DecidableEq Y]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) {T : Y → Matrix B B ℂ}
    (hT : ∀ y, (T y).PosSemidef) :
    lowerMinkowskiDim (sqrtOutputStateSet (concatDiagCQChannel W T)) =
      lowerMinkowskiDim (sqrtConcatOutputProbSet W T) := by
  rw [lowerMinkowskiDim_def, lowerMinkowskiDim_def,
    hW.sqrtOutputStateSet_concatDiagCQChannel_eq_image hT,
    (biLipschitzOnWith_diagRealMatrix _).lowerBoxDim_image]

/-- For any two Hermitian matrices $A, C$, the trace of $A C$ equals its real part cast to
$\mathbb{C}$. -/
theorem trace_mul_eq_ofReal_re_of_isHermitian {B : Type*} [Fintype B]
    {A C : Matrix B B ℂ} (hA : A.IsHermitian) (hC : C.IsHermitian) :
    (A * C).trace = (RCLike.re (A * C).trace : ℂ) := by
  have hconj : star (A * C).trace = (A * C).trace := by
    rw [← Matrix.trace_conjTranspose, conjTranspose_mul, hA.eq, hC.eq, Matrix.trace_mul_comm]
  apply Complex.ext
  · rfl
  · have him : (star (A * C).trace).im = ((A * C).trace).im := congrArg Complex.im hconj
    simp only [RCLike.star_def, Complex.conj_im] at him
    simpa using show ((A * C).trace).im = 0 by linarith

/-- The $n$-fold tensor power $T^{\otimes n} : (\mathrm{Fin}\,n \to Y) \to
\mathrm{Matrix}\,(\mathrm{Fin}\,n \to B)\,(\mathrm{Fin}\,n \to B)\,\mathbb{C}$ of a POVM $T$ is a
valid POVM. -/
theorem isPOVM_piKronecker {B Y : Type*} [Finite B] [DecidableEq B] [Fintype Y]
    {T : Y → Matrix B B ℂ} (hT : QuantumInformation.IsPOVM T) (n : ℕ) :
    QuantumInformation.IsPOVM
      (fun σ : Fin n → Y ↦ Matrix.piKronecker (fun i : Fin n ↦ T (σ i))) := by
  have := Fintype.ofFinite B
  rw [QuantumInformation.isPOVM_iff]
  refine ⟨fun σ ↦ Matrix.PosSemidef.piKronecker fun i ↦ hT.posSemidef (σ i), ?_⟩
  ext f g
  simp only [Matrix.sum_apply, Matrix.piKronecker_apply]
  rw [← Fintype.prod_sum (fun (i : Fin n) (y : Y) ↦ T y (f i) (g i))]
  have hsum_i (i : Fin n) : ∑ y : Y, T y (f i) (g i) = (1 : Matrix B B ℂ) (f i) (g i) := by
    rw [← Matrix.sum_apply, hT.sum_eq_one]
  simp_rw [hsum_i]
  have hone := congrFun (congrFun (Matrix.piKronecker_one (ι := Fin n) (α := fun _ ↦ B)
    (R := ℂ)) f) g
  simpa only [Matrix.piKronecker_apply] using hone

/-- Lifting an entropy-typical-projector DI code over the concatenated diagonal cq-channel
`concatDiagCQChannel W T` via the $n$-fold product POVM $T^{\otimes n}$ yields a simultaneous DI
code over $W$ with the same blocklength, message count, and error thresholds. -/
def IsCQChannel.liftEntropyTypicalToSimultaneousDICode {X B Y : Type*}
    [Fintype B] [DecidableEq B] [Fintype Y] [DecidableEq Y]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) {T : Y → Matrix B B ℂ}
    (hT : QuantumInformation.IsPOVM T) {n K : ℕ} {δ lam₁ lam₂ : ℝ}
    (code : DICode (concatDiagCQChannel W T) n K lam₁ lam₂)
    (hE : ∀ i : Fin K,
      code.E i = entropyTypicalProjector (concatDiagCQChannel W T) n δ (code.u i)) :
    SimultaneousDICode W n K lam₁ lam₂ := by
  classical
  let eY : Fin (Fintype.card (Fin n → Y)) ≃ (Fin n → Y) :=
    (Fintype.equivFin (Fin n → Y)).symm
  let D : Fin (Fintype.card (Fin n → Y)) → Matrix (Fin n → B) (Fin n → B) ℂ :=
    fun m ↦ Matrix.piKronecker (fun i : Fin n ↦ T (eY m i))
  have hD_povm : QuantumInformation.IsPOVM D := by
    rw [QuantumInformation.isPOVM_iff]
    refine ⟨fun m ↦ Matrix.PosSemidef.piKronecker fun i ↦ hT.posSemidef (eY m i), ?_⟩
    have hsum_comp :
        ∑ m : Fin (Fintype.card (Fin n → Y)), D m =
          ∑ σ : Fin n → Y, Matrix.piKronecker (fun i : Fin n ↦ T (σ i)) :=
      Equiv.sum_comp eY (fun σ ↦ Matrix.piKronecker (fun i : Fin n ↦ T (σ i)))
    rw [hsum_comp, (isPOVM_piKronecker hT n).sum_eq_one]
  let Ω (x : Fin n → X) : Set ℝ :=
    typicalInterval
      (Matrix.vonNeumannEntropyTwo (cqChannelExtend (concatDiagCQChannel W T) n x)) δ n
  let S_typ (x : Fin n → X) : Finset (Fin n → Y) :=
    Finset.univ.filter (fun σ : Fin n → Y ↦
      prodProb (fun i ↦ concatClassicalChannel W T (x i)) σ ∈ Ω x)
  let M_typ (x : Fin n → X) : Finset (Fin (Fintype.card (Fin n → Y))) :=
    (S_typ x).map eY.symm.toEmbedding
  let E_sim (x : Fin n → X) : Matrix (Fin n → B) (Fin n → B) ℂ :=
    ∑ m ∈ M_typ x, D m
  have htr_eq (x' x : Fin n → X) :
      RCLike.re (cqChannelExtend W n x' * E_sim x).trace =
        RCLike.re (cqChannelExtend (concatDiagCQChannel W T) n x' *
          entropyTypicalProjector (concatDiagCQChannel W T) n δ x).trace := by
    have hE_sum :
        E_sim x = ∑ σ ∈ S_typ x, Matrix.piKronecker (fun i : Fin n ↦ T (σ i)) := by
      dsimp [E_sim, M_typ, D]
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp
    rw [hE_sum, Matrix.mul_sum, Matrix.trace_sum, map_sum]
    have hterm_lhs (σ : Fin n → Y) :
        RCLike.re (cqChannelExtend W n x' *
          Matrix.piKronecker (fun i : Fin n ↦ T (σ i))).trace =
          prodProb (fun i ↦ concatClassicalChannel W T (x' i)) σ := by
      rw [cqChannelExtend_def, Matrix.piKronecker_mul, Matrix.trace_piKronecker]
      have hfac (i : Fin n) :
          (W (x' i) * T (σ i)).trace = (concatClassicalChannel W T (x' i) (σ i) : ℂ) :=
        trace_mul_eq_ofReal_re_of_isHermitian
          (hW.apply (x' i)).isHermitian (hT.isHermitian (σ i))
      simp_rw [hfac]
      rw [← Complex.ofReal_prod, ← prodProb_def]
      rfl
    simp_rw [hterm_lhs]
    have hdiag_ext :
        cqChannelExtend (concatDiagCQChannel W T) n x' =
          Matrix.diagonal (fun σ : Fin n → Y ↦
            ((prodProb (fun i ↦ concatClassicalChannel W T (x' i)) σ : ℝ) : ℂ)) :=
      cqChannelExtend_diagonal_eq (concatClassicalChannel W T) n x'
    have hmem (σ : Fin n → Y) :
        σ ∈ S_typ x ↔ prodProb (fun i ↦ concatClassicalChannel W T (x i)) σ ∈ Ω x := by
      simp [S_typ]
    have hdiag_proj :
        entropyTypicalProjector (concatDiagCQChannel W T) n δ x =
          Matrix.diagonal (fun σ : Fin n → Y ↦ if σ ∈ S_typ x then (1 : ℂ) else 0) := by
      change entropyTypicalProjector
          (fun x ↦ Matrix.diagonal (fun y : Y ↦ (concatClassicalChannel W T x y : ℂ))) n δ x = _
      rw [entropyTypicalProjector_diagonal_eq]
      congr 1; funext σ
      change (((Ω x).indicator (1 : ℝ → ℝ)
        (prodProb (fun i ↦ concatClassicalChannel W T (x i)) σ) : ℝ) : ℂ) =
        if σ ∈ S_typ x then (1 : ℂ) else 0
      by_cases hσ : prodProb (fun i ↦ concatClassicalChannel W T (x i)) σ ∈ Ω x
      · have hσ' : σ ∈ S_typ x := (hmem σ).mpr hσ
        simp only [hσ', ↓reduceIte, Set.indicator_of_mem hσ, Pi.one_apply, Complex.ofReal_one]
      · have hσ' : σ ∉ S_typ x := fun h ↦ hσ ((hmem σ).mp h)
        simp only [hσ', ↓reduceIte, Set.indicator_of_notMem hσ, Complex.ofReal_zero]
    rw [hdiag_ext, hdiag_proj, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
      map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases hσ : prodProb (fun i ↦ concatClassicalChannel W T (x i)) σ ∈ Ω x
    · have hσ' : σ ∈ S_typ x := (hmem σ).mpr hσ
      simp only [hσ, hσ', ↓reduceIte, mul_one]
      rfl
    · have hσ' : σ ∉ S_typ x := fun h ↦ hσ ((hmem σ).mp h)
      simp only [hσ, hσ', ↓reduceIte, mul_zero, map_zero]
  exact
    { u := code.u
      E := fun i ↦ E_sim (code.u i)
      effect := fun i ↦ isEffect_sum_of_isPOVM hD_povm (M_typ (code.u i))
      typeI_le := fun i ↦ by
        rw [htr_eq (code.u i) (code.u i), ← hE i]
        exact code.typeI_le i
      typeII_le := fun i₁ i₂ hne ↦ by
        rw [htr_eq (code.u i₁) (code.u i₂), ← hE i₂]
        exact code.typeII_le i₁ i₂ hne
      numOutcomes := Fintype.card (Fin n → Y)
      D := D
      povm := hD_povm
      coarseGrain := fun i ↦ M_typ (code.u i)
      E_eq := fun _ ↦ rfl }

/-- **Simultaneous DI Capacity Lower Bound** (Section I, Theorem I.3): for any
cq-channel $W : X \to \mathcal{S}(B)$ and any single-system POVM
$T : Y \to \mathrm{Matrix}\,B\,B\,\mathbb{C}$ inducing the concatenated classical channel
$\widehat{W} = T \circ W$,
$$\frac{1}{4}\underline{d}_M\!\left(\sqrt{\widehat{\mathcal{X}}}\right)
  \le \dot{C}_{\mathrm{DI}}^{\mathrm{sim}}(W).$$ -/
theorem IsCQChannel.quarter_lowerMinkowskiDim_le_superlinearSimDICapacity
    {X B Y : Type*} [Fintype B] [DecidableEq B] [Fintype Y]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) {T : Y → Matrix B B ℂ}
    (hT : QuantumInformation.IsPOVM T) :
    (1 / 4 : ℝ) * lowerMinkowskiDim (sqrtConcatOutputProbSet W T) ≤
      superlinearSimDICapacity W := by
  classical
  rw [← hW.lowerMinkowskiDim_sqrtOutputStateSet_concatDiagCQChannel hT.posSemidef,
    superlinearSimDICapacity_def]
  refine quarter_lowerMinkowskiDim_le_sInf_liminf_of_entropyTypical_lift
    (hW.isCQChannel_concatDiagCQChannel hT) (maxSimDICodeSize W)
    (fun {_ _} hlam ↦ ?_) (fun n _ _ _ _ hlam code hE ↦ ?_)
  · exact (hW.isBoundedUnder_diRate hlam).mono_le
      ((eventually_ge_atTop 2).mono fun n hn ↦ hW.simDIRate_le_diRate hn hlam)
  · exact le_csSup (hW.bddAbove_simDICode_set n hlam)
      ⟨hW.liftEntropyTypicalToSimultaneousDICode hT code hE⟩

/-- **Section I, Theorem I.3**: for any cq-channel
$W : X \to \mathcal{S}(B)$ and any single-system POVM $T : Y \to \mathrm{Matrix}\,B\,B\,\mathbb{C}$
inducing the concatenated classical channel $\widehat{W} = T \circ W$,
$$\frac{1}{4}\underline{d}_M\!\left(\sqrt{\widehat{\mathcal{X}}}\right)
  \le \dot{C}_{\mathrm{DI}}^{\mathrm{sim}}(W)
  \le \dot{C}_{\mathrm{DI}}(W)
  \le \frac{1}{2}\underline{d}_M\!\left(\sqrt{\widetilde{\mathcal{X}}}\right), \qquad
  \frac{1}{4}\underline{d}_M\!\left(\sqrt{\widetilde{\mathcal{X}}}\right)
  \le \dot{C}_{\mathrm{DI}}(W).$$ -/
theorem simultaneous_and_general_di_capacity_bounds {X B Y : Type*}
    [Fintype B] [DecidableEq B] [Fintype Y]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) {T : Y → Matrix B B ℂ}
    (hT : QuantumInformation.IsPOVM T) :
    (1 / 4 : ℝ) * lowerMinkowskiDim (sqrtConcatOutputProbSet W T) ≤
      superlinearSimDICapacity W ∧
    (1 / 4 : ℝ) * lowerMinkowskiDim (sqrtOutputStateSet W) ≤ superlinearDICapacity W ∧
    superlinearSimDICapacity W ≤ superlinearDICapacity W ∧
    superlinearDICapacity W ≤ (1 / 2 : ℝ) * lowerMinkowskiDim (sqrtOutputStateSet W) := by
  have hcap := cq_di_capacity_bounds hW (lam₁ := 1 / 3) (lam₂ := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hW.quarter_lowerMinkowskiDim_le_superlinearSimDICapacity hT,
    hcap.1,
    hW.superlinearSimDICapacity_le_superlinearDICapacity,
    hcap.2.1.trans hcap.2.2⟩

end Papers.arxiv_2504_20991
