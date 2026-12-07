module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anouar Kouraich, Chokri Manai, Simone
   Warzel, "The Quantum Random Energy Model is the Limit of Quantum $ p $-Spin Glasses",
   arXiv:2505.02458 (v2), https://arxiv.org/abs/2505.02458. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ConfigurationModel.CutCounting
public import Papers.arxiv_2505_02458.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum

/-!
# Geometry and Combinatorics of Extreme Negative Deviations

Extreme negative energy sites $\mathcal{L}_\varepsilon$, their $1$-step Hamming neighborhood
$\mathcal{L}_\varepsilon^+$, the block-perturbation decomposition of the quantum $p$-spin
Hamiltonian, maximal $r$-connected components $\mathcal{C}_{\varepsilon,r}$, the last-exit path
thinning algorithm, Hamming ball volume bounds via binary entropy, separated-path covariance
estimates, and cluster scale selection for Kouraich, Manai, and Warzel,
*The Quantum Random Energy Model is the Limit of Quantum $p$-Spin Glasses* (`arXiv:2505.02458v2`).

## Main declarations

- **Extreme negative deviations & Hamiltonian decomposition (Equations 2.3–2.4)**:
  `extremeNegSet`, `extremeNegNbhd`, `diagRestricted`, `restrictedTransverseFieldMat`,
  `restrictedHamiltonian`, `quantumPSpinHamiltonian_decomp`.
- **Maximal $r$-connected components (Definition 2.2 & Equation 2.5)**:
  `RStepReachable`, `IsRConnectedIn`, `rConnectedComponentOf`, `maximalRConnectedComponents`,
  `pairwiseDisjoint_maximalRConnectedComponents`, `biUnion_maximalRConnectedComponents`,
  `hammingDist_ge_of_ne_maximalRConnectedComponents`.
- **Last-exit path thinning (Lemma 2.4)**:
  `exists_separated_extremeNeg_path`.
- **Hamming ball volume, covariance bound, and cluster scale parameters (Equations 2.7–2.10)**:
  `card_closedBall_le_exp_binaryEntropy`, `sum_cov_separated_path_le`,
  `exists_cluster_scale_params`.

## Source correspondence

`PSpinLimit_v2.tex`, Section 2.2:
- Equations (2.1)–(2.4): `extremeNegSet`, `extremeNegNbhd`, `restrictedTransverseFieldMat`,
  `restrictedHamiltonian`, `quantumPSpinHamiltonian_decomp`.
- Definition 2.2 & Equation (2.5): `IsRConnectedIn`, `maximalRConnectedComponents`,
  `pairwiseDisjoint_maximalRConnectedComponents`, `biUnion_maximalRConnectedComponents`.
- Lemma 2.4 (lines 339–400): `exists_separated_extremeNeg_path`,
  `card_closedBall_le_exp_binaryEntropy`, `sum_cov_separated_path_le`,
  `exists_cluster_scale_params`.
-/

@[expose] public section

namespace Papers.arxiv_2505_02458

open Filter Finset Matrix ProbabilityTheory ProbabilityTheory.ConfigurationModel Real Topology

noncomputable section

/-! ### 1. Extreme Negative Deviation Set, Neighborhood, and Hamiltonian Decomposition -/

/-- The set $\mathcal{L}_\varepsilon = \{\sigma \in \mathcal{Q}_N \mid U(\sigma) < -\varepsilon N\}$
of configurations with extreme negative energy (Equation 2.1). -/
def extremeNegSet (N : ℕ) (U : SpinConfig N → ℝ) (ε : ℝ) : Set (SpinConfig N) :=
  {σ | U σ < -ε * (N : ℝ)}

theorem extremeNegSet_def (N : ℕ) (U : SpinConfig N → ℝ) (ε : ℝ) :
    extremeNegSet N U ε = {σ | U σ < -ε * (N : ℝ)} := rfl

@[simp] theorem mem_extremeNegSet_iff {N : ℕ} {U : SpinConfig N → ℝ} {ε : ℝ}
    {σ : SpinConfig N} :
    σ ∈ extremeNegSet N U ε ↔ U σ < -ε * (N : ℝ) := Iff.rfl

/-- The $1$-step Hamming neighborhood
$\mathcal{L}_\varepsilon^+ = \{\sigma \in \mathcal{Q}_N \mid \mathrm{dist}(\sigma,
\mathcal{L}_\varepsilon) \le 1\}$ (Equation 2.2). -/
def extremeNegNbhd (N : ℕ) (U : SpinConfig N → ℝ) (ε : ℝ) : Set (SpinConfig N) :=
  {σ | ∃ τ ∈ extremeNegSet N U ε, hammingDist σ τ ≤ 1}

theorem extremeNegNbhd_def (N : ℕ) (U : SpinConfig N → ℝ) (ε : ℝ) :
    extremeNegNbhd N U ε = {σ | ∃ τ ∈ extremeNegSet N U ε, hammingDist σ τ ≤ 1} := rfl

@[simp] theorem mem_extremeNegNbhd_iff {N : ℕ} {U : SpinConfig N → ℝ} {ε : ℝ}
    {σ : SpinConfig N} :
    σ ∈ extremeNegNbhd N U ε ↔ ∃ τ ∈ extremeNegSet N U ε, hammingDist σ τ ≤ 1 := Iff.rfl

theorem extremeNegSet_subset_extremeNegNbhd (N : ℕ) (U : SpinConfig N → ℝ) (ε : ℝ) :
    extremeNegSet N U ε ⊆ extremeNegNbhd N U ε :=
  fun σ hσ ↦ ⟨σ, hσ, by simp⟩

/-- Diagonal multiplication operator $U \mathbf{1}_S$ on $\ell^2(\mathcal{Q}_N)$ supported on
$S \subseteq \mathcal{Q}_N$. -/
def diagRestricted (N : ℕ) (U : SpinConfig N → ℝ) (S : Set (SpinConfig N)) :
    Matrix (SpinConfig N) (SpinConfig N) ℂ :=
  Matrix.diagonal (S.indicator fun σ ↦ (U σ : ℂ))

theorem diagRestricted_def (N : ℕ) (U : SpinConfig N → ℝ) (S : Set (SpinConfig N)) :
    diagRestricted N U S = Matrix.diagonal (S.indicator fun σ ↦ (U σ : ℂ)) := rfl

@[simp] theorem diagRestricted_apply (N : ℕ) (U : SpinConfig N → ℝ) (S : Set (SpinConfig N))
    (σ σ' : SpinConfig N) :
    diagRestricted N U S σ σ' =
      if σ = σ' then S.indicator (fun x ↦ (U x : ℂ)) σ else 0 := by
  simp only [diagRestricted_def, Matrix.diagonal_apply]

/-- Transverse field operator $T_S$ restricted to a subset $S \subseteq \mathcal{Q}_N$
(Equation 2.3): $(T_S)_{\sigma,\sigma'} = 1$ if $\sigma, \sigma' \in S$ with
$\mathrm{dist}(\sigma, \sigma') = 1$, and $0$ otherwise. -/
def restrictedTransverseFieldMat (N : ℕ) (S : Set (SpinConfig N)) :
    Matrix (SpinConfig N) (SpinConfig N) ℂ :=
  Matrix.of fun σ σ' ↦
    ({p : SpinConfig N × SpinConfig N | p.1 ∈ S ∧ p.2 ∈ S ∧ hammingDist p.1 p.2 = 1}).indicator
      (fun _ ↦ (1 : ℂ)) (σ, σ')

theorem restrictedTransverseFieldMat_def (N : ℕ) (S : Set (SpinConfig N)) :
    restrictedTransverseFieldMat N S =
      Matrix.of fun σ σ' ↦
        ({p : SpinConfig N × SpinConfig N | p.1 ∈ S ∧ p.2 ∈ S ∧ hammingDist p.1 p.2 = 1}).indicator
          (fun _ ↦ (1 : ℂ)) (σ, σ') := rfl

@[simp] theorem restrictedTransverseFieldMat_apply (N : ℕ) (S : Set (SpinConfig N))
    (σ σ' : SpinConfig N) :
    restrictedTransverseFieldMat N S σ σ' =
      ({p : SpinConfig N × SpinConfig N | p.1 ∈ S ∧ p.2 ∈ S ∧ hammingDist p.1 p.2 = 1}).indicator
        (fun _ ↦ (1 : ℂ)) (σ, σ') := rfl

theorem isHermitian_restrictedTransverseFieldMat (N : ℕ) (S : Set (SpinConfig N)) :
    (restrictedTransverseFieldMat N S).IsHermitian := by
  classical
  ext σ σ'
  simp only [conjTranspose_apply, restrictedTransverseFieldMat_apply, hammingDist_comm,
    Set.indicator_apply, Set.mem_ofPred_eq]
  by_cases h : σ' ∈ S ∧ σ ∈ S ∧ hammingDist σ σ' = 1
  · obtain ⟨h1, h2, h3⟩ := h
    simp [h1, h2, h3]
  · have h' : ¬(σ ∈ S ∧ σ' ∈ S ∧ hammingDist σ σ' = 1) := fun ⟨a, b, c⟩ ↦ h ⟨b, a, c⟩
    simp [h, h']

/-- Restriction $H_S$ of the quantum $p$-spin Hamiltonian to $\ell^2(S)$ after removing
$1$-step boundary transitions shared with the $1$-step neighborhood of $S^c$. -/
def restrictedHamiltonian (N : ℕ) (U : SpinConfig N → ℝ) (Γ : ℝ) (S : Set (SpinConfig N)) :
    Matrix (SpinConfig N) (SpinConfig N) ℂ :=
  let bd : Set (SpinConfig N) := {x | ∃ τ ∈ Sᶜ, hammingDist x τ ≤ 1}
  diagRestricted N U S - Γ • Matrix.of fun σ σ' ↦
    ({p : SpinConfig N × SpinConfig N |
      p.1 ∈ S ∧ p.2 ∈ S ∧ ¬(p.1 ∈ bd ∧ p.2 ∈ bd) ∧ hammingDist p.1 p.2 = 1}).indicator
      (fun _ ↦ (1 : ℂ)) (σ, σ')

theorem restrictedHamiltonian_def (N : ℕ) (U : SpinConfig N → ℝ) (Γ : ℝ)
    (S : Set (SpinConfig N)) :
    restrictedHamiltonian N U Γ S =
      let bd : Set (SpinConfig N) := {x | ∃ τ ∈ Sᶜ, hammingDist x τ ≤ 1}
      diagRestricted N U S - Γ • Matrix.of fun σ σ' ↦
        ({p : SpinConfig N × SpinConfig N |
          p.1 ∈ S ∧ p.2 ∈ S ∧ ¬(p.1 ∈ bd ∧ p.2 ∈ bd) ∧ hammingDist p.1 p.2 = 1}).indicator
          (fun _ ↦ (1 : ℂ)) (σ, σ') := rfl

/-- Exact matrix decomposition of the quantum $p$-spin Hamiltonian into the extreme negative
diagonal block, the complement block, and the perturbation $-\Gamma T_{\mathcal{L}_\varepsilon^+}$
(Equation 2.4). -/
theorem quantumPSpinHamiltonian_decomp (N : ℕ) (U : SpinConfig N → ℝ) (Γ ε : ℝ) :
    quantumPSpinHamiltonian N U Γ =
      diagRestricted N U (extremeNegSet N U ε) +
        restrictedHamiltonian N U Γ (extremeNegSet N U ε)ᶜ -
        Γ • restrictedTransverseFieldMat N (extremeNegNbhd N U ε) := by
  classical
  set L := extremeNegSet N U ε
  set Lplus := extremeNegNbhd N U ε
  have hbd : {x : SpinConfig N | ∃ τ ∈ Lᶜᶜ, hammingDist x τ ≤ 1} = Lplus := by
    ext x; simp [L, Lplus, extremeNegNbhd_def]
  ext σ σ'
  simp only [quantumPSpinHamiltonian_def, restrictedHamiltonian_def, hbd,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply,
    transverseField_apply, diagRestricted_apply, restrictedTransverseFieldMat_apply,
    Matrix.of_apply, Complex.real_smul, Set.indicator_apply, Set.mem_ofPred_eq]
  by_cases hσ : σ = σ'
  · subst hσ
    by_cases hmem : σ ∈ L <;> simp [hmem]
  · by_cases hd1 : hammingDist σ σ' = 1
    · by_cases h1 : σ ∈ L
      · have hp1 : σ ∈ Lplus := extremeNegSet_subset_extremeNegNbhd N U ε h1
        have hp2 : σ' ∈ Lplus := ⟨σ, h1, by rw [hammingDist_comm]; omega⟩
        simp [hσ, hd1, h1, hp1, hp2]
      · by_cases h2 : σ' ∈ L
        · have hp1 : σ ∈ Lplus := ⟨σ', h2, by omega⟩
          have hp2 : σ' ∈ Lplus := extremeNegSet_subset_extremeNegNbhd N U ε h2
          simp [hσ, hd1, h1, h2, hp1, hp2]
        · by_cases hp : σ ∈ Lplus ∧ σ' ∈ Lplus <;> simp [hσ, hd1, h1, h2, hp]
    · simp [hσ, hd1]

/-! ### 2. $r$-Connectedness and Maximal $r$-Connected Components -/

/-- Reachability between $\sigma$ and $\sigma'$ via a finite chain in $L_+$ with step lengths
strictly less than $N r / 2$. -/
def RStepReachable {N : ℕ} (L_plus : Set (SpinConfig N)) (r : ℝ)
    (σ σ' : SpinConfig N) : Prop :=
  ∃ l : List (SpinConfig N),
    l.head? = some σ ∧ l.getLast? = some σ' ∧
    (∀ x ∈ l, x ∈ L_plus) ∧
    l.IsChain (fun x y ↦ (hammingDist x y : ℝ) < (N : ℝ) * r / 2)

private lemma rStepReachable_refl {N : ℕ} {L_plus : Set (SpinConfig N)} {r : ℝ}
    {σ : SpinConfig N} (hσ : σ ∈ L_plus) :
    RStepReachable L_plus r σ σ :=
  ⟨[σ], rfl, rfl, by simp [hσ], List.IsChain.singleton σ⟩

private lemma rStepReachable_symm {N : ℕ} {L_plus : Set (SpinConfig N)} {r : ℝ}
    {σ σ' : SpinConfig N} (h : RStepReachable L_plus r σ σ') :
    RStepReachable L_plus r σ' σ := by
  obtain ⟨l, hhead, hlast, hmem, hchain⟩ := h
  refine ⟨l.reverse, ?_, ?_, ?_, ?_⟩
  · simpa [List.head?_reverse] using hlast
  · simpa [List.getLast?_reverse] using hhead
  · intro x hx; exact hmem x (List.mem_reverse.mp hx)
  · rw [List.isChain_reverse]
    refine hchain.imp fun x y hxy ↦ ?_
    simpa [hammingDist_comm] using hxy

private lemma isChain_append_tail {α : Type*} {R : α → α → Prop} {l₁ : List α} {a : α}
    {t : List α} (h1 : l₁.IsChain R) (h2 : (a :: t).IsChain R) (hlast : l₁.getLast? = some a) :
    (l₁ ++ t).IsChain R := by
  cases l₁ with
  | nil => simp at hlast
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simpa using h2
    | cons y ys =>
      rw [List.cons_append, List.cons_append, List.isChain_cons_cons]
      rw [List.isChain_cons_cons] at h1
      exact ⟨h1.1, isChain_append_tail h1.2 h2 (by simpa using hlast)⟩

private lemma getLast?_append_tail {α : Type*} {l₁ : List α} {a : α} {t : List α}
    (hlast : l₁.getLast? = some a) :
    (l₁ ++ t).getLast? = (a :: t).getLast? := by
  cases t with
  | nil => simpa using hlast
  | cons b bs =>
    have hne : b :: bs ≠ [] := List.cons_ne_nil b bs
    rw [List.getLast?_append_of_ne_nil _ hne, List.getLast?_cons_cons]

private lemma rStepReachable_trans {N : ℕ} {L_plus : Set (SpinConfig N)} {r : ℝ}
    {σ₁ σ₂ σ₃ : SpinConfig N} (h12 : RStepReachable L_plus r σ₁ σ₂)
    (h23 : RStepReachable L_plus r σ₂ σ₃) :
    RStepReachable L_plus r σ₁ σ₃ := by
  obtain ⟨l₁, hh1, hl1, hm1, hc1⟩ := h12
  obtain ⟨l₂, hh2, hl2, hm2, hc2⟩ := h23
  cases l₂ with
  | nil => simp at hh2
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at hh2
    subst hh2
    have hl1_ne : l₁ ≠ [] := by intro h; simp [h] at hh1
    refine ⟨l₁ ++ t, ?_, ?_, ?_, isChain_append_tail hc1 hc2 hl1⟩
    · rw [List.head?_append_of_ne_nil _ hl1_ne]; exact hh1
    · rw [getLast?_append_tail hl1]; exact hl2
    · intro x hx
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact hm1 x hx1
      · exact hm2 x (List.mem_cons_of_mem a hx2)

/-- A subset $C \subseteq \mathcal{Q}_N$ is *$r$-connected* in $L_+$ (Definition 2.2) if every
pair $\sigma, \sigma' \in C$ can be joined by a finite chain in $L_+$ with step lengths
$< N r / 2$. -/
def IsRConnectedIn {N : ℕ} (L_plus : Set (SpinConfig N)) (r : ℝ)
    (C : Set (SpinConfig N)) : Prop :=
  ∀ σ ∈ C, ∀ σ' ∈ C, RStepReachable L_plus r σ σ'

/-- The equivalence class in $L_+$ of $\sigma \in L_+$ under $r$-step chains in $L_+$. -/
def rConnectedComponentOf {N : ℕ} (L_plus : Set (SpinConfig N)) (r : ℝ)
    (σ : SpinConfig N) : Set (SpinConfig N) :=
  {σ' ∈ L_plus | RStepReachable L_plus r σ σ'}

/-- The finite family $\mathcal{C}_{\varepsilon,r}$ of maximal $r$-connected components of
$L_+$ (Definition 2.2). -/
def maximalRConnectedComponents {N : ℕ} (L_plus : Set (SpinConfig N)) (r : ℝ) :
    Finset (Set (SpinConfig N)) := by
  classical
  exact (Finset.univ.filter fun σ : SpinConfig N ↦ σ ∈ L_plus).image
    (rConnectedComponentOf L_plus r)

theorem mem_maximalRConnectedComponents_iff {N : ℕ} {L_plus : Set (SpinConfig N)} {r : ℝ}
    {C : Set (SpinConfig N)} :
    C ∈ maximalRConnectedComponents L_plus r ↔
      ∃ σ ∈ L_plus, C = rConnectedComponentOf L_plus r σ := by
  classical
  simp [maximalRConnectedComponents, eq_comm]

theorem nonempty_of_mem_maximalRConnectedComponents {N : ℕ} {L_plus : Set (SpinConfig N)}
    {r : ℝ} {C : Set (SpinConfig N)} (hC : C ∈ maximalRConnectedComponents L_plus r) :
    C.Nonempty := by
  obtain ⟨σ, hσ, rfl⟩ := mem_maximalRConnectedComponents_iff.mp hC
  exact ⟨σ, hσ, rStepReachable_refl hσ⟩

theorem subset_of_mem_maximalRConnectedComponents {N : ℕ} {L_plus : Set (SpinConfig N)}
    {r : ℝ} {C : Set (SpinConfig N)} (hC : C ∈ maximalRConnectedComponents L_plus r) :
    C ⊆ L_plus := by
  obtain ⟨σ, _, rfl⟩ := mem_maximalRConnectedComponents_iff.mp hC
  exact fun _ hx ↦ hx.1

theorem isRConnectedIn_of_mem_maximalRConnectedComponents {N : ℕ}
    {L_plus : Set (SpinConfig N)} {r : ℝ} {C : Set (SpinConfig N)}
    (hC : C ∈ maximalRConnectedComponents L_plus r) :
    IsRConnectedIn L_plus r C := by
  obtain ⟨σ, _, rfl⟩ := mem_maximalRConnectedComponents_iff.mp hC
  intro x hx y hy
  exact rStepReachable_trans (rStepReachable_symm hx.2) hy.2

theorem maximal_of_mem_maximalRConnectedComponents {N : ℕ} {L_plus : Set (SpinConfig N)}
    {r : ℝ} {C : Set (SpinConfig N)} (hC : C ∈ maximalRConnectedComponents L_plus r)
    {C' : Set (SpinConfig N)} (hC'_sub : C' ⊆ L_plus)
    (hC'_conn : IsRConnectedIn L_plus r C') (hsub : C ⊆ C') :
    C = C' := by
  obtain ⟨σ, hσ, rfl⟩ := mem_maximalRConnectedComponents_iff.mp hC
  have hσC' : σ ∈ C' := hsub ⟨hσ, rStepReachable_refl hσ⟩
  exact Set.Subset.antisymm hsub fun y hy ↦ ⟨hC'_sub hy, hC'_conn σ hσC' y hy⟩

theorem mem_maximalRConnectedComponents_of_maximal {N : ℕ} {L_plus : Set (SpinConfig N)}
    {r : ℝ} {C : Set (SpinConfig N)} (hC_ne : C.Nonempty) (hC_sub : C ⊆ L_plus)
    (hC_conn : IsRConnectedIn L_plus r C)
    (hmax : ∀ C' : Set (SpinConfig N), C' ⊆ L_plus → IsRConnectedIn L_plus r C' → C ⊆ C' → C = C') :
    C ∈ maximalRConnectedComponents L_plus r := by
  obtain ⟨σ, hσ⟩ := hC_ne
  have hσL : σ ∈ L_plus := hC_sub hσ
  have hsub : C ⊆ rConnectedComponentOf L_plus r σ :=
    fun y hy ↦ ⟨hC_sub hy, hC_conn σ hσ y hy⟩
  have hcomp_mem : rConnectedComponentOf L_plus r σ ∈ maximalRConnectedComponents L_plus r :=
    mem_maximalRConnectedComponents_iff.mpr ⟨σ, hσL, rfl⟩
  rw [hmax (rConnectedComponentOf L_plus r σ)
    (subset_of_mem_maximalRConnectedComponents hcomp_mem)
    (isRConnectedIn_of_mem_maximalRConnectedComponents hcomp_mem) hsub]
  exact hcomp_mem

private lemma rConnectedComponentOf_eq_of_mem {N : ℕ} {L_plus : Set (SpinConfig N)} {r : ℝ}
    {σ x : SpinConfig N} (hx : x ∈ rConnectedComponentOf L_plus r σ) :
    rConnectedComponentOf L_plus r x = rConnectedComponentOf L_plus r σ := by
  ext y
  exact ⟨fun hy ↦ ⟨hy.1, rStepReachable_trans hx.2 hy.2⟩,
    fun hy ↦ ⟨hy.1, rStepReachable_trans (rStepReachable_symm hx.2) hy.2⟩⟩

/-- Distinct maximal $r$-connected components of $L_+$ are pairwise disjoint. -/
theorem pairwiseDisjoint_maximalRConnectedComponents {N : ℕ}
    (L_plus : Set (SpinConfig N)) (r : ℝ) :
    (maximalRConnectedComponents L_plus r : Set (Set (SpinConfig N))).PairwiseDisjoint id := by
  intro C₁ hC₁ C₂ hC₂ hne
  change Disjoint C₁ C₂
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨σ₁, _, rfl⟩ := mem_maximalRConnectedComponents_iff.mp hC₁
  obtain ⟨σ₂, _, rfl⟩ := mem_maximalRConnectedComponents_iff.mp hC₂
  exact hne ((rConnectedComponentOf_eq_of_mem hx₁).symm.trans (rConnectedComponentOf_eq_of_mem hx₂))

/-- Partition identity (Equation 2.5): $L_+$ is the disjoint union of its maximal $r$-connected
components. -/
theorem biUnion_maximalRConnectedComponents {N : ℕ}
    (L_plus : Set (SpinConfig N)) (r : ℝ) :
    (⋃ C ∈ maximalRConnectedComponents L_plus r, C) = L_plus := by
  ext x
  simp only [Set.mem_iUnion, exists_prop]
  refine ⟨fun ⟨C, hC, hx⟩ ↦ subset_of_mem_maximalRConnectedComponents hC hx, fun hx ↦ ?_⟩
  exact ⟨rConnectedComponentOf L_plus r x,
    mem_maximalRConnectedComponents_iff.mpr ⟨x, hx, rfl⟩, hx, rStepReachable_refl hx⟩

/-- Any two points belonging to distinct maximal $r$-connected components of $L_+$ are
separated by Hamming distance at least $N r / 2$. -/
theorem hammingDist_ge_of_ne_maximalRConnectedComponents {N : ℕ}
    {L_plus : Set (SpinConfig N)} {r : ℝ} {C₁ C₂ : Set (SpinConfig N)}
    (hC₁ : C₁ ∈ maximalRConnectedComponents L_plus r)
    (hC₂ : C₂ ∈ maximalRConnectedComponents L_plus r) (hne : C₁ ≠ C₂)
    {σ₁ σ₂ : SpinConfig N} (hσ₁ : σ₁ ∈ C₁) (hσ₂ : σ₂ ∈ C₂) :
    (N : ℝ) * r / 2 ≤ (hammingDist σ₁ σ₂ : ℝ) := by
  by_contra hlt
  push Not at hlt
  have h1L : σ₁ ∈ L_plus := subset_of_mem_maximalRConnectedComponents hC₁ hσ₁
  have h2L : σ₂ ∈ L_plus := subset_of_mem_maximalRConnectedComponents hC₂ hσ₂
  have hreach : RStepReachable L_plus r σ₁ σ₂ := by
    refine ⟨[σ₁, σ₂], rfl, rfl, ?_, List.IsChain.cons_cons hlt (List.IsChain.singleton σ₂)⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  obtain ⟨α₁, _, rfl⟩ := mem_maximalRConnectedComponents_iff.mp hC₁
  obtain ⟨α₂, _, rfl⟩ := mem_maximalRConnectedComponents_iff.mp hC₂
  have h2_mem : σ₂ ∈ rConnectedComponentOf L_plus r α₁ :=
    ⟨h2L, rStepReachable_trans hσ₁.2 hreach⟩
  exact hne
    ((rConnectedComponentOf_eq_of_mem h2_mem).symm.trans (rConnectedComponentOf_eq_of_mem hσ₂))

/-! ### 3. Last-Exit Path Thinning Algorithm (Lemma 2.4) -/

private lemma isChain_getElem {α : Type*} {R : α → α → Prop} {l : List α}
    (hc : l.IsChain R) {i : ℕ} (hi : i + 1 < l.length) :
    R l[i] l[i + 1] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    cases xs with
    | nil => simp at hi
    | cons b ys =>
      rw [List.isChain_cons_cons] at hc
      cases i with
      | zero => exact hc.1
      | succ k => exact ih hc.2 (Nat.succ_lt_succ_iff.mp hi)

private lemma exists_extremeNeg_chain_of_diam {N L : ℕ} {U : SpinConfig N → ℝ} {ε r : ℝ}
    (hNr : 12 ≤ (N : ℝ) * r) {C : Set (SpinConfig N)}
    (hC : C ∈ maximalRConnectedComponents (extremeNegNbhd N U ε) r)
    (hdiam : ∃ τ₀ ∈ C, ∃ τ₁ ∈ C, (N : ℝ) * r * (L : ℝ) < (hammingDist τ₀ τ₁ : ℝ)) :
    ∃ (M : ℕ) (u : Fin (M + 1) → SpinConfig N),
      (∀ i : Fin (M + 1), u i ∈ extremeNegSet N U ε) ∧
      (∀ i : Fin M,
        (hammingDist (u i.castSucc) (u i.succ) : ℝ) ≤ 2 * ((N : ℝ) * r) / 3) ∧
      (N : ℝ) * r * (L : ℝ) - 2 < (hammingDist (u 0) (u ⟨M, Nat.lt_succ_self M⟩) : ℝ) := by
  obtain ⟨τ₀, hτ₀, τ₁, hτ₁, hdist⟩ := hdiam
  obtain ⟨l, hhead, hlast, hmem, hchain⟩ :=
    isRConnectedIn_of_mem_maximalRConnectedComponents hC τ₀ hτ₀ τ₁ hτ₁
  have hl_ne : l ≠ [] := by intro h; simp [h] at hhead
  have hlen_pos : 1 ≤ l.length := List.length_pos_of_ne_nil hl_ne
  set M := l.length - 1
  have hM : M + 1 = l.length := Nat.sub_add_cancel hlen_pos
  have hw0_eq : l[0]'(by omega) = τ₀ := by
    rw [← List.head_eq_getElem]
    · exact Option.some.inj ((List.head?_eq_some_head hl_ne).symm.trans hhead)
    · exact hl_ne
  have hwM_eq : l[M]'(by omega) = τ₁ := by
    rw [← List.getLast_eq_getElem]
    · exact Option.some.inj ((List.getLast?_eq_some_getLast hl_ne).symm.trans hlast)
    · exact hl_ne
  have hpick : ∀ i : Fin (M + 1),
      ∃ x ∈ extremeNegSet N U ε, hammingDist (l[i.1]'(by omega)) x ≤ 1 := fun i ↦
    hmem _ (List.getElem_mem _)
  choose u hu_mem hu_dist using hpick
  refine ⟨M, u, hu_mem, ?_, ?_⟩
  · intro i
    have hstep : (hammingDist (l[i.1]'(by omega)) (l[i.1 + 1]'(by omega)) : ℝ) <
        (N : ℝ) * r / 2 :=
      isChain_getElem hchain (by omega)
    have hd1 : (hammingDist (u i.castSucc) (l[i.1]'(by omega)) : ℝ) ≤ 1 := by
      rw [hammingDist_comm]; exact_mod_cast hu_dist i.castSucc
    have hd2 : (hammingDist (l[i.1 + 1]'(by omega)) (u i.succ) : ℝ) ≤ 1 := by
      exact_mod_cast hu_dist i.succ
    have htri1 : (hammingDist (u i.castSucc) (u i.succ) : ℝ) ≤
        (hammingDist (u i.castSucc) (l[i.1]'(by omega)) : ℝ) +
          (hammingDist (l[i.1]'(by omega)) (u i.succ) : ℝ) := by
      exact_mod_cast hammingDist_triangle (u i.castSucc) (l[i.1]'(by omega)) (u i.succ)
    have htri2 : (hammingDist (l[i.1]'(by omega)) (u i.succ) : ℝ) ≤
        (hammingDist (l[i.1]'(by omega)) (l[i.1 + 1]'(by omega)) : ℝ) +
          (hammingDist (l[i.1 + 1]'(by omega)) (u i.succ) : ℝ) := by
      exact_mod_cast
        hammingDist_triangle (l[i.1]'(by omega)) (l[i.1 + 1]'(by omega)) (u i.succ)
    linarith
  · have hd0 : (hammingDist τ₀ (u 0) : ℝ) ≤ 1 := by
      rw [← hw0_eq]; exact_mod_cast hu_dist 0
    have hdM : (hammingDist (u ⟨M, Nat.lt_succ_self M⟩) τ₁ : ℝ) ≤ 1 := by
      rw [← hwM_eq, hammingDist_comm]; exact_mod_cast hu_dist ⟨M, Nat.lt_succ_self M⟩
    have htri1 : (hammingDist τ₀ τ₁ : ℝ) ≤
        (hammingDist τ₀ (u ⟨M, Nat.lt_succ_self M⟩) : ℝ) +
          (hammingDist (u ⟨M, Nat.lt_succ_self M⟩) τ₁ : ℝ) := by
      exact_mod_cast hammingDist_triangle τ₀ (u ⟨M, Nat.lt_succ_self M⟩) τ₁
    have htri2 : (hammingDist τ₀ (u ⟨M, Nat.lt_succ_self M⟩) : ℝ) ≤
        (hammingDist τ₀ (u 0) : ℝ) +
          (hammingDist (u 0) (u ⟨M, Nat.lt_succ_self M⟩) : ℝ) := by
      exact_mod_cast hammingDist_triangle τ₀ (u 0) (u ⟨M, Nat.lt_succ_self M⟩)
    linarith

private lemma lastExit_step {N M : ℕ} {r : ℝ} (hNr : 12 ≤ (N : ℝ) * r)
    (u : Fin (M + 1) → SpinConfig N)
    (hstep : ∀ i : Fin M, (hammingDist (u i.castSucc) (u i.succ) : ℝ) ≤ 2 * ((N : ℝ) * r) / 3)
    (idx_j : Fin (M + 1))
    (hfar : (N : ℝ) * r / 3 < (hammingDist (u idx_j) (u ⟨M, Nat.lt_succ_self M⟩) : ℝ)) :
    ∃ idx_next : Fin (M + 1),
      idx_j < idx_next ∧
      (hammingDist (u idx_j) (u idx_next) : ℝ) ≤ (N : ℝ) * r ∧
      ∀ m : Fin (M + 1), idx_next ≤ m → (N : ℝ) * r / 3 ≤ (hammingDist (u idx_j) (u m) : ℝ) := by
  let S : Finset (Fin (M + 1)) :=
    Finset.univ.filter fun m : Fin (M + 1) ↦
      idx_j ≤ m ∧ (hammingDist (u idx_j) (u m) : ℝ) ≤ (N : ℝ) * r / 3
  have hS_ne : S.Nonempty := ⟨idx_j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, by
    simp; linarith⟩⟩
  let m_star := S.max' hS_ne
  have hm_mem : m_star ∈ S := Finset.max'_mem S hS_ne
  obtain ⟨hm_ge, hm_dist⟩ := (Finset.mem_filter.mp hm_mem).2
  have hm_lt_M : m_star.1 < M := by
    by_contra hge
    have hm_bound := m_star.2
    have heq : m_star = ⟨M, Nat.lt_succ_self M⟩ := Fin.ext (by simp only; omega)
    rw [heq] at hm_dist
    linarith
  let idx_next : Fin (M + 1) := ⟨m_star.1 + 1, by omega⟩
  refine ⟨idx_next, ?_, ?_, ?_⟩
  · change idx_j.1 < m_star.1 + 1
    have : idx_j.1 ≤ m_star.1 := hm_ge
    omega
  · have htri : (hammingDist (u idx_j) (u idx_next) : ℝ) ≤
        (hammingDist (u idx_j) (u m_star) : ℝ) +
          (hammingDist (u m_star) (u idx_next) : ℝ) := by
      exact_mod_cast hammingDist_triangle (u idx_j) (u m_star) (u idx_next)
    have h1 : (hammingDist (u m_star) (u idx_next) : ℝ) ≤ 2 * ((N : ℝ) * r) / 3 :=
      hstep ⟨m_star.1, hm_lt_M⟩
    linarith
  · intro m hm
    by_contra hlt
    push Not at hlt
    have hm_in : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have : m_star.1 + 1 ≤ m.1 := hm
      change idx_j.1 ≤ m.1
      have : idx_j.1 ≤ m_star.1 := hm_ge
      omega, hlt.le⟩
    have hm_le : m ≤ m_star := Finset.le_max' S m hm_in
    have : m.1 ≤ m_star.1 := hm_le
    have : m_star.1 + 1 ≤ m.1 := hm
    omega

private lemma hammingDist_idx_le_sum {N M j : ℕ} {r : ℝ}
    (u : Fin (M + 1) → SpinConfig N) (idx : Fin (j + 1) → Fin (M + 1)) (h0 : idx 0 = 0)
    (hsteps : ∀ t : Fin j,
      (hammingDist (u (idx t.castSucc)) (u (idx t.succ)) : ℝ) ≤ (N : ℝ) * r) :
    (hammingDist (u 0) (u (idx ⟨j, Nat.lt_succ_self j⟩)) : ℝ) ≤ (j : ℝ) * ((N : ℝ) * r) := by
  induction j with
  | zero => simp [h0]
  | succ j ih =>
    have htri : (hammingDist (u 0) (u (idx ⟨j + 1, Nat.lt_succ_self (j + 1)⟩)) : ℝ) ≤
        (hammingDist (u 0) (u (idx ⟨j, by omega⟩)) : ℝ) +
          (hammingDist (u (idx ⟨j, by omega⟩))
            (u (idx ⟨j + 1, Nat.lt_succ_self (j + 1)⟩)) : ℝ) := by
      exact_mod_cast hammingDist_triangle (u 0) (u (idx ⟨j, by omega⟩))
        (u (idx ⟨j + 1, Nat.lt_succ_self (j + 1)⟩))
    have hstep_last : (hammingDist (u (idx ⟨j, by omega⟩))
        (u (idx ⟨j + 1, Nat.lt_succ_self (j + 1)⟩)) : ℝ) ≤ (N : ℝ) * r :=
      hsteps ⟨j, Nat.lt_succ_self j⟩
    have hih := ih (fun t ↦ idx t.castSucc) h0 (fun t ↦ hsteps t.castSucc)
    have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := Nat.cast_succ j
    have heq : (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1)).castSucc = ⟨j, by omega⟩ := Fin.ext rfl
    rw [heq] at hih
    rw [hcast]
    nlinarith

/-- Last-exit path thinning (proof of Lemma 2.4): if some maximal $r$-connected component of
$\mathcal{L}_\varepsilon^+$ has diameter exceeding $N r L$ with $L \ge 1$ and $N r \ge 12$,
then there exists a sequence $\sigma^0, \dots, \sigma^{L-1} \in \mathcal{L}_\varepsilon$ with
consecutive steps $\le N r$ and pairwise separation $\ge N r / 3$. -/
theorem exists_separated_extremeNeg_path {N L : ℕ} {U : SpinConfig N → ℝ} {ε r : ℝ}
    (hL : 1 ≤ L) (_hr : 0 < r) (hNr : 12 ≤ (N : ℝ) * r)
    {C : Set (SpinConfig N)}
    (hC : C ∈ maximalRConnectedComponents (extremeNegNbhd N U ε) r)
    (hdiam : ∃ τ₀ ∈ C, ∃ τ₁ ∈ C, (N : ℝ) * r * (L : ℝ) < (hammingDist τ₀ τ₁ : ℝ)) :
    ∃ σ : Fin L → SpinConfig N,
      (∀ j : Fin L, σ j ∈ extremeNegSet N U ε) ∧
      (∀ j : Fin (L - 1),
        (hammingDist (σ (j.castSucc.cast (Nat.sub_add_cancel hL)))
          (σ (j.succ.cast (Nat.sub_add_cancel hL))) : ℝ) ≤ (N : ℝ) * r) ∧
      (∀ j k : Fin L, j ≠ k → (N : ℝ) * r / 3 ≤ (hammingDist (σ j) (σ k) : ℝ)) := by
  obtain ⟨M, u, hu_mem, hu_step, hu_diam⟩ :=
    exists_extremeNeg_chain_of_diam hNr hC hdiam
  have hbuild : ∀ j : ℕ, (hj : j < L) →
      ∃ idx : Fin (j + 1) → Fin (M + 1),
        idx 0 = 0 ∧
        (∀ t : Fin j,
          (hammingDist (u (idx t.castSucc)) (u (idx t.succ)) : ℝ) ≤ (N : ℝ) * r) ∧
        (∀ a b : Fin (j + 1), a < b →
          (N : ℝ) * r / 3 ≤ (hammingDist (u (idx a)) (u (idx b)) : ℝ)) ∧
        (∀ m : Fin (M + 1), idx ⟨j, Nat.lt_succ_self j⟩ ≤ m →
          ∀ k : Fin j, (N : ℝ) * r / 3 ≤ (hammingDist (u (idx k.castSucc)) (u m) : ℝ)) := by
    intro j
    induction j with
    | zero =>
      intro hj
      exact ⟨fun _ ↦ 0, rfl, fun t ↦ Fin.elim0 t,
        fun a b hab ↦ absurd hab (by omega), fun _ _ k ↦ Fin.elim0 k⟩
    | succ j ih =>
      intro hj
      obtain ⟨idx, hidx0, hsteps, hsep_prev, havoid⟩ := ih (by omega)
      set idx_j := idx ⟨j, Nat.lt_succ_self j⟩
      have hdist_0j : (hammingDist (u 0) (u idx_j) : ℝ) ≤ (j : ℝ) * ((N : ℝ) * r) :=
        hammingDist_idx_le_sum u idx hidx0 hsteps
      have hjL : (j : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ L)
      have htri_M : (hammingDist (u 0) (u ⟨M, Nat.lt_succ_self M⟩) : ℝ) ≤
          (hammingDist (u 0) (u idx_j) : ℝ) +
            (hammingDist (u idx_j) (u ⟨M, Nat.lt_succ_self M⟩) : ℝ) := by
        exact_mod_cast hammingDist_triangle (u 0) (u idx_j) (u ⟨M, Nat.lt_succ_self M⟩)
      have hfar : (N : ℝ) * r / 3 < (hammingDist (u idx_j) (u ⟨M, Nat.lt_succ_self M⟩) : ℝ) := by
        nlinarith
      obtain ⟨idx_next, hlt_next, hstep_next, havoid_next⟩ :=
        lastExit_step hNr u hu_step idx_j hfar
      let idx' : Fin (j + 2) → Fin (M + 1) := fun i ↦
        if hi : i.1 ≤ j then idx ⟨i.1, Nat.lt_succ_of_le hi⟩ else idx_next
      have hidx'_le : ∀ (i : Fin (j + 2)) (hi : i.1 ≤ j),
          idx' i = idx ⟨i.1, Nat.lt_succ_of_le hi⟩ := fun i hi ↦ by
        dsimp only [idx']
        split_ifs
        rfl
      have hidx'_last : idx' ⟨j + 1, Nat.lt_succ_self (j + 1)⟩ = idx_next := by
        dsimp only [idx']
        exact dite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))
      have havoid' : ∀ m : Fin (M + 1), idx' ⟨j + 1, Nat.lt_succ_self (j + 1)⟩ ≤ m →
          ∀ k : Fin (j + 1), (N : ℝ) * r / 3 ≤ (hammingDist (u (idx' k.castSucc)) (u m) : ℝ) := by
        intro m hm k
        rw [hidx'_last] at hm
        have hk_le : k.castSucc.1 ≤ j := by simp; omega
        rw [hidx'_le k.castSucc hk_le]
        by_cases hkj : k.1 = j
        · have hk_eq : (⟨k.castSucc.1, Nat.lt_succ_of_le hk_le⟩ : Fin (j + 1)) =
              ⟨j, Nat.lt_succ_self j⟩ := Fin.ext hkj
          rw [hk_eq]
          exact havoid_next m hm
        · have hk_lt : k.1 < j := by omega
          have hk_eq : (⟨k.castSucc.1, Nat.lt_succ_of_le hk_le⟩ : Fin (j + 1)) =
              (⟨k.1, hk_lt⟩ : Fin j).castSucc := Fin.ext rfl
          rw [hk_eq]
          exact havoid m (le_trans hlt_next.le hm) ⟨k.1, hk_lt⟩
      refine ⟨idx', ?_, ?_, ?_, havoid'⟩
      · rw [hidx'_le 0 (Nat.zero_le j)]; exact hidx0
      · intro t
        by_cases htj : t.1 = j
        · have ht1 : t.castSucc.1 ≤ j := by simp; omega
          rw [hidx'_le t.castSucc ht1]
          have ht1_eq : (⟨t.castSucc.1, Nat.lt_succ_of_le ht1⟩ : Fin (j + 1)) =
              ⟨j, Nat.lt_succ_self j⟩ := Fin.ext htj
          have ht2_eq : t.succ = ⟨j + 1, Nat.lt_succ_self (j + 1)⟩ := Fin.ext (by simp [htj])
          rw [ht1_eq, ht2_eq, hidx'_last]
          exact hstep_next
        · have ht_lt : t.1 < j := by omega
          have ht1 : t.castSucc.1 ≤ j := by simp; omega
          have ht2 : t.succ.1 ≤ j := by simp; omega
          rw [hidx'_le t.castSucc ht1, hidx'_le t.succ ht2]
          have h1 : (⟨t.castSucc.1, Nat.lt_succ_of_le ht1⟩ : Fin (j + 1)) =
              (⟨t.1, ht_lt⟩ : Fin j).castSucc := Fin.ext rfl
          have h2 : (⟨t.succ.1, Nat.lt_succ_of_le ht2⟩ : Fin (j + 1)) =
              (⟨t.1, ht_lt⟩ : Fin j).succ := Fin.ext rfl
          rw [h1, h2]
          exact hsteps ⟨t.1, ht_lt⟩
      · intro a b hab
        by_cases hb : b.1 = j + 1
        · have hb_eq : b = ⟨j + 1, Nat.lt_succ_self (j + 1)⟩ := Fin.ext hb
          have ha_lt : a.1 < j + 1 := by omega
          have ha_eq : a = (⟨a.1, ha_lt⟩ : Fin (j + 1)).castSucc := Fin.ext rfl
          rw [hb_eq, ha_eq]
          exact havoid' (idx' ⟨j + 1, Nat.lt_succ_self (j + 1)⟩) le_rfl ⟨a.1, ha_lt⟩
        · have hb_le : b.1 ≤ j := by omega
          have ha_le : a.1 ≤ j := by omega
          rw [hidx'_le a ha_le, hidx'_le b hb_le]
          exact hsep_prev ⟨a.1, Nat.lt_succ_of_le ha_le⟩ ⟨b.1, Nat.lt_succ_of_le hb_le⟩
            (by change a.1 < b.1; exact hab)
  obtain ⟨idx, _, hsteps, hsep, _⟩ := hbuild (L - 1) (by omega)
  let idxL : Fin L → Fin (M + 1) := fun j ↦ idx (j.cast (Nat.sub_add_cancel hL).symm)
  refine ⟨fun j ↦ u (idxL j), fun j ↦ hu_mem (idxL j), ?_, ?_⟩
  · intro j
    simpa [idxL] using hsteps j
  · intro j k hne
    rcases lt_or_gt_of_ne hne with hjk | hkj
    · exact hsep _ _ hjk
    · rw [hammingDist_comm]; exact hsep _ _ hkj

/-! ### 4. Hamming Ball Volume, Separated-Path Covariance, and Cluster Scale Selection -/

private def hammingDiffSet {N : ℕ} (σ₀ σ : SpinConfig N) : Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N ↦ σ i ≠ σ₀ i

private def flipBySet {N : ℕ} (σ₀ : SpinConfig N) (A : Finset (Fin N)) : SpinConfig N :=
  fun i : Fin N ↦ if i ∈ A then !σ₀ i else σ₀ i

private lemma hammingDiffSet_flipBySet {N : ℕ} (σ₀ : SpinConfig N) (A : Finset (Fin N)) :
    hammingDiffSet σ₀ (flipBySet σ₀ A) = A := by
  ext i
  simp only [hammingDiffSet, flipBySet]
  by_cases hi : i ∈ A <;> simp [hi]

private lemma flipBySet_hammingDiffSet {N : ℕ} (σ₀ σ : SpinConfig N) :
    flipBySet σ₀ (hammingDiffSet σ₀ σ) = σ := by
  ext i
  simp only [flipBySet, hammingDiffSet, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with hi
  · cases h1 : σ i <;> cases h2 : σ₀ i <;> simp_all
  · push Not at hi; exact hi.symm

private lemma card_filter_hammingDist_eq {N : ℕ} (σ₀ : SpinConfig N) (k : ℕ) :
    (Finset.univ.filter fun σ : SpinConfig N ↦ hammingDist σ σ₀ = k).card = Nat.choose N k := by
  have hbij : (Finset.univ.filter fun σ : SpinConfig N ↦ hammingDist σ σ₀ = k).card =
      (Finset.univ.powersetCard k : Finset (Finset (Fin N))).card := by
    refine Finset.card_bij (fun σ _ ↦ hammingDiffSet σ₀ σ) ?_ ?_ ?_
    · intro σ hσ
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      have hd := (Finset.mem_filter.mp hσ).2
      simpa [hammingDiffSet, hammingDist] using hd
    · intro σ₁ _ σ₂ _ heq
      rw [← flipBySet_hammingDiffSet σ₀ σ₁, ← flipBySet_hammingDiffSet σ₀ σ₂, heq]
    · intro A hA
      obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp hA
      refine ⟨flipBySet σ₀ A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        hammingDiffSet_flipBySet σ₀ A⟩
      have h1 := congrArg Finset.card (hammingDiffSet_flipBySet σ₀ A)
      simpa [hammingDiffSet, hammingDist, hcard] using h1
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Binomial Chernoff volume bound for closed Hamming balls of radius $N r$ ($0 < r < 1/2$):
$|\overline{B}_{Nr}(\sigma_0)| \le \exp(N H(r))$ (Equation 2.7). -/
theorem card_closedBall_le_exp_binaryEntropy {N : ℕ} (hN : 0 < N) (σ₀ : SpinConfig N)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    ((Finset.univ.filter fun σ : SpinConfig N ↦
      (hammingDist σ σ₀ : ℝ) ≤ (N : ℝ) * r).card : ℝ) ≤
      Real.exp ((N : ℝ) * binaryEntropy r) := by
  have hNr_nonneg : 0 ≤ (N : ℝ) * r := by positivity
  set K : ℕ := Nat.floor ((N : ℝ) * r)
  have hK_le_N : K ≤ N := by
    have hlt : (N : ℝ) * r < ((N + 1 : ℕ) : ℝ) := by
      push_cast
      nlinarith [show (0 : ℝ) < N by exact_mod_cast hN]
    exact Nat.le_of_lt_succ ((Nat.floor_lt hNr_nonneg).mpr hlt)
  have hfilter_eq : (Finset.univ.filter fun σ : SpinConfig N ↦
      (hammingDist σ σ₀ : ℝ) ≤ (N : ℝ) * r) =
      Finset.univ.filter fun σ : SpinConfig N ↦ hammingDist σ σ₀ ≤ K := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, K]
    exact (Nat.le_floor_iff hNr_nonneg).symm
  have hcard_sum : ((Finset.univ.filter fun σ : SpinConfig N ↦
      hammingDist σ σ₀ ≤ K).card : ℝ) = ∑ k ∈ Finset.Iic K, (Nat.choose N k : ℝ) := by
    have hnat : (Finset.univ.filter fun σ : SpinConfig N ↦ hammingDist σ σ₀ ≤ K).card =
        ∑ k ∈ Finset.Iic K,
          (Finset.univ.filter fun σ : SpinConfig N ↦ hammingDist σ σ₀ = k).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext σ
        simp [Finset.mem_biUnion, Finset.mem_Iic]
      · intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro σ h1 h2
        exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hnat, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact_mod_cast card_filter_hammingDist_eq σ₀ k
  rw [hfilter_eq, hcard_sum]
  have h1r : 0 < 1 - r := by linarith
  have hratio_pos : 0 < r / (1 - r) := div_pos hr0 h1r
  have hratio_le : r / (1 - r) ≤ 1 := (div_le_one h1r).mpr (by linarith)
  have hexp_id : Real.exp (-(N : ℝ) * binaryEntropy r) =
      (r / (1 - r)) ^ ((N : ℝ) * r) * (1 - r) ^ N := by
    have h1 : Real.exp (-(N : ℝ) * binaryEntropy r) =
        (Real.exp (-binaryEntropy r)) ^ N := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [h1, exp_neg_binaryEntropy hr0.le (by linarith), binaryEntropyFactor_def,
      mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul hr0.le, ← Real.rpow_mul h1r.le,
      Real.div_rpow hr0.le h1r.le, div_mul_eq_mul_div,
      div_eq_mul_inv, mul_assoc]
    congr 1
    · congr 1; ring
    · rw [mul_comm, ← div_eq_mul_inv, ← Real.rpow_sub h1r]
      congr 1; ring
  have hterm_le : ∀ k ∈ Finset.Iic K,
      (Nat.choose N k : ℝ) * Real.exp (-(N : ℝ) * binaryEntropy r) ≤
        (Nat.choose N k : ℝ) * r ^ k * (1 - r) ^ (N - k) := by
    intro k hk
    have hkK : k ≤ K := Finset.mem_Iic.mp hk
    have hkN : k ≤ N := hkK.trans hK_le_N
    have hkr : (k : ℝ) ≤ (N : ℝ) * r := (Nat.le_floor_iff hNr_nonneg).mp hkK
    have hrpow : (r / (1 - r)) ^ ((N : ℝ) * r) ≤ (r / (1 - r)) ^ k := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio_le hkr
    have hpow_eq : (r / (1 - r)) ^ k * (1 - r) ^ N = r ^ k * (1 - r) ^ (N - k) := by
      rw [div_pow]
      have hsplit : (1 - r) ^ N = (1 - r) ^ k * (1 - r) ^ (N - k) := by
        rw [← pow_add, Nat.add_sub_of_le hkN]
      rw [hsplit]
      have : (1 - r) ^ k ≠ 0 := by positivity
      field_simp
    rw [hexp_id, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact (mul_le_mul_of_nonneg_right hrpow (by positivity)).trans_eq hpow_eq
  have hsum_le :
      (∑ k ∈ Finset.Iic K, (Nat.choose N k : ℝ)) * Real.exp (-(N : ℝ) * binaryEntropy r) ≤ 1 := by
    rw [Finset.sum_mul]
    calc ∑ k ∈ Finset.Iic K, (Nat.choose N k : ℝ) * Real.exp (-(N : ℝ) * binaryEntropy r)
        ≤ ∑ k ∈ Finset.Iic K, (Nat.choose N k : ℝ) * r ^ k * (1 - r) ^ (N - k) :=
          Finset.sum_le_sum hterm_le
      _ ≤ ∑ k ∈ Finset.range (N + 1), (Nat.choose N k : ℝ) * r ^ k * (1 - r) ^ (N - k) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ ↦ by positivity)
          intro k hk
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.mem_Iic.mp hk).trans hK_le_N))
      _ = ∑ k ∈ Finset.range (N + 1), r ^ k * (1 - r) ^ (N - k) * (Nat.choose N k : ℝ) := by
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (r + (1 - r)) ^ N := (add_pow r (1 - r) N).symm
      _ = 1 := by ring_nf
  calc ∑ k ∈ Finset.Iic K, (Nat.choose N k : ℝ)
      = ((∑ k ∈ Finset.Iic K, (Nat.choose N k : ℝ)) * Real.exp (-(N : ℝ) * binaryEntropy r)) *
          Real.exp ((N : ℝ) * binaryEntropy r) := by
        rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ 1 * Real.exp ((N : ℝ) * binaryEntropy r) :=
        mul_le_mul_of_nonneg_right hsum_le (Real.exp_pos _).le
    _ = Real.exp ((N : ℝ) * binaryEntropy r) := one_mul _

/-- Covariance sum bound along a well-separated sequence of configurations within a cluster of
diameter at most $N (1 - r / 3)$ (Equation 2.9). -/
theorem sum_cov_separated_path_le {N L p : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) (_hp : 2 ≤ p)
    {c : ℝ → ℝ} {η r : ℝ} (_hη : 0 ≤ η)
    (hc : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |c x - x ^ p| ≤ η)
    (_hr0 : 0 < r) (hr1 : r ≤ 1)
    (σ : Fin L → SpinConfig N)
    (hsep : ∀ j k : Fin L, j ≠ k → (N : ℝ) * r / 3 ≤ (hammingDist (σ j) (σ k) : ℝ))
    (hdiam : ∀ j k : Fin L, (hammingDist (σ j) (σ k) : ℝ) ≤ (N : ℝ) * (1 - r / 3)) :
    ∑ j : Fin L, ∑ k : Fin L, (N : ℝ) * c (overlap N (σ j) (σ k)) ≤
      (L : ℝ) * (N : ℝ) * ((1 + η) + ((L : ℝ) - 1) * ((1 - 2 * r / 3) ^ p + η)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hc1 : c 1 ≤ 1 + η := by
    have h1 := (abs_le.mp (hc 1 ⟨by norm_num, le_rfl⟩)).2
    have h1p : (1 : ℝ) ^ p = 1 := one_pow p
    linarith
  have hoff : ∀ j k : Fin L, j ≠ k →
      c (overlap N (σ j) (σ k)) ≤ (1 - 2 * r / 3) ^ p + η := by
    intro j k hjk
    set x := overlap N (σ j) (σ k)
    have hx_mem : x ∈ Set.Icc (-1 : ℝ) 1 := overlap_mem_Icc (by omega) (σ j) (σ k)
    have hx_eq : x = 1 - 2 * (hammingDist (σ j) (σ k) : ℝ) / (N : ℝ) :=
      overlap_eq_one_sub_two_div_hammingDist (by omega) (σ j) (σ k)
    have hd_ge : (N : ℝ) * r / 3 ≤ (hammingDist (σ j) (σ k) : ℝ) := hsep j k hjk
    have hd_le : (hammingDist (σ j) (σ k) : ℝ) ≤ (N : ℝ) * (1 - r / 3) := hdiam j k
    have hx_le : x ≤ 1 - 2 * r / 3 := by
      have hdiv : 2 * r / 3 ≤ 2 * (hammingDist (σ j) (σ k) : ℝ) / (N : ℝ) := by
        rw [le_div_iff₀ hN_pos]
        linarith
      linarith
    have hx_ge : -(1 - 2 * r / 3) ≤ x := by
      have hdiv : 2 * (hammingDist (σ j) (σ k) : ℝ) / (N : ℝ) ≤ 2 * (1 - r / 3) := by
        rw [div_le_iff₀ hN_pos]
        linarith
      linarith
    have hbase_nonneg : 0 ≤ 1 - 2 * r / 3 := by linarith
    have hx_abs : |x| ≤ 1 - 2 * r / 3 := abs_le.mpr ⟨hx_ge, hx_le⟩
    have hxp_le : x ^ p ≤ (1 - 2 * r / 3) ^ p := by
      calc x ^ p ≤ |x ^ p| := le_abs_self _
        _ = |x| ^ p := abs_pow x p
        _ ≤ (1 - 2 * r / 3) ^ p := pow_le_pow_left₀ (abs_nonneg x) hx_abs p
    have hc_le : c x ≤ x ^ p + η := by
      linarith [(abs_le.mp (hc x hx_mem)).2]
    linarith
  have hrow : ∀ j : Fin L,
      ∑ k : Fin L, (N : ℝ) * c (overlap N (σ j) (σ k)) ≤
        (N : ℝ) * ((1 + η) + ((L : ℝ) - 1) * ((1 - 2 * r / 3) ^ p + η)) := by
    intro j
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hdiag : (N : ℝ) * c (overlap N (σ j) (σ j)) ≤ (N : ℝ) * (1 + η) := by
      rw [overlap_self (by omega)]
      exact mul_le_mul_of_nonneg_left hc1 hN_pos.le
    have herase : ∑ k ∈ Finset.univ.erase j, (N : ℝ) * c (overlap N (σ j) (σ k)) ≤
        ((L : ℝ) - 1) * ((N : ℝ) * ((1 - 2 * r / 3) ^ p + η)) := by
      calc ∑ k ∈ Finset.univ.erase j, (N : ℝ) * c (overlap N (σ j) (σ k))
          ≤ ∑ _k ∈ Finset.univ.erase j, (N : ℝ) * ((1 - 2 * r / 3) ^ p + η) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            exact mul_le_mul_of_nonneg_left (hoff j k (Finset.ne_of_mem_erase hk).symm) hN_pos.le
        _ = ((L - 1 : ℕ) : ℝ) * ((N : ℝ) * ((1 - 2 * r / 3) ^ p + η)) := by
            simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
        _ = ((L : ℝ) - 1) * ((N : ℝ) * ((1 - 2 * r / 3) ^ p + η)) := by
            rw [Nat.cast_sub hL, Nat.cast_one]
    linarith
  calc ∑ j : Fin L, ∑ k : Fin L, (N : ℝ) * c (overlap N (σ j) (σ k))
      ≤ ∑ _j : Fin L, (N : ℝ) * ((1 + η) + ((L : ℝ) - 1) * ((1 - 2 * r / 3) ^ p + η)) :=
        Finset.sum_le_sum fun j _ ↦ hrow j
    _ = (L : ℝ) * ((N : ℝ) * ((1 + η) + ((L : ℝ) - 1) * ((1 - 2 * r / 3) ^ p + η))) := by
        simp
    _ = (L : ℝ) * (N : ℝ) * ((1 + η) + ((L : ℝ) - 1) * ((1 - 2 * r / 3) ^ p + η)) := by
        ring

private lemma neg_one_sub_mul_log_one_sub_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    -(1 - r) * Real.log (1 - r) ≤ r := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hlog : Real.log (1 - r) = -Real.log (1 + r / (1 - r)) := by
    have heq : 1 + r / (1 - r) = (1 - r)⁻¹ := by field_simp; ring
    rw [heq, Real.log_inv, neg_neg]
  have hlog_le : Real.log (1 + r / (1 - r)) ≤ r / (1 - r) := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + r / (1 - r) by positivity)]
  rw [hlog]
  have hmul : (1 - r) * Real.log (1 + r / (1 - r)) ≤ (1 - r) * (r / (1 - r)) :=
    mul_le_mul_of_nonneg_left hlog_le h1r.le
  have hcancel : (1 - r) * (r / (1 - r)) = r := mul_div_cancel₀ r h1r.ne'
  linarith

/-- Scale parameter selection in Lemma 2.4 (lines 387–400): for any $\varepsilon > 0$, there
exist sequences $r_p \in (0, 1/2)$, $L_p \ge 2$, and $c_p > 0$ such that $L_p r_p \to 0$ and
the union-bound rate exponent is strictly negative for all large $p$. -/
theorem exists_cluster_scale_params {ε : ℝ} (hε : 0 < ε) :
    ∃ (P₀ : ℕ) (r : ℕ → ℝ) (L : ℕ → ℕ) (c_rate : ℕ → ℝ),
      Filter.Tendsto (fun p ↦ (L p : ℝ) * r p) Filter.atTop (nhds 0) ∧
      ∀ p : ℕ, P₀ ≤ p →
        0 < r p ∧ r p < 1 / 2 ∧ 2 ≤ L p ∧ 0 < c_rate p ∧
        Real.log 2 + (L p : ℝ) * binaryEntropy (r p) -
          ((L p : ℝ) * ε ^ 2) / (4 * (1 + (L p : ℝ) * (1 - 2 * r p / 3) ^ p)) ≤
          -2 * c_rate p := by
  let r : ℕ → ℝ := fun p ↦ if p = 0 then 1 / 4 else 3 * Real.log ((p : ℝ) + 2) / (2 * (p : ℝ))
  let L : ℕ → ℕ := Nat.sqrt
  let c_rate : ℕ → ℝ := fun _ ↦ 1
  let s : ℕ → ℝ := fun p ↦ Real.sqrt ((p : ℝ) + 2)
  have hs_top : Tendsto s atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlog_div : ∀ n : ℕ, Tendsto (fun p ↦ Real.log (s p) ^ n / s p) atTop (nhds 0) := fun n ↦ by
    simpa [one_mul, add_zero, Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero).comp hs_top
  have hLr_bound : ∀ p : ℕ, 2 ≤ p → 0 ≤ (L p : ℝ) * r p ∧
      (L p : ℝ) * r p ≤ 6 * (Real.log (s p) / s p) := by
    intro p hp
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
    have hp2_pos : (0 : ℝ) < (p : ℝ) + 2 := by positivity
    have hs_pos : 0 < s p := Real.sqrt_pos.mpr hp2_pos
    have hlog_s_nonneg : 0 ≤ Real.log (s p) := by
      refine Real.log_nonneg ?_
      rw [Real.le_sqrt (by norm_num) hp2_pos.le]
      linarith [show (2 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp]
    have hL_le_s : (L p : ℝ) ≤ s p := by
      have hsq : (L p : ℝ) ^ 2 ≤ s p ^ 2 := by
        rw [Real.sq_sqrt hp2_pos.le]
        have hnat : Nat.sqrt p * Nat.sqrt p ≤ p := Nat.sqrt_le p
        have hreal : (Nat.sqrt p : ℝ) * (Nat.sqrt p : ℝ) ≤ (p : ℝ) := by exact_mod_cast hnat
        nlinarith
      nlinarith [show (0 : ℝ) ≤ (L p : ℝ) by positivity]
    have hr_eq : r p = 3 * Real.log (s p) / (p : ℝ) := by
      have hp0 : p ≠ 0 := by omega
      simp only [r, hp0, ↓reduceIte]
      have hlog_eq : Real.log ((p : ℝ) + 2) = 2 * Real.log (s p) := by
        rw [show (p : ℝ) + 2 = s p ^ 2 from (Real.sq_sqrt hp2_pos.le).symm, Real.log_pow]
        ring
      rw [hlog_eq]; ring
    refine ⟨?_, ?_⟩
    · rw [hr_eq]; positivity
    · rw [hr_eq]
      have hs2_le : s p ^ 2 ≤ 2 * (p : ℝ) := by
        rw [Real.sq_sqrt hp2_pos.le]
        linarith [show (2 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp]
      calc (L p : ℝ) * (3 * Real.log (s p) / (p : ℝ))
          ≤ s p * (3 * Real.log (s p) / (p : ℝ)) :=
            mul_le_mul_of_nonneg_right hL_le_s (by positivity)
        _ = 3 * (s p ^ 2 / (p : ℝ)) * (Real.log (s p) / s p) := by
            field_simp
        _ ≤ 3 * 2 * (Real.log (s p) / s p) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hdiv : s p ^ 2 / (p : ℝ) ≤ 2 := (div_le_iff₀ hp_pos).mpr hs2_le
            linarith
        _ = 6 * (Real.log (s p) / s p) := by ring
  have hLr_tendsto : Tendsto (fun p ↦ (L p : ℝ) * r p) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hlog_div 1).const_mul (6 : ℝ)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with p hp using (hLr_bound p hp).1
    · filter_upwards [eventually_ge_atTop 2] with p hp using (hLr_bound p hp).2
  have hLH_tendsto : Tendsto (fun p ↦ (L p : ℝ) * binaryEntropy (r p)) atTop (nhds 0) := by
    have hub : Tendsto (fun p ↦ 12 * (Real.log (s p) ^ 2 / s p) + 6 * (Real.log (s p) / s p))
        atTop (nhds 0) := by
      simpa using ((hlog_div 2).const_mul (12 : ℝ)).add ((hlog_div 1).const_mul (6 : ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
    · filter_upwards [eventually_ge_atTop 4,
        (hLr_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))] with p hp hLr_lt
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
      have hr_pos : 0 < r p := by
        simp only [r, show p ≠ 0 by omega, ↓reduceIte]
        have : 1 < (p : ℝ) + 2 := by linarith [show (4 : ℝ) ≤ p by exact_mod_cast hp]
        exact div_pos (mul_pos (by norm_num) (Real.log_pos this)) (by positivity)
      have hL_ge : (1 : ℝ) ≤ (L p : ℝ) := by
        have : 2 ≤ Nat.sqrt p := by
          rw [Nat.le_sqrt]; omega
        exact_mod_cast (by omega : 1 ≤ Nat.sqrt p)
      have hr_lt : r p < 1 / 2 := by nlinarith
      exact mul_nonneg (by positivity) (binaryEntropy_nonneg hr_pos.le (by linarith))
    · filter_upwards [eventually_ge_atTop 4,
        (hLr_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))] with p hp hLr_lt
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
      have hp2_pos : (0 : ℝ) < (p : ℝ) + 2 := by positivity
      have hs_pos : 0 < s p := Real.sqrt_pos.mpr hp2_pos
      have hlog_s_nonneg : 0 ≤ Real.log (s p) := by
        refine Real.log_nonneg ?_
        rw [Real.le_sqrt (by norm_num) hp2_pos.le]
        linarith [show (4 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp]
      have hL_ge : (2 : ℝ) ≤ (L p : ℝ) := by
        have : 2 ≤ Nat.sqrt p := by rw [Nat.le_sqrt]; omega
        exact_mod_cast this
      have hr_pos : 0 < r p := by
        simp only [r, show p ≠ 0 by omega, ↓reduceIte]
        have : 1 < (p : ℝ) + 2 := by linarith [show (4 : ℝ) ≤ p by exact_mod_cast hp]
        exact div_pos (mul_pos (by norm_num) (Real.log_pos this)) (by positivity)
      have hr_lt : r p < 1 / 2 := by nlinarith
      have hr_ge_inv : (p : ℝ)⁻¹ ≤ r p := by
        simp only [r, show p ≠ 0 by omega, ↓reduceIte]
        have hlog6 : (2 / 3 : ℝ) ≤ Real.log ((p : ℝ) + 2) := by
          have hexp1 : Real.exp (2 / 3 : ℝ) ≤ 2 := by
            have h6 := Real.exp_bound (x := (2 / 3 : ℝ)) (n := 4) (by norm_num) (by norm_num)
            rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
              Finset.sum_range_succ, Finset.sum_range_zero] at h6
            norm_num [Nat.factorial] at h6
            linarith [(abs_le.mp h6).2]
          rw [Real.le_log_iff_exp_le hp2_pos]
          linarith [show (4 : ℝ) ≤ p by exact_mod_cast hp]
        rw [inv_eq_one_div, div_le_div_iff₀ hp_pos (by positivity)]
        nlinarith
      have hneg_log_r : -Real.log (r p) ≤ 2 * Real.log (s p) := by
        have h1 : -Real.log (r p) ≤ -Real.log ((p : ℝ)⁻¹) :=
          neg_le_neg (Real.log_le_log (inv_pos.mpr hp_pos) hr_ge_inv)
        rw [Real.log_inv, neg_neg] at h1
        have h2 : Real.log (p : ℝ) ≤ Real.log (s p ^ 2) := by
          refine Real.log_le_log hp_pos ?_
          rw [Real.sq_sqrt hp2_pos.le]; linarith
        rw [Real.log_pow] at h2
        push_cast at h2
        linarith
      have hH_le : binaryEntropy (r p) ≤ r p * (2 * Real.log (s p) + 1) := by
        rw [binaryEntropy_def]
        have hterm1 : -(r p * Real.log (r p)) ≤ r p * (2 * Real.log (s p)) := by
          calc -(r p * Real.log (r p)) = r p * (-Real.log (r p)) := by ring
            _ ≤ r p * (2 * Real.log (s p)) := mul_le_mul_of_nonneg_left hneg_log_r hr_pos.le
        have hterm2 : -((1 - r p) * Real.log (1 - r p)) ≤ r p := by
          calc -((1 - r p) * Real.log (1 - r p)) = -(1 - r p) * Real.log (1 - r p) := by ring
            _ ≤ r p := neg_one_sub_mul_log_one_sub_le hr_pos.le (by linarith)
        linarith
      calc (L p : ℝ) * binaryEntropy (r p)
          ≤ (L p : ℝ) * (r p * (2 * Real.log (s p) + 1)) :=
            mul_le_mul_of_nonneg_left hH_le (by positivity)
        _ = ((L p : ℝ) * r p) * (2 * Real.log (s p) + 1) := by ring
        _ ≤ (6 * (Real.log (s p) / s p)) * (2 * Real.log (s p) + 1) :=
            mul_le_mul_of_nonneg_right (hLr_bound p (by omega)).2 (by positivity)
        _ = 12 * (Real.log (s p) ^ 2 / s p) + 6 * (Real.log (s p) / s p) := by ring
  let K : ℕ := Nat.ceil (8 * (Real.log 2 + 3) / ε ^ 2) + 2
  have hev : ∀ᶠ p in atTop,
      4 ≤ p ∧ K ^ 2 ≤ p ∧ (L p : ℝ) * r p < 1 / 2 ∧ (L p : ℝ) * binaryEntropy (r p) ≤ 1 :=
    (eventually_ge_atTop 4).and <|
      (eventually_ge_atTop (K ^ 2)).and <|
        (hLr_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
          (hLH_tendsto.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨P₀, hP₀⟩ := hev
  refine ⟨P₀, r, L, c_rate, hLr_tendsto, fun p hp ↦ ?_⟩
  obtain ⟨hp4, hpK, hLr_lt, hLH_le⟩ := hP₀ p hp
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hp2_pos : (0 : ℝ) < (p : ℝ) + 2 := by positivity
  have hL_ge2 : 2 ≤ L p := by
    rw [Nat.le_sqrt]; omega
  have hL_geK : (K : ℝ) ≤ (L p : ℝ) := by
    have : K ≤ L p := by rw [Nat.le_sqrt]; simpa [sq] using hpK
    exact_mod_cast this
  have hr_pos : 0 < r p := by
    simp only [r, show p ≠ 0 by omega, ↓reduceIte]
    have : 1 < (p : ℝ) + 2 := by linarith [show (4 : ℝ) ≤ p by exact_mod_cast hp4]
    exact div_pos (mul_pos (by norm_num) (Real.log_pos this)) (by positivity)
  have hr_lt : r p < 1 / 2 := by
    have : (2 : ℝ) ≤ (L p : ℝ) := by exact_mod_cast hL_ge2
    nlinarith
  have hdelta_le : (1 - 2 * r p / 3) ^ p ≤ ((p : ℝ) + 2)⁻¹ := by
    have hbase_nonneg : 0 ≤ 1 - 2 * r p / 3 := by linarith
    have hbase_eq : 1 - 2 * r p / 3 = 1 - Real.log ((p : ℝ) + 2) / (p : ℝ) := by
      simp only [r, show p ≠ 0 by omega, ↓reduceIte]
      ring
    have hexp_step : 1 - 2 * r p / 3 ≤ Real.exp (-(Real.log ((p : ℝ) + 2) / (p : ℝ))) := by
      rw [hbase_eq]
      linarith [Real.add_one_le_exp (-(Real.log ((p : ℝ) + 2) / (p : ℝ)))]
    calc (1 - 2 * r p / 3) ^ p
        ≤ (Real.exp (-(Real.log ((p : ℝ) + 2) / (p : ℝ)))) ^ p :=
          pow_le_pow_left₀ hbase_nonneg hexp_step p
      _ = Real.exp ((p : ℝ) * (-(Real.log ((p : ℝ) + 2) / (p : ℝ)))) :=
          (Real.exp_nat_mul _ p).symm
      _ = Real.exp (-Real.log ((p : ℝ) + 2)) := by
          congr 1; field_simp
      _ = ((p : ℝ) + 2)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log hp2_pos]
  have hLdelta_le : (L p : ℝ) * (1 - 2 * r p / 3) ^ p ≤ 1 := by
    have hL_le_p2 : (L p : ℝ) ≤ (p : ℝ) + 2 := by
      have : L p ≤ p := Nat.sqrt_le_self p
      have : (L p : ℝ) ≤ (p : ℝ) := by exact_mod_cast this
      linarith
    calc (L p : ℝ) * (1 - 2 * r p / 3) ^ p
        ≤ ((p : ℝ) + 2) * ((p : ℝ) + 2)⁻¹ :=
          mul_le_mul hL_le_p2 hdelta_le (pow_nonneg (by linarith) p) hp2_pos.le
      _ = 1 := mul_inv_cancel₀ hp2_pos.ne'
  have hdenom_pos : 0 < 4 * (1 + (L p : ℝ) * (1 - 2 * r p / 3) ^ p) := by
    have : 0 ≤ (L p : ℝ) * (1 - 2 * r p / 3) ^ p :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) p)
    linarith
  have hdenom_le : 4 * (1 + (L p : ℝ) * (1 - 2 * r p / 3) ^ p) ≤ 8 := by linarith
  have hfrac_ge : (L p : ℝ) * ε ^ 2 / 8 ≤
      (L p : ℝ) * ε ^ 2 / (4 * (1 + (L p : ℝ) * (1 - 2 * r p / 3) ^ p)) :=
    div_le_div_of_nonneg_left (by positivity) hdenom_pos hdenom_le
  have hK_ge : 8 * (Real.log 2 + 3) / ε ^ 2 ≤ (L p : ℝ) := by
    have hceil : 8 * (Real.log 2 + 3) / ε ^ 2 ≤ (K : ℝ) := by
      have := Nat.le_ceil (8 * (Real.log 2 + 3) / ε ^ 2)
      have : (Nat.ceil (8 * (Real.log 2 + 3) / ε ^ 2) : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (8 * (Real.log 2 + 3) / ε ^ 2) ≤ K)
      linarith
    linarith
  have hmain_ge : Real.log 2 + 3 ≤ (L p : ℝ) * ε ^ 2 / 8 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
    have h1 := (div_le_iff₀ (sq_pos_of_pos hε)).mp hK_ge
    linarith
  refine ⟨hr_pos, hr_lt, hL_ge2, zero_lt_one, ?_⟩
  change Real.log 2 + (L p : ℝ) * binaryEntropy (r p) -
      (L p : ℝ) * ε ^ 2 / (4 * (1 + (L p : ℝ) * (1 - 2 * r p / 3) ^ p)) ≤ -2 * 1
  linarith

end

end Papers.arxiv_2505_02458
