module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fletcher Gates, Scott Rodney, "Geometric
   Structure in Weighted Alpert Wavelets", arXiv:2503.21046, https://arxiv.org/abs/2503.21046.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2503_21046.Dimension
public import Papers.arxiv_2503_21046.PolynomialDefs

/-!
# Polynomial Alpert Bases (`arXiv:2503.21046`, Section 4)

This module formalizes Section 4 ("Polynomial Alpert Bases", `main.tex` lines 251–304) of
Fletcher Gates and Scott Rodney, *Geometric Structure in Weighted Alpert Wavelets*
(`arXiv:2503.21046`):

- Dependent and independent bounded-degree monomial sets $\mathrm{dep}_k(G)$ and
  $\mathrm{ind}_k(G)$ with respect to a monomial order $M$ and generating set $G$, and the
  partition identity $\# F^n_k = \# \mathrm{ind}_k(G) + \# \mathrm{dep}_k(G)$
  (`depExponents`, `indExponents`, `depMonomials`, `indMonomials`,
  `card_indExponents_add_card_depExponents`).
- Theorem 2 (`main.tex` lines 264–275): for a locally finite
  Borel measure $\mu$, dyadic cube $Q \in D$, degree bound $k \in \mathbb{N}$, graded monomial
  order $M$, and reduced Gröbner basis $G$ for $I_Q$, $\mathrm{ind}_k(G)$ forms a basis of the
  polynomial component space $P_{Q, F^n_k}(\mu)$, every $\{u_0\} \cup \mathrm{ind}_k(G)$ with
  $u_0 \in \mathrm{dep}_k(G)$ is linearly dependent in $L^2_Q(\mu)$, and
  $\dim P_{Q, F^n_k}(\mu) = \# F^n_k - \# \mathrm{dep}_k(G)$
  (`classification_theorem_linearIndependent`, `classification_theorem_dependent_insert`,
  `classificationTheoremBasis`, `classification_theorem_finrank`).
- Lemma 2 (`main.tex` lines 279–288): for any ideal
  $I \subseteq \mathbb{R}[\mathbf{x}]$ of Hilbert dimension $d$, there exists $k \in \mathbb{N}$
  such that $x^\alpha \in LT(I)$ for every $\alpha \in \mathbb{N}^n$ with more than $d$ entries
  greater than $k$ (`unbounded_growth_lemma`, `unbounded_growth_lemma_monomial`).
- Proposition 1 (`main.tex` lines 292–301): if $I_Q$ has
  Hilbert dimension $d$, then $\dim P_{Q, F^n_k}(\mu) = O(k^d)$ as $k \to \infty$
  (`hilbert_dimension_theorem_bound`, `hilbert_dimension_theorem_isBigO`).
- The concluding remark (`main.tex` lines 303–304) showing that for a fixed Hilbert dimension $d$,
  the number of independent monomials outside a monomial ideal parametrized by exponent $t$ grows
  unboundedly with $t$.
-/

public section

open MeasureTheory Set Filter Topology Asymptotics
open scoped ENNReal NNReal RealInnerProductSpace MonomialOrder

namespace Papers.arxiv_2503_21046

/-! ## Dependent and Independent Monomials $\mathrm{dep}_k(G)$ and $\mathrm{ind}_k(G)$ -/

/-- The finite set $\mathrm{dep}_k(G)$ of exponent multi-indices $\alpha \in F^n_k$ divisible by
the leading monomial of some nonzero polynomial $g \in G$ (`main.tex` line 266). -/
noncomputable def depExponents {n : ℕ} (M : MonomialOrder (Fin n)) (k : ℕ)
    (G : Set (MvPolynomial (Fin n) ℝ)) : Finset (Fin n →₀ ℕ) := by
  classical
  exact (monomialExponents n k).filter fun α => ∃ g ∈ G, g ≠ 0 ∧ M.degree g ≤ α

theorem depExponents_def {n : ℕ} (M : MonomialOrder (Fin n)) (k : ℕ)
    (G : Set (MvPolynomial (Fin n) ℝ)) [DecidablePred fun α => ∃ g ∈ G, g ≠ 0 ∧ M.degree g ≤ α] :
    depExponents M k G =
      (monomialExponents n k).filter fun α => ∃ g ∈ G, g ≠ 0 ∧ M.degree g ≤ α := by
  unfold depExponents
  congr

@[simp]
theorem mem_depExponents {n : ℕ} {M : MonomialOrder (Fin n)} {k : ℕ}
    {G : Set (MvPolynomial (Fin n) ℝ)} {α : Fin n →₀ ℕ} :
    α ∈ depExponents M k G ↔
      α ∈ monomialExponents n k ∧ ∃ g ∈ G, g ≠ 0 ∧ M.degree g ≤ α := by
  classical simp [depExponents]

theorem depExponents_subset_monomialExponents {n : ℕ} {M : MonomialOrder (Fin n)} {k : ℕ}
    {G : Set (MvPolynomial (Fin n) ℝ)} :
    depExponents M k G ⊆ monomialExponents n k :=
  fun _ hα => (mem_depExponents.mp hα).1

/-- The finite set $\mathrm{ind}_k(G) = F^n_k \setminus \mathrm{dep}_k(G)$ of exponent
multi-indices $\alpha \in F^n_k$ not divisible by any leading monomial in $LT(G)$
(`main.tex` line 266). -/
noncomputable def indExponents {n : ℕ} (M : MonomialOrder (Fin n)) (k : ℕ)
    (G : Set (MvPolynomial (Fin n) ℝ)) : Finset (Fin n →₀ ℕ) :=
  monomialExponents n k \ depExponents M k G

theorem indExponents_def {n : ℕ} (M : MonomialOrder (Fin n)) (k : ℕ)
    (G : Set (MvPolynomial (Fin n) ℝ)) :
    indExponents M k G = monomialExponents n k \ depExponents M k G := by rfl

theorem mem_indExponents_iff_notMem_depExponents {n : ℕ} {M : MonomialOrder (Fin n)} {k : ℕ}
    {G : Set (MvPolynomial (Fin n) ℝ)} {α : Fin n →₀ ℕ} :
    α ∈ indExponents M k G ↔ α ∈ monomialExponents n k ∧ α ∉ depExponents M k G := by
  exact Finset.mem_sdiff

@[simp]
theorem mem_indExponents {n : ℕ} {M : MonomialOrder (Fin n)} {k : ℕ}
    {G : Set (MvPolynomial (Fin n) ℝ)} {α : Fin n →₀ ℕ} :
    α ∈ indExponents M k G ↔
      α ∈ monomialExponents n k ∧ ∀ g ∈ G, g ≠ 0 → ¬M.degree g ≤ α := by
  rw [mem_indExponents_iff_notMem_depExponents, mem_depExponents]
  exact ⟨fun ⟨hα, hnot⟩ => ⟨hα, fun g hgG hg0 hle => hnot ⟨hα, g, hgG, hg0, hle⟩⟩,
    fun ⟨hα, hforall⟩ => ⟨hα, fun ⟨_, g, hgG, hg0, hle⟩ => hforall g hgG hg0 hle⟩⟩

theorem indExponents_subset_monomialExponents {n : ℕ} {M : MonomialOrder (Fin n)} {k : ℕ}
    {G : Set (MvPolynomial (Fin n) ℝ)} :
    indExponents M k G ⊆ monomialExponents n k := by exact Finset.sdiff_subset

theorem disjoint_indExponents_depExponents {n : ℕ} (M : MonomialOrder (Fin n)) (k : ℕ)
    (G : Set (MvPolynomial (Fin n) ℝ)) :
    Disjoint (indExponents M k G) (depExponents M k G) := by exact Finset.sdiff_disjoint

theorem indExponents_union_depExponents {n : ℕ} (M : MonomialOrder (Fin n)) (k : ℕ)
    (G : Set (MvPolynomial (Fin n) ℝ)) :
    indExponents M k G ∪ depExponents M k G = monomialExponents n k := by
  exact Finset.sdiff_union_of_subset depExponents_subset_monomialExponents

theorem card_indExponents_add_card_depExponents {n : ℕ} (M : MonomialOrder (Fin n)) (k : ℕ)
    (G : Set (MvPolynomial (Fin n) ℝ)) :
    (indExponents M k G).card + (depExponents M k G).card = (monomialExponents n k).card := by
  rw [← Finset.card_union_of_disjoint (disjoint_indExponents_depExponents M k G),
    indExponents_union_depExponents]

theorem card_indExponents {n : ℕ} (M : MonomialOrder (Fin n)) (k : ℕ)
    (G : Set (MvPolynomial (Fin n) ℝ)) :
    (indExponents M k G).card = (monomialExponents n k).card - (depExponents M k G).card := by
  have h := card_indExponents_add_card_depExponents M k G; omega

/-- The set $\mathrm{dep}_k(G)$ as monic monomials in $\mathbb{R}[\mathbf{x}]$
(`main.tex` line 266). -/
noncomputable def depMonomials {n : ℕ} (M : MonomialOrder (Fin n)) (k : ℕ)
    (G : Set (MvPolynomial (Fin n) ℝ)) : Finset (MvPolynomial (Fin n) ℝ) :=
  (depExponents M k G).map ⟨fun α => MvPolynomial.monomial α (1 : ℝ),
    fun _ _ h => MvPolynomial.monomial_left_injective one_ne_zero h⟩

/-- The set $\mathrm{ind}_k(G)$ as monic monomials in $\mathbb{R}[\mathbf{x}]$
(`main.tex` line 266). -/
noncomputable def indMonomials {n : ℕ} (M : MonomialOrder (Fin n)) (k : ℕ)
    (G : Set (MvPolynomial (Fin n) ℝ)) : Finset (MvPolynomial (Fin n) ℝ) :=
  (indExponents M k G).map ⟨fun α => MvPolynomial.monomial α (1 : ℝ),
    fun _ _ h => MvPolynomial.monomial_left_injective one_ne_zero h⟩

@[simp]
theorem card_depMonomials {n : ℕ} (M : MonomialOrder (Fin n)) (k : ℕ)
    (G : Set (MvPolynomial (Fin n) ℝ)) :
    (depMonomials M k G).card = (depExponents M k G).card := by exact Finset.card_map _

@[simp]
theorem card_indMonomials {n : ℕ} (M : MonomialOrder (Fin n)) (k : ℕ)
    (G : Set (MvPolynomial (Fin n) ℝ)) :
    (indMonomials M k G).card = (indExponents M k G).card := by exact Finset.card_map _

theorem card_indMonomials_add_card_depMonomials {n : ℕ} (M : MonomialOrder (Fin n)) (k : ℕ)
    (G : Set (MvPolynomial (Fin n) ℝ)) :
    (indMonomials M k G).card + (depMonomials M k G).card = (monomialPolys n k).card := by
  rw [card_indMonomials, card_depMonomials, card_monomialPolys,
    card_indExponents_add_card_depExponents]

theorem card_indMonomials_eq_sub {n : ℕ} (M : MonomialOrder (Fin n)) (k : ℕ)
    (G : Set (MvPolynomial (Fin n) ℝ)) :
    (indMonomials M k G).card = (monomialPolys n k).card - (depMonomials M k G).card := by
  rw [card_indMonomials, card_depMonomials, card_monomialPolys, card_indExponents]

/-! ## Theorem 2: Classification of Polynomial Component Space Bases (`main.tex` lines 264–275) -/

private theorem restrictToLp_eval_zero {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsLocallyFiniteMeasure μ] {Q : Set (Fin n → ℝ)} (hQ : IsCube Q) :
    restrictToLp μ Q (fun x => MvPolynomial.eval x (0 : MvPolynomial (Fin n) ℝ)) = 0 :=
  (mem_vanishingIdeal_iff_restrictToLp_eq_zero μ hQ 0).mp (vanishingIdeal μ Q).zero_mem

private theorem restrictToLp_eval_add {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsLocallyFiniteMeasure μ] {Q : Set (Fin n → ℝ)} (hQ : IsCube Q)
    (p q : MvPolynomial (Fin n) ℝ) :
    restrictToLp μ Q (fun x => MvPolynomial.eval x (p + q)) =
      restrictToLp μ Q (fun x => MvPolynomial.eval x p) +
        restrictToLp μ Q (fun x => MvPolynomial.eval x q) := by
  have hp := (memL2Loc_eval_mvPolynomial μ p).memLp_indicator_cube hQ
  have hq := (memL2Loc_eval_mvPolynomial μ q).memLp_indicator_cube hQ
  have hpq := (memL2Loc_eval_mvPolynomial μ (p + q)).memLp_indicator_cube hQ
  rw [restrictToLp_of_memLp hp, restrictToLp_of_memLp hq, restrictToLp_of_memLp hpq,
    ← MemLp.toLp_add hp hq]
  refine MemLp.toLp_congr hpq (hp.add hq) (Filter.EventuallyEq.of_eq ?_)
  ext x; by_cases hx : x ∈ Q <;> simp [hx]

private theorem restrictToLp_eval_sub {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsLocallyFiniteMeasure μ] {Q : Set (Fin n → ℝ)} (hQ : IsCube Q)
    (p q : MvPolynomial (Fin n) ℝ) :
    restrictToLp μ Q (fun x => MvPolynomial.eval x (p - q)) =
      restrictToLp μ Q (fun x => MvPolynomial.eval x p) -
        restrictToLp μ Q (fun x => MvPolynomial.eval x q) := by
  have h := restrictToLp_eval_add μ hQ (p - q) q
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private theorem restrictToLp_eval_smul {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsLocallyFiniteMeasure μ] {Q : Set (Fin n → ℝ)} (hQ : IsCube Q)
    (c : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    restrictToLp μ Q (fun x => MvPolynomial.eval x (c • p)) =
      c • restrictToLp μ Q (fun x => MvPolynomial.eval x p) := by
  have hp := (memL2Loc_eval_mvPolynomial μ p).memLp_indicator_cube hQ
  have hcp := (memL2Loc_eval_mvPolynomial μ (c • p)).memLp_indicator_cube hQ
  rw [restrictToLp_of_memLp hp, restrictToLp_of_memLp hcp, ← MemLp.toLp_const_smul c hp]
  refine MemLp.toLp_congr hcp (hp.const_smul c) (Filter.EventuallyEq.of_eq ?_)
  ext x; by_cases hx : x ∈ Q <;> simp [hx, smul_eq_mul]

private theorem restrictToLp_eval_sum {n : ℕ} {ι : Type*} (μ : Measure (Fin n → ℝ))
    [IsLocallyFiniteMeasure μ] {Q : Set (Fin n → ℝ)} (hQ : IsCube Q)
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) ℝ) :
    restrictToLp μ Q (fun x => MvPolynomial.eval x (∑ i ∈ s, f i)) =
      ∑ i ∈ s, restrictToLp μ Q (fun x => MvPolynomial.eval x (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, restrictToLp_eval_zero μ hQ]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, restrictToLp_eval_add μ hQ, ih, Finset.sum_insert ha]

/-- The restriction $\mathbf{1}_Q x^\alpha \in P_{Q, F^n_k}(\mu)$ of a monomial $x^\alpha$ with
$\alpha \in F^n_k$ to the component space on $Q$. -/
noncomputable def monomialComponentVector {n : ℕ} (μ : Measure (Fin n → ℝ))
    (Q : Set (Fin n → ℝ)) (k : ℕ) (α : Fin n →₀ ℕ) (hα : α ∈ monomialExponents n k) :
    componentSpace μ Q (monomialFunctions n k) :=
  ⟨restrictToLp μ Q (fun x => MvPolynomial.eval x (MvPolynomial.monomial α 1)),
    restrictToLp_mem_componentSpace (mem_monomialFunctions_iff.mpr ⟨α, hα, rfl⟩)⟩

@[simp]
theorem coe_monomialComponentVector {n : ℕ} (μ : Measure (Fin n → ℝ))
    (Q : Set (Fin n → ℝ)) (k : ℕ) (α : Fin n →₀ ℕ) (hα : α ∈ monomialExponents n k) :
    (monomialComponentVector μ Q k α hα : Lp ℝ 2 μ) =
      restrictToLp μ Q (fun x => MvPolynomial.eval x (MvPolynomial.monomial α 1)) := by rfl

/-- The family of independent monomial vectors in $P_{Q, F^n_k}(\mu)$ indexed by
$\alpha \in \mathrm{ind}_k(G)$ (`main.tex` line 266). -/
noncomputable def indMonomialFamily {n : ℕ} (μ : Measure (Fin n → ℝ))
    (Q : Set (Fin n → ℝ)) (M : MonomialOrder (Fin n)) (k : ℕ)
    (G : Set (MvPolynomial (Fin n) ℝ)) (α : indExponents M k G) :
    componentSpace μ Q (monomialFunctions n k) :=
  monomialComponentVector μ Q k α.1 (indExponents_subset_monomialExponents α.2)

@[simp]
theorem coe_indMonomialFamily {n : ℕ} (μ : Measure (Fin n → ℝ))
    (Q : Set (Fin n → ℝ)) (M : MonomialOrder (Fin n)) (k : ℕ)
    (G : Set (MvPolynomial (Fin n) ℝ)) (α : indExponents M k G) :
    (indMonomialFamily μ Q M k G α : Lp ℝ 2 μ) =
      restrictToLp μ Q (fun x => MvPolynomial.eval x (MvPolynomial.monomial α.1 1)) := by rfl

/-- Linear independence of $\mathrm{ind}_k(G)$ in $P_{Q, F^n_k}(\mu)$ for any Gröbner basis $G$
of $I_Q$ (`main.tex` line 270). -/
theorem classification_theorem_linearIndependent_of_isGroebnerBasis {n : ℕ}
    (μ : Measure (Fin n → ℝ)) [IsLocallyFiniteMeasure μ]
    {Q : Set (Fin n → ℝ)} (hQ : IsCube Q) (k : ℕ) {M : MonomialOrder (Fin n)}
    {G : Set (MvPolynomial (Fin n) ℝ)} (hG : M.IsGroebnerBasis G (vanishingIdeal μ Q)) :
    LinearIndependent ℝ (indMonomialFamily μ Q M k G) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc_lp : ∑ α : indExponents M k G, c α •
      restrictToLp μ Q (fun x => MvPolynomial.eval x (MvPolynomial.monomial α.1 1)) = 0 := by
    simpa [Submodule.coe_sum] using congrArg Subtype.val hc
  let p : MvPolynomial (Fin n) ℝ :=
    ∑ α : indExponents M k G, c α • MvPolynomial.monomial α.1 (1 : ℝ)
  have hp_lp : restrictToLp μ Q (fun x => MvPolynomial.eval x p) = 0 := by
    dsimp [p]
    rw [restrictToLp_eval_sum μ hQ]
    simp_rw [restrictToLp_eval_smul μ hQ]
    exact hc_lp
  have hpI : p ∈ vanishingIdeal μ Q :=
    (mem_vanishingIdeal_iff_restrictToLp_eq_zero μ hQ p).mpr hp_lp
  have hsupp : p.support ⊆ indExponents M k G := by
    intro β hβ
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hβ
    rcases Finset.exists_ne_zero_of_sum_ne_zero hβ with ⟨α, _, hα0⟩
    rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul] at hα0
    split_ifs at hα0 with hEq
    · exact hEq ▸ α.2
    · exact absurd (mul_zero (c α)) hα0
  have hp0 : p = 0 := by
    by_contra hne
    have hdeg_mem : M.degree p ∈ indExponents M k G := hsupp (M.degree_mem_support hne)
    rcases hG.exists_degree_le_degree hpI hne with ⟨g, hgG, hg0, hgle⟩
    exact (mem_indExponents.mp hdeg_mem).2 g hgG hg0 hgle
  intro α
  have hcoeff : p.coeff α.1 = c α := by
    dsimp [p]
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single α]
    · simp
    · intro β _ hβα
      have hne : α.1 ≠ β.1 := fun h => hβα (Subtype.ext h.symm)
      simp [MvPolynomial.coeff_monomial, hne.symm]
    · exact fun hnot => absurd (Finset.mem_univ α) hnot
  rw [← hcoeff, hp0]; simp

/-- Linear independence of $\mathrm{ind}_k(G)$ in $P_{Q, F^n_k}(\mu)$ under the hypotheses of
Theorem 2 (`main.tex` line 270). -/
theorem classification_theorem_linearIndependent {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsLocallyFiniteMeasure μ] {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D)
    {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D) (k : ℕ) {M : MonomialOrder (Fin n)}
    {G : Set (MvPolynomial (Fin n) ℝ)}
    (hG : M.IsReducedGroebnerBasis G (vanishingIdeal μ Q)) :
    LinearIndependent ℝ (indMonomialFamily μ Q M k G) :=
  classification_theorem_linearIndependent_of_isGroebnerBasis μ (hD.isCube Q hQ) k
    hG.isGroebnerBasis

/-- Reduction step of Theorem 2 (`main.tex` lines 272–275): every dependent exponent
$u_0 \in \mathrm{dep}_k(G)$ reduces modulo $G$ to a polynomial $r$ supported on
$\mathrm{ind}_k(G)$ such that $x^{u_0} - r \in I_Q$. -/
theorem exists_indExponents_remainder_of_mem_depExponents {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {Q : Set (Fin n → ℝ)} {k : ℕ} {M : MonomialOrder (Fin n)}
    (hM : IsGradedMonomialOrder M) {G : Set (MvPolynomial (Fin n) ℝ)}
    (hG : M.IsGroebnerBasis G (vanishingIdeal μ Q))
    {u₀ : Fin n →₀ ℕ} (hu₀ : u₀ ∈ depExponents M k G) :
    ∃ r : MvPolynomial (Fin n) ℝ,
      r.support ⊆ indExponents M k G ∧
        MvPolynomial.monomial u₀ (1 : ℝ) - r ∈ vanishingIdeal μ Q := by
  have hu₀_lead : u₀ ∈ leadingExponents M (vanishingIdeal μ Q) := by
    rcases (mem_depExponents.mp hu₀).2 with ⟨g, hgG, hg0, hgle⟩
    exact leadingExponents_ideal_upward
      (mem_leadingExponents_iff.mpr ⟨g, hG.subset hgG, hg0, rfl⟩) hgle
  rcases mem_leadingExponents_iff.mp hu₀_lead with ⟨p, hpI, hp0, hpu₀⟩
  have hunit : ∀ g ∈ G, g ≠ 0 → IsUnit (M.leadingCoeff g) :=
    fun g _ hg0 => isUnit_iff_ne_zero.mpr (M.leadingCoeff_ne_zero_iff.mpr hg0)
  rcases M.exists_isRemainder hunit (MvPolynomial.monomial u₀ (1 : ℝ)) with ⟨r, hr⟩
  obtain ⟨hmemI, _, hdeg, _⟩ := hG.monic_monomial_sub_of_isRemainder hr hpI hp0 hpu₀.symm
  refine ⟨r, ?_, hmemI⟩
  intro c hc
  rw [mem_indExponents, mem_monomialExponents]
  refine ⟨?_, fun g hgG hg0 => hr.not_degree_le hc hgG hg0⟩
  have hc_ne_u₀ : c ≠ u₀ := fun h =>
    hG.not_degree_le_of_isRemainder hr (h ▸ hc) hpI hp0 hpu₀.symm.le
  have hc_supp : c ∈ (MvPolynomial.monomial u₀ (1 : ℝ) - r).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial,
      ite_eq_right_iff.mpr fun h => absurd h.symm hc_ne_u₀, zero_sub, neg_ne_zero,
      ← MvPolynomial.mem_support_iff]
    exact hc
  exact lt_of_le_of_lt (hM.degree_le_of_le (hdeg ▸ M.le_degree hc_supp))
    (mem_monomialExponents.mp (mem_depExponents.mp hu₀).1)

/-- For every dependent exponent $u_0 \in \mathrm{dep}_k(G)$, the restricted monomial vector
$\mathbf{1}_Q x^{u_0}$ lies in the span of $\mathrm{ind}_k(G)$ in $P_{Q, F^n_k}(\mu)$
(`main.tex` lines 272–275). -/
theorem depMonomial_mem_span_indMonomialFamily {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsLocallyFiniteMeasure μ] {Q : Set (Fin n → ℝ)} (hQ : IsCube Q) (k : ℕ)
    {M : MonomialOrder (Fin n)} (hM : IsGradedMonomialOrder M)
    {G : Set (MvPolynomial (Fin n) ℝ)} (hG : M.IsGroebnerBasis G (vanishingIdeal μ Q))
    {u₀ : Fin n →₀ ℕ} (hu₀ : u₀ ∈ depExponents M k G) :
    monomialComponentVector μ Q k u₀ (depExponents_subset_monomialExponents hu₀) ∈
      Submodule.span ℝ (Set.range (indMonomialFamily μ Q M k G)) := by
  rcases exists_indExponents_remainder_of_mem_depExponents hM hG hu₀ with ⟨r, hrsupp, hrI⟩
  have hr_eq :
      r = ∑ α : indExponents M k G, r.coeff α.1 • MvPolynomial.monomial α.1 (1 : ℝ) := by
    conv_lhs => rw [r.as_sum]
    have hsum_attach :
        ∑ α : indExponents M k G, r.coeff α.1 • MvPolynomial.monomial α.1 (1 : ℝ) =
          ∑ α ∈ indExponents M k G, MvPolynomial.monomial α (r.coeff α) := by
      rw [← Finset.sum_attach (indExponents M k G)]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsum_attach]
    refine Finset.sum_subset hrsupp fun α _ hαnot => ?_
    rw [MvPolynomial.notMem_support_iff.mp hαnot, MvPolynomial.monomial_zero]
  have hsub_lp := (mem_vanishingIdeal_iff_restrictToLp_eq_zero μ hQ _).mp hrI
  have hu₀_lp :
      restrictToLp μ Q (fun x => MvPolynomial.eval x (MvPolynomial.monomial u₀ 1)) =
        ∑ α : indExponents M k G,
          r.coeff α.1 • restrictToLp μ Q
            (fun x => MvPolynomial.eval x (MvPolynomial.monomial α.1 1)) := by
    rw [restrictToLp_eval_sub μ hQ, sub_eq_zero] at hsub_lp
    rw [hsub_lp]
    conv_lhs => rw [hr_eq]
    rw [restrictToLp_eval_sum μ hQ]
    simp_rw [restrictToLp_eval_smul μ hQ]
  have hu₀_vec :
      monomialComponentVector μ Q k u₀ (depExponents_subset_monomialExponents hu₀) =
        ∑ α : indExponents M k G, r.coeff α.1 • indMonomialFamily μ Q M k G α := by
    ext1; simpa [Submodule.coe_sum] using hu₀_lp
  rw [hu₀_vec]
  exact Submodule.sum_mem _ fun α _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)

/-- Maximality step of Theorem 2 (`main.tex` lines 272–275): for any $u_0 \in \mathrm{dep}_k(G)$,
the extended family $T = \{u_0\} \cup \mathrm{ind}_k(G)$ is linearly dependent in
$P_{Q, F^n_k}(\mu)$. -/
theorem classification_theorem_dependent_insert {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsLocallyFiniteMeasure μ] {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D)
    {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D) (k : ℕ) {M : MonomialOrder (Fin n)}
    (hM : IsGradedMonomialOrder M) {G : Set (MvPolynomial (Fin n) ℝ)}
    (hG : M.IsReducedGroebnerBasis G (vanishingIdeal μ Q))
    {u₀ : Fin n →₀ ℕ} (hu₀ : u₀ ∈ depExponents M k G) :
    ¬LinearIndependent ℝ (fun o : Option (indExponents M k G) =>
      o.casesOn' (monomialComponentVector μ Q k u₀ (depExponents_subset_monomialExponents hu₀))
        (indMonomialFamily μ Q M k G)) := by
  rw [linearIndependent_option']
  exact fun h =>
    h.2 (depMonomial_mem_span_indMonomialFamily μ (hD.isCube Q hQ) k hM hG.isGroebnerBasis hu₀)

/-- The independent monomial family $\mathrm{ind}_k(G)$ spans $P_{Q, F^n_k}(\mu)$
(`main.tex` lines 266, 275). -/
theorem classification_theorem_span_of_isGroebnerBasis {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsLocallyFiniteMeasure μ] {Q : Set (Fin n → ℝ)} (hQ : IsCube Q) (k : ℕ)
    {M : MonomialOrder (Fin n)} (hM : IsGradedMonomialOrder M)
    {G : Set (MvPolynomial (Fin n) ℝ)} (hG : M.IsGroebnerBasis G (vanishingIdeal μ Q)) :
    ⊤ ≤ Submodule.span ℝ (Set.range (indMonomialFamily μ Q M k G)) := by
  have hmon_mem : ∀ (α : Fin n →₀ ℕ) (hα : α ∈ monomialExponents n k),
      monomialComponentVector μ Q k α hα ∈
        Submodule.span ℝ (Set.range (indMonomialFamily μ Q M k G)) := fun α hα => by
    by_cases hdep : α ∈ depExponents M k G
    · exact depMonomial_mem_span_indMonomialFamily μ hQ k hM hG hdep
    · exact Submodule.subset_span
        ⟨⟨α, mem_indExponents_iff_notMem_depExponents.mpr ⟨hα, hdep⟩⟩, rfl⟩
  have hUlp : ∀ p ∈ monomialFunctions n k, MemLp (Q.indicator p) 2 μ :=
    fun p hp => (mem_l2Loc_iff.mp (monomialFunctions_subset_l2Loc μ k hp)).memLp_indicator_cube hQ
  rintro ⟨g, hg⟩ _
  rw [componentSpace_eq_span_image hUlp] at hg
  suffices hmap : g ∈ (Submodule.span ℝ (Set.range (indMonomialFamily μ Q M k G))).map
      (componentSpace μ Q (monomialFunctions n k)).subtype by
    rcases Submodule.mem_map.mp hmap with ⟨v, hv, hveq⟩
    exact (Subtype.ext hveq : v = ⟨g, (componentSpace_eq_span_image hUlp).symm ▸ hg⟩) ▸ hv
  refine Submodule.span_le.mpr ?_ hg
  rintro _ ⟨f, hf, rfl⟩
  rcases mem_monomialFunctions_iff.mp hf with ⟨α, hα, rfl⟩
  exact Submodule.mem_map_of_mem (hmon_mem α hα)

/-- Theorem 2 (Basis construction, `main.tex` lines 264–275):
Let $\mu$ be a locally finite positive Borel measure on $\mathbb{R}^n$, $D$ be a dyadic grid,
$Q \in D$, $k \in \mathbb{N}$, $M$ be a graded monomial order, and $G$ be the reduced Gröbner
basis for $I_Q$. Then $\mathrm{ind}_k(G)$ is a basis for $P_{Q, F^n_k}(\mu)$. -/
noncomputable def classificationTheoremBasis {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsLocallyFiniteMeasure μ] {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D)
    {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D) (k : ℕ) {M : MonomialOrder (Fin n)}
    (hM : IsGradedMonomialOrder M) {G : Set (MvPolynomial (Fin n) ℝ)}
    (hG : M.IsReducedGroebnerBasis G (vanishingIdeal μ Q)) :
    Module.Basis (indExponents M k G) ℝ (componentSpace μ Q (monomialFunctions n k)) :=
  Module.Basis.mk (classification_theorem_linearIndependent μ hD hQ k hG)
    (classification_theorem_span_of_isGroebnerBasis μ (hD.isCube Q hQ) k hM hG.isGroebnerBasis)

@[simp]
theorem classification_theorem_basis_apply {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsLocallyFiniteMeasure μ] {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D)
    {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D) (k : ℕ) {M : MonomialOrder (Fin n)}
    (hM : IsGradedMonomialOrder M) {G : Set (MvPolynomial (Fin n) ℝ)}
    (hG : M.IsReducedGroebnerBasis G (vanishingIdeal μ Q)) (α : indExponents M k G) :
    classificationTheoremBasis μ hD hQ k hM hG α = indMonomialFamily μ Q M k G α := by
  exact Module.Basis.mk_apply (classification_theorem_linearIndependent μ hD hQ k hG)
    (classification_theorem_span_of_isGroebnerBasis μ (hD.isCube Q hQ) k hM
      hG.isGroebnerBasis) α

/-- Theorem 2 (`#ind_k(G)` dimension formula, `main.tex` line 266):
$\dim P_{Q, F^n_k}(\mu) = \# \mathrm{ind}_k(G)$. -/
theorem classification_theorem_finrank_eq_card_indExponents {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsLocallyFiniteMeasure μ] {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D)
    {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D) (k : ℕ) {M : MonomialOrder (Fin n)}
    (hM : IsGradedMonomialOrder M) {G : Set (MvPolynomial (Fin n) ℝ)}
    (hG : M.IsReducedGroebnerBasis G (vanishingIdeal μ Q)) :
    Module.finrank ℝ (componentSpace μ Q (monomialFunctions n k)) =
      (indExponents M k G).card := by
  rw [Module.finrank_eq_card_basis (classificationTheoremBasis μ hD hQ k hM hG),
    Fintype.card_coe]

/-- Theorem 2 (Dimension formula, `main.tex` line 266):
$\dim P_{Q, F^n_k}(\mu) = \# F^n_k - \# \mathrm{dep}_k(G)$. -/
theorem classification_theorem_finrank {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsLocallyFiniteMeasure μ] {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D)
    {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D) (k : ℕ) {M : MonomialOrder (Fin n)}
    (hM : IsGradedMonomialOrder M) {G : Set (MvPolynomial (Fin n) ℝ)}
    (hG : M.IsReducedGroebnerBasis G (vanishingIdeal μ Q)) :
    Module.finrank ℝ (componentSpace μ Q (monomialFunctions n k)) =
      (monomialExponents n k).card - (depExponents M k G).card := by
  rw [classification_theorem_finrank_eq_card_indExponents μ hD hQ k hM hG, card_indExponents]

/-- Specialization of Corollary 1 to polynomial Alpert spaces (`main.tex` line 257):
$\dim L^2_{Q, F^n_k, F^n_k}(\mu) = \sum_{Q' \in C(Q)} \dim P_{Q', F^n_k}(\mu) -
\dim P_{Q, F^n_k}(\mu)$. -/
theorem finrank_polynomial_alpertSpace {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsLocallyFiniteMeasure μ] {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D)
    {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D) (k : ℕ) :
    Module.finrank ℝ (alpertSpace μ D Q (monomialFunctions n k) (monomialFunctions n k)) =
      (∑ Q' ∈ (hD.finite_children hQ).toFinset,
        Module.finrank ℝ (componentSpace μ Q' (monomialFunctions n k))) -
        Module.finrank ℝ (componentSpace μ Q (monomialFunctions n k)) :=
  simple_dimension_equality μ hD hQ (finite_monomialFunctions n k)
    (monomialFunctions_subset_l2Loc μ k) Subset.rfl

/-! ## Lemma 2: Unbounded Growth Lemma (`main.tex` lines 279–288) -/

/-- Lemma 2 (`main.tex` lines 279–288):
Let $I$ be an ideal in $\mathbb{R}[\mathbf{x}]$ with Hilbert dimension $d$. Then there exists
$k \in \mathbb{N}$ such that $\alpha \in LT(I)$ for all $\alpha \in \mathbb{N}^n$ with more than
$d$ entries greater than $k$. -/
theorem unbounded_growth_lemma {n : ℕ} (M : MonomialOrder (Fin n))
    (I : Ideal (MvPolynomial (Fin n) ℝ)) :
    ∃ k : ℕ, ∀ α : Fin n →₀ ℕ,
      hilbertDimension M I < (Finset.univ.filter fun i : Fin n => k < α i).card →
        α ∈ leadingExponents M I := by
  classical
  let d := hilbertDimension M I
  let 𝒜 := (Finset.univ : Finset (Finset (Fin n))).filter fun S => d < S.card
  have hex : ∀ S ∈ 𝒜, ∃ p ∈ I, p ≠ 0 ∧ (M.degree p).support ⊆ S := fun S hS => by
    have hnot := not_isIndependentVarSet_of_hilbertDimension_lt (Finset.mem_filter.mp hS).2
    rw [isIndependentVarSet_iff_groebner (M.isGroebnerBasis_self I)] at hnot
    push Not at hnot
    rcases hnot with ⟨p, hpI, hp0, hpsupp⟩
    exact ⟨p, hpI, hp0, hpsupp⟩
  choose p hpI hp0 hpsupp using hex
  let k_S (S : Finset (Fin n)) : ℕ :=
    if hS : S ∈ 𝒜 then Finset.univ.sup (fun i : Fin n => M.degree (p S hS) i) else 0
  let k : ℕ := 𝒜.sup k_S
  refine ⟨k, fun α hα => ?_⟩
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => k < α i
  have hS : S ∈ 𝒜 := Finset.mem_filter.mpr ⟨Finset.mem_univ S, hα⟩
  refine leadingExponents_ideal_upward
    (mem_leadingExponents_iff.mpr ⟨p S hS, hpI S hS, hp0 S hS, rfl⟩) fun i => ?_
  by_cases hi : i ∈ (M.degree (p S hS)).support
  · have hki : k < α i := (Finset.mem_filter.mp (hpsupp S hS hi)).2
    have hdeg_le_kS : M.degree (p S hS) i ≤ k_S S := by
      simp only [k_S, hS, ↓reduceDIte]
      exact Finset.le_sup (f := fun j : Fin n => M.degree (p S hS) j) (Finset.mem_univ i)
    have hkS_le_k : k_S S ≤ k := Finset.le_sup (f := k_S) hS
    omega
  · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _

/-- Monomial formulation of Lemma 2 (`main.tex` lines 279–288): there exists $k \in \mathbb{N}$
such that $x^\alpha \in LT(I)$ for all $\alpha \in \mathbb{N}^n$ with more than $d$ entries greater
than $k$. -/
theorem unbounded_growth_lemma_monomial {n : ℕ} (M : MonomialOrder (Fin n))
    (I : Ideal (MvPolynomial (Fin n) ℝ)) :
    ∃ k : ℕ, ∀ α : Fin n →₀ ℕ,
      hilbertDimension M I < (Finset.univ.filter fun i : Fin n => k < α i).card →
        MvPolynomial.monomial α (1 : ℝ) ∈ leadingMonomials M I := by
  rcases unbounded_growth_lemma M I with ⟨k, hk⟩
  exact ⟨k, fun α hα => leadingMonomial_mem_leadingMonomials_iff.mpr (hk α hα)⟩

/-! ## Proposition 1: Hilbert Dimension Growth Bound (`main.tex` lines 292–301) -/

private def expBox {n : ℕ} (k₀ k : ℕ) (S : Finset (Fin n)) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun i : Fin n => Finset.range (if i ∈ S then k else k₀ + 1)

private theorem card_expBox_le {n : ℕ} {k₀ k d : ℕ} (hk : 1 ≤ k) {S : Finset (Fin n)}
    (hS : S.card ≤ d) :
    (expBox k₀ k S).card ≤ k ^ d * (k₀ + 1) ^ n := by
  rw [expBox, Fintype.card_piFinset]
  simp_rw [Finset.card_range]
  have hprod_le : (∏ i : Fin n, (if i ∈ S then k else k₀ + 1)) ≤
      ∏ i : Fin n, ((if i ∈ S then k else 1) * (k₀ + 1)) := by
    refine Finset.prod_le_prod fun i _ => ?_
    by_cases hi : i ∈ S <;> simp [hi, Nat.le_mul_of_pos_right k (Nat.succ_pos k₀)]
  have hprod_eq :
      (∏ i : Fin n, ((if i ∈ S then k else 1) * (k₀ + 1))) = k ^ S.card * (k₀ + 1) ^ n := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  exact (hprod_le.trans_eq hprod_eq).trans
    (Nat.mul_le_mul_right ((k₀ + 1) ^ n) (Nat.pow_le_pow_right hk hS))

private theorem card_indExponents_le_of_unbounded_growth {n : ℕ} {M : MonomialOrder (Fin n)}
    {I : Ideal (MvPolynomial (Fin n) ℝ)} {G : Set (MvPolynomial (Fin n) ℝ)}
    (hG : M.IsGroebnerBasis G I) {k₀ : ℕ}
    (hk₀ : ∀ α : Fin n →₀ ℕ,
      hilbertDimension M I < (Finset.univ.filter fun i : Fin n => k₀ < α i).card →
        α ∈ leadingExponents M I) {k : ℕ} (hk : 1 ≤ k) :
    (indExponents M k G).card ≤ 2 ^ n * (k₀ + 1) ^ n * k ^ hilbertDimension M I := by
  let d := hilbertDimension M I
  let 𝒮 := (Finset.univ : Finset (Finset (Fin n))).filter fun S => S.card ≤ d
  have hsub : (indExponents M k G).map Finsupp.equivFunOnFinite.toEmbedding ⊆
      𝒮.biUnion (expBox k₀ k) := by
    intro f hf
    rcases Finset.mem_map.mp hf with ⟨α, hα, rfl⟩
    let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => k₀ < α i
    have hScard : S.card ≤ d := by
      by_contra hlt
      rcases mem_leadingExponents_iff.mp (hk₀ α (lt_of_not_ge hlt)) with ⟨p, hpI, hp0, hpα⟩
      rcases hG.exists_degree_le_degree hpI hp0 with ⟨g, hgG, hg0, hgle⟩
      exact (mem_indExponents.mp hα).2 g hgG hg0 (hpα ▸ hgle)
    refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hScard⟩, ?_⟩
    rw [expBox, Fintype.mem_piFinset]; intro i; rw [Finset.mem_range]
    change α i < if i ∈ S then k else k₀ + 1
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]
      have hdeg : α.degree < k := mem_monomialExponents.mp (mem_indExponents.mp hα).1
      have hi_le : α i ≤ α.degree := by
        rw [Finsupp.degree_eq_sum]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      exact lt_of_le_of_lt hi_le hdeg
    · simp only [hi, ↓reduceIte]
      have hnot : ¬k₀ < α i := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      omega
  calc
    (indExponents M k G).card
      = ((indExponents M k G).map Finsupp.equivFunOnFinite.toEmbedding).card :=
        (Finset.card_map _).symm
    _ ≤ (𝒮.biUnion (expBox k₀ k)).card := Finset.card_le_card hsub
    _ ≤ ∑ S ∈ 𝒮, (expBox k₀ k S).card := Finset.card_biUnion_le
    _ ≤ ∑ _S ∈ 𝒮, (k ^ d * (k₀ + 1) ^ n) :=
        Finset.sum_le_sum fun S hS => card_expBox_le hk (Finset.mem_filter.mp hS).2
    _ = 𝒮.card * (k ^ d * (k₀ + 1) ^ n) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 ^ n * (k ^ d * (k₀ + 1) ^ n) :=
        Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans_eq (by simp))
    _ = 2 ^ n * (k₀ + 1) ^ n * k ^ d := by ring

/-- Proposition 1 (Explicit polynomial bound, `main.tex` lines 292–301): if $I_Q$ has Hilbert
dimension $d$, then there exists $C > 0$ such that $\dim P_{Q, F^n_k}(\mu) \le C k^d$ for all
$k \ge 1$. -/
theorem hilbert_dimension_theorem_bound {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsLocallyFiniteMeasure μ] {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D)
    {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D) {M : MonomialOrder (Fin n)}
    (hM : IsGradedMonomialOrder M) :
    ∃ C > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
      (Module.finrank ℝ (componentSpace μ Q (monomialFunctions n k)) : ℝ) ≤
        C * (k : ℝ) ^ hilbertDimension M (vanishingIdeal μ Q) := by
  rcases M.exists_isReducedGroebnerBasis (vanishingIdeal μ Q) with ⟨G, hG⟩
  rcases unbounded_growth_lemma M (vanishingIdeal μ Q) with ⟨k₀, hk₀⟩
  let C : ℝ := ((2 ^ n * (k₀ + 1) ^ n : ℕ) : ℝ)
  have hCpos : 0 < C :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (Nat.succ_pos k₀)))
  refine ⟨C, hCpos, fun k hk => ?_⟩
  rw [classification_theorem_finrank_eq_card_indExponents μ hD hQ k hM hG]
  have hnat : ((indExponents M k G).card : ℝ) ≤
      ((2 ^ n * (k₀ + 1) ^ n * k ^ hilbertDimension M (vanishingIdeal μ Q) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (card_indExponents_le_of_unbounded_growth hG.isGroebnerBasis hk₀ hk)
  simpa [C, Nat.cast_mul, Nat.cast_pow] using hnat

/-- Proposition 1 (Big-$O$ formulation, `main.tex` lines 292–301): if $I_Q$ has Hilbert dimension
$d$, then $\dim P_{Q, F^n_k}(\mu) = O(k^d)$ as $k \to \infty$. -/
theorem hilbert_dimension_theorem_isBigO {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsLocallyFiniteMeasure μ] {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D)
    {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D) {M : MonomialOrder (Fin n)}
    (hM : IsGradedMonomialOrder M) :
    (fun k : ℕ =>
      (Module.finrank ℝ (componentSpace μ Q (monomialFunctions n k)) : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) ^ hilbertDimension M (vanishingIdeal μ Q)) := by
  rcases hilbert_dimension_theorem_bound μ hD hQ hM with ⟨C, _, hC⟩
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact hC k hk

/-- Counterexample to the reversed inequality $C k^d < \dim P_{Q, F^n_k}(\mu)$ in the prose
Big-$O$ definition preceding Proposition 1 (`main.tex` line 290): for the zero locally finite
Borel measure $\mu = 0$, the component space $P_{Q, F^n_k}(0)$ is trivial of dimension $0$,
whereas $C k^d > 0$ for every $C > 0$ and $k \ge 1$. -/
theorem erratum_line290_bigO_sign_counterexample {n : ℕ} {D : Set (Set (Fin n → ℝ))}
    (hD : IsDyadicGrid D) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D) (M : MonomialOrder (Fin n)) :
    ¬∃ C > (0 : ℝ), ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k →
      C * (k : ℝ) ^ hilbertDimension M (vanishingIdeal (0 : Measure (Fin n → ℝ)) Q) <
        (Module.finrank ℝ
          (componentSpace (0 : Measure (Fin n → ℝ)) Q (monomialFunctions n k)) : ℝ) := by
  have hQcube : IsCube Q := hD.isCube Q hQ
  have hcomp_bot : ∀ k : ℕ,
      componentSpace (0 : Measure (Fin n → ℝ)) Q (monomialFunctions n k) = ⊥ := fun k => by
    have hUlp : ∀ p ∈ monomialFunctions n k,
        MemLp (Q.indicator p) 2 (0 : Measure (Fin n → ℝ)) := fun p hp =>
      (mem_l2Loc_iff.mp (monomialFunctions_subset_l2Loc 0 k hp)).memLp_indicator_cube hQcube
    rw [componentSpace_eq_span_image hUlp, Submodule.span_eq_bot]
    rintro _ ⟨f, hf, rfl⟩
    rcases mem_monomialFunctions_iff.mp hf with ⟨α, _, rfl⟩
    refine (mem_vanishingIdeal_iff_restrictToLp_eq_zero (0 : Measure (Fin n → ℝ)) hQcube _).mp ?_
    rw [mem_vanishingIdeal_iff_ae_eq_zero]
    simp
  rintro ⟨C, hCpos, k₀, hk₀⟩
  have hlt := hk₀ (k₀ + 1) (Nat.lt_succ_self k₀)
  rw [hcomp_bot (k₀ + 1), finrank_bot, Nat.cast_zero] at hlt
  have hpos :
      0 < C * ((k₀ + 1 : ℕ) : ℝ) ^
        hilbertDimension M (vanishingIdeal (0 : Measure (Fin n → ℝ)) Q) :=
    mul_pos hCpos (pow_pos (Nat.cast_pos.mpr (Nat.succ_pos k₀)) _)
  linarith

/-! ## Concluding Remark: Unbounded Leading Coefficient Growth (`main.tex` lines 303–304) -/

private theorem degree_monomial_one {n : ℕ} (M : MonomialOrder (Fin n)) (α : Fin n →₀ ℕ) :
    M.degree (MvPolynomial.monomial α (1 : ℝ)) = α := by
  rw [M.degree_monomial, ite_eq_right_iff.mpr fun h => absurd h one_ne_zero]

private theorem forall_support_of_mem_ideal_span {n : ℕ}
    {G : Set (MvPolynomial (Fin n) ℝ)} {P : (Fin n →₀ ℕ) → Prop}
    (hP_up : ∀ ⦃α β : Fin n →₀ ℕ⦄, P α → α ≤ β → P β)
    (hG : ∀ g ∈ G, ∀ α ∈ g.support, P α)
    {p : MvPolynomial (Fin n) ℝ} (hp : p ∈ Ideal.span G) : ∀ α ∈ p.support, P α := by
  induction hp using Submodule.span_induction with
  | mem g hg => exact hG g hg
  | zero => simp
  | add a b _ _ ha hb =>
    intro γ hγ
    exact (Finset.mem_union.mp (MvPolynomial.support_add hγ)).elim (ha γ) (hb γ)
  | smul r a _ ha =>
    intro γ hγ; rw [smul_eq_mul] at hγ
    rcases Finset.mem_add.mp (MvPolynomial.support_mul r a hγ) with ⟨_, _, β, hβ, rfl⟩
    exact hP_up (ha β hβ) le_add_self

/-- The subset of variables $\{x_{d+1}, \dots, x_n\}$ of cardinality $n - d$
(`main.tex` line 303). -/
def lastVars (n d : ℕ) : Finset (Fin n) := Finset.univ.filter fun i : Fin n => d ≤ i.1

@[simp]
theorem mem_lastVars {n d : ℕ} {i : Fin n} : i ∈ lastVars n d ↔ d ≤ i.1 := by simp [lastVars]

theorem card_lastVars {n d : ℕ} (hd : d ≤ n) : (lastVars n d).card = n - d := by
  have hbij : (Finset.univ.filter fun i : Fin n => i.1 < d).card = (Finset.range d).card := by
    refine Finset.card_bij (fun (i : Fin n) _ => i.1)
      (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h => Fin.ext h) (fun m hm => ?_)
    have hmd : m < d := Finset.mem_range.mp hm
    exact ⟨⟨m, lt_of_lt_of_le hmd hd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmd⟩, rfl⟩
  rw [Finset.card_range] at hbij
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun i : Fin n => d ≤ i.1)
  simp only [not_le, Finset.card_univ, Fintype.card_fin] at hpart
  change (lastVars n d).card + (Finset.univ.filter fun i : Fin n => i.1 < d).card = n at hpart
  omega

/-- The exponent $\sum_{i \in T} t e_i$ of the monomial $\prod_{i \in T} x_i^t$
(`main.tex` line 303). -/
noncomputable def remarkExponent {n : ℕ} (T : Finset (Fin n)) (t : ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => if i ∈ T then t else 0

@[simp]
theorem remarkExponent_apply {n : ℕ} (T : Finset (Fin n)) (t : ℕ) (i : Fin n) :
    remarkExponent T t i = if i ∈ T then t else 0 := by simp [remarkExponent]

/-- The single monomial generator $\prod_{i \in T} x_i^t$ (`main.tex` line 303). -/
noncomputable def remarkPrincipalGenerator {n : ℕ} (T : Finset (Fin n)) (t : ℕ) :
    MvPolynomial (Fin n) ℝ := MvPolynomial.monomial (remarkExponent T t) 1

/-- The principal monomial ideal $\langle \prod_{i \in T} x_i^t \rangle$ (`main.tex` line 303). -/
noncomputable def remarkPrincipalIdeal {n : ℕ} (T : Finset (Fin n)) (t : ℕ) :
    Ideal (MvPolynomial (Fin n) ℝ) := Ideal.span {remarkPrincipalGenerator T t}

/-- The monomial power generating set $\{x_i^t : i \in T\}$ of Hilbert dimension $n - |T|$. -/
def remarkPowerGenerators {n : ℕ} (T : Finset (Fin n)) (t : ℕ) : Set (MvPolynomial (Fin n) ℝ) :=
  {g | ∃ i ∈ T, g = MvPolynomial.monomial (Finsupp.single i t) 1}

/-- The monomial ideal $\langle x_i^t : i \in T \rangle$ of Hilbert dimension $n - |T|$. -/
noncomputable def remarkPowerIdeal {n : ℕ} (T : Finset (Fin n)) (t : ℕ) :
    Ideal (MvPolynomial (Fin n) ℝ) := Ideal.span (remarkPowerGenerators T t)

theorem isGroebnerBasis_remarkPowerGenerators {n : ℕ} (M : MonomialOrder (Fin n))
    (T : Finset (Fin n)) (t : ℕ) :
    M.IsGroebnerBasis (remarkPowerGenerators T t) (remarkPowerIdeal T t) := by
  have hunit : ∀ g ∈ remarkPowerGenerators T t, g ≠ 0 → IsUnit (M.leadingCoeff g) :=
    fun g _ hg0 => isUnit_iff_ne_zero.mpr (M.leadingCoeff_ne_zero_iff.mpr hg0)
  rw [M.isGroebnerBasis_iff_forall_exists_degree_le_degree hunit]
  refine ⟨Ideal.subset_span, fun p hpI hp0 => ?_⟩
  refine forall_support_of_mem_ideal_span
    (P := fun α => ∃ g ∈ remarkPowerGenerators T t, g ≠ 0 ∧ M.degree g ≤ α)
    (fun _ _ ⟨g, hgG, hg0, hgle⟩ hαβ => ⟨g, hgG, hg0, hgle.trans hαβ⟩)
    (fun g hg α hα => ?_) hpI (M.degree p) (M.degree_mem_support hp0)
  rcases hg with ⟨i, hiT, rfl⟩
  have hα_eq : α = Finsupp.single i t :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hα)
  subst hα_eq
  exact ⟨MvPolynomial.monomial (Finsupp.single i t) 1, ⟨i, hiT, rfl⟩, by simp,
    (degree_monomial_one M _).le⟩

theorem isIndependentVarSet_remarkPowerIdeal_iff {n : ℕ} (M : MonomialOrder (Fin n))
    (T : Finset (Fin n)) {t : ℕ} (ht : 1 ≤ t) (S : Finset (Fin n)) :
    IsIndependentVarSet M (remarkPowerIdeal T t) S ↔ Disjoint S T := by
  rw [isIndependentVarSet_iff_groebner (isGroebnerBasis_remarkPowerGenerators M T t),
    Finset.disjoint_left]
  refine ⟨fun h i hiS hiT => h _ ⟨i, hiT, rfl⟩ (by simp) fun j hj => ?_, ?_⟩
  · rw [degree_monomial_one] at hj
    exact (Finset.mem_singleton.mp (Finsupp.support_single_subset hj)) ▸ hiS
  · rintro hdisj _ ⟨i, hiT, rfl⟩ _ hsupp
    have hi_supp : i ∈ (M.degree (MvPolynomial.monomial (Finsupp.single i t) (1 : ℝ))).support := by
      rw [degree_monomial_one, Finsupp.mem_support_iff, Finsupp.single_eq_same]; omega
    exact hdisj (hsupp hi_supp) hiT

/-- For any $T \subseteq \mathrm{Fin}\ n$ and $t \ge 1$, the monomial ideal
$\langle x_i^t : i \in T \rangle$ has Hilbert dimension $n - |T|$ independent of $t$
(`main.tex` lines 303–304). -/
theorem hilbertDimension_remarkPowerIdeal {n : ℕ} (M : MonomialOrder (Fin n))
    (T : Finset (Fin n)) {t : ℕ} (ht : 1 ≤ t) :
    hilbertDimension M (remarkPowerIdeal T t) = n - T.card := by
  apply le_antisymm
  · refine hilbertDimension_le_of_forall fun S hS => ?_
    have hdisj : Disjoint S T := (isIndependentVarSet_remarkPowerIdeal_iff M T ht S).mp hS
    have hcard := Finset.card_union_of_disjoint hdisj
    have hle : (S ∪ T).card ≤ n :=
      (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp)
    omega
  · have hcompl : IsIndependentVarSet M (remarkPowerIdeal T t) (Finset.univ \ T) := by
      rw [isIndependentVarSet_remarkPowerIdeal_iff M T ht]; exact Finset.sdiff_disjoint
    have hle := card_le_hilbertDimension_of_isIndependentVarSet hcompl
    rwa [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin] at hle

/-- In particular, for any $d \le n$ and $t \ge 1$, `remarkPowerIdeal (lastVars n d) t` has
Hilbert dimension $d$ (`main.tex` line 303). -/
theorem hilbertDimension_remarkPowerIdeal_lastVars {n d t : ℕ} (M : MonomialOrder (Fin n))
    (hd : d ≤ n) (ht : 1 ≤ t) :
    hilbertDimension M (remarkPowerIdeal (lastVars n d) t) = d := by
  rw [hilbertDimension_remarkPowerIdeal M (lastVars n d) ht, card_lastVars hd]; omega

/-- The singleton `{remarkPrincipalGenerator T t}` is a Gröbner basis of the principal monomial
ideal $\langle \prod_{i \in T} x_i^t \rangle$ (`main.tex` lines 303–304). -/
theorem isGroebnerBasis_remarkPrincipalGenerator {n : ℕ} (M : MonomialOrder (Fin n))
    (T : Finset (Fin n)) (t : ℕ) :
    M.IsGroebnerBasis {remarkPrincipalGenerator T t} (remarkPrincipalIdeal T t) := by
  have hunit : ∀ g ∈ ({remarkPrincipalGenerator T t} : Set (MvPolynomial (Fin n) ℝ)),
      g ≠ 0 → IsUnit (M.leadingCoeff g) :=
    fun g _ hg0 => isUnit_iff_ne_zero.mpr (M.leadingCoeff_ne_zero_iff.mpr hg0)
  rw [M.isGroebnerBasis_iff_forall_exists_degree_le_degree hunit]
  refine ⟨Ideal.subset_span, fun p hpI hp0 => ?_⟩
  refine forall_support_of_mem_ideal_span
    (P := fun α => ∃ g ∈ ({remarkPrincipalGenerator T t} : Set (MvPolynomial (Fin n) ℝ)),
      g ≠ 0 ∧ M.degree g ≤ α)
    (fun _ _ ⟨g, hgG, hg0, hgle⟩ hαβ => ⟨g, hgG, hg0, hgle.trans hαβ⟩)
    (fun g hg α hα => ?_) hpI (M.degree p) (M.degree_mem_support hp0)
  rcases Set.mem_singleton_iff.mp hg with rfl
  have hα_eq : α = remarkExponent T t :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hα)
  subst hα_eq
  refine ⟨remarkPrincipalGenerator T t, Set.mem_singleton _, ?_, ?_⟩
  · simp [remarkPrincipalGenerator]
  · rw [remarkPrincipalGenerator, degree_monomial_one]

/-- A subset of variables $S \subseteq \mathrm{Fin}\ n$ is independent for the principal monomial
ideal $\langle \prod_{i \in T} x_i^t \rangle$ ($t \ge 1$) if and only if $T \not\subseteq S$
(`main.tex` lines 303–304). -/
theorem isIndependentVarSet_remarkPrincipalIdeal_iff {n : ℕ} (M : MonomialOrder (Fin n))
    (T : Finset (Fin n)) {t : ℕ} (ht : 1 ≤ t) (S : Finset (Fin n)) :
    IsIndependentVarSet M (remarkPrincipalIdeal T t) S ↔ ¬T ⊆ S := by
  rw [isIndependentVarSet_iff_groebner (isGroebnerBasis_remarkPrincipalGenerator M T t)]
  have hsupp : (M.degree (remarkPrincipalGenerator T t)).support = T := by
    rw [remarkPrincipalGenerator, degree_monomial_one]
    ext i
    rw [Finsupp.mem_support_iff, remarkExponent_apply]
    split_ifs with hi
    · exact ⟨fun _ => hi, fun _ => by omega⟩
    · simp [hi]
  have hne : remarkPrincipalGenerator T t ≠ 0 := by simp [remarkPrincipalGenerator]
  constructor
  · intro h
    simpa [hsupp] using h (remarkPrincipalGenerator T t) (Set.mem_singleton _) hne
  · intro hnot g hg _
    rcases Set.mem_singleton_iff.mp hg with rfl
    rwa [hsupp]

/-- For any nonempty $T \subseteq \mathrm{Fin}\ n$ and $t \ge 1$, the principal monomial ideal
$\langle \prod_{i \in T} x_i^t \rangle$ always has Hilbert dimension $n - 1$, regardless of
$|T|$ (`main.tex` lines 303–304). -/
theorem hilbertDimension_remarkPrincipalIdeal {n : ℕ} (M : MonomialOrder (Fin n))
    {T : Finset (Fin n)} (hT : T.Nonempty) {t : ℕ} (ht : 1 ≤ t) :
    hilbertDimension M (remarkPrincipalIdeal T t) = n - 1 := by
  apply le_antisymm
  · refine hilbertDimension_le_of_forall fun S hS => ?_
    have hnot : ¬T ⊆ S := (isIndependentVarSet_remarkPrincipalIdeal_iff M T ht S).mp hS
    rcases Finset.not_subset.mp hnot with ⟨i, _, hiS⟩
    have hsub : S ⊆ Finset.univ.erase i :=
      fun j hj => Finset.mem_erase.mpr ⟨fun hji => hiS (hji ▸ hj), Finset.mem_univ j⟩
    calc
      S.card ≤ (Finset.univ.erase i).card := Finset.card_le_card hsub
      _ = n - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  · rcases hT with ⟨i₀, hi₀⟩
    have hind : IsIndependentVarSet M (remarkPrincipalIdeal T t) (Finset.univ.erase i₀) := by
      rw [isIndependentVarSet_remarkPrincipalIdeal_iff M T ht]
      intro hsub
      exact (Finset.mem_erase.mp (hsub hi₀)).1 rfl
    have hle := card_le_hilbertDimension_of_isIndependentVarSet hind
    simpa [Finset.card_erase_of_mem (Finset.mem_univ i₀)] using hle

/-- Counterexample to the literal principal-ideal claim in the Section 4 concluding remark
(`main.tex` lines 303–304): for $n = 3$ and $d = 1$, the principal ideal
$\langle x_2^t x_3^t \rangle$ has Hilbert dimension $2 \ne 1$ for every $t \ge 1$. -/
theorem erratum_remark_principalIdeal_counterexample (M : MonomialOrder (Fin 3)) {t : ℕ}
    (ht : 1 ≤ t) :
    hilbertDimension M (remarkPrincipalIdeal (lastVars 3 1) t) = 2 ∧
      hilbertDimension M (remarkPrincipalIdeal (lastVars 3 1) t) ≠ 1 := by
  have hne : (lastVars 3 1).Nonempty := ⟨⟨1, by omega⟩, by simp [lastVars]⟩
  have hdim := hilbertDimension_remarkPrincipalIdeal M hne ht
  exact ⟨hdim, by omega⟩

/-- Unbounded growth of independent monomials with $t$ (`main.tex` lines 303–304):
for any nonempty $T \subseteq \mathrm{Fin}\ n$ (e.g. `lastVars n d` with $d < n$) and any
$1 \le t \le k$, there are at least $t$ independent monomials in $F^n_k$ outside the leading
terms of both `remarkPrincipalGenerator T t` and `remarkPowerGenerators T t`. -/
theorem le_card_indExponents_remark {n : ℕ} (M : MonomialOrder (Fin n))
    {T : Finset (Fin n)} (hT : T.Nonempty) {t k : ℕ} (ht : 1 ≤ t) (htk : t ≤ k) :
    t ≤ (indExponents M k {remarkPrincipalGenerator T t}).card ∧
      t ≤ (indExponents M k (remarkPowerGenerators T t)).card := by
  rcases hT with ⟨i₀, hi₀⟩
  let emb : ℕ ↪ (Fin n →₀ ℕ) := ⟨Finsupp.single i₀, Finsupp.single_injective i₀⟩
  have hsub_pow : (Finset.range t).map emb ⊆ indExponents M k (remarkPowerGenerators T t) := by
    intro α hα
    rcases Finset.mem_map.mp hα with ⟨m, hm, rfl⟩
    rw [Finset.mem_range] at hm
    rw [mem_indExponents, mem_monomialExponents]
    refine ⟨by change (Finsupp.single i₀ m).degree < k; rw [Finsupp.degree_single]; omega, ?_⟩
    rintro _ ⟨i, _, rfl⟩ _ hle
    rw [degree_monomial_one] at hle
    have hi : (Finsupp.single i t) i ≤ (Finsupp.single i₀ m) i := hle i
    simp only [Finsupp.single_apply] at hi
    split_ifs at hi <;> omega
  have hsub_princ : indExponents M k (remarkPowerGenerators T t) ⊆
      indExponents M k {remarkPrincipalGenerator T t} := by
    intro α hα; rw [mem_indExponents] at hα ⊢
    refine ⟨hα.1, ?_⟩
    rintro _ ⟨rfl⟩ _ hle
    rw [remarkPrincipalGenerator, degree_monomial_one] at hle
    refine hα.2 (MvPolynomial.monomial (Finsupp.single i₀ t) 1) ⟨i₀, hi₀, rfl⟩ (by simp) ?_
    rw [degree_monomial_one]; intro j
    have hj := hle j
    simp only [remarkExponent_apply, Finsupp.single_apply] at hj ⊢
    split_ifs with hji₀
    · subst hji₀; simpa [hi₀] using hj
    · exact Nat.zero_le _
  have hcard_pow : t ≤ (indExponents M k (remarkPowerGenerators T t)).card := by
    calc
      t = ((Finset.range t).map emb).card := by simp
      _ ≤ (indExponents M k (remarkPowerGenerators T t)).card := Finset.card_le_card hsub_pow
  exact ⟨hcard_pow.trans (Finset.card_le_card hsub_princ), hcard_pow⟩

private theorem card_indExponents_remarkPower_ge {n d r t k : ℕ} (M : MonomialOrder (Fin n))
    (hd : d < n) (hk : d * r + (n - d) * t ≤ k) :
    t ^ (n - d) * r ^ d ≤ (indExponents M k (remarkPowerGenerators (lastVars n d) t)).card := by
  let T : Finset (Fin n) := lastVars n d
  let box : Finset (Fin n → ℕ) :=
    Fintype.piFinset fun i : Fin n => Finset.range (if i ∈ T then t else r)
  have hTcard : T.card = n - d := card_lastVars hd.le
  have hTcompl : (Finset.univ \ T).card = d := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hTcard]
    omega
  have hbox_card : box.card = t ^ (n - d) * r ^ d := by
    rw [Fintype.card_piFinset]
    simp_rw [Finset.card_range]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have hfilt1 : (Finset.univ.filter fun i : Fin n => i ∈ T) = T := by
      ext i; simp
    have hfilt2 : (Finset.univ.filter fun i : Fin n => i ∉ T) = Finset.univ \ T := by
      ext i; simp
    rw [hfilt1, hfilt2, hTcard, hTcompl]
  have hsub : box.map Finsupp.equivFunOnFinite.symm.toEmbedding ⊆
      indExponents M k (remarkPowerGenerators T t) := by
    intro α hα
    rcases Finset.mem_map.mp hα with ⟨f, hf, rfl⟩
    rw [Fintype.mem_piFinset] at hf
    rw [mem_indExponents, mem_monomialExponents]
    refine ⟨?_, ?_⟩
    · have hsum_lt :
          (∑ i : Fin n, f i) < ∑ i : Fin n, (if i ∈ T then t else r) := by
        refine Finset.sum_lt_sum (fun i _ => le_of_lt (Finset.mem_range.mp (hf i))) ?_
        exact ⟨⟨d, hd⟩, Finset.mem_univ _, Finset.mem_range.mp (hf ⟨d, hd⟩)⟩
      have hsum_rhs : ∑ i : Fin n, (if i ∈ T then t else r) = (n - d) * t + d * r := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
        have hfilt1 : (Finset.univ.filter fun i : Fin n => i ∈ T) = T := by
          ext i; simp
        have hfilt2 : (Finset.univ.filter fun i : Fin n => i ∉ T) = Finset.univ \ T := by
          ext i; simp
        rw [hfilt1, hfilt2, hTcard, hTcompl]
      have hdeg : (Finsupp.equivFunOnFinite.symm.toEmbedding f).degree = ∑ i : Fin n, f i := by
        rw [Finsupp.degree_eq_sum]
        rfl
      omega
    · rintro _ ⟨i, hiT, rfl⟩ _ hle
      rw [degree_monomial_one] at hle
      have hi : t ≤ f i := by
        have h := hle i
        simpa [Finsupp.single_eq_same] using h
      have hfi : f i < t := by
        have h := Finset.mem_range.mp (hf i)
        simpa [hiT] using h
      omega
  calc
    t ^ (n - d) * r ^ d = (box.map Finsupp.equivFunOnFinite.symm.toEmbedding).card := by
      rw [Finset.card_map, hbox_card]
    _ ≤ (indExponents M k (remarkPowerGenerators T t)).card := Finset.card_le_card hsub

/-- Repaired Section 4 concluding remark (`main.tex` lines 303–304): for fixed Hilbert dimension
$d < n$ and any prescribed constant $C \in \mathbb{R}$, choosing $t \ge 1$ large enough yields a
monomial ideal `remarkPowerIdeal (lastVars n d) t` of Hilbert dimension $d$ whose independent
monomial count eventually exceeds $C k^d$. -/
theorem remark_unbounded_leading_coeff {n d : ℕ} (M : MonomialOrder (Fin n)) (hd : d < n)
    (C : ℝ) :
    ∃ t ≥ 1,
      hilbertDimension M (remarkPowerIdeal (lastVars n d) t) = d ∧
      ∃ k₀ : ℕ, ∀ k ≥ k₀,
        C * (k : ℝ) ^ d <
          ((indExponents M k (remarkPowerGenerators (lastVars n d) t)).card : ℝ) := by
  let Mconst : ℕ := (2 * (d + 1)) ^ d
  rcases exists_nat_gt (max 1 (max C 0 * (Mconst : ℝ))) with ⟨t, ht⟩
  have ht1 : 1 ≤ t := by
    have h1 : (1 : ℝ) < (t : ℝ) := lt_of_le_of_lt (le_max_left _ _) ht
    exact_mod_cast h1.le
  have hCt : max C 0 * (Mconst : ℝ) < (t : ℝ) ^ (n - d) := by
    have h1 : max C 0 * (Mconst : ℝ) < (t : ℝ) := lt_of_le_of_lt (le_max_right _ _) ht
    have hpow : (t : ℝ) ≤ (t : ℝ) ^ (n - d) :=
      le_self_pow₀ (by exact_mod_cast ht1) (by omega)
    exact lt_of_lt_of_le h1 hpow
  refine ⟨t, ht1, hilbertDimension_remarkPowerIdeal_lastVars M hd.le ht1,
    2 * ((n - d) * t) + 2 * (d + 1), fun k hk => ?_⟩
  let r : ℕ := (k - (n - d) * t) / (d + 1)
  have hr1 : 1 ≤ r := by
    dsimp [r]
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos d)]
    omega
  have hsum_le : d * r + (n - d) * t ≤ k := by
    have hmul : (d + 1) * r ≤ k - (n - d) * t := Nat.mul_div_le (k - (n - d) * t) (d + 1)
    have hdr : d * r ≤ (d + 1) * r := Nat.mul_le_mul_right r (Nat.le_succ d)
    omega
  have hk_le : k ≤ 2 * (d + 1) * r := by
    have hrem : k - (n - d) * t < (d + 1) * r + (d + 1) := by
      have h : k - (n - d) * t < r * (d + 1) + (d + 1) :=
        Nat.lt_div_mul_add (a := k - (n - d) * t) (b := d + 1) (Nat.succ_pos d)
      have hcomm : r * (d + 1) = (d + 1) * r := Nat.mul_comm r (d + 1)
      linarith
    have hmul2 : 2 * ((d + 1) * r) = 2 * (d + 1) * r := (Nat.mul_assoc 2 (d + 1) r).symm
    omega
  have hkd_le : (k : ℝ) ^ d ≤ (Mconst : ℝ) * (r : ℝ) ^ d := by
    have hk_le' : (k : ℝ) ≤ ((2 * (d + 1) : ℕ) : ℝ) * (r : ℝ) := by
      exact_mod_cast hk_le
    calc
      (k : ℝ) ^ d ≤ (((2 * (d + 1) : ℕ) : ℝ) * (r : ℝ)) ^ d :=
        pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le' d
      _ = ((2 * (d + 1) : ℕ) : ℝ) ^ d * (r : ℝ) ^ d := mul_pow _ _ d
      _ = (Mconst : ℝ) * (r : ℝ) ^ d := by simp [Mconst]
  have hcard :
      ((t ^ (n - d) * r ^ d : ℕ) : ℝ) ≤
        ((indExponents M k (remarkPowerGenerators (lastVars n d) t)).card : ℝ) :=
    Nat.cast_le.mpr (card_indExponents_remarkPower_ge M hd hsum_le)
  have hrd_pos : 0 < (r : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (by omega)) d
  calc
    C * (k : ℝ) ^ d ≤ max C 0 * (k : ℝ) ^ d :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
    _ ≤ max C 0 * ((Mconst : ℝ) * (r : ℝ) ^ d) :=
      mul_le_mul_of_nonneg_left hkd_le (le_max_right C 0)
    _ = (max C 0 * (Mconst : ℝ)) * (r : ℝ) ^ d := (mul_assoc _ _ _).symm
    _ < (t : ℝ) ^ (n - d) * (r : ℝ) ^ d := mul_lt_mul_of_pos_right hCt hrd_pos
    _ = ((t ^ (n - d) * r ^ d : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ((indExponents M k (remarkPowerGenerators (lastVars n d) t)).card : ℝ) := hcard

/-! ## Concrete Non-Vacuity Witness for Theorem 2 and Proposition 1 -/

/-- The zero ideal $\bot \subseteq \mathbb{R}[x_1, \dots, x_n]$ has Hilbert dimension $n$ for
every monomial order $M$. -/
theorem hilbertDimension_bot {n : ℕ} (M : MonomialOrder (Fin n)) :
    hilbertDimension M (⊥ : Ideal (MvPolynomial (Fin n) ℝ)) = n := by
  apply le_antisymm
  · refine hilbertDimension_le_of_forall fun S _ => ?_
    exact (Finset.card_le_card (Finset.subset_univ S)).trans_eq (by simp)
  · have huniv : IsIndependentVarSet M (⊥ : Ideal (MvPolynomial (Fin n) ℝ)) Finset.univ := by
      rw [isIndependentVarSet_iff_groebner (MonomialOrder.isReducedGroebnerBasis_empty M).1]
      simp
    simpa using card_le_hilbertDimension_of_isIndependentVarSet huniv

private theorem finite_zeroLocus_singleton_one {p : MvPolynomial (Fin 1) ℝ} (hp : p ≠ 0) :
    {x : Fin 1 → ℝ | MvPolynomial.eval x p = 0}.Finite := by
  let φ : MvPolynomial (Fin 1) ℝ →ₐ[ℝ] Polynomial ℝ :=
    MvPolynomial.aeval fun _ : Fin 1 => (Polynomial.X : Polynomial ℝ)
  let ψ : Polynomial ℝ →ₐ[ℝ] MvPolynomial (Fin 1) ℝ :=
    Polynomial.aeval (MvPolynomial.X (0 : Fin 1))
  have hleft : ∀ q : MvPolynomial (Fin 1) ℝ, ψ (φ q) = q := fun q => by
    induction q using MvPolynomial.induction_on with
    | C a => simp [φ, ψ]
    | add a b ha hb => simp [map_add, ha, hb]
    | mul_X a i ha =>
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      simp [φ, ψ, ha]
  have hφp : φ p ≠ 0 := fun h0 => hp (by rw [← hleft p, h0, map_zero])
  have heval : ∀ (q : MvPolynomial (Fin 1) ℝ) (x : Fin 1 → ℝ),
      Polynomial.eval (x 0) (φ q) = MvPolynomial.eval x q := fun q x => by
    induction q using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add a b ha hb => simp [map_add, ha, hb]
    | mul_X a i ha =>
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      simp [φ, ha]
  have hpre : {x : Fin 1 → ℝ | MvPolynomial.eval x p = 0} =
      (fun x : Fin 1 → ℝ => x 0) ⁻¹' {t : ℝ | (φ p).IsRoot t} := by
    ext x
    simp [Polynomial.IsRoot, heval p x]
  have hinj : Function.Injective (fun x : Fin 1 → ℝ => x 0) := fun x y hxy => by
    ext i
    rw [Subsingleton.elim i 0]
    exact hxy
  rw [hpre]
  exact (Polynomial.finite_setOfPred_isRoot hφp).preimage hinj.injOn

/-- Non-vacuity witness for the vanishing ideal on the unit dyadic cube
$Q = [0, 1) = \mathrm{dyadicCube}\ 0\ 0 \in \mathrm{standardDyadicGrid}\ 1$ under Lebesgue
measure: $I_Q = \bot$. -/
theorem vanishingIdeal_volume_unitCube_one :
    vanishingIdeal (volume : Measure (Fin 1 → ℝ)) (TauCeti.dyadicCube (0 : ℤ) (0 : Fin 1 → ℤ)) =
      ⊥ := by
  ext p
  simp only [Ideal.mem_bot]
  constructor
  · intro hp
    by_contra hp0
    have hzero_vol : volume {x : Fin 1 → ℝ | MvPolynomial.eval x p = 0} = 0 :=
      (finite_zeroLocus_singleton_one hp0).measure_zero volume
    have hae : ∀ᵐ x ∂(volume : Measure (Fin 1 → ℝ)),
        x ∈ TauCeti.dyadicCube (0 : ℤ) (0 : Fin 1 → ℤ) → MvPolynomial.eval x p = 0 :=
      (mem_vanishingIdeal_iff_ae_eq_zero volume _ p).mp hp
    have hnull : volume {x : Fin 1 → ℝ |
        x ∈ TauCeti.dyadicCube (0 : ℤ) (0 : Fin 1 → ℤ) ∧ MvPolynomial.eval x p ≠ 0} = 0 := by
      rw [ae_iff] at hae
      simpa [not_imp] using hae
    have hsub : TauCeti.dyadicCube (0 : ℤ) (0 : Fin 1 → ℤ) ⊆
        {x : Fin 1 → ℝ | MvPolynomial.eval x p = 0} ∪
          {x : Fin 1 → ℝ |
            x ∈ TauCeti.dyadicCube (0 : ℤ) (0 : Fin 1 → ℤ) ∧ MvPolynomial.eval x p ≠ 0} := by
      intro x hx
      by_cases hpx : MvPolynomial.eval x p = 0
      · exact Or.inl hpx
      · exact Or.inr ⟨hx, hpx⟩
    have hQ0 : volume (TauCeti.dyadicCube (0 : ℤ) (0 : Fin 1 → ℤ)) = 0 := by
      have hle : volume (TauCeti.dyadicCube (0 : ℤ) (0 : Fin 1 → ℤ)) ≤
          volume {x : Fin 1 → ℝ | MvPolynomial.eval x p = 0} +
            volume {x : Fin 1 → ℝ |
              x ∈ TauCeti.dyadicCube (0 : ℤ) (0 : Fin 1 → ℤ) ∧ MvPolynomial.eval x p ≠ 0} :=
        (measure_mono hsub).trans (measure_union_le _ _)
      rw [hzero_vol, hnull, add_zero] at hle
      exact nonpos_iff_eq_zero.mp hle
    have hQ1 : volume (TauCeti.dyadicCube (0 : ℤ) (0 : Fin 1 → ℤ)) = 1 := by
      rw [dyadicCube_eq_cube, volume_cube _ (by positivity)]
      simp
    exact one_ne_zero (hQ1.symm.trans hQ0)
  · rintro rfl
    exact (vanishingIdeal _ _).zero_mem

/-- Non-vacuity witness for Proposition 1: under Lebesgue measure on $\mathbb{R}^1$ and the unit
dyadic cube $Q = [0, 1)$, the vanishing ideal $I_Q$ has Hilbert dimension $1$ with respect to
`MonomialOrder.degLex`. -/
theorem hilbertDimension_volume_unitCube_one :
    hilbertDimension (MonomialOrder.degLex (σ := Fin 1))
      (vanishingIdeal (volume : Measure (Fin 1 → ℝ))
        (TauCeti.dyadicCube (0 : ℤ) (0 : Fin 1 → ℤ))) = 1 := by
  rw [vanishingIdeal_volume_unitCube_one, hilbertDimension_bot]

/-- Non-vacuity witness for Theorem 2 and Proposition 1: under Lebesgue measure on $\mathbb{R}^1$
and the unit dyadic cube $Q = [0, 1) \in \mathrm{standardDyadicGrid}\ 1$, the polynomial component
space $P_{Q, F^1_k}(\mathrm{volume})$ has exact dimension $k$ for every $k \in \mathbb{N}$. -/
theorem finrank_componentSpace_volume_unitCube_one (k : ℕ) :
    Module.finrank ℝ
      (componentSpace (volume : Measure (Fin 1 → ℝ))
        (TauCeti.dyadicCube (0 : ℤ) (0 : Fin 1 → ℤ)) (monomialFunctions 1 k)) = k := by
  have hQcube : IsCube (TauCeti.dyadicCube (0 : ℤ) (0 : Fin 1 → ℤ)) := by
    rw [dyadicCube_eq_cube]
    exact isCube_cube _ (by positivity)
  have hG : (MonomialOrder.degLex (σ := Fin 1)).IsGroebnerBasis ∅
      (vanishingIdeal (volume : Measure (Fin 1 → ℝ))
        (TauCeti.dyadicCube (0 : ℤ) (0 : Fin 1 → ℤ))) := by
    rw [vanishingIdeal_volume_unitCube_one]
    exact (MonomialOrder.isReducedGroebnerBasis_empty _).isGroebnerBasis
  let b := Module.Basis.mk
    (classification_theorem_linearIndependent_of_isGroebnerBasis volume hQcube k hG)
    (classification_theorem_span_of_isGroebnerBasis volume hQcube k
      (isGradedMonomialOrder_degLex 1) hG)
  rw [Module.finrank_eq_card_basis b, Fintype.card_coe]
  have hind : indExponents (MonomialOrder.degLex (σ := Fin 1)) k ∅ = monomialExponents 1 k := by
    ext α
    simp [mem_indExponents]
  rw [hind, card_monomialExponents]
  cases k with
  | zero => rfl
  | succ k => simp

end Papers.arxiv_2503_21046
