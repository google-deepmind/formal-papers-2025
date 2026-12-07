module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvaro Otero Sanchez, "On key exchange
   protocol based on Two-side multiplication action", arXiv:2504.15880 (v2),
   https://arxiv.org/abs/2504.15880v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15880.DigitalSemiring

/-!
# Digital Circulant Key Exchange Protocol, Maximal Solutions, and Cryptanalysis

This module formalizes the protocol, maximal linear-system solver, and cryptanalysis of Section 2.1
(`\subsection{Digital semiring}`) of Alvaro Otero Sanchez, *On key exchange protocol based on
Two-side multiplication action* (`arXiv:2504.15880v2`):

1. **Digital circulant key exchange protocol, MAP, and quadratic/linear reduction**
   (`digitalKeyExchange_agreement`, `IsMAPSolution`, `MatrixActionProblem`,
   `circulant_twoSidedPublicKey_eq_quadratic_sum`, `map_iff_quadratic_system`): Protocol 2.5,
   Problem 2.6 (MAP), Proposition 2.7, and Equation (8).
2. **Maximal solutions over additively idempotent semirings and key recovery over $W$**
   (`componentUpperSet`, `IsMaximalLinearSolution`, `isMaximalLinearSolution_iff_natLE`,
   `isMaximalLinearSolution_digits_iff_le`, `isMaximalLinearSolution_of_componentMax`,
   `isMaximalLinearSolution_of_addIdempSemiring`, `digitsCoordBound`, `digitsComponentMax`,
   `mem_componentUpperSet_iff_le_digitsComponentMax`,
   `digitsComponentMax_isMaximalLinearSolution`, `errata_digitSum_tie_not_upper_bound`,
   `errata_unfiltered_min_not_solution`, `digitalAttackCoeff`, `digital_attack_key_recovery`,
   `exists_nontrivial_digital_attack`): Definition 2.8 and its order equivalence ($Z \leq \hat{X}$),
   Theorem 2.10, the explicit closed-form maximum of $T_i$ in
   $W$, counterexamples documenting the tie-case slip on line 267 and the multi-entry filtering
   discrepancy on lines 269-273, the complete polynomial-time shared-key recovery theorem for
   Protocol 2.5, and a non-degenerate $2 \times 2$ non-vacuity witness over $W$.

## Main declarations

- `Papers.arxiv_2504_15880.digitalKeyExchange_agreement`,
  `Papers.arxiv_2504_15880.IsMAPSolution`,
  `Papers.arxiv_2504_15880.MatrixActionProblem`,
  `Papers.arxiv_2504_15880.map_iff_quadratic_system`
- `Papers.arxiv_2504_15880.componentUpperSet`,
  `Papers.arxiv_2504_15880.IsMaximalLinearSolution`,
  `Papers.arxiv_2504_15880.isMaximalLinearSolution_iff_natLE`,
  `Papers.arxiv_2504_15880.isMaximalLinearSolution_digits_iff_le`,
  `Papers.arxiv_2504_15880.isMaximalLinearSolution_of_componentMax`,
  `Papers.arxiv_2504_15880.isMaximalLinearSolution_of_addIdempSemiring`,
  `Papers.arxiv_2504_15880.digitsComponentMax`,
  `Papers.arxiv_2504_15880.digitsComponentMax_isMaximalLinearSolution`,
  `Papers.arxiv_2504_15880.errata_digitSum_tie_not_upper_bound`,
  `Papers.arxiv_2504_15880.errata_unfiltered_min_not_solution`,
  `Papers.arxiv_2504_15880.digital_attack_key_recovery`,
  `Papers.arxiv_2504_15880.exists_nontrivial_digital_attack`

## Source correspondence

- `Arkiv.tex`, Section 2.1 (`\subsection{Digital semiring}`):
  - Protocol 2.5 (lines 200-211): `digitalKeyExchange_agreement`.
  - Problem 2.6 & Proposition 2.7 & Equation (8) (lines 214-225, 240-246): `IsMAPSolution`,
    `MatrixActionProblem`, `circulant_twoSidedPublicKey_eq_quadratic_sum`,
    `map_iff_quadratic_system`.
  - Definition 2.8 (lines 228-236): `IsMaximalLinearSolution`,
    `isMaximalLinearSolution_iff_natLE`, `isMaximalLinearSolution_digits_iff_le`.
  - Theorem 2.10 (`\label{SolucionSistemaGeneral}`, lines 258-266):
    `isMaximalLinearSolution_of_componentMax`, `isMaximalLinearSolution_of_addIdempSemiring`.
  - Explicit $\max T_i$ formula & key recovery (lines 267-276): `digitsCoordBound`,
    `digitsComponentMax`, `mem_componentUpperSet_iff_le_digitsComponentMax`,
    `digitsComponentMax_isMaximalLinearSolution`, `errata_digitSum_tie_not_upper_bound`,
    `errata_unfiltered_min_not_solution`, `digital_attack_key_recovery`,
    `exists_nontrivial_digital_attack`.

## Formalization notes

1. In `Arkiv.tex` (v1, line 267), the prose states that if
   $\delta(a) \leq \delta(y)$, then $x \otimes a \leq_W y$ for all $x \in W$. In the tie case
   $\delta(a) = \delta(y)$ with $y <_N a$, the tie-breaking rule of $\leq_W$ gives $y <_W a$, so
   taking $x = \infty$ yields $x \otimes a = a \not\leq_W y$
   (`errata_digitSum_tie_not_upper_bound` with $a = 10$, $y = 1$, $x = \infty$). The exact
   necessary and sufficient condition for $\forall x \in W,\, x \otimes a \leq_W y$ is
   $a \leq_W y$ (captured by `DigitsSemiring.mul_le_iff` and `digitsCoordBound`).
2. In `Arkiv.tex` (v1, lines 269-273), the displayed formula for
   $\max T_i$ in a multi-entry system $X H = Y$ over the digits semiring $W$ writes $\min_W Y$
   (the minimum over all entries of $Y$) in the case $H_i \not\leq_W Y$, whereas coordinates with
   $h_{ij} \leq_W y_j$ impose no upper bound on $x$. Filtering to active coordinates
   $\{k : Y_k <_W H_{i,k}\}$ yields the exact maximum `digitsComponentMax H_i Y`
   (`digitsComponentMax_isMaximalLinearSolution`), whereas the unfiltered minimum over all entries
   of $Y$ can fail to be a solution when $Y$ has at least two coordinates
   (`errata_unfiltered_min_not_solution`).
   See `Papers/arxiv_2504_15880/README.md` (Formalization Notes).
-/

@[expose] public section

namespace Papers.arxiv_2504_15880

/-! ### 1. Digital Circulant Key Exchange Protocol, MAP, and Quadratic/Linear Systems -/

section DigitalProtocol

variable {n : ℕ}

/-- **Protocol 2.5 key agreement over the digits semiring**: if Alice chooses
$A_1, A_2 \in \mathrm{Circ}_n(W)$ and publishes $pk_1 = A_1 \otimes M \otimes A_2$, and Bob chooses
$B_1, B_2 \in \mathrm{Circ}_n(W)$ and publishes $pk_2 = B_1 \otimes M \otimes B_2$, then
$A_1 \otimes pk_2 \otimes A_2 = B_1 \otimes pk_1 \otimes B_2$. -/
theorem digitalKeyExchange_agreement (M : Matrix (Fin n) (Fin n) DigitsSemiring)
    {A₁ A₂ B₁ B₂ : Matrix (Fin n) (Fin n) DigitsSemiring}
    (hA₁ : A₁ ∈ circulantSubsemiring n DigitsSemiring)
    (hA₂ : A₂ ∈ circulantSubsemiring n DigitsSemiring)
    (hB₁ : B₁ ∈ circulantSubsemiring n DigitsSemiring)
    (hB₂ : B₂ ∈ circulantSubsemiring n DigitsSemiring) :
    aliceSharedKey A₁ A₂ (twoSidedPublicKey M B₁ B₂) =
      bobSharedKey B₁ B₂ (twoSidedPublicKey M A₁ A₂) :=
  aliceSharedKey_eq_bobSharedKey isCommutativeSet_circulantSubsemiring
    isCommutativeSet_circulantSubsemiring M hA₁ hB₁ hA₂ hB₂

/-- A pair $(A_1', A_2')$ is a solution to the **Matrix Action Problem (MAP, Problem 2.6)** for
$(M, U)$ over a semiring $R$ if $A_1', A_2' \in \mathrm{Circ}_n(R)$ and
$U = A_1' \otimes M \otimes A_2'$. -/
def IsMAPSolution {R : Type*} [Semiring R] (M U A₁' A₂' : Matrix (Fin n) (Fin n) R) : Prop :=
  IsSAPSolution (circulantSubsemiring n R : Set (Matrix (Fin n) (Fin n) R))
    (circulantSubsemiring n R : Set (Matrix (Fin n) (Fin n) R)) M U A₁' A₂'

/-- Definitional equality for `IsMAPSolution`. -/
theorem isMAPSolution_def {R : Type*} [Semiring R] (M U A₁' A₂' : Matrix (Fin n) (Fin n) R) :
    IsMAPSolution M U A₁' A₂' =
      IsSAPSolution (circulantSubsemiring n R : Set (Matrix (Fin n) (Fin n) R))
        (circulantSubsemiring n R : Set (Matrix (Fin n) (Fin n) R)) M U A₁' A₂' := rfl

/-- The **Matrix Action Problem (MAP, Problem 2.6)** predicate over a semiring $R$. -/
def MatrixActionProblem {R : Type*} [Semiring R] (M U : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ A₁' A₂' : Matrix (Fin n) (Fin n) R, IsMAPSolution M U A₁' A₂'

/-- Definitional equality for `MatrixActionProblem`. -/
theorem matrixActionProblem_def {R : Type*} [Semiring R] (M U : Matrix (Fin n) (Fin n) R) :
    MatrixActionProblem M U = ∃ A₁' A₂' : Matrix (Fin n) (Fin n) R, IsMAPSolution M U A₁' A₂' :=
  rfl

/-- Expansion of $A_1 M A_2$ for circulant matrices $A_1 = \mathrm{Circ}(a)$ and
$A_2 = \mathrm{Circ}(b)$ in the canonical circulant basis $C_i = \mathrm{Circ}(e_i)$:
$\mathrm{Circ}(a) M \mathrm{Circ}(b) = \sum_{i, j} (a_i b_j) \cdot (C_i M C_j)$. -/
theorem circulant_twoSidedPublicKey_eq_quadratic_sum {R : Type*} [CommSemiring R]
    (M : Matrix (Fin n) (Fin n) R) (a b : Fin n → R) :
    twoSidedPublicKey M (Matrix.circulant a) (Matrix.circulant b) =
      ∑ i : Fin n, ∑ j : Fin n,
        (a i * b j) • (circulantBasis n R i * M * circulantBasis n R j) := by
  rw [twoSidedPublicKey_def, circulant_eq_sum_smul_circulantBasis a,
    circulant_eq_sum_smul_circulantBasis b, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, mul_comm (b j) (a i)]

/-- **Reduction of MAP to a quadratic polynomial system (Proposition 2.7)**: a matrix
$U \in \mathrm{Mat}_n(R)$ admits a circulant factorization $U = A_1' M A_2'$ if and only if there
exist coefficient vectors $a, b \in R^n$ satisfying the quadratic polynomial system
$U = \sum_{i, j} (a_i b_j) \cdot (C_i M C_j)$. -/
theorem map_iff_quadratic_system {R : Type*} [CommSemiring R]
    (M U : Matrix (Fin n) (Fin n) R) :
    MatrixActionProblem M U ↔
      ∃ a b : Fin n → R,
        U = ∑ i : Fin n, ∑ j : Fin n,
          (a i * b j) • (circulantBasis n R i * M * circulantBasis n R j) := by
  constructor
  · rintro ⟨_, _, ⟨a, rfl⟩, ⟨b, rfl⟩, hU⟩
    exact ⟨a, b, hU.trans (circulant_twoSidedPublicKey_eq_quadratic_sum M a b)⟩
  · rintro ⟨a, b, hU⟩
    refine ⟨Matrix.circulant a, Matrix.circulant b, ⟨a, rfl⟩, ⟨b, rfl⟩, ?_⟩
    exact hU.trans (circulant_twoSidedPublicKey_eq_quadratic_sum M a b).symm

end DigitalProtocol

/-! ### 2. Maximal Solutions Over Additively Idempotent Semirings and Explicit Formula in $W$ -/

section MaximalSolution

variable {R M ι : Type*}

/-- The $i$-th component upper-bound set $T_i = \{x \in R : x \bullet H_i + Y = Y\}$ for a linear
system $\sum_i x_i \bullet H_i = Y$. -/
def componentUpperSet [Add M] [SMul R M] (H : ι → M) (Y : M) (i : ι) : Set R :=
  {x : R | x • H i + Y = Y}

/-- Definitional equality for `componentUpperSet`. -/
theorem componentUpperSet_def [Add M] [SMul R M] (H : ι → M) (Y : M) (i : ι) :
    componentUpperSet H Y i = {x : R | x • H i + Y = Y} := rfl

/-- Membership characterization for `componentUpperSet`. -/
@[simp, grind =]
theorem mem_componentUpperSet_iff [Add M] [SMul R M] {H : ι → M} {Y : M} {i : ι} {x : R} :
    x ∈ componentUpperSet H Y i ↔ x • H i + Y = Y := Iff.rfl

/-- **Maximal solution of a linear system (Definition 2.8)**: $\hat{X} \in R^\iota$ is the maximal
solution of $\sum_{i \in \iota} X_i \bullet H_i = Y$ if $\hat{X}$ is a solution and for every
solution $Z \in R^\iota$, $Z + \hat{X} = \hat{X}$ (equivalently $Z_i \leq_R \hat{X}_i$ for all
$i$). -/
def IsMaximalLinearSolution [Fintype ι] [Add R] [AddCommMonoid M] [SMul R M]
    (H : ι → M) (Y : M) (Xhat : ι → R) : Prop :=
  (∑ i : ι, Xhat i • H i = Y) ∧
    ∀ Z : ι → R, (∑ i : ι, Z i • H i = Y) → Z + Xhat = Xhat

/-- Definitional equality for `IsMaximalLinearSolution`. -/
theorem isMaximalLinearSolution_def [Fintype ι] [Add R] [AddCommMonoid M] [SMul R M]
    (H : ι → M) (Y : M) (Xhat : ι → R) :
    IsMaximalLinearSolution H Y Xhat =
      ((∑ i : ι, Xhat i • H i = Y) ∧
        ∀ Z : ι → R, (∑ i : ι, Z i • H i = Y) → Z + Xhat = Xhat) := rfl

/-- **Order characterization of maximal solutions (Definition 2.8)**: over any additively
idempotent semiring $R$, the maximality condition $Z + \hat{X} = \hat{X}$ is equivalent to
$Z_i \leq_R \hat{X}_i$ (`AddIdempSemiring.natLE`) for every coordinate $i \in \iota$. -/
theorem isMaximalLinearSolution_iff_natLE [Fintype ι] [AddIdempSemiring R] [AddCommMonoid M]
    [SMul R M] (H : ι → M) (Y : M) (Xhat : ι → R) :
    IsMaximalLinearSolution H Y Xhat ↔
      (∑ i : ι, Xhat i • H i = Y) ∧
        ∀ Z : ι → R, (∑ i : ι, Z i • H i = Y) →
          ∀ i : ι, AddIdempSemiring.natLE (Z i) (Xhat i) := by
  rw [isMaximalLinearSolution_def]
  refine and_congr_right fun _ ↦ forall_congr' fun Z ↦ imp_congr_right fun _ ↦ ?_
  rw [funext_iff]
  exact forall_congr' fun i ↦ (AddIdempSemiring.natLE_iff).symm

/-- **Order characterization of maximal solutions over the digits semiring $W$ (Definition 2.8)**:
$\hat{X}$ is the maximal solution of $\sum_i X_i \bullet H_i = Y$ if and only if $\hat{X}$ solves
the system and every solution $Z$ satisfies $Z \leq \hat{X}$ in the product order induced by
$\leq_W$. -/
theorem isMaximalLinearSolution_digits_iff_le [Fintype ι] [AddCommMonoid M]
    [SMul DigitsSemiring M] (H : ι → M) (Y : M) (Xhat : ι → DigitsSemiring) :
    IsMaximalLinearSolution H Y Xhat ↔
      (∑ i : ι, Xhat i • H i = Y) ∧
        ∀ Z : ι → DigitsSemiring, (∑ i : ι, Z i • H i = Y) → Z ≤ Xhat := by
  rw [isMaximalLinearSolution_iff_natLE]
  refine and_congr_right fun _ ↦ forall_congr' fun Z ↦ imp_congr_right fun _ ↦ ?_
  simp only [Pi.le_def, DigitsSemiring.natLE_iff_le]

private lemma subterm_add_sum_eq_sum [AddCommMonoid M] (hidempM : ∀ m : M, m + m = m)
    {s : Finset ι} (f : ι → M) {i : ι} (hi : i ∈ s) :
    f i + ∑ j ∈ s, f j = ∑ j ∈ s, f j := by
  classical
  rw [← Finset.add_sum_erase s f hi, ← add_assoc, hidempM (f i)]

private lemma sum_add_eq_right_of_forall [AddCommMonoid M]
    {s : Finset ι} {f : ι → M} {Y : M} (h : ∀ i ∈ s, f i + Y = Y) :
    (∑ i ∈ s, f i) + Y = Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, add_assoc, ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi)),
      h a (Finset.mem_insert_self a s)]

/-- **Characterization of the maximal solution (Theorem 2.10)**:
let $R$ be an additively idempotent semiring acting on an additively idempotent module $M$, and let
$T_i = \{x \in R : x \bullet H_i + Y = Y\}$. If each $T_i$ has a maximum $C_i \in T_i$ with respect
to the induced order on $R$ ($x + C_i = C_i$ for all $x \in T_i$), and the linear system
$\sum_i X_i \bullet H_i = Y$ has a solution, then $C = (C_i)_{i \in \iota}$ is the maximal solution
of the system. -/
theorem isMaximalLinearSolution_of_componentMax [Fintype ι] [Semiring R] [AddCommMonoid M]
    [Module R M] (hidempM : ∀ m : M, m + m = m) (H : ι → M) (Y : M) (C : ι → R)
    (hC_mem : ∀ i, C i ∈ componentUpperSet H Y i)
    (hC_max : ∀ i x, x ∈ componentUpperSet H Y i → x + C i = C i)
    (hsol : ∃ X : ι → R, ∑ i : ι, X i • H i = Y) :
    IsMaximalLinearSolution H Y C := by
  have hle : ∀ Z : ι → R, (∑ i : ι, Z i • H i = Y) → Z + C = C := by
    intro Z hZ
    funext i
    apply hC_max i (Z i)
    rw [mem_componentUpperSet_iff, ← hZ]
    exact subterm_add_sum_eq_sum hidempM (fun j ↦ Z j • H j) (Finset.mem_univ i)
  refine ⟨?_, hle⟩
  rcases hsol with ⟨X, hX⟩
  have hXC : X + C = C := hle X hX
  have hCY : (∑ i : ι, C i • H i) + Y = Y :=
    sum_add_eq_right_of_forall fun i _ ↦ hC_mem i
  have hYC : Y + ∑ i : ι, C i • H i = ∑ i : ι, C i • H i := by
    calc
      Y + ∑ i : ι, C i • H i
        = (∑ i : ι, X i • H i) + ∑ i : ι, C i • H i := by rw [hX]
      _ = ∑ i : ι, (X i + C i) • H i := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ (add_smul (X i) (C i) (H i)).symm
      _ = ∑ i : ι, C i • H i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi : X i + C i = C i := congrFun hXC i
          rw [hi]
  rw [← hYC, add_comm, hCY]

/-- **Characterization of the maximal solution over an additively idempotent semiring
(Theorem 2.10)**: if $(R, +, \cdot)$ is an additively
idempotent semiring, each $T_i = \{x \in R : x H_i + Y = Y\}$ has maximum $C_i \in T_i$ with
respect to the induced order $\leq_R$ (`AddIdempSemiring.natLE`), and the linear system
$X H = Y$ over $R^\kappa$ has a solution, then $C = (C_i)_{i \in \iota}$ is the maximal solution
of the system. -/
theorem isMaximalLinearSolution_of_addIdempSemiring [Fintype ι] {κ : Type*}
    [Semiring R] (hidemp : ∀ a : R, a + a = a) (H : ι → κ → R) (Y : κ → R) (C : ι → R)
    (hC_mem : ∀ i, C i ∈ componentUpperSet H Y i)
    (hC_max : ∀ i x, x ∈ componentUpperSet H Y i →
      @AddIdempSemiring.natLE R { add_self := hidemp } x (C i))
    (hsol : ∃ X : ι → R, ∑ i : ι, X i • H i = Y) :
    IsMaximalLinearSolution H Y C :=
  isMaximalLinearSolution_of_componentMax
    (fun m ↦ funext fun k ↦ hidemp (m k)) H Y C hC_mem
    (fun i x hx ↦ (@AddIdempSemiring.natLE_iff R { add_self := hidemp }).mp (hC_max i x hx))
    hsol

/-- Coordinatewise upper bound on $x \in W$ imposed by a single scalar constraint
$x \otimes h \leq_W y$: equals $\infty$ when $h \leq_W y$, and $y$ when $y <_W h$. -/
noncomputable def digitsCoordBound (h y : DigitsSemiring) : DigitsSemiring :=
  if h ≤ y then DigitsSemiring.infty else y

/-- Definitional equality for `digitsCoordBound`. -/
theorem digitsCoordBound_def (h y : DigitsSemiring) :
    digitsCoordBound h y = if h ≤ y then DigitsSemiring.infty else y := rfl

/-- In the digits semiring $W$, $x \otimes h \oplus y = y$ holds if and only if
$x \leq_W \mathrm{digitsCoordBound}(h, y)$. -/
@[simp]
theorem mul_add_eq_right_iff_le_digitsCoordBound (x h y : DigitsSemiring) :
    x * h + y = y ↔ x ≤ digitsCoordBound h y := by
  rw [← DigitsSemiring.le_iff_add_eq_right, DigitsSemiring.mul_le_iff, digitsCoordBound_def]
  split_ifs with hle
  · simp [hle]
  · simp [hle]

/-- Closed-form maximum $\max T_i$ of $T_i = \{x \in W : x \otimes H_i \oplus Y = Y\}$ for
vectors/matrices $H_i, Y : \kappa \to W$, given by the infimum in $(W, \leq_W)$ of
$\mathrm{digitsCoordBound}(H_{i,k}, Y_k)$ across all coordinates $k \in \kappa$ (equaling $\infty$
if $H_i \leq_W Y$, and $\min_{\{k : Y_k <_W H_{i,k}\}} Y_k$ otherwise). -/
noncomputable def digitsComponentMax {κ : Type*} [Fintype κ] (Hᵢ Y : κ → DigitsSemiring) :
    DigitsSemiring :=
  Finset.univ.inf fun k ↦ digitsCoordBound (Hᵢ k) (Y k)

/-- Definitional equality for `digitsComponentMax`. -/
theorem digitsComponentMax_def {κ : Type*} [Fintype κ] (Hᵢ Y : κ → DigitsSemiring) :
    digitsComponentMax Hᵢ Y = Finset.univ.inf fun k ↦ digitsCoordBound (Hᵢ k) (Y k) := rfl

/-- When $H_i \leq_W Y$ coordinatewise, $\mathrm{digitsComponentMax}(H_i, Y) = \infty$. -/
theorem digitsComponentMax_eq_infty_of_le {κ : Type*} [Fintype κ]
    {Hᵢ Y : κ → DigitsSemiring} (h : Hᵢ ≤ Y) :
    digitsComponentMax Hᵢ Y = DigitsSemiring.infty := by
  apply le_antisymm (DigitsSemiring.le_infty _)
  rw [digitsComponentMax_def, Finset.le_inf_iff]
  intro k _
  simp [digitsCoordBound_def, h k]

/-- For a single scalar equation ($\kappa = \mathrm{Unit}$), `digitsComponentMax` equals $\infty$ if
$H_i \leq_W Y$ and $Y$ otherwise. -/
theorem digitsComponentMax_unit (Hᵢ Y : Unit → DigitsSemiring) :
    digitsComponentMax Hᵢ Y =
      if Hᵢ () ≤ Y () then DigitsSemiring.infty else Y () := by
  simp [digitsComponentMax_def, digitsCoordBound_def]

/-- Exact characterization of $T_i = \{x \in W : x \bullet H_i + Y = Y\}$ in the digits semiring:
$x \in T_i$ if and only if $x \leq_W \mathrm{digitsComponentMax}(H_i, Y)$. -/
theorem mem_componentUpperSet_iff_le_digitsComponentMax {κ : Type*} [Fintype κ]
    (H : ι → κ → DigitsSemiring) (Y : κ → DigitsSemiring) (i : ι) (x : DigitsSemiring) :
    x ∈ componentUpperSet H Y i ↔ x ≤ digitsComponentMax (H i) Y := by
  rw [mem_componentUpperSet_iff, funext_iff, digitsComponentMax_def, Finset.le_inf_iff]
  refine forall_congr' fun k ↦ ?_
  simp

/-- `digitsComponentMax (H i) Y` belongs to $T_i = \mathrm{componentUpperSet}\ H\ Y\ i$. -/
theorem digitsComponentMax_mem_componentUpperSet {κ : Type*} [Fintype κ]
    (H : ι → κ → DigitsSemiring) (Y : κ → DigitsSemiring) (i : ι) :
    digitsComponentMax (H i) Y ∈ componentUpperSet H Y i :=
  (mem_componentUpperSet_iff_le_digitsComponentMax H Y i _).mpr le_rfl

/-- **Maximal solution theorem over the digits semiring**: if the linear system
$\bigoplus_{i \in \iota} X_i \otimes H_i = Y$ over $W^\kappa$ has a solution, then
$C_i = \mathrm{digitsComponentMax}(H_i, Y)$ is the maximal solution of the system. -/
theorem digitsComponentMax_isMaximalLinearSolution [Fintype ι] {κ : Type*} [Fintype κ]
    (H : ι → κ → DigitsSemiring) (Y : κ → DigitsSemiring)
    (hsol : ∃ X : ι → DigitsSemiring, ∑ i : ι, X i • H i = Y) :
    IsMaximalLinearSolution H Y (fun i ↦ digitsComponentMax (H i) Y) :=
  isMaximalLinearSolution_of_componentMax
    (fun m ↦ funext fun k ↦ DigitsSemiring.add_self (m k)) H Y
    (fun i ↦ digitsComponentMax (H i) Y)
    (digitsComponentMax_mem_componentUpperSet H Y)
    (fun i x hx ↦ (DigitsSemiring.le_iff_add_eq_right x _).mp
      ((mem_componentUpperSet_iff_le_digitsComponentMax H Y i x).mp hx))
    hsol

/-- **Counterexample for the digit-sum tie-case prose slip (`Arkiv.tex`, line 267)**: the prose
claims that $\delta(a) \leq \delta(y)$ implies $x \otimes a \leq_W y$ for all $x \in W$. Taking
$a = 10_W$, $y = 1_W$, and $x = \infty$, we have $\delta(a) = 1 = \delta(y)$ so
$\delta(a) \leq \delta(y)$, yet $x \otimes a = a$ and $y <_W a$, hence $x \otimes a \not\leq_W y$.
-/
theorem errata_digitSum_tie_not_upper_bound :
    let a : DigitsSemiring := DigitsSemiring.ofNat 10
    let y : DigitsSemiring := DigitsSemiring.ofNat 1
    let x : DigitsSemiring := DigitsSemiring.infty
    DigitsSemiring.digitSum a ≤ DigitsSemiring.digitSum y ∧
      x * a = a ∧ y < a ∧ ¬ (x * a ≤ y) := by
  dsimp only
  have hsum : DigitsSemiring.digitSum (DigitsSemiring.ofNat 10) =
      DigitsSemiring.digitSum (DigitsSemiring.ofNat 1) := by
    rw [DigitsSemiring.digitSum_ofNat, DigitsSemiring.digitSum_ofNat]
    exact congrArg ((↑) : ℕ → WithTop ℕ) (by decide : natDigitSum 10 = natDigitSum 1)
  have hmul : DigitsSemiring.infty * DigitsSemiring.ofNat 10 = DigitsSemiring.ofNat 10 := by
    rw [← DigitsSemiring.one_def, one_mul]
  have hlt : DigitsSemiring.ofNat 1 < DigitsSemiring.ofNat 10 := by
    rw [DigitsSemiring.lt_iff]
    right
    exact ⟨hsum.symm, WithTop.coe_lt_coe.mpr (by decide)⟩
  refine ⟨le_of_eq hsum, hmul, hlt, ?_⟩
  rw [hmul]
  exact not_le_of_gt hlt

/-- **Counterexample for the unfiltered minimum formula (Arkiv.tex lines 269-273)**: on $W^2$ with
$n = 1$, $H_0 = (0_W, 3_W)$, and $Y = 2_W \otimes H_0 = (0_W, 2_W)$, we have $H_0 \not\leq_W Y$,
the linear system $x_0 \otimes H_0 = Y$ has unique maximal solution
$\max T_0 = \mathrm{digitsComponentMax}(H_0, Y) = 2_W$, whereas the unfiltered minimum
$\min_W Y = \min_W(0_W, 2_W) = 0_W$ neither equals $\max T_0$ nor solves $x_0 \otimes H_0 = Y$. -/
theorem errata_unfiltered_min_not_solution :
    let H : Fin 1 → Fin 2 → DigitsSemiring := fun _ ↦ ![DigitsSemiring.ofNat 0,
      DigitsSemiring.ofNat 3]
    let Y : Fin 2 → DigitsSemiring := ![DigitsSemiring.ofNat 0, DigitsSemiring.ofNat 2]
    let minY : DigitsSemiring := min (Y 0) (Y 1)
    (∃ X : Fin 1 → DigitsSemiring, ∑ i : Fin 1, X i • H i = Y) ∧
      ¬ (H 0 ≤ Y) ∧
      digitsComponentMax (H 0) Y = DigitsSemiring.ofNat 2 ∧
      minY = DigitsSemiring.ofNat 0 ∧
      minY ≠ digitsComponentMax (H 0) Y ∧
      (∑ _ : Fin 1, minY • H 0) ≠ Y := by
  dsimp only
  have h23 : DigitsSemiring.ofNat 2 < DigitsSemiring.ofNat 3 := by
    rw [DigitsSemiring.lt_iff]
    left
    exact WithTop.coe_lt_coe.mpr (by decide)
  have h02 : DigitsSemiring.ofNat 0 ≤ DigitsSemiring.ofNat 2 :=
    DigitsSemiring.zero_le (DigitsSemiring.ofNat 2)
  have hmul23 : DigitsSemiring.ofNat 2 * DigitsSemiring.ofNat 3 = DigitsSemiring.ofNat 2 :=
    min_eq_left (le_of_lt h23)
  have hsol : (∑ _ : Fin 1, DigitsSemiring.ofNat 2 •
      ![DigitsSemiring.ofNat 0, DigitsSemiring.ofNat 3]) =
      ![DigitsSemiring.ofNat 0, DigitsSemiring.ofNat 2] := by
    funext k
    rw [Fintype.sum_unique, Pi.smul_apply, smul_eq_mul]
    fin_cases k
    · exact mul_zero (DigitsSemiring.ofNat 2)
    · exact hmul23
  have hnotle : ¬ ((![DigitsSemiring.ofNat 0, DigitsSemiring.ofNat 3] : Fin 2 → DigitsSemiring) ≤
      ![DigitsSemiring.ofNat 0, DigitsSemiring.ofNat 2]) := by
    intro h
    exact not_le_of_gt h23 (h 1)
  have hmax : digitsComponentMax (![DigitsSemiring.ofNat 0, DigitsSemiring.ofNat 3])
      (![DigitsSemiring.ofNat 0, DigitsSemiring.ofNat 2]) = DigitsSemiring.ofNat 2 := by
    apply le_antisymm
    · rw [digitsComponentMax_def]
      refine (Finset.inf_le (Finset.mem_univ (1 : Fin 2))).trans_eq ?_
      change digitsCoordBound (DigitsSemiring.ofNat 3) (DigitsSemiring.ofNat 2) =
        DigitsSemiring.ofNat 2
      simp [digitsCoordBound_def, not_le_of_gt h23]
    · rw [digitsComponentMax_def, Finset.le_inf_iff]
      intro k _
      fin_cases k
      · change DigitsSemiring.ofNat 2 ≤
          digitsCoordBound (DigitsSemiring.ofNat 0) (DigitsSemiring.ofNat 0)
        simp [digitsCoordBound_def, DigitsSemiring.le_infty]
      · change DigitsSemiring.ofNat 2 ≤
          digitsCoordBound (DigitsSemiring.ofNat 3) (DigitsSemiring.ofNat 2)
        simp [digitsCoordBound_def, not_le_of_gt h23]
  have hminY : min ((![DigitsSemiring.ofNat 0, DigitsSemiring.ofNat 2] : Fin 2 → DigitsSemiring) 0)
      ((![DigitsSemiring.ofNat 0, DigitsSemiring.ofNat 2] : Fin 2 → DigitsSemiring) 1) =
      DigitsSemiring.ofNat 0 :=
    min_eq_left h02
  refine ⟨⟨fun _ ↦ DigitsSemiring.ofNat 2, hsol⟩, hnotle, hmax, hminY, ?_, ?_⟩
  · rw [hminY, hmax, ne_eq, DigitsSemiring.ofNat_inj]
    omega
  · intro hbad
    have hbad1 := congrFun hbad 1
    rw [Fintype.sum_unique, Pi.smul_apply, smul_eq_mul, hminY] at hbad1
    change (0 : DigitsSemiring) * DigitsSemiring.ofNat 3 = DigitsSemiring.ofNat 2 at hbad1
    rw [zero_mul, DigitsSemiring.zero_def, DigitsSemiring.ofNat_inj] at hbad1
    omega

end MaximalSolution

/-! ### 3. Full Cryptanalysis of Protocol 2.5 Over the Digits Semiring -/

section DigitalCryptanalysis

variable {n : ℕ}

/-- Closed-form matrix upper bound $\max T_{i,j} \in W$ for the $(i, j)$-th basis matrix
$C_i \otimes M \otimes C_j$ against a public key $pk_1 \in \mathrm{Mat}_n(W)$. -/
noncomputable def digitalAttackCoeff (M pk₁ : Matrix (Fin n) (Fin n) DigitsSemiring)
    (i j : Fin n) : DigitsSemiring :=
  digitsComponentMax
    (fun p : Fin n × Fin n ↦ (circulantBasis n DigitsSemiring i * M *
      circulantBasis n DigitsSemiring j) p.1 p.2)
    (fun p : Fin n × Fin n ↦ pk₁ p.1 p.2)

/-- Definitional equality for `digitalAttackCoeff`. -/
theorem digitalAttackCoeff_def (M pk₁ : Matrix (Fin n) (Fin n) DigitsSemiring)
    (i j : Fin n) :
    digitalAttackCoeff M pk₁ i j =
      digitsComponentMax
        (fun p : Fin n × Fin n ↦ (circulantBasis n DigitsSemiring i * M *
          circulantBasis n DigitsSemiring j) p.1 p.2)
        (fun p : Fin n × Fin n ↦ pk₁ p.1 p.2) := rfl

/-- **Main Cryptanalysis Theorem for Protocol 2.5 Over the Digits Semiring (Equation (8) and
Section 2.1)**: for any public matrix $M \in \mathrm{Mat}_n(W)$ and circulant private keys
$A_1, A_2, B_1, B_2 \in \mathrm{Circ}_n(W)$ with public keys $pk_1 = A_1 \otimes M \otimes A_2$ and
$pk_2 = B_1 \otimes M \otimes B_2$, the explicit coefficients
$d_{ij} = \mathrm{digitalAttackCoeff}(M, pk_1, i, j) \in W$ solve the linear system
$pk_1 = \bigoplus_{i, j} d_{ij} (C_i \otimes M \otimes C_j)$ and recover the shared secret key:
$$\bigoplus_{i, j} d_{ij} (C_i \otimes pk_2 \otimes C_j)
  = B_1 \otimes pk_1 \otimes B_2 = A_1 \otimes pk_2 \otimes A_2.$$ -/
theorem digital_attack_key_recovery (M : Matrix (Fin n) (Fin n) DigitsSemiring)
    {A₁ A₂ B₁ B₂ : Matrix (Fin n) (Fin n) DigitsSemiring}
    (hA₁ : A₁ ∈ circulantSubsemiring n DigitsSemiring)
    (hA₂ : A₂ ∈ circulantSubsemiring n DigitsSemiring)
    (hB₁ : B₁ ∈ circulantSubsemiring n DigitsSemiring)
    (hB₂ : B₂ ∈ circulantSubsemiring n DigitsSemiring) :
    let pk₁ := twoSidedPublicKey M A₁ A₂
    let pk₂ := twoSidedPublicKey M B₁ B₂
    let C := circulantBasis n DigitsSemiring
    let d := digitalAttackCoeff M pk₁
    (∑ i : Fin n, ∑ j : Fin n, d i j • (C i * M * C j) = pk₁) ∧
      (∑ i : Fin n, ∑ j : Fin n, d i j • (C i * pk₂ * C j) = bobSharedKey B₁ B₂ pk₁) ∧
      (∑ i : Fin n, ∑ j : Fin n, d i j • (C i * pk₂ * C j) = aliceSharedKey A₁ A₂ pk₂) := by
  dsimp only
  rcases hA₁ with ⟨a, rfl⟩
  rcases hA₂ with ⟨b, rfl⟩
  let pk₁ := twoSidedPublicKey M (Matrix.circulant a) (Matrix.circulant b)
  let pk₂ := twoSidedPublicKey M B₁ B₂
  let C := circulantBasis n DigitsSemiring
  let d := digitalAttackCoeff M pk₁
  let H : Fin n × Fin n → Fin n × Fin n → DigitsSemiring :=
    fun ij p ↦ (C ij.1 * M * C ij.2) p.1 p.2
  let Y : Fin n × Fin n → DigitsSemiring := fun p ↦ pk₁ p.1 p.2
  have hquad : pk₁ = ∑ i : Fin n, ∑ j : Fin n, (a i * b j) • (C i * M * C j) :=
    circulant_twoSidedPublicKey_eq_quadratic_sum M a b
  have hsol : ∃ X : Fin n × Fin n → DigitsSemiring, ∑ ij : Fin n × Fin n, X ij • H ij = Y := by
    refine ⟨fun ij ↦ a ij.1 * b ij.2, ?_⟩
    funext p
    have hp := congrArg (fun A : Matrix (Fin n) (Fin n) DigitsSemiring ↦ A p.1 p.2) hquad
    simpa [Y, H, Fintype.sum_prod_type, Matrix.sum_apply, Matrix.smul_apply] using hp.symm
  have hmax := (digitsComponentMax_isMaximalLinearSolution H Y hsol).1
  have hd : ∑ i : Fin n, ∑ j : Fin n, d i j • (C i * M * C j) = pk₁ := by
    refine Matrix.ext fun r s ↦ ?_
    have hrs := congrFun hmax (r, s)
    simpa [d, digitalAttackCoeff_def, C, Y, H, Fintype.sum_prod_type, Matrix.sum_apply,
      Matrix.smul_apply] using hrs
  refine ⟨hd, ?_⟩
  have hattack :
      (∑ i : Fin n, ∑ j : Fin n, d i j • (C i * pk₂ * C j)) = bobSharedKey B₁ B₂ pk₁ := by
    calc
      (∑ i : Fin n, ∑ j : Fin n, d i j • (C i * pk₂ * C j))
        = ∑ i : Fin n, ∑ j : Fin n, d i j • (C i * (B₁ * M * B₂) * C j) := rfl
      _ = ∑ i : Fin n, ∑ j : Fin n, d i j • (B₁ * (C i * M * C j) * B₂) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have h₁ : C i * B₁ = B₁ * C i :=
            circulantSubsemiring_mul_comm (circulantBasis_mem_circulantSubsemiring i) hB₁
          have h₂ : B₂ * C j = C j * B₂ :=
            circulantSubsemiring_mul_comm hB₂ (circulantBasis_mem_circulantSubsemiring j)
          congr 1
          calc
            C i * (B₁ * M * B₂) * C j = (C i * B₁) * M * (B₂ * C j) := by simp only [mul_assoc]
            _ = (B₁ * C i) * M * (C j * B₂) := by rw [h₁, h₂]
            _ = B₁ * (C i * M * C j) * B₂ := by simp only [mul_assoc]
      _ = B₁ * (∑ i : Fin n, ∑ j : Fin n, d i j • (C i * M * C j)) * B₂ := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
      _ = bobSharedKey B₁ B₂ pk₁ := by rw [hd, bobSharedKey_def]
  refine ⟨hattack, ?_⟩
  rw [hattack, digitalKeyExchange_agreement M ⟨a, rfl⟩ ⟨b, rfl⟩ hB₁ hB₂]

end DigitalCryptanalysis

/-! ### 4. Non-Vacuity Witness Over `Matrix (Fin 2) (Fin 2) DigitsSemiring` -/

section Witness

private lemma sum_fin_two {α : Type*} [AddCommMonoid α] (f : Fin 2 → α) :
    ∑ i : Fin 2, f i = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]

private lemma natDigitSum_of_lt_ten {a : ℕ} (ha : a < 10) : natDigitSum a = a := by
  rcases eq_or_ne a 0 with rfl | h0
  · rfl
  · rw [natDigitSum_def, Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero h0),
      Nat.div_eq_of_lt ha, Nat.mod_eq_of_lt ha]
    simp

private lemma ofNat_le_ofNat_of_lt_ten {a b : ℕ} (ha : a < 10) (hb : b < 10) (hab : a ≤ b) :
    DigitsSemiring.ofNat a ≤ DigitsSemiring.ofNat b := by
  rw [DigitsSemiring.le_iff, DigitsSemiring.digitSum_ofNat, DigitsSemiring.digitSum_ofNat,
    natDigitSum_of_lt_ten ha, natDigitSum_of_lt_ten hb]
  rcases lt_or_eq_of_le hab with hlt | rfl
  · exact Or.inl (WithTop.coe_lt_coe.mpr hlt)
  · exact Or.inr ⟨rfl, le_rfl⟩

private lemma ofNat_add_ofNat_of_lt_ten {a b : ℕ} (ha : a < 10) (hb : b < 10) :
    DigitsSemiring.ofNat a + DigitsSemiring.ofNat b = DigitsSemiring.ofNat (max a b) := by
  rw [DigitsSemiring.add_def]
  rcases le_total a b with h | h
  · rw [max_eq_right (ofNat_le_ofNat_of_lt_ten ha hb h), max_eq_right h]
  · rw [max_eq_left (ofNat_le_ofNat_of_lt_ten hb ha h), max_eq_left h]

private lemma ofNat_mul_ofNat_of_lt_ten {a b : ℕ} (ha : a < 10) (hb : b < 10) :
    DigitsSemiring.ofNat a * DigitsSemiring.ofNat b = DigitsSemiring.ofNat (min a b) := by
  rw [DigitsSemiring.mul_def]
  rcases le_total a b with h | h
  · rw [min_eq_left (ofNat_le_ofNat_of_lt_ten ha hb h), min_eq_left h]
  · rw [min_eq_right (ofNat_le_ofNat_of_lt_ten hb ha h), min_eq_right h]

/-- Concrete non-vacuity witness for Protocol 2.5 and `digital_attack_key_recovery` on
`Matrix (Fin 2) (Fin 2) DigitsSemiring`: with non-circulant public matrix
$M = \begin{pmatrix} 5 & 2 \\ 1 & 0 \end{pmatrix}$ and distinct non-scalar circulant private keys
$A_1 = \mathrm{Circ}(4, 1)$, $A_2 = \mathrm{Circ}(3, 2)$, $B_1 = \mathrm{Circ}(6, 2)$, and
$B_2 = \mathrm{Circ}(7, 1)$, the public keys $pk_1$ and $pk_2$ are distinct, the shared secret key
is nonzero, and the explicit `digitalAttackCoeff` expansion recovers $pk_1$ and the shared key of
both parties. -/
theorem exists_nontrivial_digital_attack :
    ∃ M A₁ A₂ B₁ B₂ : Matrix (Fin 2) (Fin 2) DigitsSemiring,
      ¬ IsCirculantMatrix M ∧
      A₁ ∈ circulantSubsemiring 2 DigitsSemiring ∧
      A₂ ∈ circulantSubsemiring 2 DigitsSemiring ∧
      B₁ ∈ circulantSubsemiring 2 DigitsSemiring ∧
      B₂ ∈ circulantSubsemiring 2 DigitsSemiring ∧
      twoSidedPublicKey M A₁ A₂ ≠ twoSidedPublicKey M B₁ B₂ ∧
      bobSharedKey B₁ B₂ (twoSidedPublicKey M A₁ A₂) ≠ 0 ∧
      (∑ i : Fin 2, ∑ j : Fin 2,
          digitalAttackCoeff M (twoSidedPublicKey M A₁ A₂) i j •
            (circulantBasis 2 DigitsSemiring i * M * circulantBasis 2 DigitsSemiring j) =
        twoSidedPublicKey M A₁ A₂) ∧
      (∑ i : Fin 2, ∑ j : Fin 2,
          digitalAttackCoeff M (twoSidedPublicKey M A₁ A₂) i j •
            (circulantBasis 2 DigitsSemiring i * twoSidedPublicKey M B₁ B₂ *
              circulantBasis 2 DigitsSemiring j) =
        bobSharedKey B₁ B₂ (twoSidedPublicKey M A₁ A₂)) ∧
      (∑ i : Fin 2, ∑ j : Fin 2,
          digitalAttackCoeff M (twoSidedPublicKey M A₁ A₂) i j •
            (circulantBasis 2 DigitsSemiring i * twoSidedPublicKey M B₁ B₂ *
              circulantBasis 2 DigitsSemiring j) =
        aliceSharedKey A₁ A₂ (twoSidedPublicKey M B₁ B₂)) := by
  let M : Matrix (Fin 2) (Fin 2) DigitsSemiring :=
    Matrix.of
      ![![DigitsSemiring.ofNat 5, DigitsSemiring.ofNat 2],
        ![DigitsSemiring.ofNat 1, DigitsSemiring.ofNat 0]]
  let A₁ : Matrix (Fin 2) (Fin 2) DigitsSemiring :=
    Matrix.circulant ![DigitsSemiring.ofNat 4, DigitsSemiring.ofNat 1]
  let A₂ : Matrix (Fin 2) (Fin 2) DigitsSemiring :=
    Matrix.circulant ![DigitsSemiring.ofNat 3, DigitsSemiring.ofNat 2]
  let B₁ : Matrix (Fin 2) (Fin 2) DigitsSemiring :=
    Matrix.circulant ![DigitsSemiring.ofNat 6, DigitsSemiring.ofNat 2]
  let B₂ : Matrix (Fin 2) (Fin 2) DigitsSemiring :=
    Matrix.circulant ![DigitsSemiring.ofNat 7, DigitsSemiring.ofNat 1]
  have hM : ¬ IsCirculantMatrix M := by
    rintro ⟨c, hc⟩
    have h00 : c 0 = DigitsSemiring.ofNat 5 := by
      have h := congrArg (fun X : Matrix (Fin 2) (Fin 2) DigitsSemiring ↦ X 0 0) hc
      simpa [M, Matrix.circulant_apply] using h
    have h11 : c 0 = DigitsSemiring.ofNat 0 := by
      have h := congrArg (fun X : Matrix (Fin 2) (Fin 2) DigitsSemiring ↦ X 1 1) hc
      simpa [M, Matrix.circulant_apply] using h
    have h50 : DigitsSemiring.ofNat 5 = DigitsSemiring.ofNat 0 := h00.symm.trans h11
    rw [DigitsSemiring.ofNat_inj] at h50
    omega
  have hA₁ : A₁ ∈ circulantSubsemiring 2 DigitsSemiring := ⟨_, rfl⟩
  have hA₂ : A₂ ∈ circulantSubsemiring 2 DigitsSemiring := ⟨_, rfl⟩
  have hB₁ : B₁ ∈ circulantSubsemiring 2 DigitsSemiring := ⟨_, rfl⟩
  have hB₂ : B₂ ∈ circulantSubsemiring 2 DigitsSemiring := ⟨_, rfl⟩
  have hpk1_00 : twoSidedPublicKey M A₁ A₂ 0 0 = DigitsSemiring.ofNat 3 := by
    simp [M, A₁, A₂, Matrix.mul_apply, sum_fin_two,
      Matrix.circulant_apply, ofNat_mul_ofNat_of_lt_ten, ofNat_add_ofNat_of_lt_ten]
  have hpk2_00 : twoSidedPublicKey M B₁ B₂ 0 0 = DigitsSemiring.ofNat 5 := by
    simp [M, B₁, B₂, Matrix.mul_apply, sum_fin_two,
      Matrix.circulant_apply, ofNat_mul_ofNat_of_lt_ten, ofNat_add_ofNat_of_lt_ten]
  have hpk_ne : twoSidedPublicKey M A₁ A₂ ≠ twoSidedPublicKey M B₁ B₂ := by
    intro h
    have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) DigitsSemiring ↦ X 0 0) h
    rw [hpk1_00, hpk2_00, DigitsSemiring.ofNat_inj] at h00
    omega
  have hshared_00 :
      bobSharedKey B₁ B₂ (twoSidedPublicKey M A₁ A₂) 0 0 = DigitsSemiring.ofNat 3 := by
    simp [bobSharedKey_def, M, A₁, A₂, B₁, B₂, Matrix.mul_apply,
      sum_fin_two, Matrix.circulant_apply, ofNat_mul_ofNat_of_lt_ten,
      ofNat_add_ofNat_of_lt_ten]
  have hshared_ne : bobSharedKey B₁ B₂ (twoSidedPublicKey M A₁ A₂) ≠ 0 := by
    intro h
    have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) DigitsSemiring ↦ X 0 0) h
    rw [hshared_00, Matrix.zero_apply, DigitsSemiring.zero_def, DigitsSemiring.ofNat_inj] at h00
    omega
  rcases digital_attack_key_recovery M hA₁ hA₂ hB₁ hB₂ with ⟨h1, h2, h3⟩
  exact ⟨M, A₁, A₂, B₁, B₂, hM, hA₁, hA₂, hB₁, hB₂, hpk_ne, hshared_ne, h1, h2, h3⟩

end Witness

end Papers.arxiv_2504_15880
