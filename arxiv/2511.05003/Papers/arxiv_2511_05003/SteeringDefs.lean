module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruifen Ma, Yanjing Sun, Xiaofei Qi,
   "Several kinds of Gaussian quantum channels related to Einstein-Podolsky-Rosen steering",
   arXiv:2511.05003 (v2), https://arxiv.org/abs/2511.05003. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumChannel.GaussianChannel

/-!
# EPR-Steering Classes of Bosonic Gaussian States, Channels, and Superchannels

Core definitions and structural equivalences from Sections II, III, and IV of Ruifen Ma,
Yanjing Sun, and Xiaofei Qi, *"Several kinds of Gaussian quantum channels related to
Einstein-Podolsky-Rosen steering"*, `arXiv:2511.05003v2` (*Phys. Rev. A* 113, 042422 (2026)):

- Partial symplectic matrices $0_{2m} \oplus \Omega_n$ (`partSympAB`) and
  $\Omega_m \oplus 0_{2n}$ (`partSympBA`) on bipartite mode spaces, together with standard-form
  $(1+1)$-mode covariance matrices (`stdBipartiteCov`, Section II.A, Eq. (2)).
- Gaussian EPR unsteerability criteria (`IsUnsteerableAB`, `IsUnsteerableBA`, Section II.B,
  Eq. (3)) and their $\pm i(0_{2m} \oplus \Omega_n)$ and complex quadratic-form characterizations.
- Gaussian unsteerable channels (`IsUnsteerableChannelAB`, Section II.C, Eq. (6)) and maximal
  Gaussian unsteerable channels (`IsMaxUnsteerableChannelAB`, `IsMaxUnsteerableChannel`).
- Gaussian steering-annihilating channels (`IsSteeringAnnihilating`, Section III, Definition 1),
  Gaussian steering-breaking channels (`IsSteeringBreaking`, Section III, Definition 2), and the
  squeezed Choi-type state $\rho_{\phi, r}$ (`choiSqueezedState`).
- Gaussian unsteerable and maximal Gaussian unsteerable superchannels
  (`IsUnsteerableSuperchannelAB`, `IsMaxUnsteerableSuperchannelAB`, Section IV).
-/

namespace Papers.arxiv_2511_05003

open QuantumInformation
open scoped Matrix ComplexOrder

public section

/-! ### Bipartite Partial Symplectic Forms and Standard-Form $(1+1)$-Mode Matrices -/

/-- Partial symplectic matrix $0_{2|\mu|} \oplus \Omega_\nu$ on the bipartite phase space
`(μ ⊕ ν) × Fin 2` (Section II.B, Eq. (3)). -/
def partSympAB (μ ν : Type*) [DecidableEq ν] :
    Matrix ((μ ⊕ ν) × Fin 2) ((μ ⊕ ν) × Fin 2) ℝ :=
  (Matrix.fromBlocks (0 : Matrix (μ × Fin 2) (μ × Fin 2) ℝ) 0 0 (sympForm ν)).submatrix
    (bipartitePhaseEquiv μ ν) (bipartitePhaseEquiv μ ν)

/-- Partial symplectic matrix $\Omega_\mu \oplus 0_{2|\nu|}$ on the bipartite phase space
`(μ ⊕ ν) × Fin 2` (Section II.B). -/
def partSympBA (μ ν : Type*) [DecidableEq μ] :
    Matrix ((μ ⊕ ν) × Fin 2) ((μ ⊕ ν) × Fin 2) ℝ :=
  (Matrix.fromBlocks (sympForm μ) 0 0 (0 : Matrix (ν × Fin 2) (ν × Fin 2) ℝ)).submatrix
    (bipartitePhaseEquiv μ ν) (bipartitePhaseEquiv μ ν)

theorem partSympAB_def (μ ν : Type*) [DecidableEq ν] :
    partSympAB μ ν =
      (Matrix.fromBlocks (0 : Matrix (μ × Fin 2) (μ × Fin 2) ℝ) 0 0 (sympForm ν)).submatrix
        (bipartitePhaseEquiv μ ν) (bipartitePhaseEquiv μ ν) := by
  rfl

theorem partSympBA_def (μ ν : Type*) [DecidableEq μ] :
    partSympBA μ ν =
      (Matrix.fromBlocks (sympForm μ) 0 0 (0 : Matrix (ν × Fin 2) (ν × Fin 2) ℝ)).submatrix
        (bipartitePhaseEquiv μ ν) (bipartitePhaseEquiv μ ν) := by
  rfl

@[simp]
theorem partSympAB_apply (μ ν : Type*) [DecidableEq ν]
    (p q : (μ ⊕ ν) × Fin 2) :
    partSympAB μ ν p q =
      match p.1, q.1 with
      | Sum.inr j₁, Sum.inr j₂ => if j₁ = j₂ then omegaBlock p.2 q.2 else 0
      | _, _ => 0 := by
  rcases p with ⟨i | j₁, a⟩ <;> rcases q with ⟨k | j₂, b⟩ <;>
    simp [partSympAB]

@[simp]
theorem partSympBA_apply (μ ν : Type*) [DecidableEq μ]
    (p q : (μ ⊕ ν) × Fin 2) :
    partSympBA μ ν p q =
      match p.1, q.1 with
      | Sum.inl i₁, Sum.inl i₂ => if i₁ = i₂ then omegaBlock p.2 q.2 else 0
      | _, _ => 0 := by
  rcases p with ⟨i₁ | j, a⟩ <;> rcases q with ⟨i₂ | k, b⟩ <;>
    simp [partSympBA]

@[simp]
theorem partSympAB_transpose (μ ν : Type*) [DecidableEq ν] :
    (partSympAB μ ν)ᵀ = -partSympAB μ ν := by
  ext ⟨i | j₁, a⟩ ⟨k | j₂, b⟩
  · simp
  · simp
  · simp
  · have h : omegaBlock b a = -omegaBlock a b := by
      simpa using congr_fun₂ omegaBlock_transpose a b
    simp only [Matrix.transpose_apply, Matrix.neg_apply, partSympAB_apply]
    by_cases hj : j₁ = j₂
    · subst hj; simp only [↓reduceIte]; exact h
    · simp [hj, eq_comm]

@[simp]
theorem partSympBA_transpose (μ ν : Type*) [DecidableEq μ] :
    (partSympBA μ ν)ᵀ = -partSympBA μ ν := by
  ext ⟨i₁ | j, a⟩ ⟨i₂ | k, b⟩
  · have h : omegaBlock b a = -omegaBlock a b := by
      simpa using congr_fun₂ omegaBlock_transpose a b
    simp only [Matrix.transpose_apply, Matrix.neg_apply, partSympBA_apply]
    by_cases hi : i₁ = i₂
    · subst hi; simp only [↓reduceIte]; exact h
    · simp [hi, eq_comm]
  · simp
  · simp
  · simp

@[simp]
theorem partSympBA_add_partSympAB (μ ν : Type*) [DecidableEq μ] [DecidableEq ν] :
    partSympBA μ ν + partSympAB μ ν = sympForm (μ ⊕ ν) := by
  ext ⟨i | j, a⟩ ⟨k | l, b⟩ <;> simp

@[simp]
theorem partSympAB_add_partSympBA (μ ν : Type*) [DecidableEq μ] [DecidableEq ν] :
    partSympAB μ ν + partSympBA μ ν = sympForm (μ ⊕ ν) := by
  rw [add_comm, partSympBA_add_partSympAB]

private lemma sum_ite_eq_of_fintype {α : Type*} [Fintype α] [DecidableEq α]
    (x : α) (f : α → ℝ) :
    (∑ y : α, if x = y then f y else 0) = f x := by
  simp

@[simp]
theorem timeRev_mul_partSympAB_mul_timeRev (μ ν : Type*)
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν] :
    timeRev (μ ⊕ ν) * partSympAB μ ν * timeRev (μ ⊕ ν) = -partSympAB μ ν := by
  ext ⟨p1, a⟩ ⟨q1, b⟩
  simp only [Matrix.mul_apply, Matrix.neg_apply, Fintype.sum_prod_type]
  rcases p1 with i | j₁ <;> rcases q1 with k | j₂
  · simp [timeRev_apply]
  · simp [timeRev_apply]
  · simp [timeRev_apply]
  · simp only [Fintype.sum_sum_type, partSympAB_apply, timeRev_apply, Sum.inr.injEq,
      reduceCtorEq, ↓reduceIte, mul_zero, Finset.sum_const_zero, zero_add]
    by_cases hj : j₁ = j₂
    · subst hj
      have hinner : ∀ x : ν, ∀ c : Fin 2,
          (∑ y : ν, ∑ d : Fin 2,
            (if j₁ = y then sigmaBlock a d else 0) *
              (if y = x then omegaBlock d c else 0)) =
            if j₁ = x then (sigmaBlock * omegaBlock) a c else 0 := by
        intro x c
        by_cases hx : j₁ = x
        · subst hx
          simp only [↓reduceIte, Matrix.mul_apply]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          have hs : (∑ y : ν, (if j₁ = y then sigmaBlock a d else 0) *
              (if y = j₁ then omegaBlock d c else 0)) =
              ∑ y : ν, if j₁ = y then sigmaBlock a d * omegaBlock d c else 0 :=
            Finset.sum_congr rfl fun y _ ↦ by by_cases hy : j₁ = y <;> simp [hy, eq_comm]
          rw [hs, sum_ite_eq_of_fintype]
        · simp only [hx, ↓reduceIte]
          rw [Finset.sum_eq_zero]; intro y _
          rw [Finset.sum_eq_zero]; intro d _
          by_cases hy : j₁ = y
          · subst hy; simp [hx]
          · simp [hy]
      simp_rw [hinner]
      rw [Finset.sum_comm]
      have hout : (∑ c : Fin 2, ∑ x : ν,
          (if j₁ = x then (sigmaBlock * omegaBlock) a c else 0) *
            (if x = j₁ then sigmaBlock c b else 0)) =
          (sigmaBlock * omegaBlock * sigmaBlock) a b := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hs : (∑ x : ν, (if j₁ = x then (sigmaBlock * omegaBlock) a c else 0) *
            (if x = j₁ then sigmaBlock c b else 0)) =
            ∑ x : ν, if j₁ = x then (sigmaBlock * omegaBlock) a c * sigmaBlock c b else 0 :=
          Finset.sum_congr rfl fun x _ ↦ by by_cases hx : j₁ = x <;> simp [hx, eq_comm]
        rw [hs, sum_ite_eq_of_fintype]
      rw [hout, sigmaBlock_mul_omegaBlock_mul_sigmaBlock]
      simp
    · simp only [hj, ↓reduceIte, neg_zero]
      rw [Finset.sum_eq_zero]; intro x _
      rw [Finset.sum_eq_zero]; intro c _
      by_cases hx : x = j₂
      · subst hx
        have h0 : (∑ y : ν, ∑ d : Fin 2,
            (if j₁ = y then sigmaBlock a d else 0) *
              (if y = x then omegaBlock d c else 0)) = 0 := by
          rw [Finset.sum_eq_zero]; intro y _
          rw [Finset.sum_eq_zero]; intro d _
          by_cases hy : j₁ = y
          · subst hy; simp [hj]
          · simp [hy]
        rw [h0, zero_mul]
      · simp [hx]

@[simp]
theorem partSympAB_submatrix_swap (μ ν : Type*) [DecidableEq μ] :
    (partSympAB ν μ).submatrix (Prod.map Sum.swap id) (Prod.map Sum.swap id) =
      partSympBA μ ν := by
  ext ⟨i | j, a⟩ ⟨k | l, b⟩ <;> simp

@[simp]
theorem partSympBA_submatrix_swap (μ ν : Type*) [DecidableEq ν] :
    (partSympBA ν μ).submatrix (Prod.map Sum.swap id) (Prod.map Sum.swap id) =
      partSympAB μ ν := by
  ext ⟨i | j, a⟩ ⟨k | l, b⟩ <;> simp

/-- Skew-symmetry helper $(B - K B K^{\mathrm{T}})^{\mathrm{T}} = -(B - K B K^{\mathrm{T}})$ for
real skew-symmetric matrices $B^{\mathrm{T}} = -B$. -/
theorem skew_sub_conj {ι : Type*} [Fintype ι] {B : Matrix ι ι ℝ} (hB : Bᵀ = -B)
    (K : Matrix ι ι ℝ) :
    (B - K * B * Kᵀ)ᵀ = -(B - K * B * Kᵀ) := by
  rw [Matrix.transpose_sub, Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hB, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc]
  abel

/-- Standard-form $(1+1)$-mode symmetric $4 \times 4$ matrix from Section II.A, Eq. (2)
(`\label{standard}`):
$$\Gamma(a, b, c, d) = \begin{pmatrix} a & 0 & c & 0 \\ 0 & a & 0 & d \\
c & 0 & b & 0 \\ 0 & d & 0 & b \end{pmatrix}.$$ -/
def stdBipartiteCov (a b c d : ℝ) :
    Matrix ((Fin 1 ⊕ Fin 1) × Fin 2) ((Fin 1 ⊕ Fin 1) × Fin 2) ℝ :=
  Matrix.of fun p q ↦
    match p.1, q.1 with
    | Sum.inl _, Sum.inl _ => if p.2 = q.2 then a else 0
    | Sum.inl _, Sum.inr _ =>
        if p.2 = 0 ∧ q.2 = 0 then c else if p.2 = 1 ∧ q.2 = 1 then d else 0
    | Sum.inr _, Sum.inl _ =>
        if p.2 = 0 ∧ q.2 = 0 then c else if p.2 = 1 ∧ q.2 = 1 then d else 0
    | Sum.inr _, Sum.inr _ => if p.2 = q.2 then b else 0

theorem stdBipartiteCov_def (a b c d : ℝ) :
    stdBipartiteCov a b c d = Matrix.of fun p q ↦
      match p.1, q.1 with
      | Sum.inl _, Sum.inl _ => if p.2 = q.2 then a else 0
      | Sum.inl _, Sum.inr _ =>
          if p.2 = 0 ∧ q.2 = 0 then c else if p.2 = 1 ∧ q.2 = 1 then d else 0
      | Sum.inr _, Sum.inl _ =>
          if p.2 = 0 ∧ q.2 = 0 then c else if p.2 = 1 ∧ q.2 = 1 then d else 0
      | Sum.inr _, Sum.inr _ => if p.2 = q.2 then b else 0 := by
  rfl

@[simp]
theorem stdBipartiteCov_apply (a b c d : ℝ) (p q : (Fin 1 ⊕ Fin 1) × Fin 2) :
    stdBipartiteCov a b c d p q =
      match p.1, q.1 with
      | Sum.inl _, Sum.inl _ => if p.2 = q.2 then a else 0
      | Sum.inl _, Sum.inr _ =>
          if p.2 = 0 ∧ q.2 = 0 then c else if p.2 = 1 ∧ q.2 = 1 then d else 0
      | Sum.inr _, Sum.inl _ =>
          if p.2 = 0 ∧ q.2 = 0 then c else if p.2 = 1 ∧ q.2 = 1 then d else 0
      | Sum.inr _, Sum.inr _ => if p.2 = q.2 then b else 0 := by
  rfl

theorem stdBipartiteCov_isSymm (a b c d : ℝ) : (stdBipartiteCov a b c d).IsSymm := by
  ext ⟨i | i, x⟩ ⟨j | j, y⟩ <;> fin_cases x <;> fin_cases y <;> simp

/-! ### Section II.B: Gaussian EPR Unsteerability (`Eq. (3)`) -/

/-- A bipartite Gaussian state `ρ` on `μ ⊕ ν` is Gaussian unsteerable from $A$ to $B$ (under all
Gaussian POVMs on $A$, Section II.B, Eq. (3)) iff
$\Gamma_\rho + (0_{2m} \oplus i\Omega_n) \ge 0$. -/
def IsUnsteerableAB {μ ν : Type*} [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (ρ : GaussianState (μ ⊕ ν)) : Prop :=
  (ρ.cov.map Complex.ofReal + Complex.I • (partSympAB μ ν).map Complex.ofReal).PosSemidef

/-- A bipartite Gaussian state `ρ` on `μ ⊕ ν` is Gaussian unsteerable from $B$ to $A$ (under all
Gaussian POVMs on $B$, Section II.B) iff $\Gamma_\rho + (i\Omega_m \oplus 0_{2n}) \ge 0$. -/
def IsUnsteerableBA {μ ν : Type*} [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (ρ : GaussianState (μ ⊕ ν)) : Prop :=
  (ρ.cov.map Complex.ofReal + Complex.I • (partSympBA μ ν).map Complex.ofReal).PosSemidef

theorem isUnsteerableAB_def {μ ν : Type*} [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (ρ : GaussianState (μ ⊕ ν)) :
    IsUnsteerableAB ρ ↔
      (ρ.cov.map Complex.ofReal + Complex.I • (partSympAB μ ν).map Complex.ofReal).PosSemidef := by
  rfl

theorem isUnsteerableBA_def {μ ν : Type*} [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (ρ : GaussianState (μ ⊕ ν)) :
    IsUnsteerableBA ρ ↔
      (ρ.cov.map Complex.ofReal + Complex.I • (partSympBA μ ν).map Complex.ofReal).PosSemidef := by
  rfl

/-- Set $\mathcal{GS}^{(m,n)}_{\mathcal{US}(A \to B)}$ of $(m+n)$-mode Gaussian states unsteerable
from $A$ to $B$ (Section II.B). -/
def unsteerableABStates (m n : ℕ) : Set (GaussianState (Fin m ⊕ Fin n)) :=
  { ρ | IsUnsteerableAB ρ }

/-- Set $\mathcal{GS}^{(m,n)}_{\mathcal{US}(B \to A)}$ of $(m+n)$-mode Gaussian states unsteerable
from $B$ to $A$ (Section II.B). -/
def unsteerableBAStates (m n : ℕ) : Set (GaussianState (Fin m ⊕ Fin n)) :=
  { ρ | IsUnsteerableBA ρ }

@[simp]
theorem mem_unsteerableABStates_iff (m n : ℕ) (ρ : GaussianState (Fin m ⊕ Fin n)) :
    ρ ∈ unsteerableABStates m n ↔ IsUnsteerableAB ρ := by
  rfl

@[simp]
theorem mem_unsteerableBAStates_iff (m n : ℕ) (ρ : GaussianState (Fin m ⊕ Fin n)) :
    ρ ∈ unsteerableBAStates m n ↔ IsUnsteerableBA ρ := by
  rfl

/-- Complex quadratic-form characterization of $A \to B$ Gaussian unsteerability:
$\Gamma_\rho + (0_{2m} \oplus i\Omega_n) \ge 0 \iff \forall \mathbf{w},
|\mathbf{w}^{\dagger}(0_{2m} \oplus \Omega_n)\mathbf{w}| \le
\mathrm{Re}(\mathbf{w}^{\dagger}\Gamma_\rho\mathbf{w})$. -/
theorem isUnsteerableAB_iff_quadForm {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (ρ : GaussianState (μ ⊕ ν)) :
    IsUnsteerableAB ρ ↔
      ∀ w : (μ ⊕ ν) × Fin 2 → ℂ,
        ‖star w ⬝ᵥ (partSympAB μ ν).map Complex.ofReal *ᵥ w‖ ≤
          (star w ⬝ᵥ ρ.cov.map Complex.ofReal *ᵥ w).re :=
  posSemidef_ofReal_add_I_smul_iff ρ.isSymm (partSympAB_transpose μ ν)

/-- Complex quadratic-form characterization of $B \to A$ Gaussian unsteerability. -/
theorem isUnsteerableBA_iff_quadForm {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (ρ : GaussianState (μ ⊕ ν)) :
    IsUnsteerableBA ρ ↔
      ∀ w : (μ ⊕ ν) × Fin 2 → ℂ,
        ‖star w ⬝ᵥ (partSympBA μ ν).map Complex.ofReal *ᵥ w‖ ≤
          (star w ⬝ᵥ ρ.cov.map Complex.ofReal *ᵥ w).re :=
  posSemidef_ofReal_add_I_smul_iff ρ.isSymm (partSympBA_transpose μ ν)

/-- Section II.B transpose equivalence: $\Gamma_\rho + (0_{2m} \oplus i\Omega_n) \ge 0 \iff
\Gamma_\rho \ge \pm i(0_{2m} \oplus \Omega_n)$. -/
theorem isUnsteerableAB_iff_posSemidef_pm {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (ρ : GaussianState (μ ⊕ ν)) :
    IsUnsteerableAB ρ ↔
      (ρ.cov.map Complex.ofReal + Complex.I • (partSympAB μ ν).map Complex.ofReal).PosSemidef ∧
        (ρ.cov.map Complex.ofReal -
          Complex.I • (partSympAB μ ν).map Complex.ofReal).PosSemidef := by
  refine ⟨fun h ↦ ⟨h, ?_⟩, fun h ↦ h.1⟩
  have hneg : (-partSympAB μ ν)ᵀ = -(-partSympAB μ ν) := by simp
  have hexpr : ρ.cov.map Complex.ofReal - Complex.I • (partSympAB μ ν).map Complex.ofReal =
      ρ.cov.map Complex.ofReal + Complex.I • (-partSympAB μ ν).map Complex.ofReal := by
    ext p q; simp [sub_eq_add_neg]
  rw [hexpr, posSemidef_ofReal_add_I_smul_iff ρ.isSymm hneg]
  intro w
  have hw := (isUnsteerableAB_iff_quadForm ρ).mp h w
  have hmap : (-partSympAB μ ν).map Complex.ofReal = -(partSympAB μ ν).map Complex.ofReal := by
    ext p q; simp
  simpa [hmap, Matrix.neg_mulVec, dotProduct_neg] using hw

/-- Subsystem-swap duality between $B \to A$ and $A \to B$ Gaussian unsteerability. -/
theorem isUnsteerableBA_iff_swap {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (ρ : GaussianState (μ ⊕ ν)) :
    IsUnsteerableBA ρ ↔ IsUnsteerableAB ρ.swap := by
  rw [isUnsteerableBA_iff_quadForm, isUnsteerableAB_iff_quadForm]
  let e : (ν ⊕ μ) × Fin 2 ≃ (μ ⊕ ν) × Fin 2 :=
    Equiv.prodCongr (Equiv.sumComm ν μ) (.refl _)
  have hpart : ∀ w : (ν ⊕ μ) × Fin 2 → ℂ,
      ‖star w ⬝ᵥ (partSympAB ν μ).map Complex.ofReal *ᵥ w‖ =
        ‖star (w ∘ e.symm) ⬝ᵥ (partSympBA μ ν).map Complex.ofReal *ᵥ (w ∘ e.symm)‖ := by
    intro w
    rw [dotProduct_mulVec_skew_complex (partSympAB_transpose ν μ),
      dotProduct_mulVec_skew_complex (partSympBA_transpose μ ν),
      norm_mul, norm_mul, Complex.norm_I, mul_one, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_mul, Nat.abs_ofNat]
    congr 2
    simp only [dotProduct, Matrix.mulVec, Function.comp_apply]
    refine (Equiv.sum_comp e.symm
      (fun x ↦ (w x).re * ∑ y, partSympAB ν μ x y * (w y).im)).symm.trans ?_
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 1
    refine (Equiv.sum_comp e.symm
      (fun y ↦ partSympAB ν μ (e.symm x) y * (w y).im)).symm.trans ?_
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    congr 1
    rcases x with ⟨i | j, a⟩ <;> rcases y with ⟨k | l, b⟩ <;> simp [e]
  constructor
  · intro h w
    rw [GaussianState.swap_cov, re_dotProduct_submatrix_equiv ρ.cov e w, hpart w]
    exact h (w ∘ e.symm)
  · intro h w
    have hw := h (w ∘ e)
    have hcomp : (w ∘ e) ∘ e.symm = w := by ext p; simp
    rw [GaussianState.swap_cov, re_dotProduct_submatrix_equiv ρ.cov e (w ∘ e),
      hpart (w ∘ e), hcomp] at hw
    exact hw

/-- Product Gaussian states $\rho_A \otimes \rho_B$ are unsteerable from $A$ to $B$. -/
theorem prod_isUnsteerableAB {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (ρA : GaussianState μ) (ρB : GaussianState ν) :
    IsUnsteerableAB (ρA.prod ρB) := by
  rw [isUnsteerableAB_iff_quadForm]
  intro w
  let wA : μ × Fin 2 → ℂ := fun p ↦ w (Sum.inl p.1, p.2)
  let wB : ν × Fin 2 → ℂ := fun q ↦ w (Sum.inr q.1, q.2)
  have hA : 0 ≤ (star wA ⬝ᵥ ρA.cov.map Complex.ofReal *ᵥ wA).re := by
    rw [re_dotProduct_mulVec_ofReal]
    exact add_nonneg (ρA.cov_posSemidef.dotProduct_mulVec_nonneg _)
      (ρA.cov_posSemidef.dotProduct_mulVec_nonneg _)
  have hB : ‖star wB ⬝ᵥ (sympForm ν).map Complex.ofReal *ᵥ wB‖ ≤
      (star wB ⬝ᵥ ρB.cov.map Complex.ofReal *ᵥ wB).re :=
    (posSemidef_ofReal_add_I_smul_iff ρB.isSymm (sympForm_transpose ν)).mp ρB.uncertainty wB
  have hsplit_cov : (star w ⬝ᵥ (ρA.prod ρB).cov.map Complex.ofReal *ᵥ w).re =
      (star wA ⬝ᵥ ρA.cov.map Complex.ofReal *ᵥ wA).re +
        (star wB ⬝ᵥ ρB.cov.map Complex.ofReal *ᵥ wB).re := by
    rw [re_dotProduct_mulVec_ofReal, re_dotProduct_mulVec_ofReal, re_dotProduct_mulVec_ofReal]
    have hreal : ∀ u : (μ ⊕ ν) × Fin 2 → ℝ,
        u ⬝ᵥ (ρA.prod ρB).cov *ᵥ u =
          (fun p ↦ u (Sum.inl p.1, p.2)) ⬝ᵥ ρA.cov *ᵥ (fun p ↦ u (Sum.inl p.1, p.2)) +
            (fun q ↦ u (Sum.inr q.1, q.2)) ⬝ᵥ ρB.cov *ᵥ (fun q ↦ u (Sum.inr q.1, q.2)) := by
      intro u
      simp only [GaussianState.prod_cov, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
        Fintype.sum_sum_type, Matrix.submatrix_apply, bipartitePhaseEquiv_inl,
        bipartitePhaseEquiv_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero, zero_add]
    rw [hreal (fun p ↦ (w p).re), hreal (fun p ↦ (w p).im)]
    simp only [wA, wB]
    ring
  have hsplit_symp : star w ⬝ᵥ (partSympAB μ ν).map Complex.ofReal *ᵥ w =
      star wB ⬝ᵥ (sympForm ν).map Complex.ofReal *ᵥ wB := by
    rw [dotProduct_mulVec_skew_complex (partSympAB_transpose μ ν),
      dotProduct_mulVec_skew_complex (sympForm_transpose ν)]
    congr 2
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type,
      partSympAB_apply, sympForm_apply, zero_mul, mul_zero, Finset.sum_const_zero,
      zero_add, wB]
  rw [hsplit_cov, hsplit_symp]
  linarith

/-- Product Gaussian states $\rho_A \otimes \rho_B$ are unsteerable from $B$ to $A$. -/
theorem prod_isUnsteerableBA {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (ρA : GaussianState μ) (ρB : GaussianState ν) :
    IsUnsteerableBA (ρA.prod ρB) := by
  rw [isUnsteerableBA_iff_swap]
  have hswap : (ρA.prod ρB).swap = ρB.prod ρA := by
    ext ⟨j | i, a⟩ ⟨l | k, b⟩ <;> simp
  rw [hswap]
  exact prod_isUnsteerableAB ρB ρA

/-! ### Section II.C: Gaussian Unsteerable and Maximal Unsteerable Channels -/

/-- A bipartite Gaussian channel `φ` on `μ ⊕ ν` is Gaussian unsteerable from $A$ to $B$
(Section II.C, Eq. (6)) iff
$M + (0_{2m} \oplus i\Omega_n) - K(0_{2m} \oplus i\Omega_n)K^{\mathrm{T}} \ge 0$. -/
def IsUnsteerableChannelAB {μ ν : Type*} [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (φ : GaussianChannel (μ ⊕ ν)) : Prop :=
  (φ.noise.map Complex.ofReal +
    Complex.I • (partSympAB μ ν - φ.lin * partSympAB μ ν * φ.linᵀ).map Complex.ofReal).PosSemidef

/-- A bipartite Gaussian channel `φ` on `μ ⊕ ν` is Gaussian unsteerable from $B$ to $A$ iff
$M + (i\Omega_m \oplus 0_{2n}) - K(i\Omega_m \oplus 0_{2n})K^{\mathrm{T}} \ge 0$. -/
def IsUnsteerableChannelBA {μ ν : Type*} [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (φ : GaussianChannel (μ ⊕ ν)) : Prop :=
  (φ.noise.map Complex.ofReal +
    Complex.I • (partSympBA μ ν - φ.lin * partSympBA μ ν * φ.linᵀ).map Complex.ofReal).PosSemidef

/-- A bipartite Gaussian channel `φ` on `μ ⊕ ν` is maximal Gaussian unsteerable from $A$ to $B$
(Section II.C) iff it maps every $A \to B$ Gaussian unsteerable state to an $A \to B$ Gaussian
unsteerable state. -/
def IsMaxUnsteerableChannelAB {μ ν : Type*} [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (φ : GaussianChannel (μ ⊕ ν)) : Prop :=
  ∀ ρ : GaussianState (μ ⊕ ν), IsUnsteerableAB ρ → IsUnsteerableAB (φ.apply ρ)

/-- A bipartite Gaussian channel `φ` on `μ ⊕ ν` is maximal Gaussian unsteerable from $B$ to $A$
iff it maps every $B \to A$ Gaussian unsteerable state to a $B \to A$ Gaussian unsteerable state. -/
def IsMaxUnsteerableChannelBA {μ ν : Type*} [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (φ : GaussianChannel (μ ⊕ ν)) : Prop :=
  ∀ ρ : GaussianState (μ ⊕ ν), IsUnsteerableBA ρ → IsUnsteerableBA (φ.apply ρ)

/-- Two-way maximal Gaussian unsteerable channel predicate
$\phi \in \mathcal{GC}^{(m,n)}_{\mathcal{MUS}} =
\mathcal{GC}^{(m,n)}_{\mathcal{MUS}(A \to B)} \cup \mathcal{GC}^{(m,n)}_{\mathcal{MUS}(B \to A)}$
(Section III). -/
def IsMaxUnsteerableChannel {μ ν : Type*} [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (φ : GaussianChannel (μ ⊕ ν)) : Prop :=
  IsMaxUnsteerableChannelAB φ ∨ IsMaxUnsteerableChannelBA φ

theorem isUnsteerableChannelAB_def {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (φ : GaussianChannel (μ ⊕ ν)) :
    IsUnsteerableChannelAB φ ↔
      (φ.noise.map Complex.ofReal + Complex.I •
        (partSympAB μ ν - φ.lin * partSympAB μ ν * φ.linᵀ).map Complex.ofReal).PosSemidef := by
  rfl

theorem isUnsteerableChannelBA_def {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (φ : GaussianChannel (μ ⊕ ν)) :
    IsUnsteerableChannelBA φ ↔
      (φ.noise.map Complex.ofReal + Complex.I •
        (partSympBA μ ν - φ.lin * partSympBA μ ν * φ.linᵀ).map Complex.ofReal).PosSemidef := by
  rfl

theorem isMaxUnsteerableChannelAB_def {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (φ : GaussianChannel (μ ⊕ ν)) :
    IsMaxUnsteerableChannelAB φ ↔
      ∀ ρ : GaussianState (μ ⊕ ν), IsUnsteerableAB ρ → IsUnsteerableAB (φ.apply ρ) := by
  rfl

theorem isMaxUnsteerableChannelBA_def {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (φ : GaussianChannel (μ ⊕ ν)) :
    IsMaxUnsteerableChannelBA φ ↔
      ∀ ρ : GaussianState (μ ⊕ ν), IsUnsteerableBA ρ → IsUnsteerableBA (φ.apply ρ) := by
  rfl

theorem isMaxUnsteerableChannel_def {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (φ : GaussianChannel (μ ⊕ ν)) :
    IsMaxUnsteerableChannel φ ↔ IsMaxUnsteerableChannelAB φ ∨ IsMaxUnsteerableChannelBA φ := by
  rfl

/-- Set $\mathcal{GC}^{(m,n)}_{\mathcal{US}(A \to B)}$ of $(m+n)$-mode Gaussian unsteerable
channels from $A$ to $B$ (Section II.C). -/
def unsteerableABChannels (m n : ℕ) : Set (GaussianChannel (Fin m ⊕ Fin n)) :=
  { φ | IsUnsteerableChannelAB φ }

/-- Set $\mathcal{GC}^{(m,n)}_{\mathcal{US}(B \to A)}$ of $(m+n)$-mode Gaussian unsteerable
channels from $B$ to $A$ (Section II.C). -/
def unsteerableBAChannels (m n : ℕ) : Set (GaussianChannel (Fin m ⊕ Fin n)) :=
  { φ | IsUnsteerableChannelBA φ }

/-- Set $\mathcal{GC}^{(m,n)}_{\mathcal{MUS}(A \to B)}$ of $(m+n)$-mode maximal Gaussian
unsteerable channels from $A$ to $B$ (Section II.C). -/
def maxUnsteerableABChannels (m n : ℕ) : Set (GaussianChannel (Fin m ⊕ Fin n)) :=
  { φ | IsMaxUnsteerableChannelAB φ }

/-- Set $\mathcal{GC}^{(m,n)}_{\mathcal{MUS}(B \to A)}$ of $(m+n)$-mode maximal Gaussian
unsteerable channels from $B$ to $A$ (Section III). -/
def maxUnsteerableBAChannels (m n : ℕ) : Set (GaussianChannel (Fin m ⊕ Fin n)) :=
  { φ | IsMaxUnsteerableChannelBA φ }

/-- Set $\mathcal{GC}^{(m,n)}_{\mathcal{MUS}}$ of $(m+n)$-mode maximal Gaussian unsteerable
channels (Section III). -/
def maxUnsteerableChannels (m n : ℕ) : Set (GaussianChannel (Fin m ⊕ Fin n)) :=
  { φ | IsMaxUnsteerableChannel φ }

@[simp]
theorem mem_unsteerableABChannels_iff (m n : ℕ) (φ : GaussianChannel (Fin m ⊕ Fin n)) :
    φ ∈ unsteerableABChannels m n ↔ IsUnsteerableChannelAB φ := by
  rfl

@[simp]
theorem mem_unsteerableBAChannels_iff (m n : ℕ) (φ : GaussianChannel (Fin m ⊕ Fin n)) :
    φ ∈ unsteerableBAChannels m n ↔ IsUnsteerableChannelBA φ := by
  rfl

@[simp]
theorem mem_maxUnsteerableABChannels_iff (m n : ℕ) (φ : GaussianChannel (Fin m ⊕ Fin n)) :
    φ ∈ maxUnsteerableABChannels m n ↔ IsMaxUnsteerableChannelAB φ := by
  rfl

@[simp]
theorem mem_maxUnsteerableBAChannels_iff (m n : ℕ) (φ : GaussianChannel (Fin m ⊕ Fin n)) :
    φ ∈ maxUnsteerableBAChannels m n ↔ IsMaxUnsteerableChannelBA φ := by
  rfl

@[simp]
theorem mem_maxUnsteerableChannels_iff (m n : ℕ) (φ : GaussianChannel (Fin m ⊕ Fin n)) :
    φ ∈ maxUnsteerableChannels m n ↔ IsMaxUnsteerableChannel φ := by
  rfl

theorem maxUnsteerableChannels_eq_union (m n : ℕ) :
    maxUnsteerableChannels m n = maxUnsteerableABChannels m n ∪ maxUnsteerableBAChannels m n := by
  rfl

/-- The bipartite identity Gaussian channel $\phi(I, 0, 0)$ belongs to
$\mathcal{GC}^{(m,n)}_{\mathcal{US}(A \to B)}$ (Section II.C). -/
theorem id_isUnsteerableChannelAB (μ ν : Type*)
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν] :
    IsUnsteerableChannelAB (GaussianChannel.id (μ ⊕ ν)) := by
  rw [isUnsteerableChannelAB_def, GaussianChannel.id_lin, GaussianChannel.id_noise]
  have hzero : (0 : Matrix ((μ ⊕ ν) × Fin 2) ((μ ⊕ ν) × Fin 2) ℝ).map Complex.ofReal +
      Complex.I • (partSympAB μ ν - 1 * partSympAB μ ν * 1ᵀ).map Complex.ofReal = 0 := by
    ext p q; simp
  rw [hzero]
  exact Matrix.PosSemidef.zero

/-- Every $A \to B$ Gaussian unsteerable channel is maximal $A \to B$ Gaussian unsteerable:
$\mathcal{GC}^{(m,n)}_{\mathcal{US}(A \to B)} \subseteq
\mathcal{GC}^{(m,n)}_{\mathcal{MUS}(A \to B)}$ (Section II.C). -/
theorem IsUnsteerableChannelAB.to_maxUnsteerableChannelAB {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    {φ : GaussianChannel (μ ⊕ ν)} (hφ : IsUnsteerableChannelAB φ) :
    IsMaxUnsteerableChannelAB φ := by
  intro ρ hρ
  rw [isUnsteerableAB_iff_quadForm] at hρ ⊢
  have hch := (posSemidef_ofReal_add_I_smul_iff φ.isSymm
    (skew_sub_conj (partSympAB_transpose μ ν) φ.lin)).mp hφ
  intro w
  have hw_ch := hch w
  have hw_ρ := hρ (φ.linᵀ.map Complex.ofReal *ᵥ w)
  have hquad := quadForm_mul_transpose φ.lin ρ.cov w
  have hquad_symp := quadForm_mul_transpose φ.lin (partSympAB μ ν) w
  have hsplit_symp : star w ⬝ᵥ (partSympAB μ ν).map Complex.ofReal *ᵥ w =
      star w ⬝ᵥ (φ.lin * partSympAB μ ν * φ.linᵀ).map Complex.ofReal *ᵥ w +
        star w ⬝ᵥ (partSympAB μ ν - φ.lin * partSympAB μ ν * φ.linᵀ).map Complex.ofReal *ᵥ w := by
    have hmap : (partSympAB μ ν).map Complex.ofReal =
        (φ.lin * partSympAB μ ν * φ.linᵀ).map Complex.ofReal +
          (partSympAB μ ν - φ.lin * partSympAB μ ν * φ.linᵀ).map Complex.ofReal := by
      ext p q; simp
    rw [hmap, Matrix.add_mulVec, dotProduct_add]
  have hnorm_le : ‖star w ⬝ᵥ (partSympAB μ ν).map Complex.ofReal *ᵥ w‖ ≤
      ‖star (φ.linᵀ.map Complex.ofReal *ᵥ w) ⬝ᵥ
          (partSympAB μ ν).map Complex.ofReal *ᵥ (φ.linᵀ.map Complex.ofReal *ᵥ w)‖ +
        ‖star w ⬝ᵥ
          (partSympAB μ ν - φ.lin * partSympAB μ ν * φ.linᵀ).map Complex.ofReal *ᵥ w‖ := by
    rw [hsplit_symp, ← hquad_symp]
    exact norm_add_le _ _
  have hre_cov : (star w ⬝ᵥ (φ.apply ρ).cov.map Complex.ofReal *ᵥ w).re =
      (star (φ.linᵀ.map Complex.ofReal *ᵥ w) ⬝ᵥ ρ.cov.map Complex.ofReal *ᵥ
        (φ.linᵀ.map Complex.ofReal *ᵥ w)).re +
        (star w ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ w).re := by
    have hmap : (φ.apply ρ).cov.map Complex.ofReal =
        (φ.lin * ρ.cov * φ.linᵀ).map Complex.ofReal + φ.noise.map Complex.ofReal := by
      ext p q; simp [GaussianChannel.apply_cov]
    rw [hmap, Matrix.add_mulVec, dotProduct_add, Complex.add_re, hquad]
  linarith

theorem IsMaxUnsteerableChannelAB.comp {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    {ψ φ : GaussianChannel (μ ⊕ ν)}
    (hψ : IsMaxUnsteerableChannelAB ψ) (hφ : IsMaxUnsteerableChannelAB φ) :
    IsMaxUnsteerableChannelAB (ψ.comp φ) := by
  intro ρ hρ
  rw [GaussianChannel.comp_apply]
  exact hψ _ (hφ ρ hρ)

/-! ### Section III: Steering-Annihilating and Steering-Breaking Channels -/

/-- A bipartite Gaussian channel `φ` on `μ ⊕ ν` is steering-annihilating from $A$ to $B$
(Section III) iff it maps every bipartite Gaussian state into an $A \to B$ unsteerable state. -/
def IsSteeringAnnihilatingAB {μ ν : Type*} [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (φ : GaussianChannel (μ ⊕ ν)) : Prop :=
  ∀ ρ : GaussianState (μ ⊕ ν), IsUnsteerableAB (φ.apply ρ)

/-- A bipartite Gaussian channel `φ` on `μ ⊕ ν` is steering-annihilating from $B$ to $A$
(Section III) iff it maps every bipartite Gaussian state into a $B \to A$ unsteerable state. -/
def IsSteeringAnnihilatingBA {μ ν : Type*} [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (φ : GaussianChannel (μ ⊕ ν)) : Prop :=
  ∀ ρ : GaussianState (μ ⊕ ν), IsUnsteerableBA (φ.apply ρ)

/-- Definition 1 (`\label{def4}`, Section III): a bipartite Gaussian channel `φ` on `μ ⊕ ν` is
Gaussian steering-annihilating iff it sends all bipartite Gaussian states into $A \to B$
Gaussian unsteerable states or sends all bipartite Gaussian states into $B \to A$ Gaussian
unsteerable states. -/
def IsSteeringAnnihilating {μ ν : Type*} [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (φ : GaussianChannel (μ ⊕ ν)) : Prop :=
  IsSteeringAnnihilatingAB φ ∨ IsSteeringAnnihilatingBA φ

/-- An $m$-mode Gaussian channel `ψ` on `μ` is steering-breaking from $A$ to $B$ (Section III) iff
for every $n$-mode ancillary system `Fin n` and every $(m+n)$-mode Gaussian state `ρ`,
$(\psi \otimes I_n)(\rho)$ is Gaussian unsteerable from $A$ to $B$. -/
def IsSteeringBreakingAB {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ψ : GaussianChannel μ) : Prop :=
  ∀ (n : ℕ) (ρ : GaussianState (μ ⊕ Fin n)), IsUnsteerableAB ((ψ.tensorId (Fin n)).apply ρ)

/-- An $m$-mode Gaussian channel `ψ` on `μ` is steering-breaking from $B$ to $A$ (Section III) iff
for every $n$-mode ancillary system `Fin n` and every $(m+n)$-mode Gaussian state `ρ`,
$(\psi \otimes I_n)(\rho)$ is Gaussian unsteerable from $B$ to $A$. -/
def IsSteeringBreakingBA {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ψ : GaussianChannel μ) : Prop :=
  ∀ (n : ℕ) (ρ : GaussianState (μ ⊕ Fin n)), IsUnsteerableBA ((ψ.tensorId (Fin n)).apply ρ)

/-- Definition 2 (`\label{def41}`, Section III): a Gaussian channel `ψ` on `μ` is Gaussian
steering-breaking iff $\psi \in \mathcal{GC}_{\mathcal{SB}(A \to B)} \cup
\mathcal{GC}_{\mathcal{SB}(B \to A)}$. -/
def IsSteeringBreaking {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ψ : GaussianChannel μ) : Prop :=
  IsSteeringBreakingAB ψ ∨ IsSteeringBreakingBA ψ

theorem isSteeringAnnihilatingAB_def {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (φ : GaussianChannel (μ ⊕ ν)) :
    IsSteeringAnnihilatingAB φ ↔ ∀ ρ : GaussianState (μ ⊕ ν), IsUnsteerableAB (φ.apply ρ) := by
  rfl

theorem isSteeringAnnihilatingBA_def {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (φ : GaussianChannel (μ ⊕ ν)) :
    IsSteeringAnnihilatingBA φ ↔ ∀ ρ : GaussianState (μ ⊕ ν), IsUnsteerableBA (φ.apply ρ) := by
  rfl

theorem isSteeringAnnihilating_def {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (φ : GaussianChannel (μ ⊕ ν)) :
    IsSteeringAnnihilating φ ↔ IsSteeringAnnihilatingAB φ ∨ IsSteeringAnnihilatingBA φ := by
  rfl

theorem isSteeringBreakingAB_def {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ψ : GaussianChannel μ) :
    IsSteeringBreakingAB ψ ↔
      ∀ (n : ℕ) (ρ : GaussianState (μ ⊕ Fin n)),
        IsUnsteerableAB ((ψ.tensorId (Fin n)).apply ρ) := by
  rfl

theorem isSteeringBreakingBA_def {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ψ : GaussianChannel μ) :
    IsSteeringBreakingBA ψ ↔
      ∀ (n : ℕ) (ρ : GaussianState (μ ⊕ Fin n)),
        IsUnsteerableBA ((ψ.tensorId (Fin n)).apply ρ) := by
  rfl

theorem isSteeringBreaking_def {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ψ : GaussianChannel μ) :
    IsSteeringBreaking ψ ↔ IsSteeringBreakingAB ψ ∨ IsSteeringBreakingBA ψ := by
  rfl

/-- Set $\mathcal{GC}^{(m,n)}_{\mathcal{SA}(A \to B)}$ of $(m+n)$-mode Gaussian
steering-annihilating channels from $A$ to $B$ (Section III). -/
def steeringAnnihilatingABChannels (m n : ℕ) : Set (GaussianChannel (Fin m ⊕ Fin n)) :=
  { φ | IsSteeringAnnihilatingAB φ }

/-- Set $\mathcal{GC}^{(m,n)}_{\mathcal{SA}(B \to A)}$ of $(m+n)$-mode Gaussian
steering-annihilating channels from $B$ to $A$ (Section III). -/
def steeringAnnihilatingBAChannels (m n : ℕ) : Set (GaussianChannel (Fin m ⊕ Fin n)) :=
  { φ | IsSteeringAnnihilatingBA φ }

/-- Set $\mathcal{GC}^{(m,n)}_{\mathcal{SA}}$ of $(m+n)$-mode Gaussian steering-annihilating
channels (Section III). -/
def steeringAnnihilatingChannels (m n : ℕ) : Set (GaussianChannel (Fin m ⊕ Fin n)) :=
  { φ | IsSteeringAnnihilating φ }

/-- Set $\mathcal{GC}^{(\mu)}_{\mathcal{SB}(A \to B)}$ of Gaussian steering-breaking channels
from $A$ to $B$ on mode space `μ` (Section III). -/
def steeringBreakingABChannels (μ : Type*) [Fintype μ] [DecidableEq μ] :
    Set (GaussianChannel μ) :=
  { ψ | IsSteeringBreakingAB ψ }

/-- Set $\mathcal{GC}^{(\mu)}_{\mathcal{SB}(B \to A)}$ of Gaussian steering-breaking channels
from $B$ to $A$ on mode space `μ` (Section III). -/
def steeringBreakingBAChannels (μ : Type*) [Fintype μ] [DecidableEq μ] :
    Set (GaussianChannel μ) :=
  { ψ | IsSteeringBreakingBA ψ }

/-- Set $\mathcal{GC}^{(\mu)}_{\mathcal{SB}}$ of Gaussian steering-breaking channels on mode space
`μ` (Section III). -/
def steeringBreakingChannels (μ : Type*) [Fintype μ] [DecidableEq μ] :
    Set (GaussianChannel μ) :=
  { ψ | IsSteeringBreaking ψ }

@[simp]
theorem mem_steeringAnnihilatingABChannels_iff (m n : ℕ) (φ : GaussianChannel (Fin m ⊕ Fin n)) :
    φ ∈ steeringAnnihilatingABChannels m n ↔ IsSteeringAnnihilatingAB φ := by
  rfl

@[simp]
theorem mem_steeringAnnihilatingBAChannels_iff (m n : ℕ) (φ : GaussianChannel (Fin m ⊕ Fin n)) :
    φ ∈ steeringAnnihilatingBAChannels m n ↔ IsSteeringAnnihilatingBA φ := by
  rfl

@[simp]
theorem mem_steeringAnnihilatingChannels_iff (m n : ℕ) (φ : GaussianChannel (Fin m ⊕ Fin n)) :
    φ ∈ steeringAnnihilatingChannels m n ↔ IsSteeringAnnihilating φ := by
  rfl

@[simp]
theorem mem_steeringBreakingABChannels_iff {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ψ : GaussianChannel μ) :
    ψ ∈ steeringBreakingABChannels μ ↔ IsSteeringBreakingAB ψ := by
  rfl

@[simp]
theorem mem_steeringBreakingBAChannels_iff {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ψ : GaussianChannel μ) :
    ψ ∈ steeringBreakingBAChannels μ ↔ IsSteeringBreakingBA ψ := by
  rfl

@[simp]
theorem mem_steeringBreakingChannels_iff {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ψ : GaussianChannel μ) :
    ψ ∈ steeringBreakingChannels μ ↔ IsSteeringBreaking ψ := by
  rfl

theorem steeringAnnihilatingChannels_eq_union (m n : ℕ) :
    steeringAnnihilatingChannels m n =
      steeringAnnihilatingABChannels m n ∪ steeringAnnihilatingBAChannels m n := by
  rfl

theorem steeringBreakingChannels_eq_union (μ : Type*) [Fintype μ] [DecidableEq μ] :
    steeringBreakingChannels μ =
      steeringBreakingABChannels μ ∪ steeringBreakingBAChannels μ := by
  rfl

/-- Squeezed Choi-type bipartite Gaussian state
$\rho_{\phi, r} = (\phi \otimes I_H)(|\psi_r\rangle\langle\psi_r|)$ associated with a Gaussian
channel `φ` and squeezing parameter $r \in \mathbb{R}$ (Section III, before Theorem 7). -/
noncomputable def choiSqueezedState {μ : Type*} [Fintype μ] [DecidableEq μ]
    (φ : GaussianChannel μ) (r : ℝ) : GaussianState (μ ⊕ μ) :=
  (φ.tensorId μ).apply (GaussianState.twoModeSqueezed μ r)

theorem choiSqueezedState_def {μ : Type*} [Fintype μ] [DecidableEq μ]
    (φ : GaussianChannel μ) (r : ℝ) :
    choiSqueezedState φ r = (φ.tensorId μ).apply (GaussianState.twoModeSqueezed μ r) := by
  rfl

/-! ### Section IV: Gaussian Unsteerable and Maximal Unsteerable Superchannels -/

/-- A bipartite Gaussian superchannel `Φ` on `μ ⊕ ν` is Gaussian unsteerable from $A$ to $B$
(Section IV) iff it maps every $A \to B$ Gaussian unsteerable channel into an $A \to B$ Gaussian
unsteerable channel. -/
def IsUnsteerableSuperchannelAB {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (Φ : GaussianSuperchannel (μ ⊕ ν)) : Prop :=
  ∀ φ : GaussianChannel (μ ⊕ ν),
    IsUnsteerableChannelAB φ → IsUnsteerableChannelAB (Φ.apply φ)

/-- A bipartite Gaussian superchannel `Φ` on `μ ⊕ ν` is maximal Gaussian unsteerable from $A$ to
$B$ (Section IV) iff it maps every maximal $A \to B$ Gaussian unsteerable channel into a maximal
$A \to B$ Gaussian unsteerable channel. -/
def IsMaxUnsteerableSuperchannelAB {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (Φ : GaussianSuperchannel (μ ⊕ ν)) : Prop :=
  ∀ φ : GaussianChannel (μ ⊕ ν),
    IsMaxUnsteerableChannelAB φ → IsMaxUnsteerableChannelAB (Φ.apply φ)

theorem isUnsteerableSuperchannelAB_def {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (Φ : GaussianSuperchannel (μ ⊕ ν)) :
    IsUnsteerableSuperchannelAB Φ ↔
      ∀ φ : GaussianChannel (μ ⊕ ν),
        IsUnsteerableChannelAB φ → IsUnsteerableChannelAB (Φ.apply φ) := by
  rfl

theorem isMaxUnsteerableSuperchannelAB_def {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (Φ : GaussianSuperchannel (μ ⊕ ν)) :
    IsMaxUnsteerableSuperchannelAB Φ ↔
      ∀ φ : GaussianChannel (μ ⊕ ν),
        IsMaxUnsteerableChannelAB φ → IsMaxUnsteerableChannelAB (Φ.apply φ) := by
  rfl

/-- Set $\mathcal{GSC}^{(m,n)}_{\mathcal{US}(A \to B)}$ of $(m+n)$-mode Gaussian unsteerable
superchannels from $A$ to $B$ (Section IV). -/
def unsteerableABSuperchannels (m n : ℕ) : Set (GaussianSuperchannel (Fin m ⊕ Fin n)) :=
  { Φ | IsUnsteerableSuperchannelAB Φ }

/-- Set $\mathcal{GSC}^{(m,n)}_{\mathcal{MUS}(A \to B)}$ of $(m+n)$-mode maximal Gaussian
unsteerable superchannels from $A$ to $B$ (Section IV). -/
def maxUnsteerableABSuperchannels (m n : ℕ) : Set (GaussianSuperchannel (Fin m ⊕ Fin n)) :=
  { Φ | IsMaxUnsteerableSuperchannelAB Φ }

@[simp]
theorem mem_unsteerableABSuperchannels_iff (m n : ℕ)
    (Φ : GaussianSuperchannel (Fin m ⊕ Fin n)) :
    Φ ∈ unsteerableABSuperchannels m n ↔ IsUnsteerableSuperchannelAB Φ := by
  rfl

@[simp]
theorem mem_maxUnsteerableABSuperchannels_iff (m n : ℕ)
    (Φ : GaussianSuperchannel (Fin m ⊕ Fin n)) :
    Φ ∈ maxUnsteerableABSuperchannels m n ↔ IsMaxUnsteerableSuperchannelAB Φ := by
  rfl

end

end Papers.arxiv_2511_05003
