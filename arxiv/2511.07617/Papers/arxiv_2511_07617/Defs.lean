module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szilárd Szalay, "The three kinds of
   three-qubit entanglement", arXiv:2511.07617 (v3), https://arxiv.org/abs/2511.07617v3, DOI:
   https://doi.org/10.22331/q-2026-10-22-2242. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Quantum.Concurrence
public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Core Definitions for Three-Qubit Entanglement Measures

Defines the three-qubit Hilbert space, reduced states, local unitary/special-linear/general-linear
actions, antisymmetric spin-flip form, two-qubit concurrence warmup, Cayley hyperdeterminant and
three-tangle $\tau$, cubic tensor $T$ and $W$-entanglement measure $\omega$, quadratic tensors
$\gamma_a$ and bipartite concurrences $c_{a|bc}$, algebraically independent $\mathrm{LU}$
invariants $I_0, I_a, I_4, I_5$, SLOCC canonical representatives, and pure LOCC entanglement
monotonicity.

## Main declarations

- `Papers.arxiv_2511_07617.TwoQubitVec`, `Papers.arxiv_2511_07617.ThreeQubitVec`,
  `Papers.arxiv_2511_07617.qubitSpaceEquiv`
- `Papers.arxiv_2511_07617.densityOp`, `Papers.arxiv_2511_07617.reduced₁`,
  `Papers.arxiv_2511_07617.reduced₂`, `Papers.arxiv_2511_07617.localAction`,
  `Papers.arxiv_2511_07617.LUEquiv`, `Papers.arxiv_2511_07617.LSLEquiv`,
  `Papers.arxiv_2511_07617.LGLEquiv`
- `Papers.arxiv_2511_07617.epsilon`, `Papers.arxiv_2511_07617.spinFlip₂`,
  `Papers.arxiv_2511_07617.spinFlip₃`, `Papers.arxiv_2511_07617.twoQubitQuadForm`,
  `Papers.arxiv_2511_07617.twoQubitConcurrence`, `Papers.arxiv_2511_07617.bellVec`
- `Papers.arxiv_2511_07617.quarticForm`, `Papers.arxiv_2511_07617.cayleyHyperdet`,
  `Papers.arxiv_2511_07617.threeTangle`, `Papers.arxiv_2511_07617.cubicTensor`,
  `Papers.arxiv_2511_07617.wMeasure`, `Papers.arxiv_2511_07617.quadTensor`,
  `Papers.arxiv_2511_07617.concurrence`
- `Papers.arxiv_2511_07617.invI₀`, `Papers.arxiv_2511_07617.invI`,
  `Papers.arxiv_2511_07617.invI₄`, `Papers.arxiv_2511_07617.invI₅`
- `Papers.arxiv_2511_07617.SLOCCClass`, `Papers.arxiv_2511_07617.sloccRep`,
  `Papers.arxiv_2511_07617.InSLOCCClass`
- `Papers.arxiv_2511_07617.IsSinglePartyKraus`, `Papers.arxiv_2511_07617.PureLOCCProtocol`,
  `Papers.arxiv_2511_07617.IsEntanglementMonotone`

## Source correspondence

Corresponds to `3qbW.tex` (`arXiv:2511.07617v3`):
- Section 2 (`\label{sec:3qb}`, lines 215--548): `\eqref{eq:SLOCCrepr}`--`\eqref{eq:invsI}`.
- Appendix A.1 (`\label{sec:Proofs.i}`, lines 921--945): `\eqref{eq:pureentmon}`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix

namespace Papers.arxiv_2511_07617

/-! ### 1. Qubit Spaces, Basis Vectors, and Reduced Density Operators -/

/-- The two-qubit Hilbert space $\mathcal{H}_1 \otimes \mathcal{H}_2 \cong \mathbb{C}^2 \otimes
\mathbb{C}^2$ realized as `EuclideanSpace ℂ (Fin 2 × Fin 2)`. -/
abbrev TwoQubitVec : Type :=
  EuclideanSpace ℂ (Fin 2 × Fin 2)

/-- The three-qubit Hilbert space $\mathcal{H}_1 \otimes \mathcal{H}_2 \otimes \mathcal{H}_3$
realized as `EuclideanSpace ℂ (Fin 3 → Fin 2)`. -/
abbrev ThreeQubitVec : Type :=
  EuclideanSpace ℂ (Fin 3 → Fin 2)

/-- Equivalence identifying a single Boolean qubit index with `Fin 2`. -/
def boolFinTwoEquiv : Bool ≃ Fin 2 :=
  finTwoEquiv.symm

@[simp, grind =]
lemma boolFinTwoEquiv_false : boolFinTwoEquiv false = 0 := by rfl

@[simp, grind =]
lemma boolFinTwoEquiv_true : boolFinTwoEquiv true = 1 := by rfl

@[simp, grind =]
lemma boolFinTwoEquiv_symm_zero : boolFinTwoEquiv.symm 0 = false := by rfl

@[simp, grind =]
lemma boolFinTwoEquiv_symm_one : boolFinTwoEquiv.symm 1 = true := by rfl

/-- Canonical unitary isomorphism between `QuantumInformation.QubitSpace 3` and
`ThreeQubitVec`. -/
def qubitSpaceEquiv : QuantumInformation.QubitSpace 3 ≃ₗᵢ[ℂ] ThreeQubitVec :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.piCongrRight fun _ ↦ boolFinTwoEquiv)

lemma qubitSpaceEquiv_def :
    qubitSpaceEquiv =
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.piCongrRight fun _ ↦ boolFinTwoEquiv) := by
  rfl

@[simp, grind =]
lemma qubitSpaceEquiv_apply (ψ : QuantumInformation.QubitSpace 3) (σ : Fin 3 → Fin 2) :
    (qubitSpaceEquiv ψ).ofLp σ = ψ.ofLp (fun a ↦ boolFinTwoEquiv.symm (σ a)) := by
  rfl

@[simp, grind =]
lemma qubitSpaceEquiv_symm_apply (ψ : ThreeQubitVec) (x : Fin 3 → Bool) :
    (qubitSpaceEquiv.symm ψ).ofLp x = ψ.ofLp (fun a ↦ boolFinTwoEquiv (x a)) := by
  simp [qubitSpaceEquiv_def]
  rfl

/-- Index triple `![i, j, k] : Fin 3 → Fin 2` for three-qubit computational basis states. -/
abbrev idx₃ (i j k : Fin 2) : Fin 3 → Fin 2 := ![i, j, k]

/-- Computational basis ket $|ij\rangle \in \mathrm{TwoQubitVec}$. -/
def ket₂ (i j : Fin 2) : TwoQubitVec :=
  EuclideanSpace.single (i, j) 1

lemma ket₂_def (i j : Fin 2) : ket₂ i j = EuclideanSpace.single (i, j) 1 := by rfl

@[simp, grind =]
lemma ket₂_apply (i j i' j' : Fin 2) :
    (ket₂ i j).ofLp (i', j') = if (i', j') = (i, j) then 1 else 0 := by
  simp [ket₂_def]

/-- Computational basis ket $|ijk\rangle \in \mathrm{ThreeQubitVec}$. -/
def ket₃ (i j k : Fin 2) : ThreeQubitVec :=
  EuclideanSpace.single (idx₃ i j k) 1

lemma ket₃_def (i j k : Fin 2) : ket₃ i j k = EuclideanSpace.single (idx₃ i j k) 1 := by rfl

@[simp, grind =]
lemma ket₃_apply (i j k : Fin 2) (σ : Fin 3 → Fin 2) :
    (ket₃ i j k).ofLp σ = if σ = idx₃ i j k then 1 else 0 := by
  simp [ket₃_def]

/-- The unnormalized rank-one density operator $\rho = |\psi\rangle\langle\psi|$ of a three-qubit
vector $\psi$. -/
def densityOp (ψ : ThreeQubitVec) : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ :=
  Matrix.pureStateDensity ψ

lemma densityOp_def (ψ : ThreeQubitVec) : densityOp ψ = Matrix.pureStateDensity ψ := by rfl

@[simp, grind =]
lemma densityOp_apply (ψ : ThreeQubitVec) (σ τ : Fin 3 → Fin 2) :
    densityOp ψ σ τ = ψ.ofLp σ * star (ψ.ofLp τ) := by
  simp [densityOp_def, Matrix.pureStateDensity_apply]

/-- The single-qubit reduced operator $\rho_a = \mathrm{tr}_{bc}(\rho)$ on qubit
$a \in \{0, 1, 2\}$. -/
def reduced₁ (a : Fin 3) (ψ : ThreeQubitVec) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.marginal a (densityOp ψ)

lemma reduced₁_def (a : Fin 3) (ψ : ThreeQubitVec) :
    reduced₁ a ψ = Matrix.marginal a (densityOp ψ) := by
  rfl

/-- The two-qubit reduced operator $\rho_{bc} = \mathrm{tr}_a(\rho)$ obtained by tracing out qubit
$a \in \{0, 1, 2\}$. -/
def reduced₂ (a : Fin 3) (ψ : ThreeQubitVec) :
    Matrix ({j : Fin 3 // j ≠ a} → Fin 2) ({j : Fin 3 // j ≠ a} → Fin 2) ℂ :=
  (Matrix.sitePerm a (densityOp ψ)).partialTraceRight

lemma reduced₂_def (a : Fin 3) (ψ : ThreeQubitVec) :
    reduced₂ a ψ = (Matrix.sitePerm a (densityOp ψ)).partialTraceRight := by
  rfl

/-! ### 2. Local Tensor Actions and SLOCC / LU / LSL Equivalence -/

/-- Local linear action $(A_0 \otimes A_1 \otimes A_2)|\psi\rangle$ of a triple of single-qubit
operators `A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ`. -/
def localAction (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (ψ : ThreeQubitVec) : ThreeQubitVec :=
  WithLp.toLp 2 ((Matrix.piIsometry A) *ᵥ ψ.ofLp)

lemma localAction_def (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (ψ : ThreeQubitVec) :
    localAction A ψ = WithLp.toLp 2 ((Matrix.piIsometry A) *ᵥ ψ.ofLp) := by
  rfl

@[simp, grind =]
lemma localAction_apply (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (ψ : ThreeQubitVec)
    (σ : Fin 3 → Fin 2) :
    (localAction A ψ).ofLp σ = ∑ τ : Fin 3 → Fin 2, (∏ a : Fin 3, A a (σ a) (τ a)) * ψ.ofLp τ := by
  simp [localAction_def, Matrix.mulVec, dotProduct]

/-- Single-qubit local action $(A \otimes \mathbb{I}_{bc})|\psi\rangle$ acting on qubit $a$. -/
def singleLocalOp (a : Fin 3) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun b ↦ if b = a then A else 1

lemma singleLocalOp_def (a : Fin 3) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    singleLocalOp a A = fun b ↦ if b = a then A else 1 := by
  rfl

@[simp, grind =]
lemma singleLocalOp_self (a : Fin 3) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    singleLocalOp a A a = A := by
  simp [singleLocalOp_def]

@[simp, grind =]
lemma singleLocalOp_ne {a b : Fin 3} (hba : b ≠ a) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    singleLocalOp a A b = 1 := by
  simp [singleLocalOp_def, hba]

/-- Local linear action $(A_1 \otimes A_2)|\phi\rangle$ on a two-qubit vector. -/
def localAction₂ (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℂ) (φ : TwoQubitVec) : TwoQubitVec :=
  WithLp.toLp 2 ((A₁ ⊗ₖ A₂) *ᵥ φ.ofLp)

lemma localAction₂_def (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℂ) (φ : TwoQubitVec) :
    localAction₂ A₁ A₂ φ = WithLp.toLp 2 ((A₁ ⊗ₖ A₂) *ᵥ φ.ofLp) := by
  rfl

@[simp, grind =]
lemma localAction₂_apply (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℂ) (φ : TwoQubitVec) (i j : Fin 2) :
    (localAction₂ A₁ A₂ φ).ofLp (i, j) =
      ∑ p : Fin 2 × Fin 2, A₁ i p.1 * A₂ j p.2 * φ.ofLp p := by
  simp [localAction₂_def, Matrix.mulVec, dotProduct]

/-- Local unitary equivalence ($\mathrm{LU} = \mathrm{U}(2)^{\times 3}$) of two three-qubit
vectors. -/
def LUEquiv (ψ φ : ThreeQubitVec) : Prop :=
  ∃ U : Fin 3 → Matrix.unitaryGroup (Fin 2) ℂ,
    ψ = localAction (fun a ↦ (U a : Matrix (Fin 2) (Fin 2) ℂ)) φ

lemma lUEquiv_iff (ψ φ : ThreeQubitVec) :
    LUEquiv ψ φ ↔ ∃ U : Fin 3 → Matrix.unitaryGroup (Fin 2) ℂ,
      ψ = localAction (fun a ↦ (U a : Matrix (Fin 2) (Fin 2) ℂ)) φ :=
  Iff.rfl

/-- Local special linear equivalence ($\mathrm{LSL} = \mathrm{SL}(2, \mathbb{C})^{\times 3}$)
of two three-qubit vectors. -/
def LSLEquiv (ψ φ : ThreeQubitVec) : Prop :=
  ∃ A : Fin 3 → Matrix.SpecialLinearGroup (Fin 2) ℂ,
    ψ = localAction (fun a ↦ (A a : Matrix (Fin 2) (Fin 2) ℂ)) φ

lemma lSLEquiv_iff (ψ φ : ThreeQubitVec) :
    LSLEquiv ψ φ ↔ ∃ A : Fin 3 → Matrix.SpecialLinearGroup (Fin 2) ℂ,
      ψ = localAction (fun a ↦ (A a : Matrix (Fin 2) (Fin 2) ℂ)) φ :=
  Iff.rfl

/-- Local general linear (SLOCC) equivalence
($\mathrm{LGL} = \mathrm{GL}(2, \mathbb{C})^{\times 3}$) of two three-qubit vectors. -/
def LGLEquiv (ψ φ : ThreeQubitVec) : Prop :=
  ∃ A : Fin 3 → GL (Fin 2) ℂ,
    ψ = localAction (fun a ↦ (A a : Matrix (Fin 2) (Fin 2) ℂ)) φ

lemma lGLEquiv_iff (ψ φ : ThreeQubitVec) :
    LGLEquiv ψ φ ↔ ∃ A : Fin 3 → GL (Fin 2) ℂ,
      ψ = localAction (fun a ↦ (A a : Matrix (Fin 2) (Fin 2) ℂ)) φ :=
  Iff.rfl

/-- Action of a permutation $\pi \in S_3$ of the three qubits on a three-qubit vector. -/
def permAction (π : Equiv.Perm (Fin 3)) (ψ : ThreeQubitVec) : ThreeQubitVec :=
  WithLp.toLp 2 (fun σ ↦ ψ.ofLp (σ ∘ π))

lemma permAction_def (π : Equiv.Perm (Fin 3)) (ψ : ThreeQubitVec) :
    permAction π ψ = WithLp.toLp 2 (fun σ ↦ ψ.ofLp (σ ∘ π)) := by
  rfl

@[simp, grind =]
lemma permAction_apply (π : Equiv.Perm (Fin 3)) (ψ : ThreeQubitVec) (σ : Fin 3 → Fin 2) :
    (permAction π ψ).ofLp σ = ψ.ofLp (σ ∘ π) := by
  rfl

/-! ### 3. Antisymmetric Spin-Flip Form and Two-Qubit Warmup -/

/-- The $2 \times 2$ antisymmetric tensor $\epsilon_{01} = 1$, $\epsilon_{10} = -1$,
$\epsilon_{00} = \epsilon_{11} = 0$. -/
def epsilon (i j : Fin 2) : ℂ :=
  if i = j then 0 else if i = 0 then 1 else -1

lemma epsilon_def (i j : Fin 2) :
    epsilon i j = if i = j then 0 else if i = 0 then 1 else -1 := by
  rfl

@[simp, grind =] lemma epsilon_zero_zero : epsilon 0 0 = 0 := by rfl
@[simp, grind =] lemma epsilon_zero_one : epsilon 0 1 = 1 := by rfl
@[simp, grind =] lemma epsilon_one_zero : epsilon 1 0 = -1 := by rfl
@[simp, grind =] lemma epsilon_one_one : epsilon 1 1 = 0 := by rfl

/-- Spin-flipped two-qubit vector $|\tilde{\phi}\rangle = (\epsilon_1 \otimes \epsilon_2)
\sum_{ij} \overline{\phi^{ij}} |ij\rangle = -(\sigma_y \otimes \sigma_y)\overline{\phi}$,
reusing the canonical `QuantumInformation.twoQubitSpinFlip`. -/
abbrev spinFlip₂ (φ : TwoQubitVec) : TwoQubitVec :=
  -QuantumInformation.twoQubitSpinFlip φ

/-- Spin-flipped three-qubit vector $|\tilde{\psi}\rangle = (\epsilon_1 \otimes \epsilon_2 \otimes
\epsilon_3) \sum_{ijk} \overline{\psi^{ijk}} |ijk\rangle$. -/
def spinFlip₃ (ψ : ThreeQubitVec) : ThreeQubitVec :=
  WithLp.toLp 2 fun σ ↦
    ∑ τ : Fin 3 → Fin 2, (∏ a : Fin 3, epsilon (σ a) (τ a)) * star (ψ.ofLp τ)

lemma spinFlip₃_def (ψ : ThreeQubitVec) :
    spinFlip₃ ψ = WithLp.toLp 2 fun σ ↦
      ∑ τ : Fin 3 → Fin 2, (∏ a : Fin 3, epsilon (σ a) (τ a)) * star (ψ.ofLp τ) := by
  rfl

@[simp, grind =]
lemma spinFlip₃_apply (ψ : ThreeQubitVec) (σ : Fin 3 → Fin 2) :
    (spinFlip₃ ψ).ofLp σ =
      ∑ τ : Fin 3 → Fin 2, (∏ a : Fin 3, epsilon (σ a) (τ a)) * star (ψ.ofLp τ) := by
  rfl

/-- The two-qubit quadratic form $q(\phi) = 2 \det(\phi) = \langle \tilde{\phi} | \phi \rangle$,
reusing `-QuantumInformation.twoQubitSpinFlipAmplitude`. -/
abbrev twoQubitQuadForm (φ : TwoQubitVec) : ℂ :=
  -QuantumInformation.twoQubitSpinFlipAmplitude φ

lemma twoQubitQuadForm_def (φ : TwoQubitVec) :
    twoQubitQuadForm φ = 2 * (Matrix.unflattenBipartite φ.ofLp).det := by
  dsimp only [twoQubitQuadForm]
  rw [QuantumInformation.twoQubitSpinFlipAmplitude_eq, Matrix.det_fin_two]
  simp only [Matrix.unflattenBipartite_apply]
  ring

/-- The two-qubit pure-state concurrence $c_{1|2}(\phi) = |q(\phi)| = 2|\det(\phi)|$,
reusing the canonical `QuantumInformation.twoQubitConcurrence`. -/
abbrev twoQubitConcurrence : TwoQubitVec → ℝ :=
  QuantumInformation.twoQubitConcurrence

lemma twoQubitConcurrence_def (φ : TwoQubitVec) :
    twoQubitConcurrence φ = ‖twoQubitQuadForm φ‖ := by
  dsimp only [twoQubitConcurrence, twoQubitQuadForm]
  rw [QuantumInformation.twoQubitConcurrence_def, norm_neg]

/-- The maximally entangled two-qubit Bell state $|\phi_{\mathrm{B}}\rangle =
(|00\rangle + |11\rangle)/\sqrt{2}$. -/
def bellVec : TwoQubitVec :=
  WithLp.toLp 2 Matrix.bellState

lemma bellVec_def : bellVec = WithLp.toLp 2 Matrix.bellState := by rfl

@[simp, grind =]
lemma bellVec_apply (p : Fin 2 × Fin 2) : bellVec.ofLp p = Matrix.bellState p := by rfl

/-! ### 4. Three-Qubit Polynomial Invariants, Tensors, and Entanglement Measures -/

/-- Cayley's hyperdeterminant $\mathrm{Det}(\psi)$ of a $2 \times 2 \times 2$ tensor $\psi$. -/
def cayleyHyperdet (ψ : ThreeQubitVec) : ℂ :=
  let c000 := ψ.ofLp (idx₃ 0 0 0)
  let c001 := ψ.ofLp (idx₃ 0 0 1)
  let c010 := ψ.ofLp (idx₃ 0 1 0)
  let c011 := ψ.ofLp (idx₃ 0 1 1)
  let c100 := ψ.ofLp (idx₃ 1 0 0)
  let c101 := ψ.ofLp (idx₃ 1 0 1)
  let c110 := ψ.ofLp (idx₃ 1 1 0)
  let c111 := ψ.ofLp (idx₃ 1 1 1)
  let d1 := c000 * c111
  let d2 := c001 * c110
  let d3 := c010 * c101
  let d4 := c011 * c100
  (d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + d4 ^ 2) -
    2 * (d1 * d2 + d1 * d3 + d1 * d4 + d2 * d3 + d2 * d4 + d3 * d4) +
    4 * (c000 * c011 * c101 * c110 + c001 * c010 * c100 * c111)

lemma cayleyHyperdet_def (ψ : ThreeQubitVec) :
    cayleyHyperdet ψ =
      let d1 := ψ.ofLp (idx₃ 0 0 0) * ψ.ofLp (idx₃ 1 1 1)
      let d2 := ψ.ofLp (idx₃ 0 0 1) * ψ.ofLp (idx₃ 1 1 0)
      let d3 := ψ.ofLp (idx₃ 0 1 0) * ψ.ofLp (idx₃ 1 0 1)
      let d4 := ψ.ofLp (idx₃ 0 1 1) * ψ.ofLp (idx₃ 1 0 0)
      (d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + d4 ^ 2) -
        2 * (d1 * d2 + d1 * d3 + d1 * d4 + d2 * d3 + d2 * d4 + d3 * d4) +
        4 * (ψ.ofLp (idx₃ 0 0 0) * ψ.ofLp (idx₃ 0 1 1) *
              ψ.ofLp (idx₃ 1 0 1) * ψ.ofLp (idx₃ 1 1 0) +
             ψ.ofLp (idx₃ 0 0 1) * ψ.ofLp (idx₃ 0 1 0) *
              ψ.ofLp (idx₃ 1 0 0) * ψ.ofLp (idx₃ 1 1 1)) := by
  rfl

/-- The $\mathrm{LSL}$-invariant quartic form $q(\psi) = -2\mathrm{Det}(\psi)$ defined via six
$\epsilon$-contractions. -/
def quarticForm (ψ : ThreeQubitVec) : ℂ :=
  ∑ i : Fin 2, ∑ i' : Fin 2, ∑ j : Fin 2, ∑ j' : Fin 2,
    ∑ k : Fin 2, ∑ k' : Fin 2, ∑ l : Fin 2, ∑ l' : Fin 2,
      ∑ m : Fin 2, ∑ m' : Fin 2, ∑ n : Fin 2, ∑ n' : Fin 2,
        epsilon i i' * epsilon j j' * epsilon k k' *
        epsilon l l' * epsilon m m' * epsilon n n' *
        ψ.ofLp (idx₃ l m n) * ψ.ofLp (idx₃ i m' n') *
        ψ.ofLp (idx₃ l' j k) * ψ.ofLp (idx₃ i' j' k')

lemma quarticForm_def (ψ : ThreeQubitVec) :
    quarticForm ψ =
      ∑ i : Fin 2, ∑ i' : Fin 2, ∑ j : Fin 2, ∑ j' : Fin 2,
        ∑ k : Fin 2, ∑ k' : Fin 2, ∑ l : Fin 2, ∑ l' : Fin 2,
          ∑ m : Fin 2, ∑ m' : Fin 2, ∑ n : Fin 2, ∑ n' : Fin 2,
            epsilon i i' * epsilon j j' * epsilon k k' *
            epsilon l l' * epsilon m m' * epsilon n n' *
            ψ.ofLp (idx₃ l m n) * ψ.ofLp (idx₃ i m' n') *
            ψ.ofLp (idx₃ l' j k) * ψ.ofLp (idx₃ i' j' k') := by
  rfl

/-- The three-tangle $\tau(\psi) = 2 |q(\psi)| = 4 |\mathrm{Det}(\psi)|$, a faithful measure of
GHZ-entanglement. -/
def threeTangle (ψ : ThreeQubitVec) : ℝ :=
  2 * ‖quarticForm ψ‖

lemma threeTangle_def (ψ : ThreeQubitVec) : threeTangle ψ = 2 * ‖quarticForm ψ‖ := by rfl

/-- The $(\mathbf{2}, \mathbf{2}, \mathbf{2})$ cubic tensor $|T(\psi)\rangle \in
\mathrm{ThreeQubitVec}$. -/
def cubicTensor (ψ : ThreeQubitVec) : ThreeQubitVec :=
  WithLp.toLp 2 fun σ ↦
    let i := σ 0
    let j := σ 1
    let k := σ 2
    ∑ l : Fin 2, ∑ l' : Fin 2, ∑ m : Fin 2, ∑ m' : Fin 2, ∑ n : Fin 2, ∑ n' : Fin 2,
      -(epsilon l l' * epsilon m m' * epsilon n n' *
        ψ.ofLp (idx₃ i m n) * ψ.ofLp (idx₃ l m' n') * ψ.ofLp (idx₃ l' j k))

lemma cubicTensor_def (ψ : ThreeQubitVec) :
    cubicTensor ψ = WithLp.toLp 2 fun σ ↦
      let i := σ 0
      let j := σ 1
      let k := σ 2
      ∑ l : Fin 2, ∑ l' : Fin 2, ∑ m : Fin 2, ∑ m' : Fin 2, ∑ n : Fin 2, ∑ n' : Fin 2,
        -(epsilon l l' * epsilon m m' * epsilon n n' *
          ψ.ofLp (idx₃ i m n) * ψ.ofLp (idx₃ l m' n') * ψ.ofLp (idx₃ l' j k)) := by
  rfl

@[simp, grind =]
lemma cubicTensor_apply (ψ : ThreeQubitVec) (i j k : Fin 2) :
    (cubicTensor ψ).ofLp (idx₃ i j k) =
      ∑ l : Fin 2, ∑ l' : Fin 2, ∑ m : Fin 2, ∑ m' : Fin 2, ∑ n : Fin 2, ∑ n' : Fin 2,
        -(epsilon l l' * epsilon m m' * epsilon n n' *
          ψ.ofLp (idx₃ i m n) * ψ.ofLp (idx₃ l m' n') * ψ.ofLp (idx₃ l' j k)) := by
  rfl

/-- The polynomial measure of $\mathrm{W}$-entanglement $\omega(\psi) = 2 \|T(\psi)\|$. -/
def wMeasure (ψ : ThreeQubitVec) : ℝ :=
  2 * ‖cubicTensor ψ‖

lemma wMeasure_def (ψ : ThreeQubitVec) : wMeasure ψ = 2 * ‖cubicTensor ψ‖ := by rfl

/-- Ordered pair `(b, c)` of the two qubits distinct from `a : Fin 3`, with `b < c`. -/
def otherPair (a : Fin 3) : Fin 3 × Fin 3 :=
  match a with
  | 0 => (1, 2)
  | 1 => (0, 2)
  | 2 => (0, 1)

@[simp, grind =] lemma otherPair_zero : otherPair 0 = (1, 2) := by rfl
@[simp, grind =] lemma otherPair_one : otherPair 1 = (0, 2) := by rfl
@[simp, grind =] lemma otherPair_two : otherPair 2 = (0, 1) := by rfl

/-- The symmetric quadratic tensor $|\gamma_a(\psi)\rangle \in \mathcal{H}_a \otimes
\mathcal{H}_a$ for qubit $a \in \{0, 1, 2\}$. -/
def quadTensor (a : Fin 3) (ψ : ThreeQubitVec) : TwoQubitVec :=
  WithLp.toLp 2 fun (p : Fin 2 × Fin 2) ↦
    match a with
    | 0 =>
      ∑ m : Fin 2, ∑ m' : Fin 2, ∑ n : Fin 2, ∑ n' : Fin 2,
        epsilon m m' * epsilon n n' * ψ.ofLp (idx₃ p.1 m n) * ψ.ofLp (idx₃ p.2 m' n')
    | 1 =>
      ∑ l : Fin 2, ∑ l' : Fin 2, ∑ n : Fin 2, ∑ n' : Fin 2,
        epsilon l l' * epsilon n n' * ψ.ofLp (idx₃ l p.1 n) * ψ.ofLp (idx₃ l' p.2 n')
    | 2 =>
      ∑ l : Fin 2, ∑ l' : Fin 2, ∑ m : Fin 2, ∑ m' : Fin 2,
        epsilon l l' * epsilon m m' * ψ.ofLp (idx₃ l m p.1) * ψ.ofLp (idx₃ l' m' p.2)

lemma quadTensor_zero_apply (ψ : ThreeQubitVec) (i i' : Fin 2) :
    (quadTensor 0 ψ).ofLp (i, i') =
      ∑ m : Fin 2, ∑ m' : Fin 2, ∑ n : Fin 2, ∑ n' : Fin 2,
        epsilon m m' * epsilon n n' * ψ.ofLp (idx₃ i m n) * ψ.ofLp (idx₃ i' m' n') := by
  rfl

lemma quadTensor_one_apply (ψ : ThreeQubitVec) (j j' : Fin 2) :
    (quadTensor 1 ψ).ofLp (j, j') =
      ∑ l : Fin 2, ∑ l' : Fin 2, ∑ n : Fin 2, ∑ n' : Fin 2,
        epsilon l l' * epsilon n n' * ψ.ofLp (idx₃ l j n) * ψ.ofLp (idx₃ l' j' n') := by
  rfl

lemma quadTensor_two_apply (ψ : ThreeQubitVec) (k k' : Fin 2) :
    (quadTensor 2 ψ).ofLp (k, k') =
      ∑ l : Fin 2, ∑ l' : Fin 2, ∑ m : Fin 2, ∑ m' : Fin 2,
        epsilon l l' * epsilon m m' * ψ.ofLp (idx₃ l m k) * ψ.ofLp (idx₃ l' m' k') := by
  rfl

/-- The bipartite concurrence $c_{a|bc}(\psi) = \sqrt{\|\gamma_b(\psi)\|^2 +
\|\gamma_c(\psi)\|^2}$ across the split $a|bc$. -/
def concurrence (a : Fin 3) (ψ : ThreeQubitVec) : ℝ :=
  Real.sqrt (‖quadTensor (otherPair a).1 ψ‖ ^ 2 + ‖quadTensor (otherPair a).2 ψ‖ ^ 2)

lemma concurrence_def (a : Fin 3) (ψ : ThreeQubitVec) :
    concurrence a ψ =
      Real.sqrt (‖quadTensor (otherPair a).1 ψ‖ ^ 2 + ‖quadTensor (otherPair a).2 ψ‖ ^ 2) := by
  rfl

/-! ### 5. Algebraically Independent Three-Qubit LU Invariants -/

/-- The degree-2 norm-squared invariant $I_0(\psi) = \mathrm{tr}(\rho) = \|\psi\|^2$. -/
def invI₀ (ψ : ThreeQubitVec) : ℝ :=
  RCLike.re (densityOp ψ).trace

lemma invI₀_def (ψ : ThreeQubitVec) : invI₀ ψ = RCLike.re (densityOp ψ).trace := by rfl

/-- The degree-4 local purity invariant $I_a(\psi) = \mathrm{tr}(\rho_a^2)$ for qubit $a$. -/
def invI (a : Fin 3) (ψ : ThreeQubitVec) : ℝ :=
  RCLike.re (reduced₁ a ψ ^ 2).trace

lemma invI_def (a : Fin 3) (ψ : ThreeQubitVec) :
    invI a ψ = RCLike.re (reduced₁ a ψ ^ 2).trace := by
  rfl

/-- The degree-6 Kempe invariant $I_4(\psi) = 3\,\mathrm{tr}(\rho_{bc}(\rho_b \otimes \rho_c)) -
\mathrm{tr}(\rho_b^3) - \mathrm{tr}(\rho_c^3)$, indexed by the complementary qubit $a$. -/
def invI₄ (a : Fin 3) (ψ : ThreeQubitVec) : ℝ :=
  3 * RCLike.re (reduced₂ a ψ *
    Matrix.piKronecker (fun j : {j : Fin 3 // j ≠ a} ↦ reduced₁ j.1 ψ)).trace -
    ∑ j : {j : Fin 3 // j ≠ a}, RCLike.re (reduced₁ j.1 ψ ^ 3).trace

lemma invI₄_def (a : Fin 3) (ψ : ThreeQubitVec) :
    invI₄ a ψ =
      3 * RCLike.re (reduced₂ a ψ *
        Matrix.piKronecker (fun j : {j : Fin 3 // j ≠ a} ↦ reduced₁ j.1 ψ)).trace -
        ∑ j : {j : Fin 3 // j ≠ a}, RCLike.re (reduced₁ j.1 ψ ^ 3).trace := by
  rfl

/-- The degree-8 invariant $I_5(\psi) = |\mathrm{Det}(\psi)|^2$. -/
def invI₅ (ψ : ThreeQubitVec) : ℝ :=
  ‖cayleyHyperdet ψ‖ ^ 2

lemma invI₅_def (ψ : ThreeQubitVec) : invI₅ ψ = ‖cayleyHyperdet ψ‖ ^ 2 := by rfl

/-! ### 6. SLOCC Classes and Canonical Representatives -/

/-- Canonical three-qubit $\mathrm{W}$ state vector
$|\psi_{\mathrm{W}}\rangle = (|100\rangle + |010\rangle + |001\rangle)/\sqrt{3}$. -/
def psiW : ThreeQubitVec :=
  ((Real.sqrt 3 : ℂ)⁻¹) • (ket₃ 1 0 0 + ket₃ 0 1 0 + ket₃ 0 0 1)

lemma psiW_def :
    psiW = ((Real.sqrt 3 : ℂ)⁻¹) • (ket₃ 1 0 0 + ket₃ 0 1 0 + ket₃ 0 0 1) := by
  rfl

/-- Canonical three-qubit $\mathrm{GHZ}$ state vector
$|\psi_{\mathrm{GHZ}}\rangle = (|000\rangle + |111\rangle)/\sqrt{2}$. -/
def psiGHZ : ThreeQubitVec :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (ket₃ 0 0 0 + ket₃ 1 1 1)

lemma psiGHZ_def : psiGHZ = ((Real.sqrt 2 : ℂ)⁻¹) • (ket₃ 0 0 0 + ket₃ 1 1 1) := by rfl

/-- Canonical biseparable representative $|\psi_{a|bc}\rangle = |0\rangle_a \otimes
(|\phi_{\mathrm{B}}\rangle)_{bc}$ for $a \in \{0, 1, 2\}$. -/
def psiBisep (a : Fin 3) : ThreeQubitVec :=
  match a with
  | 0 => ((Real.sqrt 2 : ℂ)⁻¹) • (ket₃ 0 0 0 + ket₃ 0 1 1)
  | 1 => ((Real.sqrt 2 : ℂ)⁻¹) • (ket₃ 0 0 0 + ket₃ 1 0 1)
  | 2 => ((Real.sqrt 2 : ℂ)⁻¹) • (ket₃ 0 0 0 + ket₃ 1 1 0)

lemma psiBisep_zero_def :
    psiBisep 0 = ((Real.sqrt 2 : ℂ)⁻¹) • (ket₃ 0 0 0 + ket₃ 0 1 1) := by rfl

lemma psiBisep_one_def :
    psiBisep 1 = ((Real.sqrt 2 : ℂ)⁻¹) • (ket₃ 0 0 0 + ket₃ 1 0 1) := by rfl

lemma psiBisep_two_def :
    psiBisep 2 = ((Real.sqrt 2 : ℂ)⁻¹) • (ket₃ 0 0 0 + ket₃ 1 1 0) := by rfl

/-- The seven SLOCC equivalence classes of three-qubit pure state vectors. -/
inductive SLOCCClass : Type where
  | null : SLOCCClass
  | trisep : SLOCCClass
  | bisep (a : Fin 3) : SLOCCClass
  | wClass : SLOCCClass
  | ghzClass : SLOCCClass
  deriving DecidableEq

/-- Canonical representative vector of each three-qubit SLOCC class. -/
def sloccRep : SLOCCClass → ThreeQubitVec
  | .null => 0
  | .trisep => ket₃ 0 0 0
  | .bisep a => psiBisep a
  | .wClass => psiW
  | .ghzClass => psiGHZ

@[simp, grind =] lemma sloccRep_null : sloccRep .null = 0 := by rfl
@[simp, grind =] lemma sloccRep_trisep : sloccRep .trisep = ket₃ 0 0 0 := by rfl
@[simp, grind =] lemma sloccRep_bisep (a : Fin 3) : sloccRep (.bisep a) = psiBisep a := by rfl
@[simp, grind =] lemma sloccRep_wClass : sloccRep .wClass = psiW := by rfl
@[simp, grind =] lemma sloccRep_ghzClass : sloccRep .ghzClass = psiGHZ := by rfl

/-- Membership in a three-qubit SLOCC class, defined as belonging to the $\mathrm{LGL}$ orbit of
its canonical representative. -/
def InSLOCCClass (C : SLOCCClass) (ψ : ThreeQubitVec) : Prop :=
  LGLEquiv ψ (sloccRep C)

lemma inSLOCCClass_iff (C : SLOCCClass) (ψ : ThreeQubitVec) :
    InSLOCCClass C ψ ↔ LGLEquiv ψ (sloccRep C) :=
  Iff.rfl

/-! ### 7. Pure LOCC Operations and Entanglement Monotonicity -/

/-- A single-qubit Kraus measurement family $M_\mu \in \mathrm{Lin}(\mathcal{H}_a)$ satisfies
completeness $\sum_\mu M_\mu^\dagger M_\mu = \mathbb{I}$. -/
def IsSinglePartyKraus {m : ℕ} (M : Fin m → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∑ μ : Fin m, (M μ)ᴴ * M μ = 1

lemma isSinglePartyKraus_iff {m : ℕ} (M : Fin m → Matrix (Fin 2) (Fin 2) ℂ) :
    IsSinglePartyKraus M ↔ ∑ μ : Fin m, (M μ)ᴴ * M μ = 1 :=
  Iff.rfl

/-- Single-qubit local measurement outcome state $|\psi'_\mu\rangle =
p_\mu^{-1/2}(M_\mu \otimes \mathbb{I}_{bc})|\psi\rangle$. -/
def singlePartyOutcome (a : Fin 3) (M : Matrix (Fin 2) (Fin 2) ℂ) (ψ : ThreeQubitVec) :
    ThreeQubitVec :=
  let φ := localAction (singleLocalOp a M) ψ
  ((‖φ‖ : ℂ)⁻¹) • φ

lemma singlePartyOutcome_def (a : Fin 3) (M : Matrix (Fin 2) (Fin 2) ℂ) (ψ : ThreeQubitVec) :
    singlePartyOutcome a M ψ =
      let φ := localAction (singleLocalOp a M) ψ
      ((‖φ‖ : ℂ)⁻¹) • φ := by
  rfl

/-- Outcome probability $p_\mu = \|(M_\mu \otimes \mathbb{I}_{bc})|\psi\rangle\|^2$ of applying
local Kraus operator `M` on qubit `a`. -/
def singlePartyProb (a : Fin 3) (M : Matrix (Fin 2) (Fin 2) ℂ) (ψ : ThreeQubitVec) : ℝ :=
  ‖localAction (singleLocalOp a M) ψ‖ ^ 2

lemma singlePartyProb_def (a : Fin 3) (M : Matrix (Fin 2) (Fin 2) ℂ) (ψ : ThreeQubitVec) :
    singlePartyProb a M ψ = ‖localAction (singleLocalOp a M) ψ‖ ^ 2 := by
  rfl

/-- A finite pure-state LOCC protocol tree built from sequential single-party Kraus measurements
with classical communication. -/
inductive PureLOCCProtocol : Type where
  | stop : PureLOCCProtocol
  | step (a : Fin 3) (m : ℕ) (M : Fin m → Matrix (Fin 2) (Fin 2) ℂ)
      (hM : IsSinglePartyKraus M) (next : Fin m → PureLOCCProtocol) : PureLOCCProtocol

/-- Expected value of a real function `f` over the normalized nonzero-probability branches of a pure
LOCC protocol applied to `ψ`. -/
def PureLOCCProtocol.expectedValue :
    PureLOCCProtocol → (ThreeQubitVec → ℝ) → ThreeQubitVec → ℝ
  | .stop, f, ψ => f ψ
  | .step a _ M _ next, f, ψ =>
    ∑ μ,
      let p := singlePartyProb a (M μ) ψ
      if p = 0 then 0 else p * (next μ).expectedValue f (singlePartyOutcome a (M μ) ψ)

@[simp, grind =]
lemma PureLOCCProtocol.expectedValue_stop (f : ThreeQubitVec → ℝ) (ψ : ThreeQubitVec) :
    PureLOCCProtocol.stop.expectedValue f ψ = f ψ := by
  rfl

lemma PureLOCCProtocol.expectedValue_step (a : Fin 3) (m : ℕ)
    (M : Fin m → Matrix (Fin 2) (Fin 2) ℂ) (hM : IsSinglePartyKraus M)
    (next : Fin m → PureLOCCProtocol) (f : ThreeQubitVec → ℝ) (ψ : ThreeQubitVec) :
    (PureLOCCProtocol.step a m M hM next).expectedValue f ψ =
      ∑ μ,
        let p := singlePartyProb a (M μ) ψ
        if p = 0 then 0 else p * (next μ).expectedValue f (singlePartyOutcome a (M μ) ψ) := by
  rfl

/-- One-round single-party LOCC monotonicity: $f$ is nonincreasing on average under every
$m$-outcome Kraus operation on any single qubit $a$. -/
def IsSinglePartyMonotone (f : ThreeQubitVec → ℝ) : Prop :=
  ∀ (ψ : ThreeQubitVec), QuantumInformation.IsNormalizedState ψ →
    ∀ (a : Fin 3) (m : ℕ) (M : Fin m → Matrix (Fin 2) (Fin 2) ℂ),
      IsSinglePartyKraus M →
        (∑ μ, if singlePartyProb a (M μ) ψ = 0 then 0
              else singlePartyProb a (M μ) ψ * f (singlePartyOutcome a (M μ) ψ)) ≤ f ψ

lemma isSinglePartyMonotone_iff (f : ThreeQubitVec → ℝ) :
    IsSinglePartyMonotone f ↔
      ∀ (ψ : ThreeQubitVec), QuantumInformation.IsNormalizedState ψ →
        ∀ (a : Fin 3) (m : ℕ) (M : Fin m → Matrix (Fin 2) (Fin 2) ℂ),
          IsSinglePartyKraus M →
            (∑ μ, if singlePartyProb a (M μ) ψ = 0 then 0
                  else singlePartyProb a (M μ) ψ * f (singlePartyOutcome a (M μ) ψ)) ≤ f ψ :=
  Iff.rfl

/-- A function $f : \mathrm{ThreeQubitVec} \to \mathbb{R}$ is a pure entanglement monotone if it is
nonincreasing on average under all pure LOCC protocols on normalized state vectors. -/
def IsEntanglementMonotone (f : ThreeQubitVec → ℝ) : Prop :=
  ∀ (ψ : ThreeQubitVec), QuantumInformation.IsNormalizedState ψ →
    ∀ (P : PureLOCCProtocol), P.expectedValue f ψ ≤ f ψ

lemma isEntanglementMonotone_iff (f : ThreeQubitVec → ℝ) :
    IsEntanglementMonotone f ↔
      ∀ (ψ : ThreeQubitVec), QuantumInformation.IsNormalizedState ψ →
        ∀ (P : PureLOCCProtocol), P.expectedValue f ψ ≤ f ψ :=
  Iff.rfl

/-- Product-Kraus single-round condition literally written in Eq. (32) of the source:
$M_\mu = \bigotimes_a M_{\mu, a}$ with $\sum_\mu M_{\mu, a}^\dagger M_{\mu, a} = \mathbb{I}_a$
for every qubit $a$. -/
def IsProductKrausFamily {m : ℕ} (M : Fin m → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ a : Fin 3, IsSinglePartyKraus (fun μ ↦ M μ a)

lemma isProductKrausFamily_iff {m : ℕ} (M : Fin m → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    IsProductKrausFamily M ↔ ∀ a : Fin 3, IsSinglePartyKraus (fun μ ↦ M μ a) :=
  Iff.rfl

end Papers.arxiv_2511_07617
