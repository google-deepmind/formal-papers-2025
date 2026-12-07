module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chong Zheng, "Connecting Discrete Morse
   Functions via Birth-Death Transitions", arXiv:2508.15736, https://arxiv.org/abs/2508.15736.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.DiscreteMorseComplex

/-!
# Connectedness and Connectedness Homomorphisms between Discrete Morse Complexes

Formalization of Section 2.3 and Lemma 3.7 of Chong Zheng,
*Connecting Discrete Morse Functions via Birth-Death Transitions* (`arXiv:2508.15736v2`).

## Main declarations

- `Papers.arxiv_2508_15736.IsConnectedCritical`,
  `Papers.arxiv_2508_15736.IsStronglyConnected`:
  connectedness and strong connectedness between critical simplices of two discrete gradient
  vector fields (with Morse-function wrappers `IsConnectedCriticalMorse`,
  `IsStronglyConnectedMorse`).
- `Papers.arxiv_2508_15736.connectednessCoeff`,
  `Papers.arxiv_2508_15736.connectednessLinear`,
  `Papers.arxiv_2508_15736.morseConnectednessLinear`:
  the degree-`q` connectedness homomorphism `h_q : C_q^{V₁}(K; R) →ₗ[R] C_q^{V₂}(K; R)`.
- `Papers.arxiv_2508_15736.connectednessLinear_eq_projection_comp_inclusion_of_le`,
  `Papers.arxiv_2508_15736.connectednessLinear_chain_of_le`:
  whenever `V₂ ≤ V₁`, `h_q = P_q^{V₂} ∘ I_q^{V₁}` and `h` is a chain map.
- `Papers.arxiv_2508_15736.connectednessLinear_self_eq_id`,
  `Papers.arxiv_2508_15736.eq_of_le_of_critical_subset`:
  Lemma 3.7 forward direction (`V₁ = V₂ → h = g = id`) and the sharp comparable-fields
  converse (full converse is refuted in `ErrataCounterexamples.lean`).
-/

public section

noncomputable section

open CategoryTheory AbstractSimplicialComplex

universe u v

namespace Papers.arxiv_2508_15736

section ConnectednessPredicates

variable {ι : Type u}

/-- Connectedness between critical `q`-simplices `σ₁` (for `V₁`) and `σ₂` (for `V₂`) in `K`:
for `q = 0`, a `V₂`-gradient `DownUpPath` from `σ₁` to `σ₂`; for `q = m + 1`, a `V₁`-gradient
`UpDownPath` from `σ₁` to `σ₂`. -/
def IsConnectedCritical (K : AbstractSimplicialComplex ι)
    (V₁ V₂ : K.DiscreteGradientField) :
    (q : ℕ) → K.CriticalCell V₁ q → K.CriticalCell V₂ q → Prop
  | 0, α₁, α₂ => Nonempty (K.DownUpPath V₂ 0 α₁.1 α₂.1)
  | m + 1, σ₁, σ₂ => Nonempty (K.UpDownPath V₁ m σ₁.1 σ₂.1)

/-- Degree-`0` characterization of `IsConnectedCritical`. -/
@[simp]
theorem isConnectedCritical_zero_iff {K : AbstractSimplicialComplex ι}
    {V₁ V₂ : K.DiscreteGradientField} {α₁ : K.CriticalCell V₁ 0}
    {α₂ : K.CriticalCell V₂ 0} :
    IsConnectedCritical K V₁ V₂ 0 α₁ α₂ ↔ Nonempty (K.DownUpPath V₂ 0 α₁.1 α₂.1) :=
  Iff.rfl

/-- Positive-degree characterization of `IsConnectedCritical`. -/
@[simp]
theorem isConnectedCritical_succ_iff {K : AbstractSimplicialComplex ι}
    {V₁ V₂ : K.DiscreteGradientField} {m : ℕ} {σ₁ : K.CriticalCell V₁ (m + 1)}
    {σ₂ : K.CriticalCell V₂ (m + 1)} :
    IsConnectedCritical K V₁ V₂ (m + 1) σ₁ σ₂ ↔ Nonempty (K.UpDownPath V₁ m σ₁.1 σ₂.1) :=
  Iff.rfl

/-- Reflexive connectedness holds whenever the underlying cell coincides and is critical in both
gradient fields. -/
theorem isConnectedCritical_of_eq {K : AbstractSimplicialComplex ι}
    {V₁ V₂ : K.DiscreteGradientField} {q : ℕ} {σ₁ : K.CriticalCell V₁ q}
    {σ₂ : K.CriticalCell V₂ q} (h : σ₁.1 = σ₂.1) :
    IsConnectedCritical K V₁ V₂ q σ₁ σ₂ := by
  cases q with
  | zero => exact ⟨h ▸ DownUpPath.nil⟩
  | succ m => exact ⟨h ▸ UpDownPath.nil⟩

/-- **Strong connectedness** between critical `q`-simplices `σ₁ ∈ Cr_q(V₁)` and `σ₂ ∈ Cr_q(V₂)`:
`σ₁` is connected to `σ₂` (from `V₁` to `V₂`) and `σ₂` is connected to `σ₁` (from `V₂` to `V₁`).
-/
def IsStronglyConnected (K : AbstractSimplicialComplex ι)
    (V₁ V₂ : K.DiscreteGradientField) (q : ℕ)
    (σ₁ : K.CriticalCell V₁ q) (σ₂ : K.CriticalCell V₂ q) : Prop :=
  IsConnectedCritical K V₁ V₂ q σ₁ σ₂ ∧ IsConnectedCritical K V₂ V₁ q σ₂ σ₁

/-- Definitional unfolding of `IsStronglyConnected`. -/
theorem isStronglyConnected_def (K : AbstractSimplicialComplex ι)
    (V₁ V₂ : K.DiscreteGradientField) (q : ℕ)
    (σ₁ : K.CriticalCell V₁ q) (σ₂ : K.CriticalCell V₂ q) :
    IsStronglyConnected K V₁ V₂ q σ₁ σ₂ =
      (IsConnectedCritical K V₁ V₂ q σ₁ σ₂ ∧ IsConnectedCritical K V₂ V₁ q σ₂ σ₁) := by
  rfl

/-- `IsStronglyConnected` is symmetric under swapping `(V₁, σ₁)` and `(V₂, σ₂)`. -/
theorem IsStronglyConnected.symm {K : AbstractSimplicialComplex ι}
    {V₁ V₂ : K.DiscreteGradientField} {q : ℕ}
    {σ₁ : K.CriticalCell V₁ q} {σ₂ : K.CriticalCell V₂ q}
    (h : IsStronglyConnected K V₁ V₂ q σ₁ σ₂) :
    IsStronglyConnected K V₂ V₁ q σ₂ σ₁ :=
  ⟨h.2, h.1⟩

/-- Discrete-Morse-function wrapper for `IsConnectedCritical`. -/
def IsConnectedCriticalMorse (K : AbstractSimplicialComplex ι)
    {f₁ f₂ : TauCeti.SetLike.Face K → ℝ}
    (hf₁ : K.IsDiscreteMorse f₁) (hf₂ : K.IsDiscreteMorse f₂) (q : ℕ)
    (σ₁ : K.criticalCells f₁ q) (σ₂ : K.criticalCells f₂ q) : Prop :=
  IsConnectedCritical K (K.gradientFieldOfMorse hf₁) (K.gradientFieldOfMorse hf₂) q
    ((K.criticalCellEquivCriticalCells hf₁ q).symm σ₁)
    ((K.criticalCellEquivCriticalCells hf₂ q).symm σ₂)

/-- Discrete-Morse-function wrapper for `IsStronglyConnected`. -/
def IsStronglyConnectedMorse (K : AbstractSimplicialComplex ι)
    {f₁ f₂ : TauCeti.SetLike.Face K → ℝ}
    (hf₁ : K.IsDiscreteMorse f₁) (hf₂ : K.IsDiscreteMorse f₂) (q : ℕ)
    (σ₁ : K.criticalCells f₁ q) (σ₂ : K.criticalCells f₂ q) : Prop :=
  IsStronglyConnected K (K.gradientFieldOfMorse hf₁) (K.gradientFieldOfMorse hf₂) q
    ((K.criticalCellEquivCriticalCells hf₁ q).symm σ₁)
    ((K.criticalCellEquivCriticalCells hf₂ q).symm σ₂)

end ConnectednessPredicates

section ConnectednessHomomorphisms

variable {ι : Type u} [LinearOrder ι]

/-- The connectedness incidence coefficient `n(σ₁, σ₂)` from `V₁` to `V₂` at degree `q`:
`downUpCoeff R V₂ α β` for `q = 0`, and `upDownCoeff R V₁ σ τ` for `q = m + 1`. -/
def connectednessCoeff (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (R : Type v) [Ring R] (V₁ V₂ : K.DiscreteGradientField) :
    (q : ℕ) → K.RealizationCell q → K.RealizationCell q → R
  | 0, α, β => K.downUpCoeff R V₂ α β
  | _ + 1, σ, τ => K.upDownCoeff R V₁ σ τ

/-- Degree-`0` evaluation of `connectednessCoeff`. -/
@[simp]
theorem connectednessCoeff_zero (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R]
    (V₁ V₂ : K.DiscreteGradientField) (α β : K.RealizationCell 0) :
    connectednessCoeff K R V₁ V₂ 0 α β = K.downUpCoeff R V₂ α β := by
  rfl

/-- Positive-degree evaluation of `connectednessCoeff`. -/
@[simp]
theorem connectednessCoeff_succ (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R]
    (V₁ V₂ : K.DiscreteGradientField) (m : ℕ) (σ τ : K.RealizationCell (m + 1)) :
    connectednessCoeff K R V₁ V₂ (m + 1) σ τ = K.upDownCoeff R V₁ σ τ := by
  rfl

/-- The `q`-dimensional connectedness homomorphism
`h_q : C_q^{V₁}(K; R) →ₗ[R] C_q^{V₂}(K; R)` (Section 2.3), sending each `V₁`-critical
`q`-simplex `σ` to `∑ τ ∈ Cr_q(V₂), connectednessCoeff K R V₁ V₂ q σ.1 τ.1 • τ`. -/
def connectednessLinear (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (R : Type v) [Ring R] (V₁ V₂ : K.DiscreteGradientField) (q : ℕ) :
    K.MorseChain R V₁ q →ₗ[R] K.MorseChain R V₂ q :=
  Finsupp.linearCombination R fun σ ↦
    let _ := Fintype.ofFinite (K.CriticalCell V₂ q)
    ∑ τ : K.CriticalCell V₂ q,
      connectednessCoeff K R V₁ V₂ q σ.1 τ.1 • Finsupp.single τ 1

/-- Basis evaluation of `connectednessLinear` on a single `V₁`-critical cell. -/
theorem connectednessLinear_single_eq_sum (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R]
    (V₁ V₂ : K.DiscreteGradientField) {q : ℕ} (σ : K.CriticalCell V₁ q) :
    connectednessLinear K R V₁ V₂ q (Finsupp.single σ 1) =
      by
        classical
        let _ := Fintype.ofFinite (K.CriticalCell V₂ q)
        exact ∑ τ : K.CriticalCell V₂ q,
          connectednessCoeff K R V₁ V₂ q σ.1 τ.1 • Finsupp.single τ 1 := by
  classical
  rw [connectednessLinear, Finsupp.linearCombination_single, one_smul]

/-- Coordinate evaluation of `connectednessLinear` on a single `V₁`-critical cell. -/
@[simp]
theorem connectednessLinear_single_apply (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R]
    (V₁ V₂ : K.DiscreteGradientField) {q : ℕ}
    (σ : K.CriticalCell V₁ q) (τ : K.CriticalCell V₂ q) :
    (connectednessLinear K R V₁ V₂ q (Finsupp.single σ 1)) τ =
      connectednessCoeff K R V₁ V₂ q σ.1 τ.1 := by
  classical
  let _ := Fintype.ofFinite (K.CriticalCell V₂ q)
  rw [connectednessLinear_single_eq_sum, Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

/-- Transport of discrete Morse chain groups between discrete Morse functions and their induced
gradient fields via `criticalCellEquivCriticalCells`. -/
def morseChainEquivGradient (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    {f : TauCeti.SetLike.Face K → ℝ} (hf : K.IsDiscreteMorse f) (q : ℕ) :
    (K.criticalCells f q →₀ R) ≃ₗ[R] K.MorseChain R (K.gradientFieldOfMorse hf) q :=
  Finsupp.domLCongr (K.criticalCellEquivCriticalCells hf q).symm

/-- Connectedness homomorphism directly between chain groups of discrete Morse functions
`f₁` and `f₂`. -/
def morseConnectednessLinear (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R]
    {f₁ f₂ : TauCeti.SetLike.Face K → ℝ}
    (hf₁ : K.IsDiscreteMorse f₁) (hf₂ : K.IsDiscreteMorse f₂) (q : ℕ) :
    (K.criticalCells f₁ q →₀ R) →ₗ[R] (K.criticalCells f₂ q →₀ R) :=
  ((morseChainEquivGradient K R hf₂ q).symm.toLinearMap).comp
    ((connectednessLinear K R (K.gradientFieldOfMorse hf₁)
      (K.gradientFieldOfMorse hf₂) q).comp
      (morseChainEquivGradient K R hf₁ q).toLinearMap)

/-- Definitional unfolding of `morseConnectednessLinear`. -/
theorem morseConnectednessLinear_def (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R]
    {f₁ f₂ : TauCeti.SetLike.Face K → ℝ}
    (hf₁ : K.IsDiscreteMorse f₁) (hf₂ : K.IsDiscreteMorse f₂) (q : ℕ) :
    morseConnectednessLinear K R hf₁ hf₂ q =
      ((morseChainEquivGradient K R hf₂ q).symm.toLinearMap).comp
        ((connectednessLinear K R (K.gradientFieldOfMorse hf₁)
          (K.gradientFieldOfMorse hf₂) q).comp
          (morseChainEquivGradient K R hf₁ q).toLinearMap) := by
  rfl

private lemma morseChainInclusionLinear_succ_single_eq_upDownFlow
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R]
    (V : K.DiscreteGradientField) (m : ℕ) (σ : K.CriticalCell V (m + 1)) :
    K.morseChainInclusionLinear R V (m + 1) (Finsupp.single σ 1) =
      K.upDownFlow R V m (Finsupp.single σ.1 1) := by
  have hnot : ∀ u ∈ V.pairs, u.upper ≠ σ.1.1 := fun u hu hup ↦
    ((K.isCriticalFace_iff.mp σ.2) u hu).2 hup.symm
  rw [morseChainInclusionLinear_succ_single, morseChainHomotopyLinear_def,
    ← K.unpairedBoundary_single_of_not_upper R V hnot, LinearMap.coe_comp,
    Function.comp_apply, K.upDownFlow_eq_id_add_comp_downUpFlow R V m, LinearMap.add_apply,
    LinearMap.id_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.coe_comp, Function.comp_apply]

private lemma support_upDownFlow_single_not_lower
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R]
    (V : K.DiscreteGradientField) {m : ℕ} (σ : K.CriticalCell V (m + 1))
    {τ : K.RealizationCell (m + 1)}
    (hmem : τ ∈ (K.upDownFlow R V m (Finsupp.single σ.1 1)).support) :
    ∀ u ∈ V.pairs, u.lower ≠ τ.1 := by
  classical
  intro u hu hlow
  rw [Finsupp.mem_support_iff, ← K.upDownCoeff_def, K.upDownCoeff_eq_downUpFlow] at hmem
  have hne : σ.1 ≠ τ := by
    intro heq
    have hc := (K.isCriticalFace_iff.mp σ.2) u hu
    rw [heq] at hc
    exact hc.1 hlow.symm
  have hzero :
      ((K.gradientLift R V m).comp
        ((K.downUpFlow R V m).comp (K.unpairedBoundary R V m))
        (Finsupp.single σ.1 1)) τ = 0 := by
    let y := K.downUpFlow R V m (K.unpairedBoundary R V m (Finsupp.single σ.1 1))
    change (K.gradientLift R V m y) τ = 0
    let _ := Fintype.ofFinite (K.RealizationCell m)
    have hy : y = ∑ α : K.RealizationCell m, y α • Finsupp.single α 1 := by
      conv_lhs => rw [← Finsupp.univ_sum_single y]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hy, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, K.gradientLift_single_apply,
      ite_eq_right ?_, mul_zero]
    rintro ⟨v, hv, -, hup⟩
    exact V.isMatching.lower_ne_upper hu hv (hlow.trans hup.symm)
  rw [ite_eq_right hne, hzero, zero_add] at hmem
  exact hmem rfl

/-- **Key algebraic correspondence**: whenever `V₂ ≤ V₁` (i.e. `V₂.pairs ⊆ V₁.pairs`), the
connectedness homomorphism `h_q : C_q^{V₁} →ₗ[R] C_q^{V₂}` coincides with the composition
`P_q^{V₂} ∘ₗ I_q^{V₁}` in every degree `q`. -/
theorem connectednessLinear_eq_projection_comp_inclusion_of_le
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R]
    {V₁ V₂ : K.DiscreteGradientField} (hle : V₂ ≤ V₁) (q : ℕ) :
    connectednessLinear K R V₁ V₂ q =
      (K.morseChainProjectionLinear R V₂ q).comp (K.morseChainInclusionLinear R V₁ q) := by
  refine Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
  ext τ
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    connectednessLinear_single_apply, morseChainProjectionLinear_apply]
  cases q with
  | zero =>
    rw [morseChainInclusionLinear_zero_single, ← K.downUpCoeff_def, connectednessCoeff_zero]
  | succ m =>
    rw [morseChainInclusionLinear_succ_single_eq_upDownFlow,
      K.downUpFlow_eq_self_of_support_not_lower R V₂ fun υ hυ u hu ↦
        support_upDownFlow_single_not_lower K R V₁ σ hυ u (hle hu),
      ← K.upDownCoeff_def, connectednessCoeff_succ]

/-- Whenever `V₂ ≤ V₁`, `connectednessLinear K R V₁ V₂` commutes with the discrete Morse
differentials in every degree. -/
theorem connectednessLinear_chain_of_le (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R]
    {V₁ V₂ : K.DiscreteGradientField} (hle : V₂ ≤ V₁) (q : ℕ) :
    (connectednessLinear K R V₁ V₂ q).comp (K.morseBoundaryLinear R V₁ q) =
      (K.morseBoundaryLinear R V₂ q).comp (connectednessLinear K R V₁ V₂ (q + 1)) := by
  rw [connectednessLinear_eq_projection_comp_inclusion_of_le K R hle q,
    connectednessLinear_eq_projection_comp_inclusion_of_le K R hle (q + 1),
    LinearMap.comp_assoc, ← K.boundary_comp_morseChainInclusionLinear R V₁ q,
    ← LinearMap.comp_assoc, K.morseChainProjectionLinear_comp_boundary R V₂ q,
    LinearMap.comp_assoc]

/-- Chain-complex morphism `C_*^{V₁}(K; R) ⟶ C_*^{V₂}(K; R)` induced by `connectednessLinear`
whenever `V₂ ≤ V₁`. -/
def connectednessChainHomOfLe (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R]
    {V₁ V₂ : K.DiscreteGradientField} (hle : V₂ ≤ V₁) :
    K.discreteMorseChainComplex R V₁ ⟶ K.discreteMorseChainComplex R V₂ :=
  ChainComplex.ofHom
    (fun q ↦ eqToHom (K.discreteMorseChainComplex_X R V₁ q) ≫
      ModuleCat.ofHom (connectednessLinear K R V₁ V₂ q) ≫
        eqToHom (K.discreteMorseChainComplex_X R V₂ q).symm)
    fun q ↦ by
      simp only [discreteMorseChainComplex_d, Category.assoc, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp]
      rw [← Category.assoc (ModuleCat.ofHom _), ← Category.assoc (ModuleCat.ofHom _),
        ← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp,
        connectednessLinear_chain_of_le K R hle q]

/-- Degree-`q` component of `connectednessChainHomOfLe`. -/
@[simp]
theorem connectednessChainHomOfLe_f (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R]
    {V₁ V₂ : K.DiscreteGradientField} (hle : V₂ ≤ V₁) (q : ℕ) :
    (connectednessChainHomOfLe K R hle).f q =
      eqToHom (K.discreteMorseChainComplex_X R V₁ q) ≫
        ModuleCat.ofHom (connectednessLinear K R V₁ V₂ q) ≫
          eqToHom (K.discreteMorseChainComplex_X R V₂ q).symm := by rfl

/-- **Lemma 3.7 (forward direction)**: when `V₁ = V₂ = V`, `connectednessLinear K R V V q` is
the identity map in every degree `q`. -/
theorem connectednessLinear_self_eq_id (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R]
    (V : K.DiscreteGradientField) (q : ℕ) :
    connectednessLinear K R V V q = LinearMap.id := by
  rw [connectednessLinear_eq_projection_comp_inclusion_of_le K R (le_refl V) q,
    K.morseChainProjectionLinear_comp_inclusionLinear R V q]

/-- **Lemma 3.7 (comparable-fields converse)**: if `V₂ ≤ V₁` and every `V₂`-critical face
remains `V₁`-critical (in particular, if the underlying critical cells coincide), then
`V₁ = V₂`. -/
theorem eq_of_le_of_critical_subset {ι' : Type u} (K : AbstractSimplicialComplex ι')
    {V₁ V₂ : K.DiscreteGradientField} (hle : V₂ ≤ V₁)
    (hcrit : ∀ σ : TauCeti.SetLike.Face K, K.IsCriticalFace V₂ σ → K.IsCriticalFace V₁ σ) :
    V₁ = V₂ := by
  apply le_antisymm _ hle
  intro p hp
  by_contra hp2
  have hlow2 : K.IsCriticalFace V₂ p.lower := by
    rw [K.isCriticalFace_iff]
    intro q hq
    have hne : p ≠ q := fun h ↦ hp2 (h ▸ hq)
    obtain ⟨h1, h2, _, _⟩ := (K.isMatching_iff.mp V₁.isMatching) p hp q (hle hq) hne
    exact ⟨h1, h2⟩
  exact (((K.isCriticalFace_iff.mp (hcrit p.lower hlow2)) p hp).1 rfl).elim

attribute [nolint defsWithUnderscore]
  IsConnectedCritical IsStronglyConnected IsConnectedCriticalMorse IsStronglyConnectedMorse
  connectednessCoeff connectednessLinear morseChainEquivGradient morseConnectednessLinear
  connectednessChainHomOfLe

end ConnectednessHomomorphisms

end Papers.arxiv_2508_15736
