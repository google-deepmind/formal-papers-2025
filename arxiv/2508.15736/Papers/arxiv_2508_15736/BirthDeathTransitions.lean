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

public import Papers.arxiv_2508_15736.Connectedness
public import Papers.arxiv_2508_15736.BirthDeath

/-!
# Birth-Death Transition Maps, Chain-Map Property, and Boundary Identities

Formalization of Definition 3.1, Lemma 3.2, Theorem 3.5, and Lemma 3.3 (Equations `(1)`–`(5)`)
of Chong Zheng, *Connecting Discrete Morse Functions via Birth-Death Transitions*
(`arXiv:2508.15736v2`).

As logged in `README.md#formalization-notes`, under the sharp single-pair hypothesis
`V₁ = insert p V₂`
(`p ∉ V₂.pairs`), the death transition `g_q = P_q^{V₁} ∘ₗ I_q^{V₂}` agrees with
`connectednessLinear K R V₂ V₁ q` everywhere except at `(q = m ≥ 1, δ₂ = α̃)`, where it uses
`downUpCoeff R V₁ α̃ α` rather than `upDownCoeff R V₂ α̃ α = 0`. With this repair and the
repaired signs/coefficients in Equations `(3)`–`(5)`, Lemma 3.2, Lemma 3.3, and Theorem 3.5
hold over any ring `R`.

## Main declarations

- `Papers.arxiv_2508_15736.birthTransition`,
  `Papers.arxiv_2508_15736.deathTransition`:
  Definition 3.1 birth and death transition maps `h` and `g`.
- `Papers.arxiv_2508_15736.birthTransition_single_ne`,
  `Papers.arxiv_2508_15736.birthTransition_single_succ`,
  `Papers.arxiv_2508_15736.deathTransition_single_ne`,
  `Papers.arxiv_2508_15736.deathTransition_single_upperCrit`,
  `Papers.arxiv_2508_15736.deathTransition_single_lowerCrit`:
  Lemma 3.2 (with sharp `V₁`-flow coefficient at `α̃`).
- `Papers.arxiv_2508_15736.birthTransitionChainHom`,
  `Papers.arxiv_2508_15736.deathTransitionChainHom`:
  Theorem 3.5 chain-complex morphisms `h : C_*^{V₁} ⟶ C_*^{V₂}` and `g : C_*^{V₂} ⟶ C_*^{V₁}`.
- `Papers.arxiv_2508_15736.morseBoundaryLinear_snd_eq_fst_of_ne`,
  `Papers.arxiv_2508_15736.morseBoundaryLinear_snd_succ`,
  `Papers.arxiv_2508_15736.morseBoundaryLinear_snd_mid`,
  `Papers.arxiv_2508_15736.morseBoundaryLinear_snd_upperCrit`,
  `Papers.arxiv_2508_15736.morseBoundaryLinear_snd_lowerCrit`:
  repaired Lemma 3.3 Equations `(1)`–`(5)`.
-/

public section

noncomputable section

open CategoryTheory AbstractSimplicialComplex

universe u v

namespace Papers.arxiv_2508_15736

section TransitionsAndLemma32

variable {ι : Type u} [LinearOrder ι]

/-- Definition 3.1 (birth transition): the connectedness homomorphism
`h_q : C_q^{V₁}(K; R) →ₗ[R] C_q^{V₂}(K; R)`. -/
def birthTransition {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)]
    {V₁ V₂ : K.DiscreteGradientField} {m : ℕ} (_bd : BirthDeathPair K V₁ V₂ m)
    (R : Type v) [Ring R] (q : ℕ) :
    K.MorseChain R V₁ q →ₗ[R] K.MorseChain R V₂ q :=
  connectednessLinear K R V₁ V₂ q

/-- Whenever `bd : BirthDeathPair K V₁ V₂ m`, `birthTransition bd R q = P_q^{V₂} ∘ₗ I_q^{V₁}`. -/
theorem birthTransition_eq_projection_comp_inclusion {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) (R : Type v) [Ring R] (q : ℕ) :
    birthTransition bd R q =
      (K.morseChainProjectionLinear R V₂ q).comp (K.morseChainInclusionLinear R V₁ q) :=
  connectednessLinear_eq_projection_comp_inclusion_of_le K R bd.le q

/-- Definition 3.1 (repaired death transition):
`g_q = P_q^{V₁} ∘ₗ I_q^{V₂} : C_q^{V₂}(K; R) →ₗ[R] C_q^{V₁}(K; R)`.
Agrees with `connectednessLinear K R V₂ V₁ q` everywhere except at `(q = m ≥ 1, δ₂ = α̃)`,
where `P_m^{V₁} ∘ₗ I_m^{V₂}` uses `downUpCoeff R V₁ α̃ α` rather than `upDownCoeff R V₂ α̃ α = 0`.
-/
def deathTransition {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)]
    {V₁ V₂ : K.DiscreteGradientField} {m : ℕ} (_bd : BirthDeathPair K V₁ V₂ m)
    (R : Type v) [Ring R] (q : ℕ) :
    K.MorseChain R V₂ q →ₗ[R] K.MorseChain R V₁ q :=
  (K.morseChainProjectionLinear R V₁ q).comp (K.morseChainInclusionLinear R V₂ q)

theorem deathTransition_def {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)]
    {V₁ V₂ : K.DiscreteGradientField} {m : ℕ} (bd : BirthDeathPair K V₁ V₂ m)
    (R : Type v) [Ring R] (q : ℕ) :
    deathTransition bd R q =
      (K.morseChainProjectionLinear R V₁ q).comp (K.morseChainInclusionLinear R V₂ q) := by rfl

private lemma gradientLift_apply_eq_zero_of_not_upper
    {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)]
    (R : Type v) [Ring R] (V : K.DiscreteGradientField) {r : ℕ}
    (y : TauCeti.OrderedSimplicialChain K R r) (τ : K.RealizationCell (r + 1))
    (hnot : ∀ v ∈ V.pairs, v.upper ≠ τ.1) :
    K.gradientLift R V r y τ = 0 := by
  classical
  let _ := Fintype.ofFinite (K.RealizationCell r)
  have hy : y = ∑ α : K.RealizationCell r, y α • Finsupp.single α 1 := by
    conv_lhs => rw [← Finsupp.univ_sum_single y]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hy, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, K.gradientLift_single_apply,
    ite_eq_right ?_, mul_zero]
  rintro ⟨v, hv, -, hup⟩
  exact hnot v hv hup

private lemma upDownFlow_single_support_not_lower_snd {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R]
    (V₂ : K.DiscreteGradientField) {r : ℕ} (δ : K.CriticalCell V₂ (r + 1))
    {υ : K.RealizationCell (r + 1)}
    (hmem : υ ∈ (K.upDownFlow R V₂ r (Finsupp.single δ.1 1)).support) :
    ∀ v ∈ V₂.pairs, v.lower ≠ υ.1 := by
  intro v hv hlv
  rw [Finsupp.mem_support_iff, ← K.upDownCoeff_def, K.upDownCoeff_eq_downUpFlow] at hmem
  by_cases hδ : δ.1 = υ
  · subst hδ; exact ((K.isCriticalFace_iff.mp δ.2) v hv).1 hlv.symm
  · rw [ite_eq_right hδ, zero_add] at hmem
    refine hmem (gradientLift_apply_eq_zero_of_not_upper R V₂ _ υ fun w hw hup ↦ ?_)
    exact V₂.isMatching.lower_ne_upper hv hw (hlv.trans hup.symm)

private lemma upDownFlow_single_support_eq_self_or_not_lower_fst {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) (R : Type v) [Ring R] {r : ℕ}
    (δ : K.CriticalCell V₂ (r + 1)) {τ : K.RealizationCell (r + 1)}
    (hmem : τ ∈ (K.upDownFlow R V₂ r (Finsupp.single δ.1 1)).support) :
    τ.1 = bd.pair.lower → τ = δ.1 := by
  intro hlow
  rw [Finsupp.mem_support_iff, ← K.upDownCoeff_def, K.upDownCoeff_eq_downUpFlow] at hmem
  by_contra hne
  have h0 :
      ((K.gradientLift R V₂ r).comp
        ((K.downUpFlow R V₂ r).comp (K.unpairedBoundary R V₂ r))
        (Finsupp.single δ.1 1)) τ = 0 :=
    gradientLift_apply_eq_zero_of_not_upper R V₂ _ τ fun w hw hup ↦
      V₁.isMatching.lower_ne_upper bd.mem_fst (bd.le hw) (hlow.symm.trans hup.symm)
  rw [ite_eq_right (Ne.symm hne), h0, zero_add] at hmem
  exact hmem rfl

private lemma morseChainInclusionLinear_succ_single_eq_upDownFlow
    {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R]
    (V : K.DiscreteGradientField) {r : ℕ} (δ : K.CriticalCell V (r + 1)) :
    K.morseChainInclusionLinear R V (r + 1) (Finsupp.single δ 1) =
      K.upDownFlow R V r (Finsupp.single δ.1 1) := by
  have hnot : ∀ u ∈ V.pairs, u.upper ≠ δ.1.1 := fun u hu hup ↦
    ((K.isCriticalFace_iff.mp δ.2) u hu).2 hup.symm
  rw [morseChainInclusionLinear_succ_single, morseChainHomotopyLinear_def,
    ← K.unpairedBoundary_single_of_not_upper R V hnot, LinearMap.coe_comp,
    Function.comp_apply, K.upDownFlow_eq_id_add_comp_downUpFlow R V r, LinearMap.add_apply,
    LinearMap.id_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.coe_comp, Function.comp_apply]

/-- Outside degree `m` (in particular for `q = 0`), `deathTransition` coincides literally with
`connectednessLinear K R V₂ V₁ q`. -/
theorem deathTransition_eq_connectednessLinear_of_ne {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) (R : Type v) [Ring R] {q : ℕ} (hq : q ≠ m) :
    deathTransition bd R q = connectednessLinear K R V₂ V₁ q := by
  refine Finsupp.lhom_ext' fun δ₂ ↦ LinearMap.ext_ring ?_
  ext δ₁
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, deathTransition_def,
    morseChainProjectionLinear_apply, connectednessLinear_single_apply]
  cases q with
  | zero =>
    rw [morseChainInclusionLinear_zero_single, ← K.downUpCoeff_def, connectednessCoeff_zero]
  | succ r =>
    have hnot_low : ∀ υ ∈ (K.upDownFlow R V₂ r (Finsupp.single δ₂.1 1)).support,
        ∀ u ∈ V₁.pairs, u.lower ≠ υ.1 := by
      intro υ hυ u hu hlow
      rw [bd.pairs_eq, Set.mem_insert_iff] at hu
      rcases hu with rfl | hu
      · have hc : υ.1.1.card = bd.pair.lower.1.card :=
          congrArg (fun f : TauCeti.SetLike.Face K ↦ f.1.card) hlow.symm
        rw [υ.2, bd.lower_card] at hc
        exact hq (by omega)
      · exact upDownFlow_single_support_not_lower_snd R V₂ δ₂ hυ u hu hlow
    rw [morseChainInclusionLinear_succ_single_eq_upDownFlow R V₂ δ₂,
      K.downUpFlow_eq_self_of_support_not_lower R V₁ hnot_low, ← K.upDownCoeff_def,
      connectednessCoeff_succ]

/-- **Lemma 3.2 (birth transition, `q ≠ m + 1`)**: `h_q(δ₁) = δ₁` (viewed in `Cr_q(V₂)`). -/
@[simp]
theorem birthTransition_single_ne {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) (R : Type v) [Ring R] {q : ℕ} (hq : q ≠ m + 1)
    (δ₁ : K.CriticalCell V₁ q) :
    birthTransition bd R q (Finsupp.single δ₁ 1) = Finsupp.single (bd.liftCrit δ₁) 1 := by
  classical
  ext τ
  rw [birthTransition, connectednessLinear_single_apply, Finsupp.single_apply]
  cases q with
  | zero =>
    have hnot2 : ∀ u ∈ V₂.pairs, u.lower ≠ δ₁.1.1 := fun u hu hlow ↦
      ((K.isCriticalFace_iff.mp δ₁.2) u (bd.le hu)).1 hlow.symm
    rw [connectednessCoeff_zero, K.downUpCoeff_eq_ite_of_not_lower R V₂ hnot2]
    by_cases h : bd.liftCrit δ₁ = τ
    · subst h; rw [bd.liftCrit_coe, ite_eq_left rfl, ite_eq_left rfl]
    · have hne : δ₁.1 ≠ τ.1 := by
        intro heq
        apply h
        apply CriticalCell.ext
        exact congrArg (fun x : K.RealizationCell 0 ↦ x.1.1) ((bd.liftCrit_coe δ₁).trans heq)
      rw [ite_eq_right hne, ite_eq_right h]
  | succ r =>
    rw [connectednessCoeff_succ]
    have hnot : ∀ u ∈ V₁.pairs, u.upper ≠ τ.1.1 := by
      intro u hu hup
      rw [bd.pairs_eq, Set.mem_insert_iff] at hu
      rcases hu with rfl | hu
      · have hc : τ.1.1.1.card = bd.pair.upper.1.card :=
          congrArg (fun f : TauCeti.SetLike.Face K ↦ f.1.card) hup.symm
        rw [τ.1.2, bd.pair.card_eq, bd.lower_card] at hc
        exact hq (by omega)
      · exact ((K.isCriticalFace_iff.mp τ.2) u hu).2 hup.symm
    rw [K.upDownCoeff_eq_ite_of_not_upper R V₁ hnot]
    by_cases h : bd.liftCrit δ₁ = τ
    · subst h; rw [bd.liftCrit_coe, ite_eq_left rfl, ite_eq_left rfl]
    · have hne : δ₁.1 ≠ τ.1 := by
        intro heq
        apply h
        apply CriticalCell.ext
        exact congrArg (fun x : K.RealizationCell (r + 1) ↦ x.1.1) ((bd.liftCrit_coe δ₁).trans heq)
      rw [ite_eq_right hne, ite_eq_right h]

/-- **Lemma 3.2 (birth transition, `q = m + 1`)**:
`h_{m + 1}(σ₁) = σ₁ + upDownCoeff R V₁ σ₁ σ̃ • σ̃`. -/
@[simp]
theorem birthTransition_single_succ {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) (R : Type v) [Ring R] (σ₁ : K.CriticalCell V₁ (m + 1)) :
    birthTransition bd R (m + 1) (Finsupp.single σ₁ 1) =
      Finsupp.single (bd.liftCrit σ₁) 1 +
        K.upDownCoeff R V₁ σ₁.1 bd.upperCell • Finsupp.single bd.upperCrit 1 := by
  classical
  ext τ
  rw [birthTransition, connectednessLinear_single_apply, connectednessCoeff_succ,
    Finsupp.add_apply, Finsupp.smul_single, Finsupp.single_apply, Finsupp.single_apply,
    smul_eq_mul, mul_one]
  by_cases hτ : τ = bd.upperCrit
  · subst hτ
    rw [ite_eq_left rfl, ite_eq_right (bd.liftCrit_ne_upperCrit σ₁), zero_add, bd.upperCrit_val]
  · obtain ⟨τ₁, hτ₁⟩ := bd.exists_liftCrit_of_ne_upper hτ
    have hnot : ∀ u ∈ V₁.pairs, u.upper ≠ τ.1.1 := by
      intro u hu hup
      rw [← hτ₁, bd.liftCrit_coe] at hup
      exact ((K.isCriticalFace_iff.mp τ₁.2) u hu).2 hup.symm
    rw [ite_eq_right (Ne.symm hτ), add_zero, K.upDownCoeff_eq_ite_of_not_upper R V₁ hnot]
    by_cases h : bd.liftCrit σ₁ = τ
    · subst h; rw [bd.liftCrit_coe, ite_eq_left rfl, ite_eq_left rfl]
    · have hne : σ₁.1 ≠ τ.1 := by
        intro heq
        apply h
        apply CriticalCell.ext
        exact congrArg (fun x : K.RealizationCell (m + 1) ↦ x.1.1) ((bd.liftCrit_coe σ₁).trans heq)
      rw [ite_eq_right hne, ite_eq_right h]

/-- **Lemma 3.2 (death transition, non-paired cell)**: for any `δ₂ : K.CriticalCell V₂ q` with
`δ₂.1 ≠ α̃, σ̃`, `g_q(δ₂)` is the corresponding `V₁`-critical cell. -/
theorem deathTransition_single_ne {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) (R : Type v) [Ring R] {q : ℕ} (δ₂ : K.CriticalCell V₂ q)
    (hl : δ₂.1.1 ≠ bd.pair.lower) (hu : δ₂.1.1 ≠ bd.pair.upper) :
    deathTransition bd R q (Finsupp.single δ₂ 1) =
      Finsupp.single ⟨δ₂.1, bd.isCritical_fst_of_snd δ₂.2 hl hu⟩ 1 := by
  classical
  have hcrit₁ : K.IsCriticalFace V₁ δ₂.1.1 := bd.isCritical_fst_of_snd δ₂.2 hl hu
  let δ₁ : K.CriticalCell V₁ q := ⟨δ₂.1, hcrit₁⟩
  change deathTransition bd R q (Finsupp.single δ₂ 1) = Finsupp.single δ₁ 1
  ext τ
  rw [deathTransition_def, LinearMap.coe_comp, Function.comp_apply,
    morseChainProjectionLinear_apply, Finsupp.single_apply]
  cases q with
  | zero =>
    rw [morseChainInclusionLinear_zero_single,
      K.downUpFlow_single_eq_self_of_not_lower R V₁ fun u hu' hlow ↦
        ((K.isCriticalFace_iff.mp hcrit₁) u hu').1 hlow.symm,
      Finsupp.single_apply]
    by_cases h : δ₁ = τ
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
    · have hne : δ₂.1 ≠ τ.1 :=
        fun heq ↦ h (CriticalCell.ext (congrArg (fun x : K.RealizationCell 0 ↦ x.1.1) heq))
      rw [ite_eq_right hne, ite_eq_right h]
  | succ r =>
    have hnot_low : ∀ υ ∈ (K.upDownFlow R V₂ r (Finsupp.single δ₂.1 1)).support,
        ∀ u ∈ V₁.pairs, u.lower ≠ υ.1 := by
      intro υ hυ u hu' hlow
      rw [bd.pairs_eq, Set.mem_insert_iff] at hu'
      rcases hu' with rfl | hu'
      · have heq := upDownFlow_single_support_eq_self_or_not_lower_fst bd R δ₂ hυ hlow.symm
        exact hl (by rw [← congrArg (fun x : K.RealizationCell (r + 1) ↦ x.1) heq, hlow])
      · exact upDownFlow_single_support_not_lower_snd R V₂ δ₂ hυ u hu' hlow
    have hnot2 : ∀ u ∈ V₂.pairs, u.upper ≠ τ.1.1 := fun u hu' hup ↦
      ((K.isCriticalFace_iff.mp τ.2) u (bd.le hu')).2 hup.symm
    rw [morseChainInclusionLinear_succ_single_eq_upDownFlow R V₂ δ₂,
      K.downUpFlow_eq_self_of_support_not_lower R V₁ hnot_low, ← K.upDownCoeff_def,
      K.upDownCoeff_eq_ite_of_not_upper R V₂ hnot2]
    by_cases h : δ₁ = τ
    · subst h; simp [δ₁]
    · have hne : δ₂.1 ≠ τ.1 :=
        fun heq ↦ h (CriticalCell.ext (congrArg (fun x : K.RealizationCell (r + 1) ↦ x.1.1) heq))
      rw [ite_eq_right hne, ite_eq_right h]

/-- **Lemma 3.2 (death transition on `σ̃`)**: `g_{m + 1}(σ̃) = 0`. -/
@[simp]
theorem deathTransition_single_upperCrit {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) (R : Type v) [Ring R] :
    deathTransition bd R (m + 1) (Finsupp.single bd.upperCrit 1) = 0 := by
  classical
  rw [deathTransition_eq_connectednessLinear_of_ne bd R (Nat.succ_ne_self m)]
  ext σ₁
  have hnot2 : ∀ u ∈ V₂.pairs, u.upper ≠ σ₁.1.1 := fun u hu hup ↦
    ((K.isCriticalFace_iff.mp σ₁.2) u (bd.le hu)).2 hup.symm
  rw [connectednessLinear_single_apply, connectednessCoeff_succ, Finsupp.zero_apply,
    K.upDownCoeff_eq_ite_of_not_upper R V₂ hnot2, ite_eq_right_iff]
  intro heq
  have h : bd.upperCrit.1.1 = σ₁.1.1 :=
    congrArg (fun x : K.RealizationCell (m + 1) ↦ x.1) heq
  rw [bd.upperCrit_val, bd.upperCell_val] at h
  exact (bd.not_isCritical_fst_upper (h ▸ σ₁.2)).elim

/-- **Lemma 3.2 (repaired death transition on `α̃`)**:
`g_m(α̃) = ∑ α : Cr_m(V₁), downUpCoeff R V₁ α̃ α • α`. -/
theorem deathTransition_single_lowerCrit {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) (R : Type v) [Ring R] :
    deathTransition bd R m (Finsupp.single bd.lowerCrit 1) =
      let _ := Fintype.ofFinite (K.CriticalCell V₁ m)
      ∑ α : K.CriticalCell V₁ m,
        K.downUpCoeff R V₁ bd.lowerCell α.1 • Finsupp.single α 1 := by
  classical
  let _ := Fintype.ofFinite (K.CriticalCell V₁ m)
  ext α
  rw [deathTransition_def, LinearMap.coe_comp, Function.comp_apply,
    morseChainProjectionLinear_apply, Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  cases m with
  | zero =>
    rw [morseChainInclusionLinear_zero_single, ← K.downUpCoeff_def, bd.lowerCrit_val]
  | succ r =>
    have hnot : ∀ u ∈ V₂.pairs, u.upper ≠ bd.lowerCell.1 := fun u hu hup ↦ by
      rw [← bd.lowerCrit_val] at hup
      exact ((K.isCriticalFace_iff.mp bd.lowerCrit.2) u hu).2 hup.symm
    have hincl : K.morseChainInclusionLinear R V₂ (r + 1) (Finsupp.single bd.lowerCrit 1) =
        Finsupp.single bd.lowerCell 1 +
          (K.gradientLift R V₂ r) (K.downUpFlow R V₂ r
            (K.unpairedBoundary R V₂ r (Finsupp.single bd.lowerCell 1))) := by
      rw [morseChainInclusionLinear_succ_single, bd.lowerCrit_val, morseChainHomotopyLinear_def,
        ← K.unpairedBoundary_single_of_not_upper R V₂ hnot, LinearMap.coe_comp,
        Function.comp_apply]
    let z := (K.gradientLift R V₂ r) (K.downUpFlow R V₂ r
      (K.unpairedBoundary R V₂ r (Finsupp.single bd.lowerCell 1)))
    have hz_flow : (K.downUpFlow R V₁ (r + 1) z) α.1 = 0 := by
      have hz_not : ∀ τ ∈ z.support, ∀ u ∈ V₁.pairs, u.lower ≠ τ.1 := by
        intro τ hτ u hu hlow
        rw [Finsupp.mem_support_iff] at hτ
        refine hτ (gradientLift_apply_eq_zero_of_not_upper R V₂ _ τ fun v hv hup ↦ ?_)
        exact V₁.isMatching.lower_ne_upper hu (bd.le hv) (hlow.trans hup.symm)
      rw [K.downUpFlow_eq_self_of_support_not_lower R V₁ hz_not]
      exact gradientLift_apply_eq_zero_of_not_upper R V₂ _ α.1 fun v hv hup ↦
        ((K.isCriticalFace_iff.mp α.2) v (bd.le hv)).2 hup.symm
    rw [hincl, map_add, Finsupp.add_apply, hz_flow, add_zero, ← K.downUpCoeff_def]

end TransitionsAndLemma32

section BoundaryEquationsLemma33

variable {ι : Type u} [LinearOrder ι]

/-- **Theorem 3.5 (chain map property of `birthTransition`)**. -/
theorem birthTransition_chain {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) (R : Type v) [Ring R] (q : ℕ) :
    (birthTransition bd R q).comp (K.morseBoundaryLinear R V₁ q) =
      (K.morseBoundaryLinear R V₂ q).comp (birthTransition bd R (q + 1)) := by
  rw [birthTransition]
  exact connectednessLinear_chain_of_le K R bd.le q

/-- **Theorem 3.5 (chain map property of `deathTransition`)**. -/
theorem deathTransition_chain {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) (R : Type v) [Ring R] (q : ℕ) :
    (deathTransition bd R q).comp (K.morseBoundaryLinear R V₂ q) =
      (K.morseBoundaryLinear R V₁ q).comp (deathTransition bd R (q + 1)) := by
  rw [deathTransition_def bd, deathTransition_def bd, LinearMap.comp_assoc,
    ← K.boundary_comp_morseChainInclusionLinear R V₂ q, ← LinearMap.comp_assoc,
    K.morseChainProjectionLinear_comp_boundary R V₁ q, LinearMap.comp_assoc]

/-- Chain-complex morphism `birthTransitionChainHom : C_*^{V₁} ⟶ C_*^{V₂}`. -/
def birthTransitionChainHom {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) (R : Type v) [Ring R] :
    K.discreteMorseChainComplex R V₁ ⟶ K.discreteMorseChainComplex R V₂ :=
  connectednessChainHomOfLe K R bd.le

/-- Degree-`q` component of `birthTransitionChainHom bd R`. -/
@[simp]
theorem birthTransitionChainHom_f {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) (R : Type v) [Ring R] (q : ℕ) :
    (birthTransitionChainHom bd R).f q =
      eqToHom (K.discreteMorseChainComplex_X R V₁ q) ≫
        ModuleCat.ofHom (birthTransition bd R q) ≫
          eqToHom (K.discreteMorseChainComplex_X R V₂ q).symm := by
  change (connectednessChainHomOfLe K R bd.le).f q = _
  rw [connectednessChainHomOfLe_f]; rfl

/-- Chain-complex morphism `deathTransitionChainHom : C_*^{V₂} ⟶ C_*^{V₁}`. -/
def deathTransitionChainHom {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) (R : Type v) [Ring R] :
    K.discreteMorseChainComplex R V₂ ⟶ K.discreteMorseChainComplex R V₁ :=
  ChainComplex.ofHom
    (fun q ↦ eqToHom (K.discreteMorseChainComplex_X R V₂ q) ≫
      ModuleCat.ofHom (deathTransition bd R q) ≫
        eqToHom (K.discreteMorseChainComplex_X R V₁ q).symm)
    fun q ↦ by
      simp only [discreteMorseChainComplex_d, Category.assoc, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp]
      rw [← Category.assoc (ModuleCat.ofHom _), ← Category.assoc (ModuleCat.ofHom _),
        ← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp,
        deathTransition_chain bd R q]

/-- Degree-`q` component of `deathTransitionChainHom bd R`. -/
@[simp]
theorem deathTransitionChainHom_f {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) (R : Type v) [Ring R] (q : ℕ) :
    (deathTransitionChainHom bd R).f q =
      eqToHom (K.discreteMorseChainComplex_X R V₂ q) ≫
        ModuleCat.ofHom (deathTransition bd R q) ≫
          eqToHom (K.discreteMorseChainComplex_X R V₁ q).symm := by rfl

private lemma downUpStep_lowerCell {K : AbstractSimplicialComplex ι}
    {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) (R : Type v) [Ring R] :
    K.downUpStep R V₁ m (Finsupp.single bd.lowerCell 1) =
      Finsupp.single bd.lowerCell 1 -
        bd.sign R • TauCeti.OrderedSimplicialChain.boundaryCell R bd.upperCell := by
  have hpair : ∃ u ∈ V₁.pairs, u.lower = bd.lowerCell.1 ∧ u.upper = bd.upperCell.1 :=
    ⟨bd.pair, bd.mem_fst, bd.lowerCell_val.symm, bd.upperCell_val.symm⟩
  ext δ
  rw [K.downUpStep_single_apply_of_pair R V₁ hpair, Finsupp.sub_apply, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul, BirthDeathPair.sign_def, ← incidenceSign_def]
  by_cases hδ : δ = bd.lowerCell
  · subst hδ
    rw [ite_eq_left rfl, Finsupp.single_eq_same, K.incidenceSign_mul_self R bd.lower_subset_upper,
      sub_self]
  · rw [ite_eq_right hδ, Finsupp.single_eq_of_ne hδ, zero_sub, neg_mul]

/-- Key flow identity for `V₁`:
`downUpFlow R V₁ m (boundaryCell R σ̃) = k • single α̃ 1`. -/
theorem BirthDeathPair.downUpFlow_upperCell_boundary {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) (R : Type v) [Ring R] :
    K.downUpFlow R V₁ m (TauCeti.OrderedSimplicialChain.boundaryCell R bd.upperCell) =
      bd.sign R • Finsupp.single bd.lowerCell 1 := by
  have hrec := LinearMap.congr_fun (K.downUpFlow_eq_id_add_comp_step R V₁ m)
    (Finsupp.single bd.lowerCell 1)
  rw [LinearMap.add_apply, LinearMap.id_apply, LinearMap.coe_comp, Function.comp_apply,
    downUpStep_lowerCell bd R, map_sub, map_smul] at hrec
  have hcancel : bd.sign R •
      K.downUpFlow R V₁ m (TauCeti.OrderedSimplicialChain.boundaryCell R bd.upperCell) =
      Finsupp.single bd.lowerCell 1 := by
    have h1 : K.downUpFlow R V₁ m (Finsupp.single bd.lowerCell 1) +
        bd.sign R •
          K.downUpFlow R V₁ m (TauCeti.OrderedSimplicialChain.boundaryCell R bd.upperCell) =
        K.downUpFlow R V₁ m (Finsupp.single bd.lowerCell 1) +
          Finsupp.single bd.lowerCell 1 := by
      calc
        K.downUpFlow R V₁ m (Finsupp.single bd.lowerCell 1) +
            bd.sign R •
              K.downUpFlow R V₁ m (TauCeti.OrderedSimplicialChain.boundaryCell R bd.upperCell)
            = (Finsupp.single bd.lowerCell 1 +
                (K.downUpFlow R V₁ m (Finsupp.single bd.lowerCell 1) -
                  bd.sign R • K.downUpFlow R V₁ m
                    (TauCeti.OrderedSimplicialChain.boundaryCell R bd.upperCell))) +
                bd.sign R • K.downUpFlow R V₁ m
                  (TauCeti.OrderedSimplicialChain.boundaryCell R bd.upperCell) := by
                conv_lhs => arg 1; rw [hrec]
        _ = K.downUpFlow R V₁ m (Finsupp.single bd.lowerCell 1) +
              Finsupp.single bd.lowerCell 1 := by abel
    exact add_left_cancel h1
  calc
    K.downUpFlow R V₁ m (TauCeti.OrderedSimplicialChain.boundaryCell R bd.upperCell)
        = (bd.sign R * bd.sign R) •
            K.downUpFlow R V₁ m (TauCeti.OrderedSimplicialChain.boundaryCell R bd.upperCell) := by
          rw [bd.sign_mul_self, one_smul]
    _ = bd.sign R • Finsupp.single bd.lowerCell 1 := by
          rw [mul_smul, hcancel]

private lemma downUpStep_sub_single_eq {K : AbstractSimplicialComplex ι}
    {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) (R : Type v) [Ring R] (γ : K.RealizationCell m) :
    K.downUpStep R V₁ m (Finsupp.single γ 1) - K.downUpStep R V₂ m (Finsupp.single γ 1) =
      if γ = bd.lowerCell then
        Finsupp.single bd.lowerCell 1 -
          bd.sign R • TauCeti.OrderedSimplicialChain.boundaryCell R bd.upperCell
      else 0 := by
  by_cases hγ : γ = bd.lowerCell
  · subst hγ
    rw [ite_eq_left rfl]
    have hnot2 : ∀ u ∈ V₂.pairs, u.lower ≠ bd.lowerCell.1 := fun u hu hlow ↦ by
      rw [← bd.lowerCrit_val] at hlow
      exact ((K.isCriticalFace_iff.mp bd.lowerCrit.2) u hu).1 hlow.symm
    rw [K.downUpStep_single_of_not_lower R V₂ hnot2, sub_zero, downUpStep_lowerCell bd R]
  · rw [ite_eq_right hγ]
    by_cases hlow2 : ∃ u ∈ V₂.pairs, u.lower = γ.1
    · obtain ⟨u, hu, hlow⟩ := hlow2
      have hcard : u.upper.1.card = m + 2 := by rw [u.card_eq, hlow, γ.2]
      let β : K.RealizationCell (m + 1) := ⟨u.upper, hcard⟩
      have hp2 : ∃ u' ∈ V₂.pairs, u'.lower = γ.1 ∧ u'.upper = β.1 := ⟨u, hu, hlow, rfl⟩
      have hp1 : ∃ u' ∈ V₁.pairs, u'.lower = γ.1 ∧ u'.upper = β.1 := ⟨u, bd.le hu, hlow, rfl⟩
      ext δ
      rw [Finsupp.sub_apply, K.downUpStep_single_apply_of_pair R V₁ hp1,
        K.downUpStep_single_apply_of_pair R V₂ hp2, sub_self, Finsupp.zero_apply]
    · push Not at hlow2
      have hlow1 : ∀ u ∈ V₁.pairs, u.lower ≠ γ.1 := by
        intro u hu hlow
        rw [bd.pairs_eq, Set.mem_insert_iff] at hu
        rcases hu with rfl | hu
        · exact hγ (RealizationCell.ext (congrArg (fun f : TauCeti.SetLike.Face K ↦ f.1)
            (hlow.symm.trans bd.lowerCell_val.symm)))
        · exact hlow2 u hu hlow
      rw [K.downUpStep_single_of_not_lower R V₁ hlow1,
        K.downUpStep_single_of_not_lower R V₂ hlow2, sub_zero]

private lemma downUpFlow_snd_eq_fst_add {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) (R : Type v) [Ring R]
    (x : TauCeti.OrderedSimplicialChain K R m) :
    K.downUpFlow R V₂ m x = K.downUpFlow R V₁ m x +
      ((K.downUpFlow R V₂ m x) bd.lowerCell) •
        (Finsupp.single bd.lowerCell 1 -
          K.downUpFlow R V₁ m (Finsupp.single bd.lowerCell 1)) := by
  classical
  have hdiff : K.downUpFlow R V₂ m - K.downUpFlow R V₁ m =
      (K.downUpFlow R V₁ m).comp
        (((K.downUpStep R V₂ m) - (K.downUpStep R V₁ m)).comp (K.downUpFlow R V₂ m)) := by
    calc
      K.downUpFlow R V₂ m - K.downUpFlow R V₁ m
          = ((K.downUpFlow R V₁ m).comp (LinearMap.id - K.downUpStep R V₁ m)).comp
              (K.downUpFlow R V₂ m) -
            (K.downUpFlow R V₁ m).comp
              ((LinearMap.id - K.downUpStep R V₂ m).comp (K.downUpFlow R V₂ m)) := by
            rw [K.id_sub_step_comp_downUpFlow, LinearMap.id_comp,
              K.downUpFlow_id_sub_step, LinearMap.comp_id]
      _ = (K.downUpFlow R V₁ m).comp
            (((LinearMap.id - K.downUpStep R V₁ m) - (LinearMap.id - K.downUpStep R V₂ m)).comp
              (K.downUpFlow R V₂ m)) := by
            simp only [LinearMap.comp_assoc, LinearMap.sub_comp, LinearMap.comp_sub]
      _ = _ := by congr 1; congr 1; abel
  have hstep_diff : ∀ y : TauCeti.OrderedSimplicialChain K R m,
      K.downUpStep R V₂ m y - K.downUpStep R V₁ m y =
        (y bd.lowerCell) •
          (bd.sign R • TauCeti.OrderedSimplicialChain.boundaryCell R bd.upperCell -
            Finsupp.single bd.lowerCell 1) := by
    intro y
    let _ := Fintype.ofFinite (K.RealizationCell m)
    have hy : y = ∑ γ : K.RealizationCell m, y γ • Finsupp.single γ 1 := by
      conv_lhs => rw [← Finsupp.univ_sum_single y]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    conv_lhs => rw [hy, map_sum, map_sum, ← Finset.sum_sub_distrib]
    have hterm : ∀ γ : K.RealizationCell m,
        K.downUpStep R V₂ m (y γ • Finsupp.single γ 1) -
          K.downUpStep R V₁ m (y γ • Finsupp.single γ 1) =
        if γ = bd.lowerCell then
          (y bd.lowerCell) •
            (bd.sign R • TauCeti.OrderedSimplicialChain.boundaryCell R bd.upperCell -
              Finsupp.single bd.lowerCell 1)
        else 0 := by
      intro γ
      rw [map_smul, map_smul, ← smul_sub, ← neg_sub (K.downUpStep R V₁ m (Finsupp.single γ 1)),
        downUpStep_sub_single_eq bd R γ]
      split_ifs with hγ
      · subst hγ; rw [smul_neg, ← smul_neg, neg_sub]
      · rw [neg_zero, smul_zero]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  have hx := LinearMap.congr_fun hdiff x
  rw [LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply, hstep_diff,
    map_smul, map_sub, map_smul, bd.downUpFlow_upperCell_boundary R,
    smul_smul, bd.sign_mul_self, one_smul] at hx
  calc
    K.downUpFlow R V₂ m x
        = K.downUpFlow R V₁ m x + (K.downUpFlow R V₂ m x - K.downUpFlow R V₁ m x) := by abel
    _ = K.downUpFlow R V₁ m x +
          ((K.downUpFlow R V₂ m x) bd.lowerCell) •
            (Finsupp.single bd.lowerCell 1 -
              K.downUpFlow R V₁ m (Finsupp.single bd.lowerCell 1)) := by
          rw [hx]

/-- **Lemma 3.3, Equation `(4)` (repaired)**:
`∂_{m + 1}^{V₂}(σ̃) = k • α̃ - ∑ α ∈ Cr_m(V₁), (k * downUpCoeff R V₁ α̃ α) • α`. -/
theorem morseBoundaryLinear_snd_upperCrit {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) (R : Type v) [Ring R] :
    K.morseBoundaryLinear R V₂ m (Finsupp.single bd.upperCrit 1) =
      let _ := Fintype.ofFinite (K.CriticalCell V₁ m)
      bd.sign R • Finsupp.single bd.lowerCrit 1 -
        ∑ α : K.CriticalCell V₁ m,
          (bd.sign R * K.downUpCoeff R V₁ bd.lowerCell α.1) •
            Finsupp.single (bd.liftCrit α) 1 := by
  classical
  let _ := Fintype.ofFinite (K.CriticalCell V₁ m)
  ext α₂
  rw [K.morseBoundaryLinear_single_apply, Finsupp.sub_apply, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul, Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
  by_cases hlow : α₂ = bd.lowerCrit
  · subst hlow
    rw [Finsupp.single_eq_same, mul_one, bd.upperCrit_val, bd.lowerCrit_val,
      bd.morseBoundaryCoeff_pair R]
    have hz : (∑ α : K.CriticalCell V₁ m,
        (Finsupp.single (bd.liftCrit α)
          (bd.sign R * K.downUpCoeff R V₁ bd.lowerCell α.1)) bd.lowerCrit) = 0 := by
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      exact Finsupp.single_eq_of_ne (bd.liftCrit_ne_lowerCrit α).symm
    rw [hz, sub_zero]
  · obtain ⟨α₁, rfl⟩ := bd.exists_liftCrit_of_ne_lower hlow
    rw [Finsupp.single_eq_of_ne (bd.liftCrit_ne_lowerCrit α₁), mul_zero, zero_sub,
      Finset.sum_eq_single α₁]
    · rw [Finsupp.single_eq_same, K.morseBoundaryCoeff_def, bd.upperCrit_val]
      have hb := downUpFlow_snd_eq_fst_add bd R
        (TauCeti.OrderedSimplicialChain.boundaryCell R bd.upperCell)
      have hk_coord : (K.downUpFlow R V₂ m
          (TauCeti.OrderedSimplicialChain.boundaryCell R bd.upperCell)) bd.lowerCell =
          bd.sign R := by
        rw [← K.morseBoundaryCoeff_def]
        exact bd.morseBoundaryCoeff_pair R
      rw [hk_coord, bd.downUpFlow_upperCell_boundary R] at hb
      have hα₁' := congrArg (fun f : TauCeti.OrderedSimplicialChain K R m ↦ f α₁.1) hb
      have hne_low : bd.lowerCell ≠ α₁.1 := by
        intro heq
        have heq' : α₁.1.1 = bd.pair.lower :=
          (congrArg (fun x : K.RealizationCell m ↦ x.1) heq).symm.trans bd.lowerCell_val
        exact bd.not_isCritical_fst_lower (heq' ▸ α₁.2)
      simp only [Finsupp.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        Finsupp.sub_apply, Finsupp.single_eq_of_ne hne_low.symm, mul_zero, zero_add,
        zero_sub, ← K.downUpCoeff_def, mul_neg] at hα₁'
      conv_lhs at hα₁' => rw [← bd.liftCrit_coe α₁]
      exact hα₁'
    · intro α _ hne
      exact Finsupp.single_eq_of_ne (fun heq ↦ hne (bd.liftCrit_injective heq.symm))
    · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma birthTransition_eq_mapDomain_of_ne {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) (R : Type v) [Ring R] {q : ℕ} (hq : q ≠ m + 1)
    (x : K.MorseChain R V₁ q) :
    birthTransition bd R q x = x.mapDomain bd.liftCrit := by
  classical
  let f : K.MorseChain R V₁ q →ₗ[R] K.MorseChain R V₂ q :=
    Finsupp.lmapDomain R R bd.liftCrit
  change birthTransition bd R q x = f x
  revert x
  rw [← LinearMap.ext_iff]
  refine Finsupp.lhom_ext' fun δ₁ ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, f,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, birthTransition_single_ne bd R hq]

/-- **Lemma 3.3, Equation `(1)`**: for `q ≠ m, m + 1` (i.e. `q + 1 ≠ m + 1, m + 2`),
`∂_q^{V₂}(δ) = ∂_q^{V₁}(δ)` under `bd.liftCrit`. -/
theorem morseBoundaryLinear_snd_eq_fst_of_ne {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) (R : Type v) [Ring R] {q : ℕ} (hqm : q ≠ m)
    (hqn : q ≠ m + 1) (δ₁ : K.CriticalCell V₁ (q + 1)) :
    K.morseBoundaryLinear R V₂ q (Finsupp.single (bd.liftCrit δ₁) 1) =
      (K.morseBoundaryLinear R V₁ q (Finsupp.single δ₁ 1)).mapDomain bd.liftCrit := by
  have hc := LinearMap.congr_fun (birthTransition_chain bd R q) (Finsupp.single δ₁ 1)
  simp only [LinearMap.coe_comp, Function.comp_apply] at hc
  rw [birthTransition_single_ne bd R (by omega : q + 1 ≠ m + 1),
    birthTransition_eq_mapDomain_of_ne bd R hqn] at hc
  exact hc.symm

/-- **Lemma 3.3, Equation `(2)`**: for any `τ₁ : Cr_{m + 2}(V₁)` (`= Cr_{m + 2}(V₂)`),
`∂_{m + 2}^{V₂}(τ) = ∂_{m + 2}^{V₁}(τ) + ∑ σ ∈ Cr_{m + 1}(V₁), d(τ, σ) n(σ, σ̃) σ̃`. -/
theorem morseBoundaryLinear_snd_succ {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) (R : Type v) [Ring R] (τ₁ : K.CriticalCell V₁ (m + 2)) :
    K.morseBoundaryLinear R V₂ (m + 1) (Finsupp.single (bd.liftCrit τ₁) 1) =
      (K.morseBoundaryLinear R V₁ (m + 1) (Finsupp.single τ₁ 1)).mapDomain bd.liftCrit +
        (let _ := Fintype.ofFinite (K.CriticalCell V₁ (m + 1))
        ∑ σ : K.CriticalCell V₁ (m + 1),
          K.morseBoundaryCoeff R V₁ (m + 1) τ₁.1 σ.1 *
            K.upDownCoeff R V₁ σ.1 bd.upperCell) •
          Finsupp.single bd.upperCrit 1 := by
  classical
  let _ := Fintype.ofFinite (K.CriticalCell V₁ (m + 1))
  have hc := LinearMap.congr_fun (birthTransition_chain bd R (m + 1)) (Finsupp.single τ₁ 1)
  simp only [LinearMap.coe_comp, Function.comp_apply] at hc
  rw [birthTransition_single_ne bd R (by omega : m + 2 ≠ m + 1)] at hc
  rw [← hc, K.morseBoundaryLinear_single_eq_sum R V₁ τ₁, map_sum]
  simp_rw [map_smul, birthTransition_single_succ, smul_add, Finset.sum_add_distrib, smul_smul]
  congr 1
  · simp_rw [← Finsupp.lmapDomain_apply R R bd.liftCrit, map_sum, map_smul,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  · rw [Finset.sum_smul]

/-- **Lemma 3.3, Equation `(3)` (repaired)**: for any `σ₁ : Cr_{m + 1}(V₁)`,
`∂_{m + 1}^{V₂}(σ) = ∂_{m + 1}^{V₁}(σ) - upDownCoeff R V₁ σ σ̃ • ∂_{m + 1}^{V₂}(σ̃)`. -/
theorem morseBoundaryLinear_snd_mid {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) (R : Type v) [Ring R] (σ₁ : K.CriticalCell V₁ (m + 1)) :
    K.morseBoundaryLinear R V₂ m (Finsupp.single (bd.liftCrit σ₁) 1) =
      (K.morseBoundaryLinear R V₁ m (Finsupp.single σ₁ 1)).mapDomain bd.liftCrit -
        K.upDownCoeff R V₁ σ₁.1 bd.upperCell •
          K.morseBoundaryLinear R V₂ m (Finsupp.single bd.upperCrit 1) := by
  have hc := LinearMap.congr_fun (birthTransition_chain bd R m) (Finsupp.single σ₁ 1)
  simp only [LinearMap.coe_comp, Function.comp_apply] at hc
  rw [birthTransition_eq_mapDomain_of_ne bd R (Nat.ne_of_lt (Nat.lt_succ_self m)),
    birthTransition_single_succ, map_add, map_smul] at hc
  exact eq_sub_of_add_eq hc.symm

/-- **Lemma 3.3, Equation `(5)` (repaired, `m = r + 1 ≥ 1`)**:
`∂_r^{V₂}(α̃) = ∑ α ∈ Cr_{r + 1}(V₁), downUpCoeff R V₁ α̃ α • ∂_r^{V₁}(α)`. -/
theorem morseBoundaryLinear_snd_lowerCrit {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {r : ℕ}
    (bd : BirthDeathPair K V₁ V₂ (r + 1)) (R : Type v) [Ring R] :
    K.morseBoundaryLinear R V₂ r (Finsupp.single bd.lowerCrit 1) =
      let _ := Fintype.ofFinite (K.CriticalCell V₁ (r + 1))
      ∑ α : K.CriticalCell V₁ (r + 1),
        K.downUpCoeff R V₁ bd.lowerCell α.1 •
          (K.morseBoundaryLinear R V₁ r (Finsupp.single α 1)).mapDomain bd.liftCrit := by
  classical
  let _ := Fintype.ofFinite (K.CriticalCell V₁ (r + 1))
  have hc := LinearMap.congr_fun (deathTransition_chain bd R r) (Finsupp.single bd.lowerCrit 1)
  simp only [LinearMap.coe_comp, Function.comp_apply] at hc
  rw [deathTransition_single_lowerCrit bd R, map_sum] at hc
  simp_rw [map_smul] at hc
  have hg_inv : ∀ y : K.MorseChain R V₂ r,
      (deathTransition bd R r y).mapDomain bd.liftCrit = y := by
    let g_eq : (K.MorseChain R V₂ r →ₗ[R] K.MorseChain R V₂ r) :=
      (Finsupp.lmapDomain R R bd.liftCrit).comp (deathTransition bd R r)
    intro y
    change g_eq y = (LinearMap.id (R := R)) y
    revert y
    rw [← LinearMap.ext_iff]
    refine Finsupp.lhom_ext' fun ω₂ ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, g_eq,
      Finsupp.lmapDomain_apply, LinearMap.id_apply]
    have hl : ω₂.1.1 ≠ bd.pair.lower := fun heq ↦ by
      have hc' : ω₂.1.1.1.card = bd.pair.lower.1.card :=
        congrArg (fun f : TauCeti.SetLike.Face K ↦ f.1.card) heq
      rw [ω₂.1.2, bd.lower_card] at hc'
      omega
    have hu : ω₂.1.1 ≠ bd.pair.upper := fun heq ↦ by
      have hc' : ω₂.1.1.1.card = bd.pair.upper.1.card :=
        congrArg (fun f : TauCeti.SetLike.Face K ↦ f.1.card) heq
      rw [ω₂.1.2, bd.pair.card_eq, bd.lower_card] at hc'
      omega
    rw [deathTransition_single_ne bd R ω₂ hl hu, Finsupp.mapDomain_single]
    congr 1
    exact CriticalCell.ext (congrArg (fun x : K.RealizationCell r ↦ x.1.1)
      (bd.liftCrit_coe ⟨ω₂.1, bd.isCritical_fst_of_snd ω₂.2 hl hu⟩))
  rw [← hg_inv (K.morseBoundaryLinear R V₂ r (Finsupp.single bd.lowerCrit 1)), hc]
  simp_rw [← Finsupp.lmapDomain_apply R R bd.liftCrit, map_sum, map_smul]

end BoundaryEquationsLemma33

attribute [nolint defsWithUnderscore]
  birthTransition deathTransition birthTransitionChainHom deathTransitionChainHom

end Papers.arxiv_2508_15736
