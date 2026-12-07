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

public import Papers.arxiv_2508_15736.BirthDeathTransitions

/-!
# Birth-Death Chain Homotopy Equivalence and Hexagon-Triangle Example

Formalization of Theorem 3.6 and Example 3.8 (Figure 1) of Chong
Zheng, *Connecting Discrete Morse Functions via Birth-Death Transitions* (`arXiv:2508.15736v2`).

As logged in `README.md#formalization-notes` and `BirthDeathTransitions.lean`, under the sharp
single-pair hypothesis
`V₁ = insert pair V₂` (`pair ∉ V₂.pairs`), the simplicial incidence sign satisfies
`k = [σ̃ : α̃] ∈ {±1}` (`bd.sign_mul_self R : bd.sign R * bd.sign R = 1`), so the chain homotopy
`s_m(α̃) = -k • σ̃` and the chain homotopy equivalence `C_*^{V₁}(K; R) ≃ C_*^{V₂}(K; R)` hold
over any associative unital ring `R` (and in particular over `ℚ`, as stated in Theorem 3.6).

## Main declarations

- `Papers.arxiv_2508_15736.birthDeathHomotopyLinear`:
  degree-`m` chain homotopy map `s_q : C_q^{V₂}(K; R) →ₗ[R] C_{q + 1}^{V₂}(K; R)`.
- `Papers.arxiv_2508_15736.deathTransition_comp_birthTransition`,
  `Papers.arxiv_2508_15736.birthTransition_comp_deathTransition_sub_id_zero`,
  `Papers.arxiv_2508_15736.birthTransition_comp_deathTransition_sub_id_succ`,
  `Papers.arxiv_2508_15736.birthDeathHomotopyEquiv`,
  `Papers.arxiv_2508_15736.birthDeathHomotopyEquivRat`,
  `Papers.arxiv_2508_15736.birthTransition_homologyIso`,
  `Papers.arxiv_2508_15736.birthTransition_homologyLinearEquiv`:
  Theorem 3.6 chain homotopy equivalence and induced homology isomorphism.
- `Papers.arxiv_2508_15736.example38Complex`,
  `Papers.arxiv_2508_15736.example38Field₁`,
  `Papers.arxiv_2508_15736.example38Field₂`,
  `Papers.arxiv_2508_15736.example38BirthDeath`,
  `Papers.arxiv_2508_15736.example38Field₁_card_criticalCells`,
  `Papers.arxiv_2508_15736.example38Field₂_card_criticalCells`,
  `Papers.arxiv_2508_15736.example38_realizable`,
  `Papers.arxiv_2508_15736.example38HomotopyEquiv`:
  Example 3.8 (`Fin 6` hexagon with triangle `{0, 4, 5}`), critical-cell counts, discrete Morse
  function realizations, and induced birth-death homotopy equivalence.
-/

public section

noncomputable section

open CategoryTheory AbstractSimplicialComplex

universe u v

namespace Papers.arxiv_2508_15736

section HomotopyTheorem36

variable {ι : Type u} [LinearOrder ι]

/-- **Theorem 3.6 (chain homotopy operator)**: the linear map
`s_q : C_q^{V₂}(K; R) →ₗ[R] C_{q + 1}^{V₂}(K; R)` mapping `α̃` to `-(x α̃ * k) • σ̃` when `q = m`
and vanishing for `q ≠ m`. Right-multiplying by `bd.sign R` preserves `R`-linearity over
arbitrary non-commutative rings `R`. -/
def birthDeathHomotopyLinear {K : AbstractSimplicialComplex ι}
    {V₁ V₂ : K.DiscreteGradientField} {m : ℕ} (bd : BirthDeathPair K V₁ V₂ m)
    (R : Type v) [Ring R] (q : ℕ) :
    K.MorseChain R V₂ q →ₗ[R] K.MorseChain R V₂ (q + 1) :=
  if h : q = m then
    h.symm ▸
      { toFun := fun x ↦ Finsupp.single bd.upperCrit (-(x bd.lowerCrit * bd.sign R))
        map_add' := fun x y ↦ by
          simp only [Finsupp.add_apply, add_mul, neg_add, Finsupp.single_add]
        map_smul' := fun r x ↦ by
          simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            Finsupp.smul_single, mul_assoc]
          rw [mul_neg] }
  else 0

/-- Definitional unfolding of `birthDeathHomotopyLinear` in degree `m`. -/
theorem birthDeathHomotopyLinear_def {K : AbstractSimplicialComplex ι}
    {V₁ V₂ : K.DiscreteGradientField} {m : ℕ} (bd : BirthDeathPair K V₁ V₂ m)
    (R : Type v) [Ring R] (x : K.MorseChain R V₂ m) :
    birthDeathHomotopyLinear bd R m x =
      Finsupp.single bd.upperCrit (-(x bd.lowerCrit * bd.sign R)) := by
  have h : birthDeathHomotopyLinear bd R m x =
      Finsupp.single bd.upperCrit (-(x bd.lowerCrit * bd.sign R)) := by
    unfold birthDeathHomotopyLinear
    simp
  exact h

/-- Vanishing of `birthDeathHomotopyLinear` outside degree `m`. -/
@[simp]
theorem birthDeathHomotopyLinear_ne {K : AbstractSimplicialComplex ι}
    {V₁ V₂ : K.DiscreteGradientField} {m : ℕ} (bd : BirthDeathPair K V₁ V₂ m)
    (R : Type v) [Ring R] {q : ℕ} (hq : q ≠ m) :
    birthDeathHomotopyLinear bd R q = 0 := by
  have h : birthDeathHomotopyLinear bd R q = 0 := by
    unfold birthDeathHomotopyLinear
    simp [hq]
  exact h

/-- Evaluation of `birthDeathHomotopyLinear` at the paired lower critical cell `α̃`. -/
@[simp]
theorem birthDeathHomotopyLinear_apply_lowerCrit {K : AbstractSimplicialComplex ι}
    {V₁ V₂ : K.DiscreteGradientField} {m : ℕ} (bd : BirthDeathPair K V₁ V₂ m)
    (R : Type v) [Ring R] (r : R) :
    birthDeathHomotopyLinear bd R m (Finsupp.single bd.lowerCrit r) =
      Finsupp.single bd.upperCrit (-(r * bd.sign R)) := by
  rw [birthDeathHomotopyLinear_def bd, Finsupp.single_eq_same]

/-- Vanishing of `birthDeathHomotopyLinear` on any lifted `V₁`-critical `m`-cell. -/
@[simp]
theorem birthDeathHomotopyLinear_apply_liftCrit {K : AbstractSimplicialComplex ι}
    {V₁ V₂ : K.DiscreteGradientField} {m : ℕ} (bd : BirthDeathPair K V₁ V₂ m)
    (R : Type v) [Ring R] (α₁ : K.CriticalCell V₁ m) (r : R) :
    birthDeathHomotopyLinear bd R m (Finsupp.single (bd.liftCrit α₁) r) = 0 := by
  rw [birthDeathHomotopyLinear_def,
    Finsupp.single_eq_of_ne (bd.liftCrit_ne_lowerCrit α₁).symm, zero_mul, neg_zero,
    Finsupp.single_zero]

private lemma birthDeathHomotopyLinear_apply_mapDomain {K : AbstractSimplicialComplex ι}
    {V₁ V₂ : K.DiscreteGradientField} {m : ℕ} (bd : BirthDeathPair K V₁ V₂ m)
    (R : Type v) [Ring R] (x : K.MorseChain R V₁ m) :
    birthDeathHomotopyLinear bd R m (x.mapDomain bd.liftCrit) = 0 := by
  rw [birthDeathHomotopyLinear_def,
    Finsupp.mapDomain_of_notMem_range _ _ fun ⟨α₁, h⟩ ↦ bd.liftCrit_ne_lowerCrit α₁ h,
    zero_mul, neg_zero, Finsupp.single_zero]

private lemma deathTransition_single_liftCrit {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) (R : Type v) [Ring R] {q : ℕ}
    (δ₁ : K.CriticalCell V₁ q) :
    deathTransition bd R q (Finsupp.single (bd.liftCrit δ₁) 1) = Finsupp.single δ₁ 1 := by
  have hl : (bd.liftCrit δ₁).1.1 ≠ bd.pair.lower := by
    rw [bd.liftCrit_coe]
    exact fun h ↦ bd.not_isCritical_fst_lower (h ▸ δ₁.2)
  have hu : (bd.liftCrit δ₁).1.1 ≠ bd.pair.upper := by
    rw [bd.liftCrit_coe]
    exact fun h ↦ bd.not_isCritical_fst_upper (h ▸ δ₁.2)
  rw [deathTransition_single_ne bd R (bd.liftCrit δ₁) hl hu]
  congr 1
  exact CriticalCell.ext (congrArg (fun x : K.RealizationCell q ↦ x.1.1) (bd.liftCrit_coe δ₁))

/-- **Theorem 3.6 (left inverse)**: `g_q ∘ h_q = id` on `C_q^{V₁}(K; R)` in every degree `q`. -/
theorem deathTransition_comp_birthTransition {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) (R : Type v) [Ring R] (q : ℕ) :
    (deathTransition bd R q).comp (birthTransition bd R q) = LinearMap.id := by
  refine Finsupp.lhom_ext' fun δ₁ ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply]
  by_cases hq : q = m + 1
  · subst hq
    rw [birthTransition_single_succ, map_add, map_smul, deathTransition_single_liftCrit,
      deathTransition_single_upperCrit, smul_zero, add_zero]
  · rw [birthTransition_single_ne bd R hq, deathTransition_single_liftCrit]

private lemma birth_comp_death_single_of_ne {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) (R : Type v) [Ring R] {q : ℕ} (hqm : q ≠ m)
    (hqn : q ≠ m + 1) (δ₂ : K.CriticalCell V₂ q) :
    birthTransition bd R q (deathTransition bd R q (Finsupp.single δ₂ 1)) =
      Finsupp.single δ₂ 1 := by
  have hl : δ₂.1.1 ≠ bd.pair.lower := fun heq ↦ by
    have hc : δ₂.1.1.1.card = bd.pair.lower.1.card :=
      congrArg (fun f : TauCeti.SetLike.Face K ↦ f.1.card) heq
    rw [δ₂.1.2, bd.lower_card] at hc
    exact hqm (by omega)
  have hu : δ₂.1.1 ≠ bd.pair.upper := fun heq ↦ by
    have hc : δ₂.1.1.1.card = bd.pair.upper.1.card :=
      congrArg (fun f : TauCeti.SetLike.Face K ↦ f.1.card) heq
    rw [δ₂.1.2, bd.pair.card_eq, bd.lower_card] at hc
    exact hqn (by omega)
  rw [deathTransition_single_ne bd R δ₂ hl hu, birthTransition_single_ne bd R hqn]
  congr 1
  exact CriticalCell.ext (congrArg (fun x : K.RealizationCell q ↦ x.1.1) (bd.liftCrit_coe _))

private lemma birth_comp_death_sub_single_lowerCrit {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) (R : Type v) [Ring R] :
    birthTransition bd R m (deathTransition bd R m (Finsupp.single bd.lowerCrit 1)) -
        Finsupp.single bd.lowerCrit 1 =
      K.morseBoundaryLinear R V₂ m
        (birthDeathHomotopyLinear bd R m (Finsupp.single bd.lowerCrit 1)) := by
  classical
  let _ := Fintype.ofFinite (K.CriticalCell V₁ m)
  have hne_succ : m ≠ m + 1 := Nat.ne_of_lt (Nat.lt_succ_self m)
  rw [deathTransition_single_lowerCrit bd R, map_sum]
  simp_rw [map_smul, birthTransition_single_ne bd R hne_succ]
  have hsingle :
      Finsupp.single bd.upperCrit (-(1 * bd.sign R)) =
        (-bd.sign R) • Finsupp.single bd.upperCrit 1 := by
    simp
  rw [birthDeathHomotopyLinear_apply_lowerCrit, hsingle, map_smul,
    morseBoundaryLinear_snd_upperCrit, smul_sub, smul_smul, neg_mul, bd.sign_mul_self,
    neg_one_smul, Finset.smul_sum]
  simp_rw [smul_smul, neg_mul, ← mul_assoc, bd.sign_mul_self, one_mul, neg_smul,
    Finset.sum_neg_distrib, sub_neg_eq_add]
  abel

private lemma homotopy_boundary_upperCrit {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) (R : Type v) [Ring R] :
    birthDeathHomotopyLinear bd R m
        (K.morseBoundaryLinear R V₂ m (Finsupp.single bd.upperCrit 1)) =
      -Finsupp.single bd.upperCrit 1 := by
  classical
  let _ := Fintype.ofFinite (K.CriticalCell V₁ m)
  rw [morseBoundaryLinear_snd_upperCrit, map_sub, map_smul, map_sum,
    birthDeathHomotopyLinear_apply_lowerCrit, one_mul, Finsupp.smul_single, smul_eq_mul,
    mul_neg, bd.sign_mul_self]
  have hz : (∑ α : K.CriticalCell V₁ m,
      birthDeathHomotopyLinear bd R m
        ((bd.sign R * K.downUpCoeff R V₁ bd.lowerCell α.1) •
          Finsupp.single (bd.liftCrit α) 1)) = 0 := by
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [map_smul, birthDeathHomotopyLinear_apply_liftCrit, smul_zero]
  rw [hz, sub_zero, Finsupp.single_neg]

/-- **Theorem 3.6 (degree-`0` homotopy identity)**:
`h₀ ∘ g₀ - id = ∂₁^{V₂} ∘ s₀` on `C₀^{V₂}(K; R)`. -/
theorem birthTransition_comp_deathTransition_sub_id_zero {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) (R : Type v) [Ring R] :
    (birthTransition bd R 0).comp (deathTransition bd R 0) - LinearMap.id =
      (K.morseBoundaryLinear R V₂ 0).comp (birthDeathHomotopyLinear bd R 0) := by
  refine Finsupp.lhom_ext' fun δ₂ ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
    Finsupp.lsingle_apply, LinearMap.id_apply]
  by_cases hm : m = 0
  · subst hm
    by_cases hδ : δ₂ = bd.lowerCrit
    · subst hδ; exact birth_comp_death_sub_single_lowerCrit bd R
    · obtain ⟨α₁, rfl⟩ := bd.exists_liftCrit_of_ne_lower hδ
      rw [deathTransition_single_liftCrit,
        birthTransition_single_ne bd R (Nat.zero_ne_add_one 0), sub_self,
        birthDeathHomotopyLinear_apply_liftCrit, map_zero]
  · rw [birth_comp_death_single_of_ne bd R (Ne.symm hm) (Nat.zero_ne_add_one m) δ₂,
      sub_self, birthDeathHomotopyLinear_ne bd R (Ne.symm hm), LinearMap.zero_apply, map_zero]

/-- **Theorem 3.6 (positive-degree homotopy identity)**:
`h_{r + 1} ∘ g_{r + 1} - id = ∂_{r + 2}^{V₂} ∘ s_{r + 1} + s_r ∘ ∂_{r + 1}^{V₂}`
on `C_{r + 1}^{V₂}(K; R)`. -/
theorem birthTransition_comp_deathTransition_sub_id_succ {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) (R : Type v) [Ring R] (r : ℕ) :
    (birthTransition bd R (r + 1)).comp (deathTransition bd R (r + 1)) - LinearMap.id =
      (K.morseBoundaryLinear R V₂ (r + 1)).comp (birthDeathHomotopyLinear bd R (r + 1)) +
        (birthDeathHomotopyLinear bd R r).comp (K.morseBoundaryLinear R V₂ r) := by
  refine Finsupp.lhom_ext' fun δ₂ ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.coe_comp,
    Function.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply]
  by_cases hrm : r + 1 = m
  · have hr_ne : r ≠ m := by omega
    rw [birthDeathHomotopyLinear_ne bd R hr_ne, LinearMap.zero_apply, add_zero]
    subst hrm
    by_cases hδ : δ₂ = bd.lowerCrit
    · subst hδ; exact birth_comp_death_sub_single_lowerCrit bd R
    · obtain ⟨α₁, rfl⟩ := bd.exists_liftCrit_of_ne_lower hδ
      rw [deathTransition_single_liftCrit,
        birthTransition_single_ne bd R (Nat.ne_of_lt (Nat.lt_succ_self (r + 1))), sub_self,
        birthDeathHomotopyLinear_apply_liftCrit, map_zero]
  · by_cases hr : r = m
    · subst hr
      rw [birthDeathHomotopyLinear_ne bd R (Nat.succ_ne_self r), LinearMap.zero_apply,
        map_zero, zero_add]
      by_cases hδ : δ₂ = bd.upperCrit
      · subst hδ
        rw [deathTransition_single_upperCrit, map_zero, zero_sub,
          homotopy_boundary_upperCrit bd R]
      · obtain ⟨σ₁, rfl⟩ := bd.exists_liftCrit_of_ne_upper hδ
        rw [deathTransition_single_liftCrit, birthTransition_single_succ, add_sub_cancel_left,
          morseBoundaryLinear_snd_mid, map_sub, map_smul,
          birthDeathHomotopyLinear_apply_mapDomain, homotopy_boundary_upperCrit bd R,
          zero_sub, smul_neg, neg_neg]
    · rw [birth_comp_death_single_of_ne bd R hrm (by omega) δ₂, sub_self,
        birthDeathHomotopyLinear_ne bd R hrm, birthDeathHomotopyLinear_ne bd R hr,
        LinearMap.zero_apply, LinearMap.zero_apply, map_zero, add_zero]

/-- **Theorem 3.6 (chain homotopy equivalence, arbitrary ring `R`)**:
for any `bd : BirthDeathPair K V₁ V₂ m`, `birthTransitionChainHom bd R` and
`deathTransitionChainHom bd R` form a chain homotopy equivalence
`C_*^{V₁}(K; R) ≃ C_*^{V₂}(K; R)`. -/
def birthDeathHomotopyEquiv {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) (R : Type v) [Ring R] :
    HomotopyEquiv (K.discreteMorseChainComplex R V₁)
      (K.discreteMorseChainComplex R V₂) where
  hom := birthTransitionChainHom bd R
  inv := deathTransitionChainHom bd R
  homotopyHomInvId := Homotopy.ofEq <| by
    ext q : 2
    simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f,
      birthTransitionChainHom_f, deathTransitionChainHom_f, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (ModuleCat.ofHom _), ← ModuleCat.ofHom_comp,
      deathTransition_comp_birthTransition bd R q, ModuleCat.ofHom_id,
      Category.id_comp, eqToHom_trans, eqToHom_refl]
  homotopyInvHomId :=
    { hom := fun i j ↦
        if hij : i + 1 = j then
          eqToHom (K.discreteMorseChainComplex_X R V₂ i) ≫
            ModuleCat.ofHom (birthDeathHomotopyLinear bd R i) ≫
              eqToHom ((K.discreteMorseChainComplex_X R V₂ (i + 1)).symm.trans
                (congrArg _ hij))
        else 0
      zero := fun i j hij ↦ by
        rw [ComplexShape.down_Rel] at hij
        exact dite_eq_right hij
      comm := fun i ↦ by
        cases i with
        | zero =>
          rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add]
          simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f,
            birthTransitionChainHom_f, deathTransitionChainHom_f,
            discreteMorseChainComplex_d, dite_true, Category.assoc, eqToHom_trans_assoc,
            eqToHom_refl, Category.id_comp]
          have h0 : (birthTransition bd R 0).comp (deathTransition bd R 0) =
              LinearMap.id +
                (K.morseBoundaryLinear R V₂ 0).comp (birthDeathHomotopyLinear bd R 0) := by
            rw [sub_eq_iff_eq_add.mp (birthTransition_comp_deathTransition_sub_id_zero bd R)]
            abel
          rw [← Category.assoc (ModuleCat.ofHom (deathTransition bd R 0)),
            ← Category.assoc (ModuleCat.ofHom (birthDeathHomotopyLinear bd R 0)),
            ← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp, h0,
            ModuleCat.ofHom_add, ModuleCat.ofHom_id]
          simp only [Preadditive.add_comp, Preadditive.comp_add, Category.id_comp,
            eqToHom_trans, eqToHom_refl]
          abel
        | succ r =>
          rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex]
          simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f,
            birthTransitionChainHom_f, deathTransitionChainHom_f,
            discreteMorseChainComplex_d, dite_true, Category.assoc, eqToHom_trans_assoc,
            eqToHom_refl, Category.id_comp]
          have hsucc : (birthTransition bd R (r + 1)).comp (deathTransition bd R (r + 1)) =
              LinearMap.id +
                (K.morseBoundaryLinear R V₂ (r + 1)).comp
                  (birthDeathHomotopyLinear bd R (r + 1)) +
                (birthDeathHomotopyLinear bd R r).comp (K.morseBoundaryLinear R V₂ r) := by
            rw [sub_eq_iff_eq_add.mp (birthTransition_comp_deathTransition_sub_id_succ bd R r)]
            abel
          rw [← Category.assoc (ModuleCat.ofHom (deathTransition bd R (r + 1))),
            ← Category.assoc (ModuleCat.ofHom (K.morseBoundaryLinear R V₂ r)),
            ← Category.assoc (ModuleCat.ofHom (birthDeathHomotopyLinear bd R (r + 1))),
            ← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp,
            hsucc, ModuleCat.ofHom_add, ModuleCat.ofHom_add, ModuleCat.ofHom_id]
          simp only [Preadditive.add_comp, Preadditive.comp_add, Category.id_comp,
            eqToHom_trans, eqToHom_refl]
          abel }

/-- Forward chain map of `birthDeathHomotopyEquiv bd R`. -/
@[simp]
theorem birthDeathHomotopyEquiv_hom {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) (R : Type v) [Ring R] :
    (birthDeathHomotopyEquiv bd R).hom = birthTransitionChainHom bd R := by rfl

/-- Inverse chain map of `birthDeathHomotopyEquiv bd R`. -/
@[simp]
theorem birthDeathHomotopyEquiv_inv {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) (R : Type v) [Ring R] :
    (birthDeathHomotopyEquiv bd R).inv = deathTransitionChainHom bd R := by rfl

/-- **Theorem 3.6 (rational specialization)**: chain homotopy equivalence over `ℚ`. -/
def birthDeathHomotopyEquivRat {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) :
    HomotopyEquiv (K.discreteMorseChainComplex ℚ V₁) (K.discreteMorseChainComplex ℚ V₂) :=
  birthDeathHomotopyEquiv bd ℚ

/-- Forward chain map of `birthDeathHomotopyEquivRat bd`. -/
@[simp]
theorem birthDeathHomotopyEquivRat_hom {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) :
    (birthDeathHomotopyEquivRat bd).hom = birthTransitionChainHom bd ℚ := by rfl

/-- Inverse chain map of `birthDeathHomotopyEquivRat bd`. -/
@[simp]
theorem birthDeathHomotopyEquivRat_inv {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) :
    (birthDeathHomotopyEquivRat bd).inv = deathTransitionChainHom bd ℚ := by rfl

/-- Homology isomorphism in degree `q` induced by `birthTransitionChainHom bd R`. -/
def birthTransition_homologyIso {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) (R : Type v) [Ring R] (q : ℕ) :
    (K.discreteMorseChainComplex R V₁).homology q ≅
      (K.discreteMorseChainComplex R V₂).homology q :=
  (birthDeathHomotopyEquiv bd R).toHomologyIso q

/-- Forward morphism of `birthTransition_homologyIso` is `homologyMap`. -/
@[simp]
theorem birthTransition_homologyIso_hom {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) (R : Type v) [Ring R] (q : ℕ) :
    (birthTransition_homologyIso bd R q).hom =
      HomologicalComplex.homologyMap (birthTransitionChainHom bd R) q := by rfl

/-- Inverse morphism of `birthTransition_homologyIso` is `homologyMap` of `deathTransition`. -/
@[simp]
theorem birthTransition_homologyIso_inv {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) (R : Type v) [Ring R] (q : ℕ) :
    (birthTransition_homologyIso bd R q).inv =
      HomologicalComplex.homologyMap (deathTransitionChainHom bd R) q := by rfl

/-- `R`-linear equivalence on degree-`q` discrete Morse homology induced by a birth-death
transition. -/
def birthTransition_homologyLinearEquiv {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) (R : Type v) [Ring R] (q : ℕ) :
    ((K.discreteMorseChainComplex R V₁).homology q) ≃ₗ[R]
      ((K.discreteMorseChainComplex R V₂).homology q) :=
  (birthTransition_homologyIso bd R q).toLinearEquiv

end HomotopyTheorem36

section Example38

/-- The simplicial complex on `Fin 6` from Example 3.8 (Figure 1):
the 6-cycle `{0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 5}, {0, 5}` together with the filled
`2`-simplex `τ = {0, 4, 5}` (containing `{0, 4}`, `{4, 5}`, `{0, 5}`). -/
def example38Complex : AbstractSimplicialComplex (Fin 6) where
  faces :=
    {s | s.Nonempty ∧
      (s ⊆ {0, 1} ∨ s ⊆ {1, 2} ∨ s ⊆ {2, 3} ∨ s ⊆ {3, 4} ∨
        s ⊆ {4, 5} ∨ s ⊆ {0, 5} ∨ s ⊆ {0, 4, 5})}
  isRelLowerSet_faces := by
    rintro s ⟨hne, hs⟩
    refine ⟨hne, fun t hts ht ↦ ⟨ht, ?_⟩⟩
    rcases hs with h | h | h | h | h | h | h
    · exact Or.inl (hts.trans h)
    · exact Or.inr (Or.inl (hts.trans h))
    · exact Or.inr (Or.inr (Or.inl (hts.trans h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hts.trans h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hts.trans h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hts.trans h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hts.trans h))))))
  singleton_mem := fun v ↦ by fin_cases v <;> simp

/-- Membership characterization for `example38Complex`. -/
@[simp]
theorem mem_example38Complex_iff (s : Finset (Fin 6)) :
    s ∈ example38Complex ↔
      s.Nonempty ∧
        (s ⊆ {0, 1} ∨ s ⊆ {1, 2} ∨ s ⊆ {2, 3} ∨ s ⊆ {3, 4} ∨
          s ⊆ {4, 5} ∨ s ⊆ {0, 5} ∨ s ⊆ {0, 4, 5}) := by rfl

private def example38Faces : Finset (Finset (Fin 6)) :=
  {{0}, {1}, {2}, {3}, {4}, {5},
   {0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 5}, {0, 5}, {0, 4},
   {0, 4, 5}}

private lemma mem_example38Complex_iff_mem_faces (s : Finset (Fin 6)) :
    s ∈ example38Complex ↔ s ∈ example38Faces := by
  rw [mem_example38Complex_iff]
  revert s
  decide

/-- The birth-death pair `({0}, {0, 4})` (`(α̃, σ̃)`) from Example 3.8. -/
def example38Pair₀ : example38Complex.PrimitiveVectorField :=
  ⟨⟨{0}, by simp⟩, ⟨{0, 4}, by simp⟩, by decide, by decide⟩

/-- The gradient pair `({1}, {0, 1})` from Example 3.8. -/
def example38Pair₁ : example38Complex.PrimitiveVectorField :=
  ⟨⟨{1}, by simp⟩, ⟨{0, 1}, by simp⟩, by decide, by decide⟩

/-- The gradient pair `({2}, {2, 3})` from Example 3.8. -/
def example38Pair₂ : example38Complex.PrimitiveVectorField :=
  ⟨⟨{2}, by simp⟩, ⟨{2, 3}, by simp⟩, by decide, by decide⟩

/-- The gradient pair `({4}, {3, 4})` from Example 3.8. -/
def example38Pair₄ : example38Complex.PrimitiveVectorField :=
  ⟨⟨{4}, by simp⟩, ⟨{3, 4}, by simp⟩, by decide, by decide⟩

/-- The gradient pair `({5}, {4, 5})` from Example 3.8. -/
def example38Pair₅ : example38Complex.PrimitiveVectorField :=
  ⟨⟨{5}, by simp⟩, ⟨{4, 5}, by simp⟩, by decide, by decide⟩

@[simp] theorem example38Pair₀_lower : example38Pair₀.lower.1 = {0} := by rfl
@[simp] theorem example38Pair₀_upper : example38Pair₀.upper.1 = {0, 4} := by rfl
@[simp] theorem example38Pair₁_lower : example38Pair₁.lower.1 = {1} := by rfl
@[simp] theorem example38Pair₁_upper : example38Pair₁.upper.1 = {0, 1} := by rfl
@[simp] theorem example38Pair₂_lower : example38Pair₂.lower.1 = {2} := by rfl
@[simp] theorem example38Pair₂_upper : example38Pair₂.upper.1 = {2, 3} := by rfl
@[simp] theorem example38Pair₄_lower : example38Pair₄.lower.1 = {4} := by rfl
@[simp] theorem example38Pair₄_upper : example38Pair₄.upper.1 = {3, 4} := by rfl
@[simp] theorem example38Pair₅_lower : example38Pair₅.lower.1 = {5} := by rfl
@[simp] theorem example38Pair₅_upper : example38Pair₅.upper.1 = {4, 5} := by rfl

private def example38PairFinsets₁ : Finset (Finset (Fin 6) × Finset (Fin 6)) :=
  {({0}, {0, 4}), ({1}, {0, 1}), ({2}, {2, 3}), ({4}, {3, 4}), ({5}, {4, 5})}

private def example38PairSet₁ : Set example38Complex.PrimitiveVectorField :=
  {example38Pair₀, example38Pair₁, example38Pair₂, example38Pair₄, example38Pair₅}

private def example38PairSet₂ : Set example38Complex.PrimitiveVectorField :=
  {example38Pair₁, example38Pair₂, example38Pair₄, example38Pair₅}

private lemma mem_example38PairSet₁_iff (p : example38Complex.PrimitiveVectorField) :
    p ∈ example38PairSet₁ ↔ (p.lower.1, p.upper.1) ∈ example38PairFinsets₁ := by
  simp only [example38PairSet₁, example38PairFinsets₁, Set.mem_insert_iff,
    Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp
  · rintro (⟨hl, hu⟩ | ⟨hl, hu⟩ | ⟨hl, hu⟩ | ⟨hl, hu⟩ | ⟨hl, hu⟩)
    · exact Or.inl (PrimitiveVectorField.ext (Subtype.ext hl) (Subtype.ext hu))
    · exact Or.inr (Or.inl (PrimitiveVectorField.ext (Subtype.ext hl) (Subtype.ext hu)))
    · exact Or.inr (Or.inr (Or.inl
        (PrimitiveVectorField.ext (Subtype.ext hl) (Subtype.ext hu))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (PrimitiveVectorField.ext (Subtype.ext hl) (Subtype.ext hu)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        (PrimitiveVectorField.ext (Subtype.ext hl) (Subtype.ext hu)))))

private lemma example38_isMatching₁ : example38Complex.IsMatching example38PairSet₁ := by
  rw [example38Complex.isMatching_iff]
  intro p hp q hq hpq
  simp only [example38PairSet₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | exact (hpq rfl).elim
    | refine ⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide),
        fun h ↦ absurd (congrArg Subtype.val h) (by decide),
        fun h ↦ absurd (congrArg Subtype.val h) (by decide),
        fun h ↦ absurd (congrArg Subtype.val h) (by decide)⟩

private def example38Rank (s : Finset (Fin 6)) : ℕ :=
  if s = {3} then 0
  else if s = {2, 3} ∨ s = {3, 4} then 1
  else if s = {2} ∨ s = {4} then 2
  else if s = {4, 5} ∨ s = {0, 4} then 3
  else if s = {5} ∨ s = {0} then 4
  else if s = {0, 1} then 5
  else if s = {1} then 6
  else if s = {1, 2} ∨ s = {0, 5} then 50
  else 100

private lemma example38_rank_lt :
    ∀ a ∈ example38Faces, ∀ b ∈ example38Faces,
      ((a, b) ∈ example38PairFinsets₁ ∨
        (b ⊆ a ∧ a.card = b.card + 1 ∧ (b, a) ∉ example38PairFinsets₁)) →
        example38Rank b < example38Rank a := by
  decide

private lemma example38_isAcyclic₁ :
    (example38Complex.hasseGradientDigraph example38PairSet₁).IsAcyclic := by
  have hdrop : ∀ {x y : TauCeti.SetLike.Face example38Complex},
      (example38Complex.hasseGradientDigraph example38PairSet₁).Adj x y →
        example38Rank y.1 < example38Rank x.1 := by
    intro x y hxy
    rw [example38Complex.hasseGradientDigraph_adj] at hxy
    refine example38_rank_lt x.1 ((mem_example38Complex_iff_mem_faces x.1).mp x.2)
      y.1 ((mem_example38Complex_iff_mem_faces y.1).mp y.2) ?_
    rcases hxy with ⟨p, hp, rfl, rfl⟩ | ⟨hsub, hcard, hnot⟩
    · exact Or.inl ((mem_example38PairSet₁_iff p).mp hp)
    · refine Or.inr ⟨hsub, hcard, fun hmem ↦ hnot ?_⟩
      simp only [example38PairFinsets₁, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq] at hmem
      rcases hmem with ⟨hl, hu⟩ | ⟨hl, hu⟩ | ⟨hl, hu⟩ | ⟨hl, hu⟩ | ⟨hl, hu⟩
      · exact ⟨example38Pair₀, by simp [example38PairSet₁],
          Subtype.ext hl.symm, Subtype.ext hu.symm⟩
      · exact ⟨example38Pair₁, by simp [example38PairSet₁],
          Subtype.ext hl.symm, Subtype.ext hu.symm⟩
      · exact ⟨example38Pair₂, by simp [example38PairSet₁],
          Subtype.ext hl.symm, Subtype.ext hu.symm⟩
      · exact ⟨example38Pair₄, by simp [example38PairSet₁],
          Subtype.ext hl.symm, Subtype.ext hu.symm⟩
      · exact ⟨example38Pair₅, by simp [example38PairSet₁],
          Subtype.ext hl.symm, Subtype.ext hu.symm⟩
  have htrans : ∀ {x y : TauCeti.SetLike.Face example38Complex},
      Relation.TransGen (example38Complex.hasseGradientDigraph example38PairSet₁).Adj x y →
        example38Rank y.1 < example38Rank x.1 := by
    intro x y hxy
    induction hxy with
    | single h => exact hdrop h
    | tail _ h ih => exact (hdrop h).trans ih
  exact fun v hv ↦ lt_irrefl (example38Rank v.1) (htrans hv)

/-- Discrete gradient vector field `V₁` (Figure 1(a), corresponding to `f₁`) in Example 3.8,
consisting of the five pairs `({1}, {0,1}), ({2}, {2,3}), ({4}, {3,4}), ({5}, {4,5}),
({0}, {0,4})`. -/
def example38Field₁ : example38Complex.DiscreteGradientField where
  pairs := example38PairSet₁
  isMatching := example38_isMatching₁
  isAcyclic := example38_isAcyclic₁

/-- Pair-set characterization for `example38Field₁`. -/
@[simp]
theorem example38Field₁_pairs :
    example38Field₁.pairs =
      {example38Pair₀, example38Pair₁, example38Pair₂, example38Pair₄, example38Pair₅} := by
  rfl

/-- Discrete gradient vector field `V₂` (Figure 1(b), corresponding to `f₂`) in Example 3.8,
obtained from `example38Field₁` by removing `example38Pair₀ = ({0}, {0, 4})`. -/
def example38Field₂ : example38Complex.DiscreteGradientField :=
  example38Field₁.ofSubset example38PairSet₂ (fun _ hp ↦ Set.mem_insert_of_mem _ hp)

/-- Pair-set characterization for `example38Field₂`. -/
@[simp]
theorem example38Field₂_pairs :
    example38Field₂.pairs =
      {example38Pair₁, example38Pair₂, example38Pair₄, example38Pair₅} := by
  exact DiscreteGradientField.ofSubset_pairs example38Field₁ example38PairSet₂ _

/-- **Example 3.8 (birth-death transition data)**: `example38Field₁` and `example38Field₂` form
a `BirthDeathPair` at dimension `m = 0` with cancelling pair `({0}, {0, 4})`. -/
def example38BirthDeath :
    BirthDeathPair example38Complex example38Field₁ example38Field₂ 0 where
  pair := example38Pair₀
  mem_fst := by simp
  notMem_snd := by
    simp only [example38Field₂_pairs, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h | h | h) <;>
      exact absurd (congrArg (fun p : example38Complex.PrimitiveVectorField ↦ p.lower.1) h)
        (by decide)
  pairs_eq := by rw [example38Field₁_pairs, example38Field₂_pairs]
  lower_card := by decide

/-- Underlying cancelling pair of `example38BirthDeath`. -/
@[simp]
theorem example38BirthDeath_pair : example38BirthDeath.pair = example38Pair₀ := by rfl

theorem example38BirthDeath_lowerCrit_val :
    example38BirthDeath.lowerCrit.1.1.1 = {0} := by
  rw [BirthDeathPair.lowerCrit_val, BirthDeathPair.lowerCell_val]; simp

theorem example38BirthDeath_upperCrit_val :
    example38BirthDeath.upperCrit.1.1.1 = {0, 4} := by
  rw [BirthDeathPair.upperCrit_val, BirthDeathPair.upperCell_val]; simp

private lemma example38Field₁_crit_zero_unique
    (c : example38Complex.CriticalCell example38Field₁ 0) : c.1.1.1 = {3} := by
  have hmem := (mem_example38Complex_iff_mem_faces c.1.1.1).mp c.1.1.2
  have hcr := example38Complex.isCriticalFace_iff.mp c.2
  have hdec : ∀ s ∈ example38Faces, s.card = 1 →
      s ≠ {0} → s ≠ {1} → s ≠ {2} → s ≠ {4} → s ≠ {5} → s = {3} := by decide
  exact hdec _ hmem c.1.2
    (fun h ↦ (hcr example38Pair₀ (by simp)).1 (Subtype.ext h))
    (fun h ↦ (hcr example38Pair₁ (by simp)).1 (Subtype.ext h))
    (fun h ↦ (hcr example38Pair₂ (by simp)).1 (Subtype.ext h))
    (fun h ↦ (hcr example38Pair₄ (by simp)).1 (Subtype.ext h))
    (fun h ↦ (hcr example38Pair₅ (by simp)).1 (Subtype.ext h))

private lemma example38Field₁_crit_one_mem
    (c : example38Complex.CriticalCell example38Field₁ 1) :
    c.1.1.1 = {1, 2} ∨ c.1.1.1 = {0, 5} := by
  have hmem := (mem_example38Complex_iff_mem_faces c.1.1.1).mp c.1.1.2
  have hcr := example38Complex.isCriticalFace_iff.mp c.2
  have hdec : ∀ s ∈ example38Faces, s.card = 2 →
      s ≠ {0, 4} → s ≠ {0, 1} → s ≠ {2, 3} → s ≠ {3, 4} → s ≠ {4, 5} →
        s = {1, 2} ∨ s = {0, 5} := by decide
  exact hdec _ hmem c.1.2
    (fun h ↦ (hcr example38Pair₀ (by simp)).2 (Subtype.ext h))
    (fun h ↦ (hcr example38Pair₁ (by simp)).2 (Subtype.ext h))
    (fun h ↦ (hcr example38Pair₂ (by simp)).2 (Subtype.ext h))
    (fun h ↦ (hcr example38Pair₄ (by simp)).2 (Subtype.ext h))
    (fun h ↦ (hcr example38Pair₅ (by simp)).2 (Subtype.ext h))

private lemma example38Field₁_crit_two_unique
    (c : example38Complex.CriticalCell example38Field₁ 2) : c.1.1.1 = {0, 4, 5} := by
  have hmem := (mem_example38Complex_iff_mem_faces c.1.1.1).mp c.1.1.2
  have hdec : ∀ s ∈ example38Faces, s.card = 3 → s = {0, 4, 5} := by decide
  exact hdec _ hmem c.1.2

private lemma example38Field₁_crit_ge_three {q : ℕ} (hq : 3 ≤ q) :
    IsEmpty (example38Complex.CriticalCell example38Field₁ q) := by
  refine ⟨fun c ↦ ?_⟩
  have hmem := (mem_example38Complex_iff_mem_faces c.1.1.1).mp c.1.1.2
  have hcard : c.1.1.1.card = q + 1 := c.1.2
  have hle : ∀ s ∈ example38Faces, s.card ≤ 3 := by decide
  have := hle _ hmem
  omega

private lemma example38Field₁_isCritical_of_mem {s : Finset (Fin 6)} (hs : s ∈ example38Complex)
    (hcr : s = {3} ∨ s = {1, 2} ∨ s = {0, 5} ∨ s = {0, 4, 5}) :
    example38Complex.IsCriticalFace example38Field₁ ⟨s, hs⟩ := by
  rw [example38Complex.isCriticalFace_iff]
  intro p hp
  simp only [example38Field₁_pairs, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hcr with rfl | rfl | rfl | rfl <;>
    rcases hp with rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    · replace h := congrArg Subtype.val h
      simp only [example38Pair₀_lower, example38Pair₀_upper,
        example38Pair₁_lower, example38Pair₁_upper,
        example38Pair₂_lower, example38Pair₂_upper,
        example38Pair₄_lower, example38Pair₄_upper,
        example38Pair₅_lower, example38Pair₅_upper] at h
      exact absurd h (by decide)

/-- Exact critical cell counts for `example38Field₁`:
`#Cr₀(V₁) = 1`, `#Cr₁(V₁) = 2`, `#Cr₂(V₁) = 1`, and `#Cr_q(V₁) = 0` for `q ≥ 3`. -/
theorem example38Field₁_card_criticalCells :
    Nat.card (example38Complex.CriticalCell example38Field₁ 0) = 1 ∧
    Nat.card (example38Complex.CriticalCell example38Field₁ 1) = 2 ∧
    Nat.card (example38Complex.CriticalCell example38Field₁ 2) = 1 ∧
    ∀ q, 3 ≤ q → Nat.card (example38Complex.CriticalCell example38Field₁ q) = 0 := by
  have h0 : Nat.card (example38Complex.CriticalCell example38Field₁ 0) = 1 := by
    let c₃ : example38Complex.CriticalCell example38Field₁ 0 :=
      ⟨⟨⟨{3}, by simp⟩, by decide⟩, example38Field₁_isCritical_of_mem (by simp) (Or.inl rfl)⟩
    exact Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun c₁ c₂ ↦ CriticalCell.ext
        ((example38Field₁_crit_zero_unique c₁).trans
          (example38Field₁_crit_zero_unique c₂).symm)⟩, ⟨c₃⟩⟩
  have h1 : Nat.card (example38Complex.CriticalCell example38Field₁ 1) = 2 := by
    let e₁ : example38Complex.CriticalCell example38Field₁ 1 :=
      ⟨⟨⟨{1, 2}, by simp⟩, by decide⟩,
        example38Field₁_isCritical_of_mem (by simp) (Or.inr (Or.inl rfl))⟩
    let e₂ : example38Complex.CriticalCell example38Field₁ 1 :=
      ⟨⟨⟨{0, 5}, by simp⟩, by decide⟩,
        example38Field₁_isCritical_of_mem (by simp) (Or.inr (Or.inr (Or.inl rfl)))⟩
    let eqv : example38Complex.CriticalCell example38Field₁ 1 ≃ Bool :=
      { toFun := fun c ↦ decide (c.1.1.1 = {1, 2})
        invFun := fun b ↦ if b then e₁ else e₂
        left_inv := fun c ↦ by
          rcases example38Field₁_crit_one_mem c with hc | hc
          · simp only [hc, decide_true, ↓reduceIte]; exact CriticalCell.ext hc.symm
          · have hne : ({0, 5} : Finset (Fin 6)) ≠ {1, 2} := by decide
            simp only [hc, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
            exact CriticalCell.ext hc.symm
        right_inv := fun b ↦ by cases b <;> decide }
    rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_bool]
  have h2 : Nat.card (example38Complex.CriticalCell example38Field₁ 2) = 1 := by
    let τ : example38Complex.CriticalCell example38Field₁ 2 :=
      ⟨⟨⟨{0, 4, 5}, by simp⟩, by decide⟩,
        example38Field₁_isCritical_of_mem (by simp) (Or.inr (Or.inr (Or.inr rfl)))⟩
    exact Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun c₁ c₂ ↦ CriticalCell.ext
        ((example38Field₁_crit_two_unique c₁).trans
          (example38Field₁_crit_two_unique c₂).symm)⟩, ⟨τ⟩⟩
  refine ⟨h0, h1, h2, fun q hq ↦ ?_⟩
  exact @Nat.card_of_isEmpty _ (example38Field₁_crit_ge_three hq)

/-- Exact critical cell counts for `example38Field₂`:
`#Cr₀(V₂) = 2`, `#Cr₁(V₂) = 3`, `#Cr₂(V₂) = 1`, and `#Cr_q(V₂) = 0` for `q ≥ 3`. -/
theorem example38Field₂_card_criticalCells :
    Nat.card (example38Complex.CriticalCell example38Field₂ 0) = 2 ∧
    Nat.card (example38Complex.CriticalCell example38Field₂ 1) = 3 ∧
    Nat.card (example38Complex.CriticalCell example38Field₂ 2) = 1 ∧
    ∀ q, 3 ≤ q → Nat.card (example38Complex.CriticalCell example38Field₂ q) = 0 := by
  have : Finite (TauCeti.SetLike.Face example38Complex) := inferInstance
  obtain ⟨h0, h1, h2, hge⟩ := example38Field₁_card_criticalCells
  refine ⟨?_, ?_, ?_, fun q hq ↦ ?_⟩
  · rw [example38BirthDeath.card_criticalCell_lower, h0]
  · rw [example38BirthDeath.card_criticalCell_upper, h1]
  · rw [example38BirthDeath.card_criticalCell_eq_of_ne (by decide) (by decide), h2]
  · rw [example38BirthDeath.card_criticalCell_eq_of_ne (by omega) (by omega), hge q hq]

/-- **Example 3.8 (realization by discrete Morse functions)**: there exist discrete Morse
functions `f₁, f₂` on `example38Complex` realizing `example38Field₁` and `example38Field₂`. -/
theorem example38_realizable :
    ∃ (f₁ f₂ : TauCeti.SetLike.Face example38Complex → ℝ)
      (hf₁ : example38Complex.IsDiscreteMorse f₁)
      (hf₂ : example38Complex.IsDiscreteMorse f₂),
      example38Complex.gradientFieldOfMorse hf₁ = example38Field₁ ∧
      example38Complex.gradientFieldOfMorse hf₂ = example38Field₂ := by
  obtain ⟨f₁, hf₁, h₁⟩ :=
    AbstractSimplicialComplex.exists_isDiscreteMorse_of_discreteGradientField example38Field₁
  obtain ⟨f₂, hf₂, h₂⟩ :=
    AbstractSimplicialComplex.exists_isDiscreteMorse_of_discreteGradientField example38Field₂
  exact ⟨f₁, f₂, hf₁, hf₂, h₁, h₂⟩

/-- **Example 3.8 (chain homotopy equivalence)**: instantiation of Theorem 3.6 on
`example38Complex` for `example38Field₁` and `example38Field₂` over an arbitrary ring `R`. -/
def example38HomotopyEquiv (R : Type v) [Ring R] :
    HomotopyEquiv (example38Complex.discreteMorseChainComplex R example38Field₁)
      (example38Complex.discreteMorseChainComplex R example38Field₂) :=
  birthDeathHomotopyEquiv example38BirthDeath R

end Example38

attribute [nolint defsWithUnderscore]
  birthDeathHomotopyLinear birthDeathHomotopyEquiv birthDeathHomotopyEquivRat
  birthTransition_homologyIso birthTransition_homologyLinearEquiv example38Complex example38Pair₀
  example38Pair₁ example38Pair₂ example38Pair₄ example38Pair₅ example38Field₁ example38Field₂
  example38BirthDeath example38HomotopyEquiv

end Papers.arxiv_2508_15736
