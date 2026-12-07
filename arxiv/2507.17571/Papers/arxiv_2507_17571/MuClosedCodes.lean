module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Ou-azzou, Anna-Lena Horlemann, Nuh
   Aydin, "Bounds and Equivalence of Skew Polycyclic Codes over Finite Fields", arXiv:2507.17571
   (v2), https://arxiv.org/abs/2507.17571. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17571.RoosBounds

/-!
# $\mu$-Closed Sets and Minimal Polynomial Descent

This module develops $\mu$-closed defining sets, $\mu$-coset minimal polynomials
$M_{\theta^i(\beta)}(x)$, and base-ring skew polynomial descent and right divisibility in
$K[x; \sigma_K]$ from Subsection 3.3 (and post-Definition 3.2) of Hassan Ou-azzou, Anna-Lena
Horlemann, and Nuh Aydin, *Bounds and Equivalence of Skew Polycyclic Codes over Finite Fields*
(`arXiv:2507.17571v2`).

## Main declarations

- **Equivariant evaluation and $\mu$-coset minimal polynomials**: `map_normPower_of_comm`,
  `map_skewEval_of_coeff_fixed`, `skewEval_iterate_mu_eq_zero_iff`, `muCosetOrbit`,
  `muCosetMinPoly`, `natDegree_muCosetMinPoly`, `isPIndependent_muCosetOrbit`,
  `skewPolyEnd`, `existsUnique_mapSkewPoly_eq_of_coeff_mem_range`,
  `existsUnique_descent_muCosetMinPoly`, `rightDvd_muCosetMinPoly_iff`,
  `rightDvd_descent_muCosetMinPoly_iff`, and `existsUnique_base_muCosetMinPoly`.
- **$\mu$-closed sets and base-ring divisibility**: `IsMuClosed`, `muCosetReps`,
  `card_eq_mul_card_muCosetReps`, `isMuClosed_betaDefiningSet`,
  `betaRootSet_eq_biUnion_muCosetOrbit`, `existsUnique_descent_minimalPolySet_of_isMuClosed`,
  `existsUnique_descent_betaDefiningSet_and_rightDvd`,
  `existsUnique_descent_minimalPolySet_rightDvd_of_subset`, and
  `descent_minimalPolySet_natDegree_and_betaDefiningSet`.

## Source correspondence

- Post-Definition 3.2 base-ring divisibility (`Version_2.tex:890`):
  `existsUnique_descent_betaDefiningSet_and_rightDvd`.
- Subsection 3.3, Lemma 3.9 (`\label{Skew_Roots}`, `Version_2.tex:1073-1075`):
  `map_normPower_of_comm`, `map_skewEval_of_coeff_fixed`,
  `skewEval_map_eq_zero_iff_of_coeff_fixed`, `skewEval_iterate_eq_zero_iff_of_coeff_fixed`,
  `map_sigma_skewEval_of_coeff_fixed`, `skewEval_sigma_iterate_eq_zero_iff_of_coeff_fixed`,
  `skewEval_sigma_eq_zero_iff_of_mem_center`, `skewEval_iterate_mu_eq_zero_iff`.
- Subsection 3.3, Proposition 3.10 (`\label{mu-closed}`, `Version_2.tex:1077-1103`):
  `muCosetOrbitFinset`, `muCosetOrbit`, `muCosetMinPoly`, `natDegree_muCosetMinPoly`,
  `isPIndependent_muCosetOrbit`, `skewPolyEnd`, `coeff_minimalPolySet_fixed`,
  `existsUnique_mapSkewPoly_eq_of_coeff_mem_range`, `existsUnique_descent_muCosetMinPoly`,
  `rightDvd_muCosetMinPoly_iff`, `rightDvd_descent_muCosetMinPoly_iff`,
  `existsUnique_base_muCosetMinPoly`.
- Subsection 3.3, Definition 3.11 (`Version_2.tex:1105-1113`): `IsMuClosed`, `muCosetReps`,
  `IsMuClosed.mem_iff_mod_mem_muCosetReps`, `card_eq_mul_card_muCosetReps`.
- Subsection 3.3, Proposition 3.12 & post-Proposition 3.13 construction
  (`Version_2.tex:1116-1129, 1151-1152`): `isMuClosed_betaDefiningSet`,
  `betaRootSet_eq_biUnion_muCosetOrbit`, `rightDvd_muCosetMinPoly_of_isMuClosed`,
  `existsUnique_descent_minimalPolySet_of_isMuClosed`,
  `existsUnique_descent_minimalPolySet_rightDvd_of_subset`,
  `descent_minimalPolySet_natDegree_and_betaDefiningSet`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Matrix
open TauCeti.OreExtension

namespace Papers.arxiv_2507_17571

/-! ### §3.3 $\mu$-closed sets and minimal polynomial descent -/

section MuClosedAndMinPoly

variable {k F L : Type*} [CommSemiring k] [Field F] [Field L] [Algebra k L] [Algebra F L]
  (σ : L →ₐ[k] L)

/-- Commuting $\tau : L \to+* L$ (with $\tau \circ \sigma = \sigma \circ \tau$) past
`normPower σ 0`: $\tau(N_i^\sigma(\gamma)) = N_i^\sigma(\tau(\gamma))$. -/
theorem map_normPower_of_comm (τ : L →+* L) (hcomm : ∀ x : L, τ (σ x) = σ (τ x))
    (γ : L) (i : ℕ) : τ (normPower σ 0 γ i) = normPower σ 0 (τ γ) i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [normPower_zero_derivation_succ, normPower_zero_derivation_succ, map_mul, hcomm, ih]

/-- If $\tau : L \to+* L$ commutes with $\sigma$ and fixes every nonzero coefficient of
$P \in L[x; \sigma]$, then $\tau(P(\gamma)) = P(\tau(\gamma))$ for all $\gamma \in L$. -/
theorem map_skewEval_of_coeff_fixed (τ : L →+* L) (hcomm : ∀ x : L, τ (σ x) = σ (τ x))
    {P : SkewPoly σ} (hP : ∀ i : ℕ, coeff P i ≠ 0 → τ (coeff P i) = coeff P i) (γ : L) :
    τ (skewEval γ P) = skewEval (τ γ) P := by
  rw [skewEval_def, skewEval_def, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hfi : coeff P i ≠ 0 := by rw [coeff_def]; exact Finsupp.mem_support_iff.mp hi
  rw [map_mul, hP i hfi, map_normPower_of_comm σ τ hcomm]

/-- If $\tau : L \to+* L$ commutes with $\sigma$ and fixes every nonzero coefficient of
$P \in L[x; \sigma]$, then $P(\tau(\gamma)) = 0 \leftrightarrow P(\gamma) = 0$. -/
theorem skewEval_map_eq_zero_iff_of_coeff_fixed (τ : L →+* L)
    (hcomm : ∀ x : L, τ (σ x) = σ (τ x))
    {P : SkewPoly σ} (hP : ∀ i : ℕ, coeff P i ≠ 0 → τ (coeff P i) = coeff P i) (γ : L) :
    skewEval (τ γ) P = 0 ↔ skewEval γ P = 0 := by
  rw [← map_skewEval_of_coeff_fixed σ τ hcomm hP, map_eq_zero_iff τ τ.injective]

theorem skewEval_iterate_eq_zero_iff_of_coeff_fixed (τ : L →+* L)
    (hcomm : ∀ x : L, τ (σ x) = σ (τ x))
    {P : SkewPoly σ} (hP : ∀ i : ℕ, coeff P i ≠ 0 → τ (coeff P i) = coeff P i)
    (γ : L) (m : ℕ) : skewEval ((τ : L → L)^[m] γ) P = 0 ↔ skewEval γ P = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', skewEval_map_eq_zero_iff_of_coeff_fixed σ τ hcomm hP, ih]

/-- For $P \in L[x; \sigma]$ with coefficients fixed by $\sigma$,
$\sigma(P(\gamma)) = P(\sigma(\gamma))$ for all $\gamma \in L$. -/
theorem map_sigma_skewEval_of_coeff_fixed {P : SkewPoly σ}
    (hP : ∀ i : ℕ, coeff P i ≠ 0 → σ (coeff P i) = coeff P i) (γ : L) :
    σ (skewEval γ P) = skewEval (σ γ) P :=
  map_skewEval_of_coeff_fixed σ σ.toRingHom (fun _ ↦ rfl) hP γ

theorem skewEval_sigma_iterate_eq_zero_iff_of_coeff_fixed {P : SkewPoly σ}
    (hP : ∀ i : ℕ, coeff P i ≠ 0 → σ (coeff P i) = coeff P i) (γ : L) (m : ℕ) :
    skewEval ((σ : L → L)^[m] γ) P = 0 ↔ skewEval γ P = 0 :=
  skewEval_iterate_eq_zero_iff_of_coeff_fixed σ σ.toRingHom (fun _ ↦ rfl) hP γ m

theorem skewEval_sigma_eq_zero_iff_of_mem_center {μ : ℕ}
    (hord : ∀ i : ℕ, (∀ a : L, (σ : L → L)^[i] a = a) ↔ μ ∣ i)
    {P : SkewPoly σ} (hP : P ∈ Subring.center (SkewPoly σ)) (γ : L) :
    skewEval (σ γ) P = 0 ↔ skewEval γ P = 0 :=
  skewEval_map_eq_zero_iff_of_coeff_fixed σ σ.toRingHom (fun _ ↦ rfl)
    (fun i hi ↦ ((mem_center_iff σ hord P).mp hP i hi).1) γ

/-- If $\theta : L \to+* L$ commutes with $\sigma$ and $g \in L[x; \sigma]$ has coefficients fixed
by $\theta^\mu$, then $g(\theta^{k \mu}(\gamma)) = 0 \leftrightarrow g(\gamma) = 0$. -/
theorem skewEval_iterate_mu_eq_zero_iff {μ : ℕ} (θ : L →+* L)
    (hcomm : ∀ x : L, θ (σ x) = σ (θ x))
    {g : SkewPoly σ} (hg : ∀ i : ℕ, coeff g i ≠ 0 → (θ : L → L)^[μ] (coeff g i) = coeff g i)
    (γ : L) (k : ℕ) : skewEval ((θ : L → L)^[k * μ] γ) g = 0 ↔ skewEval γ g = 0 := by
  let τ : L →+* L := θ ^ μ
  have hτ_coe : (τ : L → L) = (θ : L → L)^[μ] := RingHom.coe_pow θ μ
  have hτ_comm : ∀ x : L, τ (σ x) = σ (τ x) := fun x ↦ by
    have h1 := Function.Commute.iterate_left hcomm μ x; rwa [← hτ_coe] at h1
  have hmul : (θ : L → L)^[k * μ] γ = (τ : L → L)^[k] γ := by
    rw [hτ_coe, ← Function.iterate_mul, mul_comm]
  rw [hmul]
  refine skewEval_iterate_eq_zero_iff_of_coeff_fixed σ τ hτ_comm (fun i hi ↦ ?_) γ k
  have hgi := hg i hi; rwa [← hτ_coe] at hgi

/-- The $\mu$-coset root orbit $T_\beta^{(i)} = \{\theta^{i + k \mu}(\beta) : 0 \le k < m\}$ as a
`Finset L`. -/
def muCosetOrbitFinset (θ : L → L) (β : L) (μ m i : ℕ) : Finset L := by
  classical exact (Finset.range m).image fun k ↦ θ^[i + k * μ] β

/-- The $\mu$-coset root orbit $T_\beta^{(i)} \subseteq L$ as a `Set L`. -/
def muCosetOrbit (θ : L → L) (β : L) (μ m i : ℕ) : Set L :=
  (fun k : ℕ ↦ θ^[i + k * μ] β) '' (Finset.range m : Set ℕ)

omit [Field L] in
@[simp]
theorem coe_muCosetOrbitFinset (θ : L → L) (β : L) (μ m i : ℕ) :
    (muCosetOrbitFinset θ β μ m i : Set L) = muCosetOrbit θ β μ m i := by
  classical ext x; simp [muCosetOrbitFinset, muCosetOrbit]

/-- The minimal polynomial $M_{\theta^i(\beta)}(x)$ of the $\mu$-coset orbit $T_\beta^{(i)}$ in
$L[x; \sigma]$. -/
def muCosetMinPoly (θ : L → L) (β : L) (μ m i : ℕ) : SkewPoly σ :=
  minimalPolySet σ (muCosetOrbit θ β μ m i)

theorem isSigmaAlgebraic_muCosetOrbit (θ : L → L) (β : L) (μ m i : ℕ) :
    IsSigmaAlgebraic σ (muCosetOrbit θ β μ m i) := by
  rw [← coe_muCosetOrbitFinset]; exact isSigmaAlgebraic_coe_finset σ _

theorem monic_muCosetMinPoly (θ : L → L) (β : L) (μ m i : ℕ) :
    (muCosetMinPoly σ θ β μ m i).Monic :=
  (minimalPolySet_monic_and_span σ (isSigmaAlgebraic_muCosetOrbit σ θ β μ m i)).1

theorem natDegree_muCosetMinPoly_le (θ : L → L) (β : L) (μ m i : ℕ) :
    (muCosetMinPoly σ θ β μ m i).natDegree ≤ m := by
  classical
  rw [muCosetMinPoly, ← coe_muCosetOrbitFinset]
  exact (natDegree_minimalPolySet_coe_finset_le σ _).trans
    (Finset.card_image_le.trans (by simp))

/-- If $\beta = \sigma(\alpha)\alpha^{-1}$ ($\alpha \ne 0$), $\theta$ commutes with $\sigma$, and
$\{\sigma^u(\theta^i(\alpha)) : 0 \le u < m\}$ is $F$-linearly independent ($F = L^{\theta^\mu}$),
then no nonzero $P \in L[x; \sigma]$ of degree $< m$ vanishes on $T_\beta^{(i)}$. -/
theorem natDegree_ge_of_vanishing_muCosetOrbit {μ m i : ℕ} (θ : L →+* L)
    (hcomm : ∀ x : L, θ (σ x) = σ (θ x))
    (hfix : ∀ x : L, (θ : L → L)^[μ] x = x ↔ x ∈ Set.range (algebraMap F L))
    {α : L} (hα_ne : α ≠ 0)
    (hα_ind : LinearIndependent F
      (fun u : Fin m ↦ (σ : L → L)^[(u : ℕ)] ((θ : L → L)^[i] α)))
    {P : SkewPoly σ} (hP_ne : P ≠ 0)
    (hvan : ∀ x ∈ muCosetOrbit θ (σ α * α⁻¹) μ m i, skewEval x P = 0) : m ≤ P.natDegree := by
  by_contra hlt; push Not at hlt
  let c : Fin m → L := skewPolyToVec σ m P
  have hP_eq : vecToSkewPoly σ c = P := eq_vecToSkewPoly_of_natDegree_lt σ hlt
  let τ : L →+* L := θ ^ μ
  have hτ_coe : (τ : L → L) = (θ : L → L)^[μ] := RingHom.coe_pow θ μ
  have hτ_fix : ∀ x : L, τ x = x ↔ x ∈ Set.range (algebraMap F L) := fun x ↦ by
    rw [congrFun hτ_coe x, hfix]
  have hc0 : c = 0 := by
    refine artin_wronskian_eq_zero τ hτ_fix hα_ind fun k hk ↦ ?_
    have hmem : (θ : L → L)^[i + k * μ] (σ α * α⁻¹) ∈ muCosetOrbit θ (σ α * α⁻¹) μ m i :=
      ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr hk), rfl⟩
    have hev := hvan _ hmem
    rw [← hP_eq, skewEval_iterate_beta_vecToSkewPoly_eq_zero_iff σ hα_ne θ hcomm] at hev
    rw [← hev]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hcomm_i := Function.Commute.iterate_right (Function.Commute.iterate_left hcomm i) (u : ℕ)
    rw [hτ_coe, ← Function.iterate_mul, ← hcomm_i, ← Function.iterate_add_apply,
      add_comm (μ * k) i, mul_comm μ k]
  refine hP_ne ?_; rw [← hP_eq, hc0, vecToSkewPoly_zero]

/-- Under linear independence of $\{\sigma^u(\theta^i(\alpha)) : 0 \le u < m\}$ over
$F = L^{\theta^\mu}$ ($\alpha \ne 0$, $\theta \circ \sigma = \sigma \circ \theta$),
$\deg(M_{\theta^i(\beta)}) = m$. -/
theorem natDegree_muCosetMinPoly {μ m i : ℕ} (θ : L →+* L)
    (hcomm : ∀ x : L, θ (σ x) = σ (θ x))
    (hfix : ∀ x : L, (θ : L → L)^[μ] x = x ↔ x ∈ Set.range (algebraMap F L))
    {α : L} (hα_ne : α ≠ 0)
    (hα_ind : LinearIndependent F
      (fun u : Fin m ↦ (σ : L → L)^[(u : ℕ)] ((θ : L → L)^[i] α))) :
    (muCosetMinPoly σ θ (σ α * α⁻¹) μ m i).natDegree = m := by
  refine le_antisymm (natDegree_muCosetMinPoly_le σ θ (σ α * α⁻¹) μ m i) ?_
  obtain ⟨hmon, hspan⟩ :=
    minimalPolySet_monic_and_span σ (isSigmaAlgebraic_muCosetOrbit σ θ (σ α * α⁻¹) μ m i)
  have hmem : muCosetMinPoly σ θ (σ α * α⁻¹) μ m i ∈
      vanishingIdeal σ (muCosetOrbit θ (σ α * α⁻¹) μ m i) := by
    rw [muCosetMinPoly, hspan]; exact Ideal.mem_span_singleton_self _
  exact natDegree_ge_of_vanishing_muCosetOrbit σ θ hcomm hfix hα_ne hα_ind hmon.ne_zero
    ((mem_vanishingIdeal_iff σ).mp hmem)

theorem card_muCosetOrbitFinset {μ m i : ℕ} (θ : L →+* L)
    (hcomm : ∀ x : L, θ (σ x) = σ (θ x))
    (hfix : ∀ x : L, (θ : L → L)^[μ] x = x ↔ x ∈ Set.range (algebraMap F L))
    {α : L} (hα_ne : α ≠ 0)
    (hα_ind : LinearIndependent F
      (fun u : Fin m ↦ (σ : L → L)^[(u : ℕ)] ((θ : L → L)^[i] α))) :
    (muCosetOrbitFinset θ (σ α * α⁻¹) μ m i).card = m := by
  classical
  refine le_antisymm (Finset.card_image_le.trans (by simp)) ?_
  have hdeg := natDegree_muCosetMinPoly σ θ hcomm hfix hα_ne hα_ind
  have hle := natDegree_minimalPolySet_coe_finset_le σ (muCosetOrbitFinset θ (σ α * α⁻¹) μ m i)
  rw [coe_muCosetOrbitFinset] at hle
  change (muCosetMinPoly σ θ (σ α * α⁻¹) μ m i).natDegree ≤ _ at hle; omega

/-- Under linear independence of $\{\sigma^u(\theta^i(\alpha)) : 0 \le u < m\}$ over
$F = L^{\theta^\mu}$ ($\alpha \ne 0$, $\theta \circ \sigma = \sigma \circ \theta$), the $\mu$-coset
orbit $T_\beta^{(i)}$ is $P$-independent. -/
theorem isPIndependent_muCosetOrbit {μ m i : ℕ} (θ : L →+* L)
    (hcomm : ∀ x : L, θ (σ x) = σ (θ x))
    (hfix : ∀ x : L, (θ : L → L)^[μ] x = x ↔ x ∈ Set.range (algebraMap F L))
    {α : L} (hα_ne : α ≠ 0)
    (hα_ind : LinearIndependent F
      (fun u : Fin m ↦ (σ : L → L)^[(u : ℕ)] ((θ : L → L)^[i] α))) :
    IsPIndependent σ (muCosetOrbit θ (σ α * α⁻¹) μ m i) := by
  classical
  let S := muCosetOrbitFinset θ (σ α * α⁻¹) μ m i
  have hcard : S.card = m := card_muCosetOrbitFinset σ θ hcomm hfix hα_ne hα_ind
  refine ⟨isSigmaAlgebraic_muCosetOrbit σ θ (σ α * α⁻¹) μ m i, fun b hb hdep ↦ ?_⟩
  have hbS : b ∈ S := by rwa [← Finset.mem_coe, coe_muCosetOrbitFinset]
  have hdiff_coe : ((S.erase b : Finset L) : Set L) =
      muCosetOrbit θ (σ α * α⁻¹) μ m i \ {b} := by
    rw [Finset.coe_erase, coe_muCosetOrbitFinset]
  have hSalg : IsSigmaAlgebraic σ (muCosetOrbit θ (σ α * α⁻¹) μ m i \ {b}) := by
    rw [← hdiff_coe]; exact isSigmaAlgebraic_coe_finset σ (S.erase b)
  let Q := minimalPolySet σ (muCosetOrbit θ (σ α * α⁻¹) μ m i \ {b})
  obtain ⟨hQ_mon, hQ_span⟩ := minimalPolySet_monic_and_span σ hSalg
  have hQ_mem : Q ∈ vanishingIdeal σ (muCosetOrbit θ (σ α * α⁻¹) μ m i \ {b}) :=
    hQ_span ▸ Ideal.mem_span_singleton_self Q
  have hQ_van : ∀ x ∈ muCosetOrbit θ (σ α * α⁻¹) μ m i, skewEval x Q = 0 := fun x hx ↦ by
    by_cases hxb : x = b
    · subst hxb; exact hdep Q hQ_mem
    · exact (mem_vanishingIdeal_iff σ).mp hQ_mem x ⟨hx, hxb⟩
  have hQ_ge : m ≤ Q.natDegree :=
    natDegree_ge_of_vanishing_muCosetOrbit σ θ hcomm hfix hα_ne hα_ind hQ_mon.ne_zero hQ_van
  have hQ_le : Q.natDegree ≤ (S.erase b).card := by
    dsimp [Q]; rw [← hdiff_coe]; exact natDegree_minimalPolySet_coe_finset_le σ (S.erase b)
  have herase : (S.erase b).card < m := hcard ▸ Finset.card_erase_lt_of_mem hbS
  omega

/-- Coefficient-wise endomorphism of `SkewPoly σ` induced via `TauCeti.OreExtension.mapRingHom` by
a ring endomorphism $\tau : L \to+* L$ commuting with $\sigma$. -/
def skewPolyEnd (τ : L →+* L) (hcomm : ∀ x : L, τ (σ x) = σ (τ x)) :
    SkewPoly σ →+* SkewPoly σ :=
  TauCeti.OreExtension.mapRingHom τ hcomm (fun _ ↦ map_zero τ)

@[simp, grind =]
theorem skewPolyEnd_C (τ : L →+* L) (hcomm : ∀ x : L, τ (σ x) = σ (τ x)) (c : L) :
    skewPolyEnd σ τ hcomm (C c) = C (τ c) :=
  TauCeti.OreExtension.mapRingHom_C _ _ _ c

@[simp, grind =]
theorem skewPolyEnd_X (τ : L →+* L) (hcomm : ∀ x : L, τ (σ x) = σ (τ x)) :
    skewPolyEnd σ τ hcomm X = X :=
  TauCeti.OreExtension.mapRingHom_X _ _ _

@[simp, grind =]
theorem skewPolyEnd_monomial (τ : L →+* L) (hcomm : ∀ x : L, τ (σ x) = σ (τ x)) (i : ℕ) (c : L) :
    skewPolyEnd σ τ hcomm (monomial i c) = monomial i (τ c) :=
  TauCeti.OreExtension.mapRingHom_monomial _ _ _ i c

@[simp, grind =]
theorem skewPolyEnd_vecToSkewPoly (τ : L →+* L) (hcomm : ∀ x : L, τ (σ x) = σ (τ x))
    {n : ℕ} (v : Fin n → L) :
    skewPolyEnd σ τ hcomm (vecToSkewPoly σ v) = vecToSkewPoly σ (fun i ↦ τ (v i)) := by
  simp [vecToSkewPoly_def, map_sum]

@[simp, grind =]
theorem coeff_skewPolyEnd (τ : L →+* L) (hcomm : ∀ x : L, τ (σ x) = σ (τ x))
    (f : SkewPoly σ) (j : ℕ) :
    coeff (skewPolyEnd σ τ hcomm f) j = τ (coeff f j) :=
  TauCeti.OreExtension.coeff_mapRingHom _ _ _ f j

theorem skewEval_skewPolyEnd (τ : L →+* L) (hcomm : ∀ x : L, τ (σ x) = σ (τ x))
    (f : SkewPoly σ) (γ : L) :
    skewEval (τ γ) (skewPolyEnd σ τ hcomm f) = τ (skewEval γ f) := by
  have hf : f = vecToSkewPoly σ (skewPolyToVec σ (f.natDegree + 1) f) :=
    (eq_vecToSkewPoly_of_natDegree_lt σ (Nat.lt_succ_of_le (le_refl f.natDegree))).symm
  conv_lhs => rw [hf, skewPolyEnd_vecToSkewPoly]
  conv_rhs => rw [hf]
  rw [skewEval_vecToSkewPoly, skewEval_vecToSkewPoly, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_normPower_of_comm σ τ hcomm]

/-- If $S \subseteq L$ is finite/$\sigma$-algebraic and every element of $S$ is in the image of
$S$ under a ring endomorphism $\tau : L \to+* L$ commuting with $\sigma$, then every coefficient of
`minimalPolySet σ S` is fixed by $\tau$. -/
theorem coeff_minimalPolySet_fixed (τ : L →+* L) (hcomm : ∀ x : L, τ (σ x) = σ (τ x))
    {S : Set L} (hSalg : IsSigmaAlgebraic σ S)
    (hS_surj : ∀ y ∈ S, ∃ x ∈ S, τ x = y) (j : ℕ) :
    τ (coeff (minimalPolySet σ S) j) = coeff (minimalPolySet σ S) j := by
  let f := minimalPolySet σ S
  obtain ⟨hf_mon, hf_span⟩ := minimalPolySet_monic_and_span σ hSalg
  change f.Monic at hf_mon
  change vanishingIdeal σ S = Ideal.span {f} at hf_span
  let f' := skewPolyEnd σ τ hcomm f
  have hdeg_le : f'.natDegree ≤ f.natDegree := by
    refine natDegree_le_iff.mpr fun k hk ↦ ?_
    rw [coeff_skewPolyEnd, coeff_eq_zero_of_natDegree_lt hk, map_zero]
  have hf'_mon : f'.Monic := by
    have hlc : coeff f' f.natDegree = 1 := by
      rw [coeff_skewPolyEnd, ← leadingCoeff_def, monic_iff.mp hf_mon, map_one]
    have hdeg_eq : f'.natDegree = f.natDegree :=
      le_antisymm hdeg_le (le_natDegree_of_ne_zero (by rw [hlc]; exact one_ne_zero))
    rw [monic_iff, leadingCoeff_def, hdeg_eq, hlc]
  have hf'_mem : f' ∈ vanishingIdeal σ S := by
    rw [mem_vanishingIdeal_iff]
    intro y hy
    obtain ⟨x, hxS, rfl⟩ := hS_surj y hy
    have hfx : skewEval x f = 0 :=
      (mem_vanishingIdeal_iff σ).mp (hf_span ▸ Ideal.mem_span_singleton_self f) x hxS
    dsimp [f']; rw [skewEval_skewPolyEnd, hfx, map_zero]
  have hdvd : TauCeti.OreExtension.RightDvd f f' :=
    (rightDvd_minimalPolySet_iff σ hSalg f').mpr ((mem_vanishingIdeal_iff σ).mp hf'_mem)
  obtain ⟨q, hq⟩ := hdvd
  have hq_ne : q ≠ 0 := left_ne_zero_of_mul (hq ▸ hf'_mon.ne_zero)
  have hdeg_q : q.natDegree = 0 := by
    have hm := hf_mon.natDegree_mul hq_ne
    rw [← hq] at hm; omega
  have hq_lc : coeff q 0 = 1 := by
    have hlc := hf_mon.leadingCoeff_mul q
    rw [← hq, monic_iff.mp hf'_mon, eq_C_coeff_zero_of_natDegree_eq_zero hdeg_q, leadingCoeff_C]
      at hlc
    exact hlc.symm
  have hf'_eq : f' = f := by
    rw [hq, eq_C_coeff_zero_of_natDegree_eq_zero hdeg_q, hq_lc, C_one, one_mul]
  rw [← coeff_skewPolyEnd σ τ hcomm f j]
  exact congrArg (fun p ↦ coeff p j) hf'_eq

/-- If $\sigma : L \to_{\mathrm{Alg}} L$ extends $\sigma_K : K \to_{\mathrm{Alg}} K$ and every
coefficient of $f \in L[x; \sigma]$ lies in the image of $K \hookrightarrow L$, then $f$ descends
to a unique polynomial $g_K \in K[x; \sigma_K]$. -/
theorem existsUnique_mapSkewPoly_eq_of_coeff_mem_range {K : Type*} [Field K] [Algebra k K]
    [Algebra K L] (σK : K →ₐ[k] K)
    (hσ_ext : ∀ x : K, σ (algebraMap K L x) = algebraMap K L (σK x))
    {f : SkewPoly σ} (hmem : ∀ j : ℕ, coeff f j ∈ Set.range (algebraMap K L)) :
    ∃! gK : SkewPoly σK, mapSkewPoly σK σ hσ_ext gK = f := by
  classical
  let v : Fin (f.natDegree + 1) → K := fun i ↦ (hmem (i : ℕ)).choose
  let gK : SkewPoly σK := vecToSkewPoly σK v
  have hgK : mapSkewPoly σK σ hσ_ext gK = f := by
    dsimp [gK]
    rw [mapSkewPoly_vecToSkewPoly]
    have hvec : (fun i : Fin (f.natDegree + 1) ↦ algebraMap K L (v i)) =
        skewPolyToVec σ (f.natDegree + 1) f := by
      ext i; exact (hmem (i : ℕ)).choose_spec
    rw [hvec]
    exact eq_vecToSkewPoly_of_natDegree_lt σ (Nat.lt_succ_of_le (le_refl f.natDegree))
  exact ⟨gK, hgK, fun _ hg' ↦ mapSkewPoly_injective σK σ hσ_ext (hg'.trans hgK.symm)⟩

theorem monic_of_mapSkewPoly_monic {K : Type*} [Field K] [Algebra k K] [Algebra K L]
    (σK : K →ₐ[k] K) (hσ_ext : ∀ x : K, σ (algebraMap K L x) = algebraMap K L (σK x))
    {gK : SkewPoly σK} (hf : (mapSkewPoly σK σ hσ_ext gK).Monic) :
    gK.Monic ∧ gK.natDegree = (mapSkewPoly σK σ hσ_ext gK).natDegree :=
  ⟨(mapSkewPoly_monic_iff σK σ hσ_ext gK).mp hf, (natDegree_mapSkewPoly σK σ hσ_ext gK).symm⟩

/-- When $\theta$ commutes with $\sigma$, $\theta^{m \mu} = \mathrm{id}$, and $K = L^{\theta^\mu}$
with $\sigma$ extending $\sigma_K$, every `muCosetMinPoly σ θ β μ m i` descends uniquely to a
skew polynomial in $K[x; \sigma_K]$. -/
theorem existsUnique_descent_muCosetMinPoly {K : Type*} [Field K] [Algebra k K] [Algebra K L]
    (σK : K →ₐ[k] K) (hσ_ext : ∀ x : K, σ (algebraMap K L x) = algebraMap K L (σK x))
    {μ m i : ℕ} (θ : L →+* L) (hcomm : ∀ x : L, θ (σ x) = σ (θ x))
    (he : ∀ x : L, (θ : L → L)^[m * μ] x = x)
    (hfix : ∀ x : L, (θ : L → L)^[μ] x = x ↔ x ∈ Set.range (algebraMap K L)) (β : L) :
    ∃! gK : SkewPoly σK, mapSkewPoly σK σ hσ_ext gK = muCosetMinPoly σ θ β μ m i := by
  let τ : L →+* L := θ ^ μ
  have hτ_coe : (τ : L → L) = (θ : L → L)^[μ] := RingHom.coe_pow θ μ
  have hτ_comm : ∀ x : L, τ (σ x) = σ (τ x) := fun x ↦ by
    have h1 := Function.Commute.iterate_left hcomm μ x; rwa [← hτ_coe] at h1
  have hsurj_orbit : ∀ y ∈ muCosetOrbit θ β μ m i, ∃ x ∈ muCosetOrbit θ β μ m i, τ x = y := by
    rintro _ ⟨j, hj, rfl⟩
    rw [Finset.mem_coe, Finset.mem_range] at hj
    by_cases hj0 : j = 0
    · subst hj0
      refine ⟨(θ : L → L)^[i + (m - 1) * μ] β,
        ⟨m - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.sub_lt (by omega) Nat.one_pos)),
          rfl⟩, ?_⟩
      have hidx : μ + (i + (m - 1) * μ) = m * μ + i := by
        zify [show 1 ≤ m by omega]; ring
      rw [hτ_coe, ← Function.iterate_add_apply, hidx, Function.iterate_add_apply, he]
      simp
    · refine ⟨(θ : L → L)^[i + (j - 1) * μ] β,
        ⟨j - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), rfl⟩, ?_⟩
      have hidx : μ + (i + (j - 1) * μ) = i + j * μ := by
        zify [show 1 ≤ j by omega]; ring
      rw [hτ_coe, ← Function.iterate_add_apply, hidx]
  refine existsUnique_mapSkewPoly_eq_of_coeff_mem_range σ σK hσ_ext fun j ↦ ?_
  rw [← hfix, ← congrFun hτ_coe]
  exact coeff_minimalPolySet_fixed σ τ hτ_comm (isSigmaAlgebraic_muCosetOrbit σ θ β μ m i)
    hsurj_orbit j

/-- If $g \in L[x; \sigma]$ has coefficients fixed by $\theta^\mu$ ($\theta \circ \sigma = \sigma
\circ \theta$, $m > 0$), then $M_{\theta^i(\beta)}(x) \mid_r g(x) \leftrightarrow
g(\theta^i(\beta)) = 0$. -/
theorem rightDvd_muCosetMinPoly_iff {μ m i : ℕ} (hm : 0 < m) (θ : L →+* L)
    (hcomm : ∀ x : L, θ (σ x) = σ (θ x)) {β : L}
    {g : SkewPoly σ} (hg : ∀ j : ℕ, coeff g j ≠ 0 → (θ : L → L)^[μ] (coeff g j) = coeff g j) :
    TauCeti.OreExtension.RightDvd (muCosetMinPoly σ θ β μ m i) g ↔
      skewEval ((θ : L → L)^[i] β) g = 0 := by
  rw [muCosetMinPoly, rightDvd_minimalPolySet_iff σ (isSigmaAlgebraic_muCosetOrbit σ θ β μ m i)]
  refine ⟨fun h ↦ h ((θ : L → L)^[i] β) ⟨0, Finset.mem_coe.mpr (Finset.mem_range.mpr hm), by simp⟩,
    ?_⟩
  rintro h0 _ ⟨k, _, rfl⟩; dsimp only
  rw [add_comm i (k * μ), Function.iterate_add_apply, skewEval_iterate_mu_eq_zero_iff σ θ hcomm hg]
  exact h0

/-- Base-ring right-divisibility characterization for the descended $\mu$-coset minimal polynomial:
if $M_K \in K[x; \sigma_K]$ lifts to `muCosetMinPoly σ θ β μ m i` ($m > 0$, $\theta \circ \sigma =
\sigma \circ \theta$, $\theta^\mu|_K = \mathrm{id}_K$), then $M_K \mid_r g_K$ in $K[x; \sigma_K]$
if and only if $\widehat{g}_K(\theta^i(\beta)) = 0$. -/
theorem rightDvd_descent_muCosetMinPoly_iff {K : Type*} [Field K] [Algebra k K] [Algebra K L]
    (σK : K →ₐ[k] K) (hσ_ext : ∀ x : K, σ (algebraMap K L x) = algebraMap K L (σK x))
    {μ m i : ℕ} (hm : 0 < m) (θ : L →+* L) (hcomm : ∀ x : L, θ (σ x) = σ (θ x))
    (hfix_K : ∀ x : K, (θ : L → L)^[μ] (algebraMap K L x) = algebraMap K L x)
    {β : L} {M_K : SkewPoly σK}
    (hM_K : mapSkewPoly σK σ hσ_ext M_K = muCosetMinPoly σ θ β μ m i) (gK : SkewPoly σK) :
    TauCeti.OreExtension.RightDvd M_K gK ↔
      skewEval ((θ : L → L)^[i] β) (mapSkewPoly σK σ hσ_ext gK) = 0 := by
  rw [← mapSkewPoly_rightDvd_iff σK σ hσ_ext M_K gK, hM_K]
  refine rightDvd_muCosetMinPoly_iff σ hm θ hcomm fun j _ ↦ ?_
  rw [coeff_mapSkewPoly, hfix_K]

/-- Under a normal basis $\{\alpha, \sigma(\alpha), \ldots, \sigma^{m\mu - 1}(\alpha)\}$ of $L$ over
$F = L^\sigma$ ($m > 0$, $\mu > 0$, $\sigma^{m\mu} = \mathrm{id}$), every $\mu$-coset minimal
polynomial $M_{\sigma^i(\beta)}(x)$ ($\beta = \sigma(\alpha)\alpha^{-1}$) descends uniquely to a
monic polynomial $M_K \in K[x; \sigma_K]$ ($K = L^{\sigma^\mu}$) of degree $m$ that vanishes on
$T_\beta^{(i)}$, has minimal degree among nonzero polynomials in $K[x; \sigma_K]$ vanishing on
$T_\beta^{(i)}$, and right-divides $g_K \in K[x; \sigma_K]$ iff
$\widehat{g}_K(\sigma^i(\beta)) = 0$. -/
theorem existsUnique_base_muCosetMinPoly {K : Type*} [Field K] [Algebra k K] [Algebra K L]
    (σK : K →ₐ[k] K) (hσ_ext : ∀ x : K, σ (algebraMap K L x) = algebraMap K L (σK x))
    {μ m i : ℕ} (hm : 0 < m) (hμ : 0 < μ)
    (he : ∀ x : L, (σ : L → L)^[m * μ] x = x)
    (hfixF : ∀ x : L, σ x = x ↔ x ∈ Set.range (algebraMap F L))
    (hfixK : ∀ x : L, (σ : L → L)^[μ] x = x ↔ x ∈ Set.range (algebraMap K L))
    {α : L} (hα_ne : α ≠ 0)
    (hα_ind : LinearIndependent F (fun u : Fin (m * μ) ↦ (σ : L → L)^[(u : ℕ)] α)) :
    (∃! M_K : SkewPoly σK,
      mapSkewPoly σK σ hσ_ext M_K = muCosetMinPoly σ σ (σ α * α⁻¹) μ m i) ∧
    ∀ M_K : SkewPoly σK,
      mapSkewPoly σK σ hσ_ext M_K = muCosetMinPoly σ σ (σ α * α⁻¹) μ m i →
        M_K.Monic ∧
        M_K.natDegree = m ∧
        (∀ gK : SkewPoly σK, TauCeti.OreExtension.RightDvd M_K gK ↔
          skewEval ((σ : L → L)^[i] (σ α * α⁻¹)) (mapSkewPoly σK σ hσ_ext gK) = 0) ∧
        (∀ x ∈ muCosetOrbit σ (σ α * α⁻¹) μ m i,
          skewEval x (mapSkewPoly σK σ hσ_ext M_K) = 0) ∧
        (∀ P_K : SkewPoly σK, P_K ≠ 0 →
          (∀ x ∈ muCosetOrbit σ (σ α * α⁻¹) μ m i,
            skewEval x (mapSkewPoly σK σ hσ_ext P_K) = 0) →
          M_K.natDegree ≤ P_K.natDegree) := by
  refine ⟨existsUnique_descent_muCosetMinPoly σ σK hσ_ext σ.toRingHom (fun _ ↦ rfl) he hfixK _,
    fun M_K hM_K ↦ ?_⟩
  let β : L := σ α * α⁻¹
  have he_pos : 0 < m * μ := Nat.mul_pos hm hμ
  let T_i : Finset ℕ := (Finset.range m).image fun k ↦ (i + k * μ) % (m * μ)
  have hT_lt : ∀ j ∈ T_i, j < m * μ := fun j hj ↦ by
    rcases Finset.mem_image.mp hj with ⟨_, _, rfl⟩
    exact Nat.mod_lt _ he_pos
  have hinj : Set.InjOn (fun k : ℕ ↦ (i + k * μ) % (m * μ)) (Finset.range m : Set ℕ) := by
    have hstep : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → k₂ < m →
        (i + k₁ * μ) % (m * μ) = (i + k₂ * μ) % (m * μ) → k₁ = k₂ := fun k₁ k₂ hle hk₂ hmod ↦ by
      have hd₁ := Nat.mod_add_div (i + k₁ * μ) (m * μ)
      have hd₂ := Nat.mod_add_div (i + k₂ * μ) (m * μ)
      rw [hmod] at hd₁
      let r := (i + k₂ * μ) % (m * μ)
      let q₁ := (i + k₁ * μ) / (m * μ)
      let q₂ := (i + k₂ * μ) / (m * μ)
      change r + m * μ * q₁ = i + k₁ * μ at hd₁
      change r + m * μ * q₂ = i + k₂ * μ at hd₂
      have hq_le : q₁ ≤ q₂ :=
        Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_right μ hle) i)
      have hmul_eq : (k₂ - k₁) * μ = (m * (q₂ - q₁)) * μ := by
        zify [hle, hq_le] at hd₁ hd₂ ⊢; nlinarith
      have hk_sub : k₂ - k₁ = m * (q₂ - q₁) := Nat.eq_of_mul_eq_mul_right hμ hmul_eq
      by_cases hq0 : q₂ - q₁ = 0
      · rw [hq0, mul_zero] at hk_sub; omega
      · have hge := Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero hq0); omega
    intro k₁ hk₁ k₂ hk₂ hmod
    rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
    rcases le_total k₁ k₂ with hle | hle
    · exact hstep k₁ k₂ hle hk₂ hmod
    · exact (hstep k₂ k₁ hle hk₁ hmod.symm).symm
  have hT_card : T_i.card = m :=
    (Finset.card_image_of_injOn hinj).trans (Finset.card_range m)
  have horbit_eq : muCosetOrbit σ β μ m i = betaRootSet σ β T_i := by
    ext x
    simp only [muCosetOrbit, Set.mem_image, Finset.mem_coe, Finset.mem_range, mem_betaRootSet_iff,
      T_i, Finset.mem_image]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨(i + k * μ) % (m * μ), ⟨k, hk, rfl⟩,
        (iterate_mod_eq_of_iterate_eq_self he (i + k * μ) β).symm⟩
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨k, hk, iterate_mod_eq_of_iterate_eq_self he (i + k * μ) β⟩
  have hM_mon : M_K.Monic :=
    (mapSkewPoly_monic_iff σK σ hσ_ext M_K).mp (hM_K.symm ▸ monic_muCosetMinPoly σ σ β μ m i)
  have hM_deg : M_K.natDegree = m := by
    rw [← natDegree_mapSkewPoly σK σ hσ_ext M_K, hM_K, muCosetMinPoly, horbit_eq,
      natDegree_minimalPolySet_betaRootSet_eq_card σ hfixF hα_ne hα_ind hT_lt, hT_card]
  have hdvd_iff : ∀ gK : SkewPoly σK, TauCeti.OreExtension.RightDvd M_K gK ↔
      skewEval ((σ : L → L)^[i] β) (mapSkewPoly σK σ hσ_ext gK) = 0 :=
    rightDvd_descent_muCosetMinPoly_iff σ σK hσ_ext hm σ.toRingHom (fun _ ↦ rfl)
      (fun x ↦ (hfixK _).mpr ⟨x, rfl⟩) hM_K
  have hvan_M : ∀ x ∈ muCosetOrbit σ β μ m i, skewEval x (mapSkewPoly σK σ hσ_ext M_K) = 0 := by
    rw [hM_K, muCosetMinPoly]
    obtain ⟨_, hspan⟩ := minimalPolySet_monic_and_span σ (isSigmaAlgebraic_muCosetOrbit σ σ β μ m i)
    exact (mem_vanishingIdeal_iff σ).mp (hspan ▸ Ideal.mem_span_singleton_self _)
  refine ⟨hM_mon, hM_deg, hdvd_iff, hvan_M, fun P_K hPK_ne hPK_van ↦ ?_⟩
  have hi_mem : (σ : L → L)^[i] β ∈ muCosetOrbit σ β μ m i :=
    ⟨0, Finset.mem_coe.mpr (Finset.mem_range.mpr hm), by simp⟩
  exact ((hdvd_iff P_K).mpr (hPK_van _ hi_mem)).natDegree_le hPK_ne

/-- A finite set $T \subseteq \{0, \ldots, e - 1\}$ is $\mu$-closed modulo $e$ if
$i \in T \Rightarrow (i + \mu) \bmod e \in T$. -/
def IsMuClosed (μ e : ℕ) (T : Finset ℕ) : Prop :=
  (∀ i ∈ T, i < e) ∧ ∀ i ∈ T, (i + μ) % e ∈ T

/-- The $\mu$-coset representative set $S_T = T \cap \{0, \ldots, \mu - 1\}$ of a subset
$T \subseteq \{0, \ldots, e - 1\}$. -/
def muCosetReps (μ : ℕ) (T : Finset ℕ) : Finset ℕ := T.filter (· < μ)

@[simp, grind =]
theorem mem_muCosetReps_iff {μ : ℕ} {T : Finset ℕ} {i : ℕ} :
    i ∈ muCosetReps μ T ↔ i ∈ T ∧ i < μ := Finset.mem_filter

theorem muCosetReps_subset (μ : ℕ) (T : Finset ℕ) : muCosetReps μ T ⊆ T :=
  Finset.filter_subset _ T

theorem card_muCosetReps_le (μ : ℕ) (T : Finset ℕ) : (muCosetReps μ T).card ≤ μ := by
  have hsub : muCosetReps μ T ⊆ Finset.range μ := fun i hi ↦
    Finset.mem_range.mpr ((mem_muCosetReps_iff.mp hi).2)
  exact (Finset.card_le_card hsub).trans (by simp)

theorem IsMuClosed.add_mul_mod_mem {μ m : ℕ} {T : Finset ℕ}
    (hT : IsMuClosed μ (m * μ) T) {i : ℕ} (hi : i ∈ T) (d : ℕ) :
    (i + d * μ) % (m * μ) ∈ T := by
  induction d with
  | zero => rw [Nat.zero_mul, add_zero, Nat.mod_eq_of_lt (hT.1 i hi)]; exact hi
  | succ d ih =>
    have hstep := hT.2 _ ih; rwa [Nat.mod_add_mod, add_assoc, ← Nat.succ_mul] at hstep

/-- For a $\mu$-closed set $T \subseteq \{0, \ldots, m \mu - 1\}$, $i < m \mu$ belongs to $T$ iff
$i \bmod \mu \in S_T$. -/
theorem IsMuClosed.mem_iff_mod_mem_muCosetReps {μ m : ℕ} (hμ : 0 < μ) {T : Finset ℕ}
    (hT : IsMuClosed μ (m * μ) T) {i : ℕ} (hi : i < m * μ) :
    i ∈ T ↔ i % μ ∈ muCosetReps μ T := by
  rw [mem_muCosetReps_iff]
  have hmod_lt : i % μ < μ := Nat.mod_lt i hμ
  have hdiv_lt : i / μ < m := (Nat.div_lt_iff_lt_mul hμ).mpr hi
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by simp [hm0] at hi
  refine ⟨fun hiT ↦ ⟨?_, hmod_lt⟩, fun ⟨hrep, _⟩ ↦ ?_⟩
  · have hshift := hT.add_mul_mod_mem hiT (m - i / μ)
    have hdiv : i % μ + μ * (i / μ) = i := Nat.mod_add_div i μ
    have hsub : i / μ + (m - i / μ) = m := Nat.add_sub_of_le (le_of_lt hdiv_lt)
    have hsum : i + (m - i / μ) * μ = i % μ + m * μ := by
      calc
        i + (m - i / μ) * μ = (i % μ + μ * (i / μ)) + (m - i / μ) * μ := by rw [hdiv]
        _ = i % μ + (i / μ + (m - i / μ)) * μ := by ring
        _ = i % μ + m * μ := by rw [hsub]
    have hmod_lt_e : i % μ < m * μ := lt_of_lt_of_le hmod_lt (Nat.le_mul_of_pos_left μ hm_pos)
    rwa [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hmod_lt_e] at hshift
  · have hshift := hT.add_mul_mod_mem hrep (i / μ)
    have hsum : i % μ + (i / μ) * μ = i := by rw [mul_comm (i / μ) μ, Nat.mod_add_div]
    rwa [hsum, Nat.mod_eq_of_lt hi] at hshift

/-- Every $\mu$-closed subset $T \subseteq \{0, \ldots, m \mu - 1\}$ ($0 < \mu$) has cardinality
$|T| = m \cdot |S_T|$. -/
theorem card_eq_mul_card_muCosetReps {μ m : ℕ} (hμ : 0 < μ) {T : Finset ℕ}
    (hT : IsMuClosed μ (m * μ) T) : T.card = m * (muCosetReps μ T).card := by
  have hbij : (Finset.range m ×ˢ muCosetReps μ T).card = T.card := by
    refine Finset.card_bij (fun (kr : ℕ × ℕ) _ ↦ kr.2 + kr.1 * μ)
      (fun ⟨k, r⟩ hkr ↦ ?_) (fun ⟨k₁, r₁⟩ hkr₁ ⟨k₂, r₂⟩ hkr₂ heq ↦ ?_) (fun i hiT ↦ ?_)
    · rw [Finset.mem_product, Finset.mem_range, mem_muCosetReps_iff] at hkr
      have hlt : r + k * μ < m * μ := by
        calc
          r + k * μ < μ + k * μ := Nat.add_lt_add_right hkr.2.2 (k * μ)
          _ = (k + 1) * μ := by ring
          _ ≤ m * μ := Nat.mul_le_mul_right μ hkr.1
      have hmem := hT.add_mul_mod_mem hkr.2.1 k; rwa [Nat.mod_eq_of_lt hlt] at hmem
    · rw [Finset.mem_product, Finset.mem_range, mem_muCosetReps_iff] at hkr₁ hkr₂; dsimp at heq
      have hr : r₁ = r₂ := by
        have hmod := congrArg (· % μ) heq
        rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hkr₁.2.2, Nat.mod_eq_of_lt hkr₂.2.2] at hmod
      subst hr
      have hk : k₁ = k₂ := Nat.eq_of_mul_eq_mul_right hμ (Nat.add_left_cancel heq)
      subst hk; rfl
    · have hi_lt : i < m * μ := hT.1 i hiT
      have hrep := (hT.mem_iff_mod_mem_muCosetReps hμ hi_lt).mp hiT
      have hdiv : i / μ < m := (Nat.div_lt_iff_lt_mul hμ).mpr hi_lt
      refine ⟨(i / μ, i % μ), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hdiv, hrep⟩, ?_⟩
      dsimp; rw [mul_comm (i / μ) μ, Nat.mod_add_div]
  rw [← hbij, Finset.card_product, Finset.card_range]

/-- If $\theta : L \to+* L$ commutes with $\sigma$, has period $e$, and $g \in L[x; \sigma]$ has
coefficients fixed by $\theta^\mu$, then $T_\beta(g)$ is $\mu$-closed modulo $e$. -/
theorem isMuClosed_betaDefiningSet {μ e : ℕ} (θ : L →+* L)
    (hcomm : ∀ x : L, θ (σ x) = σ (θ x)) (he : ∀ x : L, (θ : L → L)^[e] x = x)
    (β : L) {g : SkewPoly σ}
    (hg : ∀ j : ℕ, coeff g j ≠ 0 → (θ : L → L)^[μ] (coeff g j) = coeff g j) :
    IsMuClosed μ e (betaDefiningSet σ θ β e g) := by
  refine ⟨fun i hi ↦ ((mem_betaDefiningSet_iff σ).mp hi).1, fun i hi ↦ ?_⟩
  obtain ⟨hi_lt, hev⟩ := (mem_betaDefiningSet_iff σ).mp hi
  have he_pos : 0 < e := by omega
  rw [mem_betaDefiningSet_iff, ← iterate_mod_eq_of_iterate_eq_self he,
    add_comm i μ, Function.iterate_add_apply]
  refine ⟨Nat.mod_lt _ he_pos, ?_⟩
  simpa using (skewEval_iterate_mu_eq_zero_iff σ (μ := μ) θ hcomm hg ((θ : L → L)^[i] β) 1).mpr hev

omit [Field L] in
/-- For any $\mu$-closed subset $T \subseteq \{0, \ldots, m \mu - 1\}$ ($0 < \mu$),
$\{\theta^j(\beta) : j \in T\} = \bigcup_{i \in S_T} T_\beta^{(i)}$. -/
theorem betaRootSet_eq_biUnion_muCosetOrbit {μ m : ℕ} (hμ : 0 < μ) (θ : L → L) (β : L)
    {T : Finset ℕ} (hT : IsMuClosed μ (m * μ) T) :
    betaRootSet θ β T = ⋃ i ∈ (muCosetReps μ T : Set ℕ), muCosetOrbit θ β μ m i := by
  ext x
  simp only [mem_betaRootSet_iff, Set.mem_iUnion, Finset.mem_coe, mem_muCosetReps_iff,
    muCosetOrbit, Set.mem_image]
  constructor
  · rintro ⟨j, hjT, rfl⟩
    have hj_lt : j < m * μ := hT.1 j hjT
    have hrep := (hT.mem_iff_mod_mem_muCosetReps hμ hj_lt).mp hjT
    rw [mem_muCosetReps_iff] at hrep
    refine ⟨j % μ, hrep, j / μ, Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hμ).mpr hj_lt), ?_⟩
    rw [mul_comm (j / μ) μ, Nat.mod_add_div]
  · rintro ⟨i, ⟨hiT, hiμ⟩, k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    have hlt : i + k * μ < m * μ := by
      calc
        i + k * μ < μ + k * μ := Nat.add_lt_add_right hiμ (k * μ)
        _ = (k + 1) * μ := by ring
        _ ≤ m * μ := Nat.mul_le_mul_right μ hk
    have hmem := hT.add_mul_mod_mem hiT k
    rw [Nat.mod_eq_of_lt hlt] at hmem; exact ⟨i + k * μ, hmem, rfl⟩

theorem rightDvd_muCosetMinPoly_of_isMuClosed {μ m : ℕ} (hμ : 0 < μ) (θ : L → L) (β : L)
    {T : Finset ℕ} (hT : IsMuClosed μ (m * μ) T) {i : ℕ} (hi : i ∈ muCosetReps μ T) :
    TauCeti.OreExtension.RightDvd (muCosetMinPoly σ θ β μ m i)
      (minimalPolySet σ (betaRootSet θ β T)) := by
  rw [muCosetMinPoly, rightDvd_minimalPolySet_iff σ (isSigmaAlgebraic_muCosetOrbit σ θ β μ m i)]
  intro x hx
  have hx_mem : x ∈ betaRootSet θ β T := by
    rw [betaRootSet_eq_biUnion_muCosetOrbit hμ θ β hT]; exact Set.mem_biUnion hi hx
  obtain ⟨_, hspan⟩ := minimalPolySet_monic_and_span σ (isSigmaAlgebraic_betaRootSet σ θ β T)
  have hm : minimalPolySet σ (betaRootSet θ β T) ∈ vanishingIdeal σ (betaRootSet θ β T) :=
    hspan ▸ Ideal.mem_span_singleton_self _
  exact (mem_vanishingIdeal_iff σ).mp hm x hx_mem

/-- If $T \subseteq \{0, \ldots, m \mu - 1\}$ is $\mu$-closed modulo $e = m \mu$
($\theta^e = \mathrm{id}$, $K = L^{\theta^\mu}$), then `minimalPolySet σ (betaRootSet θ β T)`
descends uniquely to a polynomial in $K[x; \sigma_K]$. -/
theorem existsUnique_descent_minimalPolySet_of_isMuClosed {K : Type*} [Field K] [Algebra k K]
    [Algebra K L] (σK : K →ₐ[k] K)
    (hσ_ext : ∀ x : K, σ (algebraMap K L x) = algebraMap K L (σK x))
    {μ m : ℕ} (θ : L →+* L) (hcomm : ∀ x : L, θ (σ x) = σ (θ x))
    (he : ∀ x : L, (θ : L → L)^[m * μ] x = x)
    (hfix : ∀ x : L, (θ : L → L)^[μ] x = x ↔ x ∈ Set.range (algebraMap K L))
    (β : L) {T : Finset ℕ} (hT : IsMuClosed μ (m * μ) T) :
    ∃! gK : SkewPoly σK, mapSkewPoly σK σ hσ_ext gK = minimalPolySet σ (betaRootSet θ β T) := by
  let τ : L →+* L := θ ^ μ
  have hτ_coe : (τ : L → L) = (θ : L → L)^[μ] := RingHom.coe_pow θ μ
  have hτ_comm : ∀ x : L, τ (σ x) = σ (τ x) := fun x ↦ by
    have h1 := Function.Commute.iterate_left hcomm μ x; rwa [← hτ_coe] at h1
  have hsurj_set : ∀ y ∈ betaRootSet θ β T, ∃ x ∈ betaRootSet θ β T, τ x = y := by
    rintro _ ⟨j, hj, rfl⟩
    rw [Finset.mem_coe] at hj
    have hj_lt : j < m * μ := hT.1 j hj
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by simp [hm0] at hj_lt
    let j' : ℕ := (j + (m - 1) * μ) % (m * μ)
    have hj' : j' ∈ T := hT.add_mul_mod_mem hj (m - 1)
    refine ⟨(θ : L → L)^[j'] β, ⟨j', Finset.mem_coe.mpr hj', rfl⟩, ?_⟩
    have hidx : ((j + (m - 1) * μ) % (m * μ) + μ) % (m * μ) = j := by
      have h1 : j + (m - 1) * μ + μ = j + m * μ := by zify [hm_pos]; ring
      rw [Nat.mod_add_mod, h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]
    rw [hτ_coe, ← Function.iterate_add_apply, add_comm μ j']
    dsimp [j']
    rw [iterate_mod_eq_of_iterate_eq_self he, hidx]
  refine existsUnique_mapSkewPoly_eq_of_coeff_mem_range σ σK hσ_ext fun j ↦ ?_
  rw [← hfix, ← congrFun hτ_coe]
  exact coeff_minimalPolySet_fixed σ τ hτ_comm (isSigmaAlgebraic_betaRootSet σ θ β T)
    hsurj_set j

/-- If $T \subseteq T_\beta(\widehat{f}_K)$ is $\mu$-closed modulo $e = m \mu$
($\theta^e = \mathrm{id}$, $K = L^{\theta^\mu}$), then `minimalPolySet σ (betaRootSet θ β T)`
descends uniquely to a monic polynomial $g_K \in K[x; \sigma_K]$ that right-divides $f_K$ in
$K[x; \sigma_K]$. -/
theorem existsUnique_descent_minimalPolySet_rightDvd_of_subset {K : Type*} [Field K] [Algebra k K]
    [Algebra K L] (σK : K →ₐ[k] K)
    (hσ_ext : ∀ x : K, σ (algebraMap K L x) = algebraMap K L (σK x))
    {μ m : ℕ} (θ : L →+* L) (hcomm : ∀ x : L, θ (σ x) = σ (θ x))
    (he : ∀ x : L, (θ : L → L)^[m * μ] x = x)
    (hfix : ∀ x : L, (θ : L → L)^[μ] x = x ↔ x ∈ Set.range (algebraMap K L))
    (β : L) (fK : SkewPoly σK) {T : Finset ℕ} (hT : IsMuClosed μ (m * μ) T)
    (hsub : T ⊆ betaDefiningSet σ θ β (m * μ) (mapSkewPoly σK σ hσ_ext fK)) :
    (∃! gK : SkewPoly σK, mapSkewPoly σK σ hσ_ext gK = minimalPolySet σ (betaRootSet θ β T)) ∧
    ∀ gK : SkewPoly σK, mapSkewPoly σK σ hσ_ext gK = minimalPolySet σ (betaRootSet θ β T) →
      gK.Monic ∧ TauCeti.OreExtension.RightDvd gK fK := by
  refine ⟨existsUnique_descent_minimalPolySet_of_isMuClosed σ σK hσ_ext θ hcomm he hfix β hT,
    fun gK hgK ↦ ?_⟩
  have hSalg : IsSigmaAlgebraic σ (betaRootSet θ β T) := isSigmaAlgebraic_betaRootSet σ θ β T
  have hgK_mon : gK.Monic :=
    (mapSkewPoly_monic_iff σK σ hσ_ext gK).mp (hgK.symm ▸ (minimalPolySet_monic_and_span σ hSalg).1)
  refine ⟨hgK_mon, (mapSkewPoly_rightDvd_iff σK σ hσ_ext gK fK).mp ?_⟩
  rw [hgK, rightDvd_minimalPolySet_iff σ hSalg]
  rintro _ ⟨j, hj, rfl⟩
  exact ((mem_betaDefiningSet_iff σ).mp (hsub (Finset.mem_coe.mp hj))).2

/-- For any $g_K \in K[x; \sigma_K]$ ($\theta^e = \mathrm{id}$, $e = m\mu$, $K = L^{\theta^\mu}$),
its $\beta$-defining set $T = T_\beta(\widehat{g}_K)$ is $\mu$-closed modulo $m\mu$, and
$\mathrm{lclm}\{x - \theta^i(\beta) : i \in T\}$ descends uniquely to a monic polynomial
$g_K' \in K[x; \sigma_K]$ that right-divides $g_K$ in $K[x; \sigma_K]$. -/
theorem existsUnique_descent_betaDefiningSet_and_rightDvd {K : Type*} [Field K] [Algebra k K]
    [Algebra K L] (σK : K →ₐ[k] K)
    (hσ_ext : ∀ x : K, σ (algebraMap K L x) = algebraMap K L (σK x))
    {μ m : ℕ} (θ : L →+* L) (hcomm : ∀ x : L, θ (σ x) = σ (θ x))
    (he : ∀ x : L, (θ : L → L)^[m * μ] x = x)
    (hfix : ∀ x : L, (θ : L → L)^[μ] x = x ↔ x ∈ Set.range (algebraMap K L))
    (β : L) (gK : SkewPoly σK) :
    let T := betaDefiningSet σ θ β (m * μ) (mapSkewPoly σK σ hσ_ext gK)
    IsMuClosed μ (m * μ) T ∧
    (∃! gK' : SkewPoly σK, mapSkewPoly σK σ hσ_ext gK' = minimalPolySet σ (betaRootSet θ β T)) ∧
    ∀ gK' : SkewPoly σK, mapSkewPoly σK σ hσ_ext gK' = minimalPolySet σ (betaRootSet θ β T) →
      gK'.Monic ∧ TauCeti.OreExtension.RightDvd gK' gK := by
  intro T
  have hT : IsMuClosed μ (m * μ) T :=
    isMuClosed_betaDefiningSet σ θ hcomm he β fun j _ ↦ by
      rw [coeff_mapSkewPoly]; exact (hfix _).mpr ⟨coeff gK j, rfl⟩
  exact ⟨hT, existsUnique_descent_minimalPolySet_rightDvd_of_subset σ σK hσ_ext θ hcomm he hfix β
    gK hT Finset.Subset.rfl⟩

/-- Under a normal-basis orbit $\{\alpha, \sigma(\alpha), \ldots, \sigma^{m\mu - 1}(\alpha)\}$ over
$F = L^\sigma$ ($\mu > 0$, $\alpha \ne 0$), any descent $g_K \in K[x; \sigma_K]$ of
`minimalPolySet σ (betaRootSet σ (σ α * α⁻¹) T)` for a $\mu$-closed set $T$ modulo $m\mu$ is monic
of degree $m \cdot |S_T|$ and has $\beta$-defining set equal to $T$. -/
theorem descent_minimalPolySet_natDegree_and_betaDefiningSet {K : Type*} [Field K] [Algebra k K]
    [Algebra K L] (σK : K →ₐ[k] K)
    (hσ_ext : ∀ x : K, σ (algebraMap K L x) = algebraMap K L (σK x))
    {μ m : ℕ} (hμ : 0 < μ)
    (hfixF : ∀ x : L, σ x = x ↔ x ∈ Set.range (algebraMap F L))
    {α : L} (hα_ne : α ≠ 0)
    (hα_ind : LinearIndependent F (fun u : Fin (m * μ) ↦ (σ : L → L)^[(u : ℕ)] α))
    {T : Finset ℕ} (hT : IsMuClosed μ (m * μ) T)
    {gK : SkewPoly σK}
    (hgK : mapSkewPoly σK σ hσ_ext gK = minimalPolySet σ (betaRootSet σ (σ α * α⁻¹) T)) :
    gK.Monic ∧ gK.natDegree = m * (muCosetReps μ T).card ∧
      betaDefiningSet σ σ (σ α * α⁻¹) (m * μ) (mapSkewPoly σK σ hσ_ext gK) = T := by
  let β : L := σ α * α⁻¹
  have hgK_mon : gK.Monic :=
    (mapSkewPoly_monic_iff σK σ hσ_ext gK).mp
      (hgK.symm ▸ (minimalPolySet_monic_and_span σ (isSigmaAlgebraic_betaRootSet σ σ β T)).1)
  have hgK_deg : gK.natDegree = m * (muCosetReps μ T).card := by
    rw [← natDegree_mapSkewPoly σK σ hσ_ext gK, hgK,
      natDegree_minimalPolySet_betaRootSet_eq_card σ hfixF hα_ne hα_ind hT.1,
      card_eq_mul_card_muCosetReps hμ hT]
  have hdef : betaDefiningSet σ σ β (m * μ) (mapSkewPoly σK σ hσ_ext gK) = T := by
    rw [hgK, betaDefiningSet_minimalPolySet_betaRootSet σ hfixF hα_ne hα_ind hT.1]
  exact ⟨hgK_mon, hgK_deg, hdef⟩

end MuClosedAndMinPoly

end Papers.arxiv_2507_17571
