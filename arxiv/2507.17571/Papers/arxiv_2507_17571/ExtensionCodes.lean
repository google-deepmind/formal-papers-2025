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

public import Papers.arxiv_2507_17571.SkewRootsMatrix

import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Normal-Basis Decompositions, Extension-Code Lifts, and Hartmann–Tzeng Wronskians

This module establishes normal-basis root decompositions of $x^n - 1$ and
$x^n - N_n^\sigma(\gamma)$, functorial skew-polynomial lifts and right-divisibility reflection
across field extensions, extension-code Hamming and rank distance inequalities, and the general
Hartmann–Tzeng Wronskian vanishing theorem from Section 3 of Hassan Ou-azzou, Anna-Lena Horlemann,
and Nuh Aydin, *Bounds and Equivalence of Skew Polycyclic Codes over Finite Fields*
(`arXiv:2507.17571v2`).

## Main declarations

1. **Normal-basis decompositions of $x^n - 1$ and $x^n - N_n^\sigma(\gamma)$**:
   - `minimalPolySet_scaled_betaRootSet_eq_X_pow_sub_C`, `isPIndependent_scaled_betaRootSet`,
     `minimalPolySet_betaRootSet_range_eq_X_pow_sub_one`, `isPIndependent_betaRootSet_range`,
     `natDegree_minimalPolySet_betaRootSet_eq_card`, and
     `betaDefiningSet_minimalPolySet_betaRootSet`.
2. **Base-to-extension skew polynomial and code lifts**:
   - `mapSkewPoly`, `coeff_mapSkewPoly`, `mapSkewPoly_injective`, `natDegree_mapSkewPoly`,
     `mapSkewPoly_monic_iff`, `mapSkewPoly_rightDvd_iff`, `hammingWeight_comp_algebraMap`,
     `rankWeight_comp_algebraMap`, `minHammingDist_extensionCode_le`, and
     `minRankDist_extensionCode_le`.
3. **General Hartmann–Tzeng Wronskian vanishing theorem ($\gcd(e, c) < \delta$)**:
   - `hartmannTzeng_wronskian_eq_zero` via modular inversion of $b \bmod e$ and the semilinear
     stabilization chain $U_0 \le U_1 \le \cdots \le U_s$.

## Source correspondence

- Section 3.0 normal-basis decomposition of $x^e - 1$ (`Version_2.tex:863-867`):
  `minimalPolySet_betaRootSet_range_eq_X_pow_sub_one`, `isPIndependent_betaRootSet_range`,
  `natDegree_minimalPolySet_betaRootSet_eq_card`, `betaDefiningSet_minimalPolySet_betaRootSet`.
- Remark 3.1 (`\label{RmqConsta}`, `Version_2.tex:871-880`):
  `minimalPolySet_scaled_betaRootSet_eq_X_pow_sub_C`, `isPIndependent_scaled_betaRootSet`.
- Definition 3.2 & Theorems 3.4 & 3.6 extension-code lifts (`Version_2.tex:884, 920, 980`):
  `mapSkewPoly`, `coeff_mapSkewPoly`, `mapSkewPoly_injective`, `natDegree_mapSkewPoly`,
  `mapSkewPoly_monic_iff`, `mapSkewPoly_rightDvd`, `mapSkewPoly_rightDvd_iff`,
  `hammingWeight_comp_algebraMap`, `rankWeight_comp_algebraMap`,
  `minHammingDist_extensionCode_le`, `minRankDist_extensionCode_le`.
- Corollaries 3.5(2) & 3.8(2) Hartmann–Tzeng kernel theorem (`\label{CorBch}`,
  `Version_2.tex:962-966, 1038-1041`): `hartmannTzeng_wronskian_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Matrix
open TauCeti.OreExtension

namespace Papers.arxiv_2507_17571

/-! ### §3.1 Normal-basis root decompositions of $x^n - 1$ and $x^n - a$ (Remark 3.1) -/

section NormalBasisDecompositions

variable {k F L : Type*} [CommSemiring k] [Field F] [Field L] [Algebra k L] [Algebra F L]
  (σ : L →ₐ[k] L)

private theorem artin_wronskian_no_small_poly {n : ℕ}
    (hfix : ∀ x : L, σ x = x ↔ x ∈ Set.range (algebraMap F L))
    {α : L} (hα_ne : α ≠ 0)
    (hα_ind : LinearIndependent F (fun u : Fin n ↦ (σ : L → L)^[(u : ℕ)] α))
    {γ : L} (hγ_ne : γ ≠ 0) {Q : SkewPoly σ} (hQ_ne : Q ≠ 0)
    (hvan : ∀ i : ℕ, i < n → skewEval (γ * (σ : L → L)^[i] (σ α * α⁻¹)) Q = 0) :
    n ≤ Q.natDegree := by
  by_contra hlt; push Not at hlt
  let c : Fin n → L := skewPolyToVec σ n Q
  have hQ_eq : vecToSkewPoly σ c = Q := eq_vecToSkewPoly_of_natDegree_lt σ hlt
  let d : Fin n → L := fun u ↦ c u * normPower σ 0 γ (u : ℕ)
  have hσ_pow : ∀ (m : ℕ) (y : L), (σ.toRingHom ^ m) y = (σ : L → L)^[m] y := fun m y ↦
    congrFun (RingHom.coe_pow σ.toRingHom m) y
  have hd0 : d = 0 := by
    refine artin_wronskian_eq_zero σ.toRingHom hfix hα_ind fun i hi ↦ ?_
    have hαi_ne : (σ : L → L)^[i] α ≠ 0 := by
      rw [← hσ_pow i α]
      exact (map_ne_zero_iff (σ.toRingHom ^ i) (RingHom.injective _)).mpr hα_ne
    have hev := hvan i hi
    rw [← hQ_eq, skewEval_vecToSkewPoly] at hev
    have hsum : (∑ u : Fin n, c u * normPower σ 0 (γ * (σ : L → L)^[i] (σ α * α⁻¹)) (u : ℕ)) =
        (∑ u : Fin n, d u * (σ : L → L)^[i] ((σ : L → L)^[(u : ℕ)] α)) *
          ((σ : L → L)^[i] α)⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [normPower_mul, normPower_iterate_map, normPower_sigma_mul_inv σ hα_ne,
        ← hσ_pow i (_ * _), map_mul, map_inv₀, hσ_pow i, hσ_pow i,
        ← Function.iterate_add_apply, add_comm i (u : ℕ), Function.iterate_add_apply]
      dsimp [d]; ring
    rw [hsum, mul_eq_zero, inv_eq_zero] at hev
    exact hev.resolve_right hαi_ne
  have hc0 : c = 0 := funext fun u ↦
    (mul_eq_zero.mp (congrFun hd0 u)).resolve_right (normPower_ne_zero σ hγ_ne (u : ℕ))
  exact hQ_ne (by rw [← hQ_eq, hc0, vecToSkewPoly_zero])

/-- If $n > 0$, $\alpha \in L^\times$ has $\{\alpha, \sigma(\alpha), \ldots, \sigma^{n-1}(\alpha)\}$
linearly independent over $F = L^\sigma$ with $\sigma^n(\alpha) = \alpha$, and
$\gamma \in L^\times$, then the minimal polynomial of $\{\gamma \sigma^i(\beta) : 0 \le i < n\}$
($\beta = \sigma(\alpha) \alpha^{-1}$) is $x^n - N_n^\sigma(\gamma)$. -/
theorem minimalPolySet_scaled_betaRootSet_eq_X_pow_sub_C {n : ℕ} [NeZero n]
    (hfix : ∀ x : L, σ x = x ↔ x ∈ Set.range (algebraMap F L))
    {α : L} (hα_ne : α ≠ 0)
    (hα_ind : LinearIndependent F (fun u : Fin n ↦ (σ : L → L)^[(u : ℕ)] α))
    (hσn : (σ : L → L)^[n] α = α) {γ : L} (hγ_ne : γ ≠ 0) :
    minimalPolySet σ ((fun x ↦ γ * x) '' betaRootSet σ (σ α * α⁻¹) (Finset.range n)) =
      X ^ n - C (normPower σ 0 γ n) := by
  classical
  let β : L := σ α * α⁻¹
  let S : Set L := (fun x ↦ γ * x) '' betaRootSet σ β (Finset.range n)
  let F_S : Finset L := (Finset.range n).image fun i ↦ γ * (σ : L → L)^[i] β
  have hS_coe : S = (F_S : Set L) := by
    ext x
    simp only [S, F_S, Set.mem_image, mem_betaRootSet_iff, Finset.mem_coe, Finset.mem_image,
      Finset.mem_range]
    exact ⟨fun ⟨y, ⟨i, hi, hy⟩, hyx⟩ ↦ ⟨i, hi, hy ▸ hyx⟩, fun ⟨i, hi, hix⟩ ↦ ⟨_, ⟨i, hi, rfl⟩, hix⟩⟩
  have hS_alg : IsSigmaAlgebraic σ S := by
    rw [hS_coe]; exact isSigmaAlgebraic_coe_finset σ F_S
  obtain ⟨hm_mon, _⟩ := minimalPolySet_monic_and_span σ hS_alg
  let g : SkewPoly σ := modulusPoly σ (constacyclicVec n (normPower σ 0 γ n))
  have hg_eq : g = X ^ n - C (normPower σ 0 γ n) := by
    dsimp [g]; rw [modulusPoly_constacyclicVec, constacyclicModulus_def]
  have hg_mon : g.Monic := monic_modulusPoly σ _
  have hg_deg : g.natDegree = n := natDegree_modulusPoly σ _
  have hvan_g : ∀ x ∈ S, skewEval x g = 0 := by
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    rw [hg_eq, map_sub, skewEval_X_pow, skewEval_C, normPower_mul, normPower_iterate_map,
      normPower_sigma_mul_inv σ hα_ne n, hσn, mul_inv_cancel₀ hα_ne, iterate_map_one, mul_one,
      sub_self]
  have hdvd : TauCeti.OreExtension.RightDvd (minimalPolySet σ S) g :=
    (rightDvd_minimalPolySet_iff σ hS_alg g).mpr hvan_g
  obtain ⟨q, hq⟩ := hdvd
  have hm_ge : n ≤ (minimalPolySet σ S).natDegree := by
    refine artin_wronskian_no_small_poly σ hfix hα_ne hα_ind hγ_ne hm_mon.ne_zero fun i hi ↦ ?_
    obtain ⟨_, hspan⟩ := minimalPolySet_monic_and_span σ hS_alg
    have hm_mem : minimalPolySet σ S ∈ vanishingIdeal σ S :=
      hspan ▸ Ideal.mem_span_singleton_self _
    exact (mem_vanishingIdeal_iff σ).mp hm_mem _
      ⟨(σ : L → L)^[i] β, ⟨i, Finset.mem_coe.mpr (Finset.mem_range.mpr hi), rfl⟩, rfl⟩
  have hq_ne : q ≠ 0 := left_ne_zero_of_mul (hq ▸ hg_mon.ne_zero)
  have hq_deg : q.natDegree = 0 := by
    have hm_deg := hm_mon.natDegree_mul hq_ne
    rw [← hq, hg_deg] at hm_deg; omega
  have hq_lc : coeff q 0 = 1 := by
    have hlc := hm_mon.leadingCoeff_mul q
    rw [← hq, monic_iff.mp hg_mon, eq_C_coeff_zero_of_natDegree_eq_zero hq_deg, leadingCoeff_C]
      at hlc
    exact hlc.symm
  have hq1 : q = 1 := by
    rw [eq_C_coeff_zero_of_natDegree_eq_zero hq_deg, hq_lc, C_one]
  change minimalPolySet σ S = _
  rw [← hg_eq, hq, hq1, one_mul]

/-- The scaled root set $\{\gamma \sigma^i(\beta) : 0 \le i < n\}$ is $P$-independent of rank
and cardinality $n$. -/
theorem isPIndependent_scaled_betaRootSet {n : ℕ}
    (hfix : ∀ x : L, σ x = x ↔ x ∈ Set.range (algebraMap F L))
    {α : L} (hα_ne : α ≠ 0)
    (hα_ind : LinearIndependent F (fun u : Fin n ↦ (σ : L → L)^[(u : ℕ)] α))
    {γ : L} (hγ_ne : γ ≠ 0) :
    IsPIndependent σ ((fun x ↦ γ * x) '' betaRootSet σ (σ α * α⁻¹) (Finset.range n)) := by
  classical
  let β : L := σ α * α⁻¹
  let S : Set L := (fun x ↦ γ * x) '' betaRootSet σ β (Finset.range n)
  let F_S : Finset L := (Finset.range n).image fun i ↦ γ * (σ : L → L)^[i] β
  have hS_coe : S = (F_S : Set L) := by
    ext x
    simp only [S, F_S, Set.mem_image, mem_betaRootSet_iff, Finset.mem_coe, Finset.mem_image,
      Finset.mem_range]
    exact ⟨fun ⟨y, ⟨i, hi, hy⟩, hyx⟩ ↦ ⟨i, hi, hy ▸ hyx⟩, fun ⟨i, hi, hix⟩ ↦ ⟨_, ⟨i, hi, rfl⟩, hix⟩⟩
  have hS_alg : IsSigmaAlgebraic σ S := by
    rw [hS_coe]; exact isSigmaAlgebraic_coe_finset σ F_S
  refine ⟨hS_alg, fun b hb hdep ↦ ?_⟩
  have hbF : b ∈ F_S := by rwa [← Finset.mem_coe, ← hS_coe]
  have hdiff_coe : ((F_S.erase b : Finset L) : Set L) = S \ {b} := by
    rw [Finset.coe_erase, hS_coe]
  have hSalg' : IsSigmaAlgebraic σ (S \ {b}) := by
    rw [← hdiff_coe]; exact isSigmaAlgebraic_coe_finset σ _
  let Q := minimalPolySet σ (S \ {b})
  obtain ⟨hQ_mon, hQ_span⟩ := minimalPolySet_monic_and_span σ hSalg'
  have hQ_mem : Q ∈ vanishingIdeal σ (S \ {b}) := hQ_span ▸ Ideal.mem_span_singleton_self Q
  have hQ_van : ∀ i : ℕ, i < n → skewEval (γ * (σ : L → L)^[i] β) Q = 0 := fun i hi ↦ by
    have hmem : γ * (σ : L → L)^[i] β ∈ S :=
      ⟨(σ : L → L)^[i] β, ⟨i, Finset.mem_coe.mpr (Finset.mem_range.mpr hi), rfl⟩, rfl⟩
    by_cases hxb : γ * (σ : L → L)^[i] β = b
    · rw [hxb]; exact hdep Q hQ_mem
    · exact (mem_vanishingIdeal_iff σ).mp hQ_mem _ ⟨hmem, hxb⟩
  have hQ_ge : n ≤ Q.natDegree :=
    artin_wronskian_no_small_poly σ hfix hα_ne hα_ind hγ_ne hQ_mon.ne_zero hQ_van
  have hQ_le : Q.natDegree ≤ (F_S.erase b).card := by
    dsimp [Q]; rw [← hdiff_coe]; exact natDegree_minimalPolySet_coe_finset_le σ _
  have hcard_le : F_S.card ≤ n := Finset.card_image_le.trans (by simp)
  have herase : (F_S.erase b).card < n := lt_of_lt_of_le (Finset.card_erase_lt_of_mem hbF) hcard_le
  omega

/-- For $\alpha \in L^\times$ with $\{\alpha, \sigma(\alpha), \ldots, \sigma^{n-1}(\alpha)\}$
linearly independent over $F = L^\sigma$ and $\sigma^n(\alpha) = \alpha$ ($n > 0$), the minimal
polynomial of $\{\sigma^i(\beta) : 0 \le i < n\}$ ($\beta = \sigma(\alpha) \alpha^{-1}$) is
$x^n - 1$. -/
theorem minimalPolySet_betaRootSet_range_eq_X_pow_sub_one {n : ℕ} [NeZero n]
    (hfix : ∀ x : L, σ x = x ↔ x ∈ Set.range (algebraMap F L))
    {α : L} (hα_ne : α ≠ 0)
    (hα_ind : LinearIndependent F (fun u : Fin n ↦ (σ : L → L)^[(u : ℕ)] α))
    (hσn : (σ : L → L)^[n] α = α) :
    minimalPolySet σ (betaRootSet σ (σ α * α⁻¹) (Finset.range n)) = X ^ n - 1 := by
  have h := minimalPolySet_scaled_betaRootSet_eq_X_pow_sub_C σ hfix hα_ne hα_ind hσn
    (γ := (1 : L)) one_ne_zero
  simpa [normPower_one_arg, C_one] using h

/-- For $\alpha \in L^\times$ with $\{\alpha, \sigma(\alpha), \ldots, \sigma^{n-1}(\alpha)\}$
linearly independent over $F = L^\sigma$, the root set $\{\sigma^i(\beta) : 0 \le i < n\}$
($\beta = \sigma(\alpha) \alpha^{-1}$) is $P$-independent. -/
theorem isPIndependent_betaRootSet_range {n : ℕ}
    (hfix : ∀ x : L, σ x = x ↔ x ∈ Set.range (algebraMap F L))
    {α : L} (hα_ne : α ≠ 0)
    (hα_ind : LinearIndependent F (fun u : Fin n ↦ (σ : L → L)^[(u : ℕ)] α)) :
    IsPIndependent σ (betaRootSet σ (σ α * α⁻¹) (Finset.range n)) := by
  have h := isPIndependent_scaled_betaRootSet σ hfix hα_ne hα_ind (γ := (1 : L)) one_ne_zero
  simpa using h

/-- For any finite index set $T \subseteq \mathbb{N}$ and $\beta \in L$, the minimal polynomial of
`betaRootSet θ β T` has degree at most $|T|$. -/
theorem natDegree_minimalPolySet_betaRootSet_le_card (θ : L → L) (β : L) (T : Finset ℕ) :
    (minimalPolySet σ (betaRootSet θ β T)).natDegree ≤ T.card := by
  classical
  have hcoe : betaRootSet θ β T = ((T.image fun i : ℕ ↦ θ^[i] β) : Set L) := by
    ext x; simp [mem_betaRootSet_iff]
  rw [hcoe]
  exact (natDegree_minimalPolySet_coe_finset_le σ _).trans Finset.card_image_le

/-- Under $F$-linear independence of $\{\alpha, \sigma(\alpha), \ldots, \sigma^{n-1}(\alpha)\}$
($F = L^\sigma$, $\alpha \ne 0$), every subset $T \subseteq \{0, \ldots, n - 1\}$ satisfies
$\deg(m_{\{\sigma^i(\beta) : i \in T\}}) = |T|$ ($\beta = \sigma(\alpha)\alpha^{-1}$). -/
theorem natDegree_minimalPolySet_betaRootSet_eq_card {n : ℕ}
    (hfix : ∀ x : L, σ x = x ↔ x ∈ Set.range (algebraMap F L))
    {α : L} (hα_ne : α ≠ 0)
    (hα_ind : LinearIndependent F (fun u : Fin n ↦ (σ : L → L)^[(u : ℕ)] α))
    {T : Finset ℕ} (hT : ∀ j ∈ T, j < n) :
    (minimalPolySet σ (betaRootSet σ (σ α * α⁻¹) T)).natDegree = T.card := by
  classical
  let β : L := σ α * α⁻¹
  have hsub : T ⊆ Finset.range n := fun j hj ↦ Finset.mem_range.mpr (hT j hj)
  let Tc : Finset ℕ := Finset.range n \ T
  let mT := minimalPolySet σ (betaRootSet σ β T)
  let mTc := minimalPolySet σ (betaRootSet σ β Tc)
  obtain ⟨hmT_mon, hmT_span⟩ :=
    minimalPolySet_monic_and_span σ (isSigmaAlgebraic_betaRootSet σ σ β T)
  obtain ⟨hmTc_mon, hmTc_span⟩ :=
    minimalPolySet_monic_and_span σ (isSigmaAlgebraic_betaRootSet σ σ β Tc)
  change mT.Monic at hmT_mon
  change mTc.Monic at hmTc_mon
  have hmT_mem : mT ∈ vanishingIdeal σ (betaRootSet σ β T) :=
    hmT_span ▸ Ideal.mem_span_singleton_self mT
  have hmTc_mem : mTc ∈ vanishingIdeal σ (betaRootSet σ β Tc) :=
    hmTc_span ▸ Ideal.mem_span_singleton_self mTc
  have hQ_mon : (lclm mT mTc).Monic :=
    monic_lclm (σ := σ) (δ := 0) hmT_mon.ne_zero hmTc_mon.ne_zero
  have hQ_van : ∀ i : ℕ, i < n → skewEval ((1 : L) * (σ : L → L)^[i] β) (lclm mT mTc) = 0 :=
    fun i hi ↦ by
      rw [one_mul]
      by_cases hiT : i ∈ T
      · have hev : skewEval ((σ : L → L)^[i] β) mT = 0 :=
          (mem_vanishingIdeal_iff σ).mp hmT_mem _ ⟨i, Finset.mem_coe.mpr hiT, rfl⟩
        exact rightDvd_X_sub_C_iff.mp ((rightDvd_X_sub_C_iff.mpr hev).trans
          (isLclm_lclm mT mTc).rightDvd_left)
      · have hiTc : i ∈ Tc := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hi, hiT⟩
        have hev : skewEval ((σ : L → L)^[i] β) mTc = 0 :=
          (mem_vanishingIdeal_iff σ).mp hmTc_mem _ ⟨i, Finset.mem_coe.mpr hiTc, rfl⟩
        exact rightDvd_X_sub_C_iff.mp ((rightDvd_X_sub_C_iff.mpr hev).trans
          (isLclm_lclm mT mTc).rightDvd_right)
  have hQ_ge : n ≤ (lclm mT mTc).natDegree :=
    artin_wronskian_no_small_poly σ hfix hα_ne hα_ind one_ne_zero hQ_mon.ne_zero hQ_van
  have hjac := natDegree_add_natDegree_eq_lclm_add_rgcd (σ := σ) (δ := 0)
    hmT_mon.ne_zero hmTc_mon.ne_zero (isRightGcd_rgcd mT mTc) (isLclm_lclm mT mTc)
  have hle_T : natDegree mT ≤ T.card := natDegree_minimalPolySet_betaRootSet_le_card σ σ β T
  have hle_Tc : natDegree mTc ≤ Tc.card := natDegree_minimalPolySet_betaRootSet_le_card σ σ β Tc
  have hcards : Tc.card + T.card = n :=
    (Finset.card_sdiff_add_card_eq_card hsub).trans (Finset.card_range n)
  change natDegree mT = T.card
  omega

/-- Under $F$-linear independence of $\{\alpha, \sigma(\alpha), \ldots, \sigma^{n-1}(\alpha)\}$
($F = L^\sigma$, $\alpha \ne 0$), the $\beta$-defining set of
`minimalPolySet σ (betaRootSet σ (σ α * α⁻¹) T)` in $\{0, \ldots, n - 1\}$ equals $T$. -/
theorem betaDefiningSet_minimalPolySet_betaRootSet {n : ℕ}
    (hfix : ∀ x : L, σ x = x ↔ x ∈ Set.range (algebraMap F L))
    {α : L} (hα_ne : α ≠ 0)
    (hα_ind : LinearIndependent F (fun u : Fin n ↦ (σ : L → L)^[(u : ℕ)] α))
    {T : Finset ℕ} (hT : ∀ j ∈ T, j < n) :
    betaDefiningSet σ σ (σ α * α⁻¹) n (minimalPolySet σ (betaRootSet σ (σ α * α⁻¹) T)) = T := by
  classical
  let β : L := σ α * α⁻¹
  let mT := minimalPolySet σ (betaRootSet σ β T)
  obtain ⟨hmT_mon, hmT_span⟩ :=
    minimalPolySet_monic_and_span σ (isSigmaAlgebraic_betaRootSet σ σ β T)
  have hmT_mem : mT ∈ vanishingIdeal σ (betaRootSet σ β T) :=
    hmT_span ▸ Ideal.mem_span_singleton_self mT
  refine le_antisymm (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · rw [mem_betaDefiningSet_iff] at hj
    by_contra hjT
    let T' : Finset ℕ := insert j T
    have hT' : ∀ i ∈ T', i < n := fun i hi ↦ by
      rcases Finset.mem_insert.mp hi with rfl | hiT
      · exact hj.1
      · exact hT i hiT
    have hvan : ∀ x ∈ betaRootSet σ β T', skewEval x mT = 0 := by
      rintro _ ⟨i, hi, rfl⟩
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hi) with rfl | hiT
      · exact hj.2
      · exact (mem_vanishingIdeal_iff σ).mp hmT_mem _ ⟨i, Finset.mem_coe.mpr hiT, rfl⟩
    have hdvd : TauCeti.OreExtension.RightDvd (minimalPolySet σ (betaRootSet σ β T')) mT :=
      (rightDvd_minimalPolySet_iff σ (isSigmaAlgebraic_betaRootSet σ σ β T') mT).mpr hvan
    have hle := hdvd.natDegree_le hmT_mon.ne_zero
    rw [natDegree_minimalPolySet_betaRootSet_eq_card σ hfix hα_ne hα_ind hT',
      show mT.natDegree = T.card from
        natDegree_minimalPolySet_betaRootSet_eq_card σ hfix hα_ne hα_ind hT,
      Finset.card_insert_of_notMem hjT] at hle
    omega
  · rw [mem_betaDefiningSet_iff]
    exact ⟨hT j hj, (mem_vanishingIdeal_iff σ).mp hmT_mem _ ⟨j, Finset.mem_coe.mpr hj, rfl⟩⟩

end NormalBasisDecompositions

/-! ### §3.3 Base-to-extension code lifts ($\widehat{C}$ vs. $C$, Theorems 3.4 & 3.6) -/

section WeightLifts

variable {F K L : Type*} [Field F] [Field K] [Field L] [Algebra K L]

/-- Embedding coordinates along `algebraMap K L` preserves Hamming weight. -/
theorem hammingWeight_comp_algebraMap [DecidableEq K] [DecidableEq L] {n : ℕ} (c : Fin n → K) :
    hammingWeight (fun i ↦ algebraMap K L (c i)) = hammingWeight c := by
  simp only [hammingWeight_eq_hammingNorm, hammingNorm]
  congr 1; ext i; simp

/-- Embedding coordinates along `algebraMap K L` in a scalar tower $F \to K \to L$ preserves rank
weight over $F$. -/
theorem rankWeight_comp_algebraMap [Algebra F K] [Algebra F L] [IsScalarTower F K L]
    {n : ℕ} (c : Fin n → K) :
    rankWeight F (fun i ↦ algebraMap K L (c i)) = rankWeight F c := by
  let fKL : K →ₗ[F] L := (IsScalarTower.toAlgHom F K L).toLinearMap
  have hmap : (coordSpan F c).map fKL = coordSpan F (fun i ↦ algebraMap K L (c i)) := by
    rw [coordSpan_def, coordSpan_def, Submodule.map_span]
    congr 1; ext y; simp [fKL]
  rw [rankWeight_def, rankWeight_def, ← hmap]
  exact ((coordSpan F c).equivMapOfInjective fKL (algebraMap K L).injective).finrank_eq.symm

end WeightLifts

section ExtensionCodeLift

variable {k F K L : Type*} [CommSemiring k] [Field F] [Field K] [Field L]
  [Algebra k K] [Algebra k L] [Algebra K L]
  (σK : K →ₐ[k] K) (θ : L →ₐ[k] L)

/-- Ring homomorphism $K[x; \sigma_K] \to+* L[x; \theta]$ induced via `mapRingHom` by an extension
$\theta$ of $\sigma_K$ satisfying $\theta(\iota(x)) = \iota(\sigma_K(x))$. -/
def mapSkewPoly (hθ_ext : ∀ x : K, θ (algebraMap K L x) = algebraMap K L (σK x)) :
    SkewPoly σK →+* SkewPoly θ :=
  TauCeti.OreExtension.mapRingHom (algebraMap K L) (fun x ↦ (hθ_ext x).symm)
    (fun _ ↦ map_zero (algebraMap K L))

@[simp, grind =]
theorem mapSkewPoly_C (hθ_ext : ∀ x : K, θ (algebraMap K L x) = algebraMap K L (σK x)) (c : K) :
    mapSkewPoly σK θ hθ_ext (C c) = C (algebraMap K L c) :=
  TauCeti.OreExtension.mapRingHom_C _ _ _ c

@[simp, grind =]
theorem mapSkewPoly_X (hθ_ext : ∀ x : K, θ (algebraMap K L x) = algebraMap K L (σK x)) :
    mapSkewPoly σK θ hθ_ext X = X :=
  TauCeti.OreExtension.mapRingHom_X _ _ _

@[simp, grind =]
theorem mapSkewPoly_monomial (hθ_ext : ∀ x : K, θ (algebraMap K L x) = algebraMap K L (σK x))
    (i : ℕ) (c : K) :
    mapSkewPoly σK θ hθ_ext (monomial i c) = monomial i (algebraMap K L c) :=
  TauCeti.OreExtension.mapRingHom_monomial _ _ _ i c

@[simp, grind =]
theorem coeff_mapSkewPoly (hθ_ext : ∀ x : K, θ (algebraMap K L x) = algebraMap K L (σK x))
    (p : SkewPoly σK) (j : ℕ) :
    coeff (mapSkewPoly σK θ hθ_ext p) j = algebraMap K L (coeff p j) :=
  TauCeti.OreExtension.coeff_mapRingHom _ _ _ p j

/-- `mapSkewPoly σK θ hθ_ext` is injective because `algebraMap K L` is injective between fields. -/
theorem mapSkewPoly_injective (hθ_ext : ∀ x : K, θ (algebraMap K L x) = algebraMap K L (σK x)) :
    Function.Injective (mapSkewPoly σK θ hθ_ext) := fun p q hpq ↦ by
  ext j
  apply (algebraMap K L).injective
  simpa only [coeff_mapSkewPoly] using congrArg (fun r ↦ coeff r j) hpq

@[simp, grind =]
theorem natDegree_mapSkewPoly (hθ_ext : ∀ x : K, θ (algebraMap K L x) = algebraMap K L (σK x))
    (p : SkewPoly σK) :
    (mapSkewPoly σK θ hθ_ext p).natDegree = p.natDegree := by
  by_cases hp0 : p = 0
  · simp [hp0]
  · refine le_antisymm ?_ ?_
    · refine natDegree_le_iff.mpr fun m hm ↦ ?_
      rw [coeff_mapSkewPoly, coeff_eq_zero_of_natDegree_lt hm, map_zero]
    · refine le_natDegree_of_ne_zero ?_
      rw [coeff_mapSkewPoly, ← leadingCoeff_def]
      exact (map_ne_zero_iff (algebraMap K L) (algebraMap K L).injective).mpr
        (leadingCoeff_eq_zero.not.mpr hp0)

@[simp, grind =]
theorem leadingCoeff_mapSkewPoly (hθ_ext : ∀ x : K, θ (algebraMap K L x) = algebraMap K L (σK x))
    (p : SkewPoly σK) :
    (mapSkewPoly σK θ hθ_ext p).leadingCoeff = algebraMap K L p.leadingCoeff := by
  rw [leadingCoeff_def, leadingCoeff_def, natDegree_mapSkewPoly, coeff_mapSkewPoly]

@[grind =]
theorem mapSkewPoly_monic_iff (hθ_ext : ∀ x : K, θ (algebraMap K L x) = algebraMap K L (σK x))
    (p : SkewPoly σK) :
    (mapSkewPoly σK θ hθ_ext p).Monic ↔ p.Monic := by
  rw [monic_iff, monic_iff, leadingCoeff_mapSkewPoly, ← map_one (algebraMap K L)]
  exact (algebraMap K L).injective.eq_iff

@[simp, grind =]
theorem mapSkewPoly_vecToSkewPoly
    (hθ_ext : ∀ x : K, θ (algebraMap K L x) = algebraMap K L (σK x))
    {n : ℕ} (v : Fin n → K) :
    mapSkewPoly σK θ hθ_ext (vecToSkewPoly σK v) =
      vecToSkewPoly θ (fun i ↦ algebraMap K L (v i)) := by
  simp [vecToSkewPoly_def, map_sum]

@[simp, grind =]
theorem mapSkewPoly_modulusPoly
    (hθ_ext : ∀ x : K, θ (algebraMap K L x) = algebraMap K L (σK x))
    {n : ℕ} (a : Fin n → K) :
    mapSkewPoly σK θ hθ_ext (modulusPoly σK a) =
      modulusPoly θ (fun i ↦ algebraMap K L (a i)) := by
  simp [modulusPoly_def, map_sub, map_pow]

/-- `mapSkewPoly σK θ hθ_ext` preserves right divisibility. -/
theorem mapSkewPoly_rightDvd
    (hθ_ext : ∀ x : K, θ (algebraMap K L x) = algebraMap K L (σK x))
    {g f : SkewPoly σK} (hdvd : TauCeti.OreExtension.RightDvd g f) :
    TauCeti.OreExtension.RightDvd
      (mapSkewPoly σK θ hθ_ext g) (mapSkewPoly σK θ hθ_ext f) := by
  rcases hdvd with ⟨q, hq⟩
  exact ⟨mapSkewPoly σK θ hθ_ext q, by rw [← map_mul, hq]⟩

/-- Right divisibility in $L[x; \theta]$ reflects to right divisibility in $K[x; \sigma_K]$:
$\widehat{g} \mid_r \widehat{f} \leftrightarrow g \mid_r f$. -/
theorem mapSkewPoly_rightDvd_iff
    (hθ_ext : ∀ x : K, θ (algebraMap K L x) = algebraMap K L (σK x))
    (g f : SkewPoly σK) :
    TauCeti.OreExtension.RightDvd (mapSkewPoly σK θ hθ_ext g) (mapSkewPoly σK θ hθ_ext f) ↔
      TauCeti.OreExtension.RightDvd g f := by
  refine ⟨fun hdvd ↦ ?_, mapSkewPoly_rightDvd σK θ hθ_ext⟩
  by_cases hg0 : g = 0
  · subst hg0
    rw [map_zero, zero_rightDvd_iff] at hdvd
    have hf0 : f = 0 := mapSkewPoly_injective σK θ hθ_ext (hdvd.trans (map_zero _).symm)
    subst hf0
    exact rightDvd_zero 0
  · have hu : IsUnit g.leadingCoeff :=
      isUnit_iff_ne_zero.mpr (leadingCoeff_eq_zero.not.mpr hg0)
    have huL : IsUnit (mapSkewPoly σK θ hθ_ext g).leadingCoeff := by
      rw [leadingCoeff_mapSkewPoly]; exact hu.map (algebraMap K L)
    obtain ⟨Q, hQ⟩ := hdvd
    have hdivK := congrArg (mapSkewPoly σK θ hθ_ext) (divByUnit_mul_add_modByUnit f hu).symm
    rw [map_add, map_mul] at hdivK
    have hrL : mapSkewPoly σK θ hθ_ext (modByUnit f hu) = 0 ∨
        (mapSkewPoly σK θ hθ_ext (modByUnit f hu)).natDegree <
          (mapSkewPoly σK θ hθ_ext g).natDegree := by
      rcases modByUnit_eq_zero_or_natDegree_lt f hu with hr0 | hrlt
      · exact Or.inl (by rw [hr0, map_zero])
      · exact Or.inr (by rwa [natDegree_mapSkewPoly, natDegree_mapSkewPoly])
    have hrem0 : (0 : SkewPoly θ) = mapSkewPoly σK θ hθ_ext (modByUnit f hu) :=
      (div_mod_unique_of_isUnit_leadingCoeff huL (hQ.trans (add_zero _).symm) (Or.inl rfl)
        hdivK hrL).2
    have hmod0 : modByUnit f hu = 0 :=
      mapSkewPoly_injective σK θ hθ_ext (hrem0.symm.trans (map_zero _).symm)
    exact (modByUnit_eq_zero_iff_exists_mul f hu).mp hmod0

/-- Embedding codewords of `skewPolycyclicCodeOfGen σK g` along `algebraMap K L` lands in the
extension code `skewPolycyclicCodeOfGen θ (mapSkewPoly σK θ hθ_ext g)`. -/
theorem comp_algebraMap_mem_skewPolycyclicCodeOfGen
    (hθ_ext : ∀ x : K, θ (algebraMap K L x) = algebraMap K L (σK x))
    {n : ℕ} {g : SkewPoly σK} {c : Fin n → K} (hc : c ∈ skewPolycyclicCodeOfGen σK g) :
    (fun i ↦ algebraMap K L (c i)) ∈
      skewPolycyclicCodeOfGen θ (mapSkewPoly σK θ hθ_ext g) := by
  rw [mem_skewPolycyclicCodeOfGen_iff] at hc ⊢
  rw [← mapSkewPoly_vecToSkewPoly σK θ hθ_ext]
  exact mapSkewPoly_rightDvd σK θ hθ_ext hc

/-- If $\theta$ extends $\sigma_K$ across $L/K$, then for any nonzero code
$C = K[x; \sigma_K] g \subseteq K^n$, the extension code $\widehat{C} = L[x; \theta] \widehat{g}$
satisfies $d_H(\widehat{C}) \le d_H(C)$. -/
theorem minHammingDist_extensionCode_le [DecidableEq K] [DecidableEq L]
    (hθ_ext : ∀ x : K, θ (algebraMap K L x) = algebraMap K L (σK x))
    {n : ℕ} {g : SkewPoly σK} (hC_ne : skewPolycyclicCodeOfGen σK (n := n) g ≠ ⊥) :
    minHammingDist (skewPolycyclicCodeOfGen θ (n := n) (mapSkewPoly σK θ hθ_ext g)) ≤
      minHammingDist (skewPolycyclicCodeOfGen σK (n := n) g) := by
  have hC' : (skewPolycyclicCodeOfGen σK (n := n) g).toAddSubgroup ≠ ⊥ :=
    fun h ↦ hC_ne (Submodule.toAddSubgroup_injective h)
  obtain ⟨c, hcC, hc_ne, hwt⟩ :=
    Set.exists_hammingNorm_eq_hammingMinDist (E := (skewPolycyclicCodeOfGen σK g).toAddSubgroup) hC'
  have hwt' : hammingWeight c = minHammingDist (skewPolycyclicCodeOfGen σK (n := n) g) := by
    simpa [hammingWeight_eq_hammingNorm, minHammingDist_def] using hwt
  rw [← hwt', ← hammingWeight_comp_algebraMap (L := L) c, hammingWeight_eq_hammingNorm,
    minHammingDist_def]
  have hc_ext : (fun i ↦ algebraMap K L (c i)) ∈
      skewPolycyclicCodeOfGen θ (mapSkewPoly σK θ hθ_ext g) :=
    comp_algebraMap_mem_skewPolycyclicCodeOfGen σK θ hθ_ext hcC
  have hc_ext_ne : (fun i ↦ algebraMap K L (c i)) ≠ 0 := fun h0 ↦ hc_ne (funext fun i ↦
    (algebraMap K L).injective (by simpa using congrFun h0 i))
  exact Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) hc_ext hc_ext_ne

/-- If $\theta$ extends $\sigma_K$ across $L/K$ with scalar tower $F \to K \to L$, then for any
nonzero code $C = K[x; \sigma_K] g \subseteq K^n$, the extension code
$\widehat{C} = L[x; \theta] \widehat{g}$ satisfies $d_R(\widehat{C}) \le d_R(C)$ over $F$. -/
theorem minRankDist_extensionCode_le [Algebra F K] [Algebra F L] [IsScalarTower F K L]
    (hθ_ext : ∀ x : K, θ (algebraMap K L x) = algebraMap K L (σK x))
    {n : ℕ} {g : SkewPoly σK} (hC_ne : skewPolycyclicCodeOfGen σK (n := n) g ≠ ⊥) :
    minRankDist F (skewPolycyclicCodeOfGen θ (n := n) (mapSkewPoly σK θ hθ_ext g)) ≤
      minRankDist F (skewPolycyclicCodeOfGen σK (n := n) g) := by
  have hmem_inf := Nat.sInf_mem (nonempty_rankWeight_set_of_ne_bot (F := F) hC_ne)
  rcases hmem_inf with ⟨c, hcC, hc_ne, hwt⟩
  have hwt' : rankWeight F c = minRankDist F (skewPolycyclicCodeOfGen σK (n := n) g) := by
    rw [minRankDist_def]; exact hwt
  rw [← hwt', ← rankWeight_comp_algebraMap (F := F) (L := L) c]
  have hc_ext_ne : (fun i ↦ algebraMap K L (c i)) ≠ 0 := fun h0 ↦ hc_ne (funext fun i ↦
    (algebraMap K L).injective (by simpa using congrFun h0 i))
  exact minRankDist_le_rankWeight
    (comp_algebraMap_mem_skewPolycyclicCodeOfGen σK θ hθ_ext hcC) hc_ext_ne

end ExtensionCodeLift

/-! ### §3.3–§3.4 General Hartmann–Tzeng Wronskian Kernel Theorem ($\gcd(e, c) < \delta$) -/

section HartmannTzengWronskian

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

private theorem exists_coprime_mul_mod_eq_one {b e : ℕ} (he_pos : 0 < e)
    (hcop : Nat.Coprime b e) :
    ∃ u : ℕ, Nat.Coprime u e ∧ (b * u) % e = 1 % e := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt he_pos) with rfl | he1
  · exact ⟨1, Nat.coprime_one_left 1, by simp [Nat.mod_one]⟩
  · obtain ⟨u, _, hbu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop he1
    have hbu' : (b * u) % e = 1 % e := hbu.trans (Nat.mod_eq_of_lt he1).symm
    refine ⟨u, ?_, hbu'⟩
    refine Nat.coprime_of_dvd fun p hp hpu hpe ↦ ?_
    have hdiv := Nat.mod_add_div (b * u) e
    have hp_bu : p ∣ b * u := dvd_mul_of_dvd_right hpu b
    have hp_emod : p ∣ e * (b * u / e) := dvd_mul_of_dvd_left hpe _
    have hp_mod : p ∣ (b * u) % e := (Nat.dvd_add_left hp_emod).mp (hdiv.symm ▸ hp_bu)
    rw [hbu] at hp_mod
    exact hp.not_dvd_one hp_mod

private theorem bezout_mul_mod_eq_gcd {e c : ℕ} (he_pos : 0 < e) :
    ∃ q : ℕ, (q * c) % e = Nat.gcd e c % e := by
  by_cases hlt : Nat.gcd c e < e
  · obtain ⟨q, _, hq⟩ := Nat.exists_mul_mod_eq_gcd hlt
    refine ⟨q, ?_⟩
    rw [mul_comm, hq, Nat.gcd_comm, Nat.mod_eq_of_lt (Nat.gcd_comm e c ▸ hlt)]
  · have hle : Nat.gcd c e ≤ e := Nat.gcd_le_right c he_pos
    have heq : Nat.gcd c e = e := le_antisymm hle (not_lt.mp hlt)
    refine ⟨0, ?_⟩
    rw [zero_mul, Nat.zero_mod, Nat.gcd_comm, heq, Nat.mod_self]

private def semilinearShift {w : ℕ} (τ : L →+* L) (t : ℕ) (v : Fin w → L) : Fin w → L :=
  fun h ↦ (τ : L → L)^[t] (v h)

private theorem semilinearShift_add {w : ℕ} (τ : L →+* L) (t : ℕ) (u v : Fin w → L) :
    semilinearShift τ t (u + v) = semilinearShift τ t u + semilinearShift τ t v := by
  ext h; dsimp [semilinearShift]
  rw [← RingHom.coe_pow τ t, map_add, RingHom.coe_pow]

private theorem semilinearShift_smul {w : ℕ} (τ : L →+* L) (t : ℕ) (a : L) (v : Fin w → L) :
    semilinearShift τ t (a • v) = ((τ : L → L)^[t] a) • semilinearShift τ t v := by
  ext h; dsimp [semilinearShift]
  rw [← RingHom.coe_pow τ t, map_mul, RingHom.coe_pow]

private theorem semilinearShift_row {w : ℕ} (τ : L →+* L) (γ : Fin w → L) (t m : ℕ) :
    semilinearShift τ t (fun h : Fin w ↦ (τ : L → L)^[m] (γ h)) =
      fun h : Fin w ↦ (τ : L → L)^[m + t] (γ h) := by
  ext h; dsimp [semilinearShift]; rw [← Function.iterate_add_apply, add_comm t m]

private theorem finrank_chain_add_le {V : Type*} [AddCommGroup V] [Module L V]
    [FiniteDimensional L V] (s : ℕ) (U : ℕ → Submodule L V)
    (hstrict : ∀ k : Fin s, U k < U (k + 1)) :
    Module.finrank L (U 0) + s ≤ Module.finrank L (U s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hih := ih fun k ↦ hstrict k.castSucc
    have hlt := Submodule.finrank_lt_finrank_of_lt (hstrict (Fin.last s))
    change Module.finrank L (U s) < Module.finrank L (U (s + 1)) at hlt
    omega

/-- **General Skew Hartmann–Tzeng Wronskian Kernel Theorem ($\gcd(e, c) < \delta$)**:
If $\theta : L \to+* L$ has period $e > 0$ and fixed field $F$, $\gcd(b, e) = 1$,
$\gcd(e, c) < \delta$, $\gamma : \mathrm{Fin}\ w \to L$ is $F$-linearly independent with
$w \le \delta + s - 1$, and $\sum_{h < w} d_h \theta^{a + b i + r c}(\gamma_h) = 0$ for all
$i < \delta - 1$ and $r \in \mathrm{Fin}\ (s + 1)$, then $d = 0$. -/
theorem hartmannTzeng_wronskian_eq_zero {w e a b c δ s : ℕ} (he_pos : 0 < e)
    (θ : L →+* L) (he : ∀ x : L, (θ : L → L)^[e] x = x) (hcop : Nat.Coprime b e)
    (hfix : ∀ x : L, θ x = x ↔ x ∈ Set.range (algebraMap F L))
    (hce : Nat.gcd e c < δ) (hw : w ≤ δ + s - 1)
    {γ : Fin w → L} (hγ : LinearIndependent F γ) {d : Fin w → L}
    (hc : ∀ i : ℕ, i < δ - 1 → ∀ r : Fin (s + 1),
      ∑ h : Fin w, d h * (θ : L → L)^[a + b * i + (r : ℕ) * c] (γ h) = 0) : d = 0 := by
  have hgcd_pos : 0 < Nat.gcd e c := Nat.gcd_pos_of_pos_left c he_pos
  have hδ2 : 2 ≤ δ := by omega
  have hfix_alg : ∀ x : F, θ (algebraMap F L x) = algebraMap F L x := fun x ↦ (hfix _).mpr ⟨x, rfl⟩
  let τ : L →+* L := θ ^ b
  have hτ_coe : (τ : L → L) = (θ : L → L)^[b] := RingHom.coe_pow θ b
  have hτ_e : ∀ x : L, (τ : L → L)^[e] x = x := fun x ↦ by
    rw [hτ_coe, ← Function.iterate_mul, mul_comm, iterate_mul_eq_self he]
  have hτ_fix : ∀ x : L, τ x = x ↔ x ∈ Set.range (algebraMap F L) := fun x ↦ by
    rw [congrFun hτ_coe x, iterate_coprime_eq_self_iff he hcop, hfix]
  let γ' : Fin w → L := fun h ↦ (θ : L → L)^[a] (γ h)
  have hγ' : LinearIndependent F γ' := linearIndependent_iterate_ringHom_of_fixed hγ θ hfix_alg a
  obtain ⟨u, hucop, hbu⟩ := exists_coprime_mul_mod_eq_one he_pos hcop
  let c' : ℕ := (u * c) % e
  have hgcd_c' : Nat.gcd e c' = Nat.gcd e c := by
    dsimp [c']
    rw [Nat.gcd_comm e _, ← Nat.gcd_rec e (u * c), Nat.gcd_comm, hucop.gcd_mul_left_cancel c,
      Nat.gcd_comm]
  have hc' : ∀ i : ℕ, i < δ - 1 → ∀ r : Fin (s + 1),
      ∑ h : Fin w, d h * (τ : L → L)^[i + (r : ℕ) * c'] (γ' h) = 0 := fun i hi r ↦ by
    have hmod : (a + b * (i + (r : ℕ) * c')) % e = (a + b * i + (r : ℕ) * c) % e := by
      change (a + b * (i + (r : ℕ) * c')) ≡ (a + b * i + (r : ℕ) * c) [MOD e]
      have hc'm : c' ≡ u * c [MOD e] := Nat.mod_modEq (u * c) e
      have hbm : b * c' ≡ c [MOD e] := by
        have h1 : b * c' ≡ b * (u * c) [MOD e] := hc'm.mul_left b
        have h2 : b * (u * c) ≡ 1 * c [MOD e] := by
          rw [← mul_assoc]; exact Nat.ModEq.mul_right c hbu
        simpa [one_mul] using h1.trans h2
      have hsum : a + b * (i + (r : ℕ) * c') = a + b * i + (r : ℕ) * (b * c') := by ring
      rw [hsum]
      exact (hbm.mul_left (r : ℕ)).add_left (a + b * i)
    have hsub := hc i hi r
    rw [← hsub]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    have hL : (τ : L → L)^[i + (r : ℕ) * c'] (γ' h) =
        (θ : L → L)^[(a + b * (i + (r : ℕ) * c')) % e] (γ h) := by
      rw [hτ_coe, ← Function.iterate_mul, ← Function.iterate_add_apply, add_comm (b * _) a,
        iterate_mod_eq_of_iterate_eq_self he]
    have hR : (θ : L → L)^[a + b * i + (r : ℕ) * c] (γ h) =
        (θ : L → L)^[(a + b * i + (r : ℕ) * c) % e] (γ h) :=
      iterate_mod_eq_of_iterate_eq_self he _ _
    rw [hL, hmod, ← hR]
  by_cases hw_small : w ≤ δ - 1
  · exact artin_wronskian_eq_zero τ hτ_fix hγ' fun i hi ↦ by
      simpa using hc' i (lt_of_lt_of_le hi hw_small) 0
  · have hw_ge : δ - 1 ≤ w := by omega
    let R : ℕ → Fin w → L := fun m h ↦ (τ : L → L)^[m] (γ' h)
    let U : ℕ → Submodule L (Fin w → L) := fun k ↦
      Submodule.span L {v : Fin w → L | ∃ i j : ℕ, i < δ - 1 ∧ j ≤ k ∧ v = R (i + j * c')}
    have hU_mono : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → U k₁ ≤ U k₂ := fun k₁ k₂ hk ↦
      Submodule.span_mono fun v ⟨i, j, hi, hj, hv⟩ ↦ ⟨i, j, hi, hj.trans hk, hv⟩
    have hU_orth : ∀ k : ℕ, k ≤ s → ∀ v ∈ U k, ∑ h : Fin w, d h * v h = 0 := by
      intro k hk v hv
      refine Submodule.span_induction (fun _ ⟨i, j, hi, hj, hv_eq⟩ ↦ ?_) (by simp)
        (fun x y _ _ hx hy ↦ by simp [mul_add, Finset.sum_add_distrib, hx, hy])
        (fun a x _ hx ↦ by
          simp only [Pi.smul_apply, smul_eq_mul]
          calc
            ∑ h : Fin w, d h * (a * x h) = a * ∑ h : Fin w, d h * x h := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
            _ = 0 := by rw [hx, mul_zero])
        hv
      subst hv_eq
      exact hc' i hi ⟨j, Nat.lt_succ_of_le (hj.trans hk)⟩
    have hkill_of_all_R : (∀ m : ℕ, m < w → R m ∈ U s) → d = 0 := fun hR ↦
      artin_wronskian_eq_zero τ hτ_fix hγ' fun m hm ↦ hU_orth s le_rfl (R m) (hR m hm)
    by_cases hcollapse : ∃ k : Fin s, U k = U ((k : ℕ) + 1)
    · obtain ⟨k, hk_eq⟩ := hcollapse
      have hk_le : (k : ℕ) ≤ s := Nat.le_of_lt k.2
      have hshift_c' : ∀ v ∈ U k, semilinearShift τ c' v ∈ U k := by
        intro v hv
        refine Submodule.span_induction (fun _ ⟨i, j, hi, hj, hv_eq⟩ ↦ ?_)
          (by change (fun _ ↦ (τ : L → L)^[c'] (0 : L)) ∈ U k
              simp_rw [iterate_map_zero]; exact Submodule.zero_mem _)
          (fun x y _ _ hx hy ↦ by rw [semilinearShift_add]; exact Submodule.add_mem _ hx hy)
          (fun a x _ hx ↦ by rw [semilinearShift_smul]; exact Submodule.smul_mem _ _ hx)
          hv
        subst hv_eq
        rw [semilinearShift_row, add_assoc, ← Nat.succ_mul, hk_eq]
        exact Submodule.subset_span ⟨i, j + 1, hi, Nat.add_le_add_right hj 1, rfl⟩
      have hshift_mul_c' :
          ∀ (q : ℕ) (v : Fin w → L), v ∈ U k → semilinearShift τ (q * c') v ∈ U k :=
        fun q ↦ by
          induction q with
          | zero => intro v hv; rw [Nat.zero_mul]; exact hv
          | succ q ih =>
            intro v hv
            have h1 : semilinearShift τ (q * c' + c') v =
                semilinearShift τ c' (semilinearShift τ (q * c') v) := by
              ext h; dsimp [semilinearShift]; rw [← Function.iterate_add_apply, add_comm]
            rw [Nat.succ_mul, h1]
            exact hshift_c' _ (ih v hv)
      let g : ℕ := Nat.gcd e c'
      have hg_pos : 0 < g := by omega
      have hg_le : g ≤ δ - 1 := by omega
      obtain ⟨q, hq_mod⟩ := bezout_mul_mod_eq_gcd (e := e) (c := c') he_pos
      have hshift_g : ∀ v ∈ U k, semilinearShift τ g v ∈ U k := fun v hv ↦ by
        have heq : semilinearShift τ g v = semilinearShift τ (q * c') v := by
          ext h
          dsimp [semilinearShift]
          rw [iterate_mod_eq_of_iterate_eq_self hτ_e g, ← hq_mod,
            ← iterate_mod_eq_of_iterate_eq_self hτ_e (q * c')]
        rw [heq]
        exact hshift_mul_c' q v hv
      have hall_R_k : ∀ m : ℕ, R m ∈ U k := fun m ↦ by
        induction m using Nat.strong_induction_on with
        | ind m ih =>
          by_cases hm : m < δ - 1
          · exact Submodule.subset_span ⟨m, 0, hm, Nat.zero_le _, by simp [R]⟩
          · have hlt_m : m - g < m := Nat.sub_lt (by omega) hg_pos
            have hadd : m - g + g = m := Nat.sub_add_cancel (by omega)
            have hstep := hshift_g _ (ih (m - g) hlt_m)
            rwa [semilinearShift_row, hadd] at hstep
      exact hkill_of_all_R fun m _ ↦ hU_mono (k : ℕ) s hk_le (hall_R_k m)
    · push Not at hcollapse
      have hstrict : ∀ k : Fin s, U k < U ((k : ℕ) + 1) := fun k ↦
        lt_of_le_of_ne (hU_mono k ((k : ℕ) + 1) (Nat.le_succ _)) (hcollapse k)
      have hU0_ge : δ - 1 ≤ Module.finrank L (U 0) := by
        let ι : Fin (δ - 1) → Fin w := fun i ↦ ⟨(i : ℕ), lt_of_lt_of_le i.2 hw_ge⟩
        have hι : Function.Injective ι := fun i₁ i₂ h ↦ Fin.ext (Fin.mk.inj h)
        have hind_win : LinearIndependent L (fun i : Fin (δ - 1) ↦ R (i : ℕ)) :=
          (linearIndependent_rows_artinWronskian τ hτ_fix hγ').comp ι hι
        have hspan_le : Submodule.span L (Set.range fun i : Fin (δ - 1) ↦ R (i : ℕ)) ≤ U 0 := by
          rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          exact Submodule.subset_span ⟨(i : ℕ), 0, i.2, le_rfl, by simp [R]⟩
        have hfr := Submodule.finrank_mono hspan_le
        rw [finrank_span_eq_card hind_win, Fintype.card_fin] at hfr
        exact hfr
      have hchain := finrank_chain_add_le s U hstrict
      have hUs_le : Module.finrank L (U s) ≤ w := by
        simpa [Module.finrank_fin_fun] using Submodule.finrank_le (U s)
      have hUs_eq_top : U s = ⊤ := by
        refine Submodule.eq_of_le_of_finrank_le le_top ?_
        rw [finrank_top, Module.finrank_fin_fun]
        omega
      exact hkill_of_all_R fun m _ ↦ hUs_eq_top ▸ Submodule.mem_top

end HartmannTzengWronskian

end Papers.arxiv_2507_17571
