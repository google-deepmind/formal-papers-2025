module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisenda Feliu, Joan Ferrer, Máté L. Telek,
   "Copositivity, discriminants and nonseparable signed supports", arXiv:2512.07373 (v3),
   https://arxiv.org/abs/2512.07373. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07373.NonseparableSONC

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Main SONC Theorems for Nonseparable Signed Supports (Base)

Formalization of singleton nonseparability, Theorem 3.15, Theorem 3.16 (arbitrary-face and
relative-interior forms, plus the explicit Viro-lifted circuit decomposition), and Theorem B from
Feliu, Ferrer, and Telek (`arXiv:2512.07373v3`, `main.tex`),
proved completely under standard Lean axioms:

- **Singleton nonseparability helper**: `isNonseparable_of_singleton_mem_intrinsicInterior`.
- **Theorem 3.15** (`main.tex:1891-1895`):
  `isSONC_of_isNonseparable_posSingSet_nonempty`, `signedDiscriminant_subset_soncSupportCone`.
- **Theorem 3.16 & Theorem B** (`main.tex:272-274, 1905-1944`):
  `isSONCSignedSupport_of_isNonseparable_relint`, `isSONCSignedSupport_of_isNonseparable`,
  `soncSupportCone_eq_copositiveSupportCone_of_isNonseparable_relint`,
  `soncSupportCone_eq_copositiveSupportCone_of_isNonseparable`,
  `isSONCLaurentSignedSupport_of_isNonseparable_relint`,
  `isSONCLaurentSignedSupport_of_isNonseparable`,
  `exists_viro_circuit_decomp_of_isNonseparable`,
  `thm_alphabetic_sonc_relint`, `thm_alphabetic_sonc`.

## Source correspondence

Source: E. Feliu, J. Ferrer, M. L. Telek, *Copositivity, discriminants and nonseparable signed
supports*, `arXiv:2512.07373v3` (`main.tex`).

- Theorem 3.15 (`main.tex:1891-1895`).
- Theorem 3.16 & Theorem B (`main.tex:272-274, 1905-1944`): explicit Viro-lifted circuit
  decomposition.

## Formalization notes

None.
-/

public section

open Set Filter Topology Finset
open scoped BigOperators Pointwise Matrix

namespace Papers.arxiv_2512_07373

/-! ### 1. Singleton nonseparability in the relative interior -/

section SingletonNonseparable

/-- Any disjoint singleton `b ∈ relint(conv(A_+))` forms a nonseparable pair `(A_+, {b})`,
because full-dimensional cells in `topRegularCells A_+` cover `conv(A_+)`, proved under standard
Lean axioms. -/
theorem isNonseparable_of_singleton_mem_intrinsicInterior {n : ℕ} {Apos : Finset (Fin n → ℝ)}
    {b : Fin n → ℝ} (hb_not : b ∉ Apos) (hb_int : b ∈ intrinsicInterior ℝ (supportHull Apos)) :
    IsNonseparable Apos {b} := by
  classical
  have hdisj : Disjoint Apos {b} := Finset.disjoint_singleton_right.mpr hb_not
  have hb_hull : b ∈ supportHull Apos := intrinsicInterior_subset hb_int
  have hPne : (supportHull Apos).Nonempty := ⟨b, hb_hull⟩
  have hPpoly := isPolytope_supportHull Apos
  have hℛ := isPolyhedralSubdivision_commonRegularRefinement Apos
  let properSpans : Finset (AffineSubspace ℝ (Fin n → ℝ)) :=
    ((commonRegularRefinement Apos).filter
      fun C ↦ Convex.affineDim C < supportDim Apos).image (affineSpan ℝ)
  obtain ⟨y₀, hy₀_int, hy₀_avoid⟩ :=
    Convex.exists_mem_intrinsicInterior_not_mem_biUnion hPne hPpoly.convex properSpans
      fun H hH hle ↦ by
        obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hH
        have hClt := (Finset.mem_filter.mp hC).2
        have hdim_le : supportDim Apos ≤ Convex.affineDim C := by
          rw [supportDim_def, Convex.affineDim_eq_finrank_direction_affineSpan,
            Convex.affineDim_eq_finrank_direction_affineSpan]
          exact Submodule.finrank_mono (AffineSubspace.direction_le hle)
        omega
  have hy₀_hull : y₀ ∈ supportHull Apos := intrinsicInterior_subset hy₀_int
  let xseq : ℕ → (Fin n → ℝ) := fun k ↦
    AffineMap.lineMap b y₀ ((1 : ℝ) / ((k : ℝ) + 2))
  have hx_hull (k : ℕ) : xseq k ∈ supportHull Apos := by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have ht0 : 0 ≤ (1 : ℝ) / ((k : ℝ) + 2) := by positivity
    have ht1 : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) hk_pos.le
    dsimp only [xseq]
    rw [AffineMap.lineMap_apply_module', show (1 / ((k : ℝ) + 2)) • (y₀ - b) + b =
      (1 - 1 / ((k : ℝ) + 2)) • b + (1 / ((k : ℝ) + 2)) • y₀ by ext; simp; ring]
    exact hPpoly.convex hb_hull hy₀_hull (sub_nonneg.mpr ht1) ht0 (by ring)
  have hhit_sub : ∀ H ∈ properSpans, {k : ℕ | xseq k ∈ H}.Subsingleton := by
    intro H hH k₁ hk₁ k₂ hk₂
    by_contra hne
    let t₁ : ℝ := 1 / ((k₁ : ℝ) + 2)
    let t₂ : ℝ := 1 / ((k₂ : ℝ) + 2)
    have htne : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr fun heq ↦ by
      apply hne
      have hk12 : (k₁ : ℝ) + 2 = (k₂ : ℝ) + 2 := by
        have h := congrArg (· ⁻¹) heq
        simpa [t₁, t₂] using h.symm
      have hk_real : (k₁ : ℝ) = k₂ := by linarith
      exact Nat.cast_injective hk_real
    let s : ℝ := (1 - t₁) / (t₂ - t₁)
    have hy₀_eq : y₀ = s • (xseq k₂ -ᵥ xseq k₁) +ᵥ xseq k₁ := by
      ext i
      dsimp only [xseq]
      simp only [vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.sub_apply, AffineMap.lineMap_apply_module']
      change y₀ i = s * (t₂ * (y₀ i - b i) + b i - (t₁ * (y₀ i - b i) + b i)) +
        (t₁ * (y₀ i - b i) + b i)
      dsimp only [s]
      field_simp [htne]
      ring
    exact hy₀_avoid H hH
      (hy₀_eq ▸ H.smul_vsub_vadd_mem s hk₂ hk₁ hk₁)
  have hbad_fin : {k : ℕ | ∃ H ∈ properSpans, xseq k ∈ H}.Finite := by
    rw [show {k : ℕ | ∃ H ∈ properSpans, xseq k ∈ H} = ⋃ H ∈ properSpans, {k : ℕ | xseq k ∈ H} by
      ext k; simp]
    exact properSpans.finite_toSet.biUnion fun H hH ↦ (hhit_sub H hH).finite
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ k ≥ K, ∀ H ∈ properSpans, xseq k ∉ H := by
    rcases hbad_fin.bddAbove with ⟨M, hM⟩
    refine ⟨M + 1, fun k hk H hH hmem ↦ ?_⟩
    have hle : k ≤ M := hM ⟨H, hH, hmem⟩
    omega
  have htop_k (k : ℕ) (hk : K ≤ k) : ∃ D ∈ topRegularCells Apos, xseq k ∈ D := by
    obtain ⟨C, ⟨hC_mem, hxC_int⟩, _⟩ := hℛ.existsUnique_mem_intrinsicInterior (hx_hull k)
    have hxC : xseq k ∈ C := intrinsicInterior_subset hxC_int
    have hCdim_le : Convex.affineDim C ≤ supportDim Apos :=
      supportDim_def Apos ▸ Convex.affineDim_mono (hℛ.subset_of_mem hC_mem)
    have hCdim_eq : Convex.affineDim C = supportDim Apos := by
      by_contra hne
      have hH_mem : affineSpan ℝ C ∈ properSpans := Finset.mem_image.mpr
        ⟨C, Finset.mem_filter.mpr ⟨hC_mem, lt_of_le_of_ne hCdim_le hne⟩, rfl⟩
      exact hK k hk (affineSpan ℝ C) hH_mem (subset_affineSpan ℝ C hxC)
    exact ⟨C, mem_topRegularCells_iff.mpr ⟨hC_mem, hCdim_eq⟩, hxC⟩
  let cellOf : {k : ℕ // K ≤ k} → ↥(topRegularCells Apos) :=
    fun k ↦ ⟨(htop_k k.1 k.2).choose, (htop_k k.1 k.2).choose_spec.1⟩
  have : Infinite {k : ℕ // K ≤ k} := Set.infinite_coe_iff.mpr (Set.Ici_infinite K)
  obtain ⟨⟨D, hD⟩, hD_inf⟩ := Finite.exists_infinite_fiber cellOf
  have hb_sub : (({b} : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) ⊆ D := by
    rw [Finset.coe_singleton, Set.singleton_subset_iff]
    have hx_tend : Tendsto xseq atTop (𝓝 b) := by
      have ht0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      have hcont : Continuous fun t : ℝ ↦ AffineMap.lineMap b y₀ t := by
        simp_rw [AffineMap.lineMap_apply_module']
        fun_prop
      simpa [xseq, Function.comp_def] using (hcont.tendsto 0).comp ht0
    have hD_closed : IsClosed D :=
      (hℛ.isPolytope_of_mem (mem_topRegularCells_iff.mp hD).1).isCompact.isClosed
    have hfib : (cellOf ⁻¹' {⟨D, hD⟩}).Infinite := Set.infinite_coe_iff.mp hD_inf
    have hfreq : ∃ᶠ k in atTop, xseq k ∈ D := by
      rw [Filter.frequently_atTop]
      intro N
      have hne_fin : ({k : ℕ | ∃ hk : K ≤ k, cellOf ⟨k, hk⟩ = ⟨D, hD⟩} \
          ↑(Finset.range (max N K))).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
        have hsub_fib : cellOf ⁻¹' {⟨D, hD⟩} ⊆ Subtype.val ⁻¹' ↑(Finset.range (max N K)) :=
          fun k hk ↦ hemp ⟨k.2, hk⟩
        exact hfib (((Finset.range (max N K)).finite_toSet.preimage
          Subtype.val_injective.injOn).subset hsub_fib)
      obtain ⟨k, ⟨hkK, hck⟩, hkN⟩ := hne_fin
      have hgeN : N ≤ k := by
        by_contra hlt; push Not at hlt
        exact hkN (Finset.mem_range.mpr (lt_of_lt_of_le hlt (le_max_left N K)))
      have hxD : xseq k ∈ D := by
        have hmem : xseq k ∈ (htop_k k hkK).choose := (htop_k k hkK).choose_spec.2
        have hDeq : (htop_k k hkK).choose = D := congrArg Subtype.val hck
        rwa [← hDeq]
      exact ⟨k, hgeN, hxD⟩
    exact hD_closed.mem_of_frequently_of_tendsto hfreq hx_tend
  exact isNonseparable_iff.mpr ⟨hdisj, by simpa using hb_hull, D, hD, hb_sub⟩

end SingletonNonseparable

/-! ### 2. Theorem 3.15: Nonseparable singular signomials are SONC -/

section Theorem315

/-- **Theorem 3.15** (`main.tex:1891-1895`):
for any nonseparable pair $(\mathcal{A}_+, \mathcal{A}_-)$ in $\mathbb{R}^n$ (allowing
$\mathcal{A}_- \subseteq \partial\mathrm{conv}(\mathcal{A}_+)$), every
$f \in \mathcal{S}(\mathcal{A}_+, \mathcal{A}_-)$ with $\mathrm{Sing}_{>0}(f) \neq \varnothing$ is
SONC, proved under standard Lean axioms. -/
theorem isSONC_of_isNonseparable_posSingSet_nonempty {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hns : IsNonseparable Apos Aneg) {f : RealSignomial n}
    (hf : f ∈ signomialSet Apos Aneg) (hnon : (posSingSet f).Nonempty) : IsSONC f := by
  classical
  set d := supportDim (Apos ∪ Aneg)
  have hd : d ≤ n := supportDim_le n (Apos ∪ Aneg)
  obtain ⟨ψ, hψ_zero, hfull⟩ := exists_affineEquiv_coord_zero_of_supportDim (Apos ∪ Aneg)
  let Apos' : Finset (Fin d → ℝ) := (Apos.image ψ).image (projFinLE hd)
  let Aneg' : Finset (Fin d → ℝ) := (Aneg.image ψ).image (projFinLE hd)
  let gψ := transformSignomial ψ f
  have hpos_ψ : ∀ a ∈ Apos.image ψ, ∀ i : Fin n, d ≤ i.1 → a i = 0 := by
    intro _ ha i hi
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
    exact hψ_zero a₀ (Finset.mem_union_left _ ha₀) i hi
  have hneg_ψ : ∀ b ∈ Aneg.image ψ, ∀ i : Fin n, d ≤ i.1 → b i = 0 := by
    intro _ hb i hi
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hb
    exact hψ_zero b₀ (Finset.mem_union_right _ hb₀) i hi
  have hgψ_supp : HasSignedSupport gψ (Apos.image ψ) (Aneg.image ψ) :=
    (hasSignedSupport_transformSignomial_iff ψ).mpr (mem_signomialSet_iff.mp hf)
  have hgψ_zero : ∀ a ∈ gψ.support, ∀ i : Fin n, d ≤ i.1 → a i = 0 := by
    intro a ha i hi
    rw [hgψ_supp.support_eq, Finset.mem_union] at ha
    exact ha.elim (fun h ↦ hpos_ψ a h i hi) (fun h ↦ hneg_ψ a h i hi)
  have hfull' : IsFullDim (Apos' ∪ Aneg') := by
    have heq : Apos' ∪ Aneg' = (Apos ∪ Aneg).image (fun a ↦ projFinLE hd (ψ a)) := by
      simp only [Apos', Aneg', ← Finset.image_union, Finset.image_image]
      rfl
    simpa only [heq] using hfull
  have hns' : IsNonseparable Apos' Aneg' :=
    (isNonseparable_project_iff hd hpos_ψ hneg_ψ).mpr
      ((isNonseparable_image_affineEquiv_iff ψ).mpr hns)
  let g := projectSignomial hd gψ
  have hg_supp : g ∈ signomialSet Apos' Aneg' :=
    mem_signomialSet_iff.mpr
      ((hasSignedSupport_projectSignomial_iff hd hgψ_zero hpos_ψ hneg_ψ).mp hgψ_supp)
  have hg_sing : (posSingSet g).Nonempty :=
    (posSingSet_projectSignomial_nonempty_iff hd hgψ_zero).mpr
      ((posSingSet_transformSignomial_nonempty_iff ψ f).mp hnon)
  obtain ⟨x₀, hx₀⟩ := hg_sing
  have hx₀_orth : x₀ ∈ Signomial.posOrthant d := (mem_posSingSet_iff.mp hx₀).1
  let g₁ := scaleSignomial x₀ g
  have hg₁_supp : g₁ ∈ signomialSet Apos' Aneg' :=
    mem_signomialSet_iff.mpr
      ((hasSignedSupport_scaleSignomial_iff hx₀_orth).mpr (mem_signomialSet_iff.mp hg_supp))
  have hg₁_one : (1 : Fin d → ℝ) ∈ posSingSet g₁ :=
    (one_mem_posSingSet_scaleSignomial_iff hx₀_orth).mpr hx₀
  obtain ⟨_, _, D, hD, hAnegD⟩ := isNonseparable_iff.mp hns'
  let 𝒮 := containingSimplices Apos' D
  let r := 𝒮.card
  let e : Fin r ≃ ↥𝒮 := (Fintype.equivFinOfCardEq (Fintype.card_coe 𝒮)).symm
  obtain ⟨δ, hδ_mem⟩ :=
    exists_nonneg_mem_decompSolSet_equiv hns' hfull' hD hAnegD e hg₁_supp hg₁_one
  have hΔ_simp : ∀ k : Fin r, (e k).1 ∈ dSimplices Apos' := fun k ↦
    (mem_containingSimplices_iff.mp (e k).2).1
  have hAneg_Δ : ∀ k : Fin r, (Aneg' : Set (Fin d → ℝ)) ⊆ (e k).1 := fun k ↦
    hns'.subset_of_mem_containingSimplices hD hAnegD (e k).2
  have hg₁_sonc : IsSONC g₁ :=
    isSONC_of_nonneg_mem_decompSolSet hns'.apos_nonempty hΔ_simp hAneg_Δ hg₁_supp hg₁_one hδ_mem
  have hg_sonc : IsSONC g := (isSONC_scaleSignomial_iff hx₀_orth).mp hg₁_sonc
  have hgψ_sonc : IsSONC gψ := (isSONC_projectSignomial_iff hd hgψ_zero).mp hg_sonc
  exact (isSONC_transformSignomial_iff ψ).mp hgψ_sonc

/-- **Theorem 3.15, SONC inclusion (signomial form)**
(`main.tex:1891-1895`): for any
nonseparable signed support $(\mathcal{A}_+, \mathcal{A}_-)$ in $\mathbb{R}^n$, every signomial
in the signed discriminant belongs to the SONC cone
$\mathcal{C}_{\mathrm{SONC}}(\mathcal{A}_+, \mathcal{A}_-)$, proved under standard Lean axioms. -/
theorem signedDiscriminant_subset_soncSupportCone {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hns : IsNonseparable Apos Aneg) :
    signomialOfNonsigned Apos Aneg '' signedDiscriminant Apos Aneg ⊆
      soncSupportCone Apos Aneg := by
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨hc_orth, hsing⟩ := mem_signedDiscriminant_iff.mp hc
  have hsupp : HasSignedSupport (signomialOfNonsigned Apos Aneg c) Apos Aneg :=
    hasSignedSupport_signomialOfNonsigned (isNonseparable_iff.mp hns).1 hc_orth
  exact mem_soncSupportCone_iff.mpr
    ⟨isSONC_of_isNonseparable_posSingSet_nonempty hns (mem_signomialSet_iff.mpr hsupp) hsing, hsupp⟩

end Theorem315

/-! ### 3. Theorem 3.16 & Theorem B: Nonseparable signed supports are SONC -/

section Theorem316AndTheoremB

private lemma isSONC_singleton_pos {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (a : Fin n → ℝ) {r : ℝ} (hr : 0 < r) : IsSONC (Finsupp.single a r) := by
  refine IsCircuitSignomial.isSONC ?_ ?_
  · have hss : HasSignedSupport (Finsupp.single a r) {a} ∅ := by
      rw [hasSignedSupport_iff]
      refine ⟨Finset.disjoint_empty_right _, fun u hu ↦ by rwa [Finset.mem_singleton.mp hu,
          Finsupp.single_eq_same],
        fun b hb ↦ absurd hb (Finset.notMem_empty b), fun x hx _ ↦
          Finsupp.single_eq_of_ne (fun h ↦ hx (Finset.mem_singleton.mpr h))⟩
    exact IsCircuitSignomial.of_hasSignedSupport hss (isCircuit_of_singleton a)
  · rw [isCopositive_iff]; intro x hx
    rw [evalSignomial_single]
    exact mul_nonneg hr.le (Signomial.monomialRpow_pos a hx).le

private lemma isSONC_of_negSupport_empty {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos : Finset (Fin n → ℝ)} (hApos : Apos.Nonempty) {f : RealSignomial n}
    (hf : f ∈ signomialSet Apos ∅) : IsSONC f := by
  classical
  have hf_supp := mem_signomialSet_iff.mp hf
  have hsum : f = ∑ a ∈ Apos, Finsupp.single a (f a) := by
    ext x
    rw [Finsupp.finsetSum_apply]
    by_cases hx : x ∈ Apos
    · rw [Finset.sum_eq_single x (fun a _ hne ↦ Finsupp.single_eq_of_ne hne.symm)
        (fun h ↦ absurd hx h), Finsupp.single_eq_same]
    · rw [Finset.sum_eq_zero fun a ha ↦ Finsupp.single_eq_of_ne (by rintro rfl; exact hx ha),
        (hasSignedSupport_iff.mp hf_supp).2.2.2 x hx (Finset.notMem_empty x)]
  rw [hsum]
  exact isSONC_finset_sum hApos fun a ha ↦
    isSONC_singleton_pos a ((hasSignedSupport_iff.mp hf_supp).2.1 a ha)

/-- **Theorem 3.16 (signomial SONC support theorem, relative-interior base case)**
(`main.tex:1905-1909`): every nonseparable
signed support $(\mathcal{A}_+, \mathcal{A}_-)$ in $\mathbb{R}^n$ satisfying
$\mathcal{A}_- \subseteq \mathrm{relint}(\mathrm{conv}(\mathcal{A}_+))$ is a SONC signed
support ($\mathcal{C}_{\mathrm{SONC}}(\mathcal{A}_+, \mathcal{A}_-) = \mathcal{C}(\mathcal{A}_+,
\mathcal{A}_-)$), proved under standard Lean axioms. -/
theorem isSONCSignedSupport_of_isNonseparable_relint {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hns : IsNonseparable Apos Aneg)
    (hrelint : (Aneg : Set (Fin n → ℝ)) ⊆ intrinsicInterior ℝ (supportHull Apos)) :
    IsSONCSignedSupport Apos Aneg := by
  classical
  rw [isSONCSignedSupport_iff]
  intro f hf hcop
  rcases Aneg.eq_empty_or_nonempty with rfl | hneg_ne
  · exact isSONC_of_negSupport_empty hns.apos_nonempty hf
  · have hdisj := (isNonseparable_iff.mp hns).1
    let c := nonsignedCoeff Apos Aneg f
    have hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg) := mem_posCoeffOrthant_iff.mpr fun a ↦ by
      dsimp [c]; rw [nonsignedCoeff_apply, abs_pos]
      rcases Finset.mem_union.mp a.2 with ha | hb
      · exact ((hasSignedSupport_iff.mp (mem_signomialSet_iff.mp hf)).2.1 a.1 ha).ne'
      · exact ((hasSignedSupport_iff.mp (mem_signomialSet_iff.mp hf)).2.2.1 a.1 hb).ne
    let h := unitNegHeight Apos Aneg
    have hh := isLiftingHeight_unitNegHeight Apos Aneg
    obtain ⟨⟨t_star, ht_mem, ht_pos, hisLeast, _⟩, hiff⟩ :=
      cor_copositivity_interior_signomial hdisj hneg_ne hrelint hc hh
    have hf_eq : signomialOfNonsigned Apos Aneg c = f :=
      signomialOfNonsigned_nonsignedCoeff (mem_signomialSet_iff.mp hf)
    have hle1 : 1 ≤ t_star := (hiff t_star hisLeast).mp (hf_eq ▸ hcop)
    obtain ⟨_, hsing⟩ := mem_interiorCritParamSet_iff_posSingSet.mp ht_mem
    have hft_supp : viroSignomial Apos Aneg c h t_star ∈ signomialSet Apos Aneg :=
      mem_signomialSet_iff.mpr (hasSignedSupport_viroSignomial hdisj hc h ht_pos)
    have hft_sonc : IsSONC (viroSignomial Apos Aneg c h t_star) :=
      isSONC_of_isNonseparable_posSingSet_nonempty hns hft_supp hsing
    rcases eq_or_lt_of_le hle1 with rfl | h1_lt
    · simpa [viroSignomial_one, hf_eq] using hft_sonc
    · have hdecomp : f = viroSignomial Apos Aneg c h t_star +
          ∑ b : ↥Aneg, Finsupp.single b.1
            ((t_star - 1) * c ⟨b.1, Finset.mem_union_right _ b.2⟩) := by
        rw [← hf_eq]
        ext x
        rw [Finsupp.add_apply, Finsupp.finsetSum_apply]
        by_cases hxA : x ∈ Apos
        · have hxNotB : x ∉ Aneg := Finset.disjoint_left.mp hdisj hxA
          have hh0 : h ⟨x, Finset.mem_union_left _ hxA⟩ = 0 := unitNegHeight_of_notMem hxNotB
          rw [signomialOfNonsigned_apply_of_mem_left c hxA, viroSignomial_def,
            signomialOfNonsigned_apply_of_mem_left _ hxA, viroCoeff_apply, hh0, Real.rpow_zero,
            mul_one, Finset.sum_eq_zero fun b _ ↦
              Finsupp.single_eq_of_ne fun hb ↦ by subst hb; exact hxNotB b.2, add_zero]
        · by_cases hxB : x ∈ Aneg
          · have hh1 : h ⟨x, Finset.mem_union_right _ hxB⟩ = 1 := unitNegHeight_of_mem hxB
            rw [signomialOfNonsigned_apply_of_mem_right hdisj c hxB, viroSignomial_def,
              signomialOfNonsigned_apply_of_mem_right hdisj _ hxB, viroCoeff_apply, hh1,
              Real.rpow_one, Finset.sum_eq_single ⟨x, hxB⟩
                (fun b _ hne ↦ Finsupp.single_eq_of_ne fun hb ↦ hne (Subtype.ext hb.symm))
                (fun hm ↦ absurd (Finset.mem_univ _) hm),
              Finsupp.single_eq_same]
            ring
          · rw [signomialOfNonsigned_apply_of_notMem _ (Finset.notMem_union.mpr ⟨hxA, hxB⟩),
              viroSignomial_def,
              signomialOfNonsigned_apply_of_notMem _ (Finset.notMem_union.mpr ⟨hxA, hxB⟩),
              Finset.sum_eq_zero fun b _ ↦ Finsupp.single_eq_of_ne fun hb ↦ by
                subst hb; exact hxB b.2,
              add_zero]
      have : Nonempty ↥Aneg := hneg_ne.to_subtype
      rw [hdecomp]
      refine hft_sonc.add (isSONC_finset_sum Finset.univ_nonempty fun b _ ↦ ?_)
      exact isSONC_singleton_pos b.1
        (mul_pos (sub_pos.mpr h1_lt) (mem_posCoeffOrthant_iff.mp hc _))

/-- **Theorem 3.16 (signomial SONC support theorem, arbitrary face)**
(`main.tex:1905-1909`): for disjoint finite
sets $\mathcal{A}_+, \mathcal{A}_- \subseteq \mathbb{R}^n$ with
$\mathcal{A}_- \subseteq \mathrm{relint}(\Gamma)$ for a face $\Gamma$ of
$\mathrm{conv}(\mathcal{A}_+)$, if $(\mathcal{A}_+^\Gamma, \mathcal{A}_-)$ is nonseparable,
then $\mathcal{C}_{\mathrm{SONC}}(\mathcal{A}_+, \mathcal{A}_-) = \mathcal{C}(\mathcal{A}_+,
\mathcal{A}_-)$, proved under standard Lean axioms. -/
theorem isSONCSignedSupport_of_isNonseparable {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)}
    {Γ : Set (Fin n → ℝ)} (hΓ_face : Convex.IsFace (supportHull Apos) Γ)
    (hrelint : (Aneg : Set (Fin n → ℝ)) ⊆ intrinsicInterior ℝ Γ)
    (hnsΓ : IsNonseparable (truncSupport Apos Γ) Aneg) :
    IsSONCSignedSupport Apos Aneg := by
  classical
  rw [isSONCSignedSupport_iff]
  intro f hf hcop
  have hf_supp := mem_signomialSet_iff.mp hf
  have hApos_ne : Apos.Nonempty :=
    let ⟨a, ha⟩ := hnsΓ.apos_nonempty
    ⟨a, (mem_truncSupport_iff.mp ha).1⟩
  rcases Aneg.eq_empty_or_nonempty with rfl | hneg_ne
  · exact isSONC_of_negSupport_empty hApos_ne hf
  · have hAneg_subΓ : (Aneg : Set (Fin n → ℝ)) ⊆ Γ := hrelint.trans intrinsicInterior_subset
    have hAneg_subPos : (Aneg : Set (Fin n → ℝ)) ⊆ supportHull Apos :=
      hAneg_subΓ.trans hΓ_face.subset
    have hHull_eq : supportHull (Apos ∪ Aneg) = supportHull Apos :=
      supportHull_union_eq_left hAneg_subPos
    have hΓ_face_all : Convex.IsFace (supportHull (Apos ∪ Aneg)) Γ := hHull_eq ▸ hΓ_face
    have hΓ_ne : Γ.Nonempty := (Finset.coe_nonempty.mpr hneg_ne).mono hAneg_subΓ
    have htrunc_neg : truncSupport Aneg Γ = Aneg := by
      ext b; simp only [mem_truncSupport_iff, and_iff_left_iff_imp]; exact fun hb ↦ hAneg_subΓ hb
    have htrunc_cop : IsCopositive (truncation f Γ) :=
      isCopositive_truncation_of_isCopositive hf_supp hcop hΓ_face_all hΓ_ne
    have htrunc_supp : truncation f Γ ∈ signomialSet (truncSupport Apos Γ) Aneg :=
      mem_signomialSet_iff.mpr (htrunc_neg ▸ hf_supp.truncation Γ)
    have hHullΓ_eq : supportHull (truncSupport Apos Γ) = Γ := by
      have hP := isPolytope_supportHull Apos
      refine Set.Subset.antisymm ?_ ?_
      · rw [supportHull_def]
        exact convexHull_min (fun _ hx ↦ (mem_truncSupport_iff.mp hx).2)
          (hΓ_face.convex hP.convex)
      · rw [supportHull_def]
        exact (hΓ_face.eq_convexHull_extremePoints hP).le.trans (convexHull_mono (𝕜 := ℝ)
          fun _ ⟨hx, hΓ'⟩ ↦ mem_truncSupport_iff.mpr
            ⟨polytopeVertices_supportHull_subset Apos (mem_polytopeVertices_iff.mpr hx), hΓ'⟩)
    have hrelintΓ : (Aneg : Set (Fin n → ℝ)) ⊆
        intrinsicInterior ℝ (supportHull (truncSupport Apos Γ)) :=
      hHullΓ_eq.symm ▸ hrelint
    have htrunc_sonc : IsSONC (truncation f Γ) :=
      (isSONCSignedSupport_iff.mp (isSONCSignedSupport_of_isNonseparable_relint hnsΓ hrelintΓ))
        (truncation f Γ) htrunc_supp htrunc_cop
    let Aoff := Apos.filter (· ∉ Γ)
    rcases Aoff.eq_empty_or_nonempty with hAoff_emp | hAoff_ne
    · have hfeq : f = truncation f Γ := by
        ext x
        by_cases hxΓ : x ∈ Γ
        · exact (truncation_apply_of_mem f hxΓ).symm
        · rw [truncation_apply_of_notMem f hxΓ]
          have hxA : x ∉ Apos := fun h ↦ by
            have hm : x ∈ Aoff := Finset.mem_filter.mpr ⟨h, hxΓ⟩
            rw [hAoff_emp] at hm
            exact Finset.notMem_empty x hm
          exact (hasSignedSupport_iff.mp hf_supp).2.2.2 x hxA fun h ↦ hxΓ (hAneg_subΓ h)
      exact hfeq ▸ htrunc_sonc
    · have hrem_eq : f = truncation f Γ + ∑ a ∈ Aoff, Finsupp.single a (f a) := by
        ext x
        rw [Finsupp.add_apply, Finsupp.finsetSum_apply]
        by_cases hxΓ : x ∈ Γ
        · rw [truncation_apply_of_mem f hxΓ, Finset.sum_eq_zero, add_zero]
          intro a ha
          exact Finsupp.single_eq_of_ne fun h ↦ (Finset.mem_filter.mp ha).2 (h ▸ hxΓ)
        · rw [truncation_apply_of_notMem f hxΓ, zero_add]
          by_cases hxA : x ∈ Apos
          · have hx_off : x ∈ Aoff := Finset.mem_filter.mpr ⟨hxA, hxΓ⟩
            rw [Finset.sum_eq_single x (fun _ _ hne ↦ Finsupp.single_eq_of_ne hne.symm)
              (fun hm ↦ absurd hx_off hm), Finsupp.single_eq_same]
          · have hsum0 : ∑ a ∈ Aoff, (Finsupp.single a (f a)) x = 0 :=
              Finset.sum_eq_zero fun a ha ↦
                Finsupp.single_eq_of_ne fun h ↦ hxA (h ▸ (Finset.mem_filter.mp ha).1)
            rw [hsum0]
            exact (hasSignedSupport_iff.mp hf_supp).2.2.2 x hxA fun h ↦ hxΓ (hAneg_subΓ h)
      rw [hrem_eq]
      refine htrunc_sonc.add (isSONC_finset_sum hAoff_ne fun a ha ↦ ?_)
      exact isSONC_singleton_pos a
        ((hasSignedSupport_iff.mp hf_supp).2.1 a (Finset.mem_filter.mp ha).1)

/-- Cone-equality form of Theorem 3.16 (relative-interior base case):
$\mathcal{C}_{\mathrm{SONC}}(\mathcal{A}_+, \mathcal{A}_-) = \mathcal{C}(\mathcal{A}_+,
\mathcal{A}_-)$, proved under standard Lean axioms. -/
theorem soncSupportCone_eq_copositiveSupportCone_of_isNonseparable_relint {n : ℕ}
    [DecidableEq (Fin n → ℝ)] {Apos Aneg : Finset (Fin n → ℝ)}
    (hns : IsNonseparable Apos Aneg)
    (hrelint : (Aneg : Set (Fin n → ℝ)) ⊆ intrinsicInterior ℝ (supportHull Apos)) :
    soncSupportCone Apos Aneg = copositiveSupportCone Apos Aneg :=
  (isSONCSignedSupport_def Apos Aneg ▸
    isSONCSignedSupport_of_isNonseparable_relint hns hrelint).symm

/-- Cone-equality form of Theorem 3.16 (arbitrary face):
$\mathcal{C}_{\mathrm{SONC}}(\mathcal{A}_+, \mathcal{A}_-) = \mathcal{C}(\mathcal{A}_+,
\mathcal{A}_-)$ when $\mathcal{A}_- \subseteq \mathrm{relint}(\Gamma)$ and
$(\mathcal{A}_+^\Gamma, \mathcal{A}_-)$ is nonseparable, proved under standard Lean axioms. -/
theorem soncSupportCone_eq_copositiveSupportCone_of_isNonseparable {n : ℕ}
    [DecidableEq (Fin n → ℝ)] {Apos Aneg : Finset (Fin n → ℝ)}
    {Γ : Set (Fin n → ℝ)} (hΓ_face : Convex.IsFace (supportHull Apos) Γ)
    (hrelint : (Aneg : Set (Fin n → ℝ)) ⊆ intrinsicInterior ℝ Γ)
    (hnsΓ : IsNonseparable (truncSupport Apos Γ) Aneg) :
    soncSupportCone Apos Aneg = copositiveSupportCone Apos Aneg :=
  (isSONCSignedSupport_def Apos Aneg ▸
    isSONCSignedSupport_of_isNonseparable hΓ_face hrelint hnsΓ).symm

/-- **Theorem 3.16 (integer exponents, relative-interior base case)**
(`main.tex:1905-1909`), proved under standard
Lean axioms. -/
theorem isSONCLaurentSignedSupport_of_isNonseparable_relint {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℤ)}
    (hns : IsNonseparable (castSupport Apos) (castSupport Aneg))
    (hrelint : (castSupport Aneg : Set (Fin n → ℝ)) ⊆
      intrinsicInterior ℝ (supportHull (castSupport Apos))) :
    IsSONCLaurentSignedSupport Apos Aneg :=
  isSONCLaurentSignedSupport_iff.mpr (isSONCSignedSupport_of_isNonseparable_relint hns hrelint)

/-- **Theorem 3.16 (integer exponents, arbitrary face)**
(`main.tex:1905-1909`): every integer signed
support $(\mathcal{A}_+, \mathcal{A}_-) \subseteq \mathbb{Z}^n \times \mathbb{Z}^n$ with
$\mathcal{A}_- \subseteq \mathrm{relint}(\Gamma)$ for a face $\Gamma$ of
$\mathrm{conv}(\mathcal{A}_+)$ and $(\mathcal{A}_+^\Gamma, \mathcal{A}_-)$ nonseparable is a
SONC signed support, proved under standard Lean axioms. -/
theorem isSONCLaurentSignedSupport_of_isNonseparable {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℤ)}
    {Γ : Set (Fin n → ℝ)} (hΓ_face : Convex.IsFace (supportHull (castSupport Apos)) Γ)
    (hrelint : (castSupport Aneg : Set (Fin n → ℝ)) ⊆ intrinsicInterior ℝ Γ)
    (hnsΓ : IsNonseparable (truncSupport (castSupport Apos) Γ) (castSupport Aneg)) :
    IsSONCLaurentSignedSupport Apos Aneg :=
  isSONCLaurentSignedSupport_iff.mpr
    (isSONCSignedSupport_of_isNonseparable hΓ_face hrelint hnsΓ)

/-- **Explicit Viro-lifted circuit decomposition** (`main.tex:1925-1944`): when
$(\mathcal{A}_+, \mathcal{A}_-)$ is full dimensional and nonseparable with $\mathcal{A}_-
\subseteq D \in \mathcal{F}_d(\mathcal{A}_+)$, $\mathbbm{1} \in \mathrm{Sing}_{>0}(f_{t_*})$
with $t_* > 0$, $h \colon \mathcal{A} \to \mathbb{R}$ lifting $\mathcal{A}_-$, and
$e \colon \mathrm{Fin}\,r \simeq \Lambda(\mathcal{A}_+, D)$, setting
$q_{j,b,t}(x) = \delta_j c_b (\sum_{a} t_*^{h(b)} \lambda_{a,j}^b x^a - t^{h(b)} x^b)$ yields a
SONC circuit decomposition $f_t = \sum_{j \in J} \sum_{b \in \mathcal{A}_-} q_{j,b,t}$ for every
$t \in (0, t_*]$, in particular for $f = f_1$, proved under standard Lean axioms. -/
theorem exists_viro_circuit_decomp_of_isNonseparable {n r : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hns : IsNonseparable Apos Aneg)
    (hfull : IsFullDim (Apos ∪ Aneg))
    {D : Set (Fin n → ℝ)} (hD : D ∈ topRegularCells Apos)
    (hAnegD : (Aneg : Set (Fin n → ℝ)) ⊆ D) (e : Fin r ≃ ↥(containingSimplices Apos D))
    {c : ↑(Apos ∪ Aneg) → ℝ} (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg))
    {h : ↑(Apos ∪ Aneg) → ℝ} (hh : IsLiftingHeight {a : ↑(Apos ∪ Aneg) | a.1 ∈ Aneg} h)
    {t_star : ℝ} (ht_pos : 0 < t_star)
    (h1 : (1 : Fin n → ℝ) ∈ posSingSet (viroSignomial Apos Aneg c h t_star)) :
    ∃ (δ : Fin r → ℝ), (∀ j, 0 ≤ δ j) ∧
      let J := Finset.univ.filter fun j : Fin r ↦ 0 < δ j
      let q : Fin r → ↥Aneg → ℝ → RealSignomial n := fun j b t ↦
        (δ j * c ⟨b.1, Finset.mem_union_right _ b.2⟩) •
          ((∑ a ∈ polytopeVerticesFinset (e j).1,
              Finsupp.single a
                (t_star ^ h ⟨b.1, Finset.mem_union_right _ b.2⟩ *
                  simplexBarycentricCoord (e j).1 b.1 a)) -
            Finsupp.single b.1 (t ^ h ⟨b.1, Finset.mem_union_right _ b.2⟩))
      J.Nonempty ∧
      ∀ t : ℝ, 0 < t → t ≤ t_star →
        viroSignomial Apos Aneg c h t = ∑ j ∈ J, ∑ b : ↥Aneg, q j b t ∧
        ∀ j ∈ J, ∀ b : ↥Aneg,
          IsCircuitSignomial (q j b t) ∧ IsCopositive (q j b t) ∧
            ∀ x ∈ Signomial.posOrthant n,
              evalSignomial (q j b t_star) x ≤ evalSignomial (q j b t) x := by
  classical
  have hdisj_ns : Disjoint Apos Aneg := (isNonseparable_iff.mp hns).1
  let ft := viroSignomial Apos Aneg c h t_star
  have hft_supp : ft ∈ signomialSet Apos Aneg :=
    mem_signomialSet_iff.mpr (hasSignedSupport_viroSignomial hdisj_ns hc h ht_pos)
  obtain ⟨δ, hδ_sol⟩ :=
    exists_nonneg_mem_decompSolSet_equiv hns hfull hD hAnegD e hft_supp h1
  have hδ_nn : ∀ j : Fin r, 0 ≤ δ j := nonneg_of_mem_decompSolSet hδ_sol
  let Δ : Fin r → Set (Fin n → ℝ) := fun j ↦ (e j).1
  have hΔ_simp : ∀ j : Fin r, Δ j ∈ dSimplices Apos := fun j ↦
    (mem_containingSimplices_iff.mp (e j).2).1
  have hAneg_Δ : ∀ j : Fin r, (Aneg : Set (Fin n → ℝ)) ⊆ Δ j := fun j ↦
    hns.subset_of_mem_containingSimplices hD hAnegD (e j).2
  obtain ⟨hJne, hft_sum, hq_star⟩ := sum_extendedCircuitComponent_eq_of_nonneg_mem_decompSolSet
    hns.apos_nonempty hΔ_simp hAneg_Δ hft_supp h1 hδ_sol
  let cft := nonsignedCoeff Apos Aneg ft
  have hcft_neg (b : ↥Aneg) :
      cft ⟨b.1, Finset.mem_union_right _ b.2⟩ =
        c ⟨b.1, Finset.mem_union_right _ b.2⟩ *
          t_star ^ h ⟨b.1, Finset.mem_union_right _ b.2⟩ := by
    dsimp [cft, ft]
    rw [nonsignedCoeff_apply, viroSignomial_def,
      signomialOfNonsigned_apply_of_mem_right hdisj_ns _ b.2, abs_neg,
      abs_of_pos (mem_posCoeffOrthant_iff.mp (viroCoeff_mem_posCoeffOrthant hc h ht_pos) _),
      viroCoeff_apply]
  let J := Finset.univ.filter fun j : Fin r ↦ 0 < δ j
  let q : Fin r → ↥Aneg → ℝ → RealSignomial n := fun j b t ↦
    (δ j * c ⟨b.1, Finset.mem_union_right _ b.2⟩) •
      ((∑ a ∈ polytopeVerticesFinset (e j).1,
          Finsupp.single a
            (t_star ^ h ⟨b.1, Finset.mem_union_right _ b.2⟩ *
              simplexBarycentricCoord (e j).1 b.1 a)) -
        Finsupp.single b.1 (t ^ h ⟨b.1, Finset.mem_union_right _ b.2⟩))
  have hq_split (j : Fin r) (b : ↥Aneg) (t : ℝ) :
      q j b t =
        extendedCircuitComponent (polytopeVerticesFinset (Δ j))
          (δ j * cft ⟨b.1, Finset.mem_union_right _ b.2⟩) b.1 +
          Finsupp.single b.1 (δ j * c ⟨b.1, Finset.mem_union_right _ b.2⟩ *
            (t_star ^ h ⟨b.1, Finset.mem_union_right _ b.2⟩ -
              t ^ h ⟨b.1, Finset.mem_union_right _ b.2⟩)) := by
    have hV : polytopeVerticesFinset (Δ j) = polytopeVerticesFinset (e j).1 := rfl
    rw [extendedCircuitComponent_def, hcft_neg b]
    ext a
    simp only [q, hV, Finsupp.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finsupp.coe_sub, Pi.sub_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
      simplexBarycentricCoord_def]
    have hif : (∑ x ∈ polytopeVerticesFinset (e j).1,
          if x = a then t_star ^ h ⟨b.1, Finset.mem_union_right _ b.2⟩ *
            vertexBarycentricCoord (polytopeVerticesFinset (e j).1) b.1 x else 0) =
        t_star ^ h ⟨b.1, Finset.mem_union_right _ b.2⟩ *
          ∑ x ∈ polytopeVerticesFinset (e j).1,
            if x = a then vertexBarycentricCoord (polytopeVerticesFinset (e j).1) b.1 x else 0 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
    rw [hif]
    split_ifs <;> ring
  have hsum_J_δ : ∑ j ∈ J, δ j = 1 := by
    have h1' := sum_eq_one_of_mem_decompSolSet hns.apos_nonempty hΔ_simp hAneg_Δ hft_supp h1 hδ_sol
    rw [← h1']
    exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ by
      rw [Finset.mem_filter] at hj
      exact le_antisymm (not_lt.mp fun hlt ↦ hj ⟨Finset.mem_univ j, hlt⟩) (hδ_nn j)
  refine ⟨δ, hδ_nn, hJne, fun t ht ht_le ↦ ⟨?_, fun j hj b ↦ ?_⟩⟩
  · have hq_sum : ∑ j ∈ J, ∑ b : ↥Aneg, q j b t =
        ft + ∑ b : ↥Aneg, Finsupp.single b.1 (c ⟨b.1, Finset.mem_union_right _ b.2⟩ *
          (t_star ^ h ⟨b.1, Finset.mem_union_right _ b.2⟩ -
            t ^ h ⟨b.1, Finset.mem_union_right _ b.2⟩)) := by
      simp_rw [hq_split, Finset.sum_add_distrib]
      rw [← hft_sum]; congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hfactor : ∀ j ∈ J,
          Finsupp.single b.1 (δ j * c ⟨b.1, Finset.mem_union_right _ b.2⟩ *
            (t_star ^ h ⟨b.1, Finset.mem_union_right _ b.2⟩ -
              t ^ h ⟨b.1, Finset.mem_union_right _ b.2⟩)) =
          δ j • Finsupp.single b.1 (c ⟨b.1, Finset.mem_union_right _ b.2⟩ *
            (t_star ^ h ⟨b.1, Finset.mem_union_right _ b.2⟩ -
              t ^ h ⟨b.1, Finset.mem_union_right _ b.2⟩)) := fun j _ ↦ by
        ext a; simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hfactor, ← Finset.sum_smul, hsum_J_δ, one_smul]
    rw [hq_sum]
    ext a
    rw [Finsupp.add_apply, Finsupp.finsetSum_apply]
    by_cases ha : a ∈ Apos ∪ Aneg
    · rcases Finset.mem_union.mp ha with ha_pos | ha_neg
      · have ha_notB : a ∉ Aneg := Finset.disjoint_left.mp hdisj_ns ha_pos
        have hh0 : h ⟨a, Finset.mem_union_left _ ha_pos⟩ = 0 :=
          (isLiftingHeight_iff.mp hh).2 _ ha_notB
        dsimp [ft]
        rw [viroSignomial_def, viroSignomial_def, signomialOfNonsigned_apply_of_mem_left _ ha_pos,
          signomialOfNonsigned_apply_of_mem_left _ ha_pos, viroCoeff_apply, viroCoeff_apply, hh0,
          Real.rpow_zero, Real.rpow_zero, Finset.sum_eq_zero fun b _ ↦
            Finsupp.single_eq_of_ne fun hb ↦ by subst hb; exact ha_notB b.2, add_zero]
      · dsimp [ft]
        rw [viroSignomial_def, viroSignomial_def,
          signomialOfNonsigned_apply_of_mem_right hdisj_ns _ ha_neg,
          signomialOfNonsigned_apply_of_mem_right hdisj_ns _ ha_neg,
          viroCoeff_apply, viroCoeff_apply]
        have hsum_single : ∑ x ∈ Aneg.attach, (Finsupp.single x.1
            (c ⟨x.1, Finset.mem_union_right _ x.2⟩ *
              (t_star ^ h ⟨x.1, Finset.mem_union_right _ x.2⟩ -
                t ^ h ⟨x.1, Finset.mem_union_right _ x.2⟩))) a =
            c ⟨a, Finset.mem_union_right _ ha_neg⟩ *
              (t_star ^ h ⟨a, Finset.mem_union_right _ ha_neg⟩ -
                t ^ h ⟨a, Finset.mem_union_right _ ha_neg⟩) := by
          rw [Finset.sum_eq_single ⟨a, ha_neg⟩
            (fun b _ hne ↦ Finsupp.single_eq_of_ne fun hb ↦ hne (Subtype.ext hb.symm))
            (fun hm ↦ absurd (Finset.mem_attach Aneg ⟨a, ha_neg⟩) hm), Finsupp.single_eq_same]
        rw [hsum_single]
        ring
    · have ha_notB : a ∉ Aneg := fun hmem ↦ ha (Finset.mem_union_right _ hmem)
      dsimp [ft]
      rw [viroSignomial_def, viroSignomial_def, signomialOfNonsigned_apply_of_notMem _ ha,
        signomialOfNonsigned_apply_of_notMem _ ha,
        Finset.sum_eq_zero fun b _ ↦
          Finsupp.single_eq_of_ne fun hb ↦ by subst hb; exact ha_notB b.2,
        add_zero]
  · have hqjb := hq_star j hj b
    have hδj : 0 < δ j := (Finset.mem_filter.mp hj).2
    have hcb_pos : 0 < c ⟨b.1, Finset.mem_union_right _ b.2⟩ := mem_posCoeffOrthant_iff.mp hc _
    have hpow_le : t ^ h ⟨b.1, Finset.mem_union_right _ b.2⟩ ≤
        t_star ^ h ⟨b.1, Finset.mem_union_right _ b.2⟩ :=
      Real.rpow_le_rpow ht.le ht_le ((isLiftingHeight_iff.mp hh).1 _ b.2).le
    have hdiff_nn : 0 ≤ δ j * c ⟨b.1, Finset.mem_union_right _ b.2⟩ *
        (t_star ^ h ⟨b.1, Finset.mem_union_right _ b.2⟩ -
          t ^ h ⟨b.1, Finset.mem_union_right _ b.2⟩) :=
      mul_nonneg (mul_nonneg hδj.le hcb_pos.le) (sub_nonneg.mpr hpow_le)
    have hss_star := hqjb.1
    have hss_t : HasSignedSupport (q j b t)
        (truncSupport (polytopeVerticesFinset (Δ j)) (Convex.minimalFace (Δ j) b.1)) {b.1} := by
      rw [hasSignedSupport_iff] at hss_star ⊢
      refine ⟨hss_star.1, fun a ha ↦ ?_, fun y hy ↦ ?_, fun x hx1 hx2 ↦ ?_⟩
      · have hne : a ≠ b.1 := fun heq ↦
          Finset.disjoint_right.mp hss_star.1 (Finset.mem_singleton_self b.1) (heq ▸ ha)
        rw [hq_split, Finsupp.add_apply, Finsupp.single_eq_of_ne hne, add_zero]
        exact hss_star.2.1 a ha
      · rw [Finset.mem_singleton.mp hy, hq_split, Finsupp.add_apply, Finsupp.single_eq_same]
        have hqb_star : extendedCircuitComponent (polytopeVerticesFinset (Δ j))
            (δ j * cft ⟨b.1, Finset.mem_union_right _ b.2⟩) b.1 b.1 =
            -(δ j * cft ⟨b.1, Finset.mem_union_right _ b.2⟩) :=
          extendedCircuitComponent_apply_self _
            (Finset.disjoint_right.mp (hdisj_ns.mono_left
              (polytopeVerticesFinset_subset_of_mem_dSimplices (hΔ_simp j))) b.2)
        rw [hqb_star, hcft_neg b]
        have hval : -(δ j * (c ⟨b.1, Finset.mem_union_right _ b.2⟩ *
              t_star ^ h ⟨b.1, Finset.mem_union_right _ b.2⟩)) +
            δ j * c ⟨b.1, Finset.mem_union_right _ b.2⟩ *
              (t_star ^ h ⟨b.1, Finset.mem_union_right _ b.2⟩ -
                t ^ h ⟨b.1, Finset.mem_union_right _ b.2⟩) =
            -(δ j * c ⟨b.1, Finset.mem_union_right _ b.2⟩ *
              t ^ h ⟨b.1, Finset.mem_union_right _ b.2⟩) := by ring
        rw [hval, neg_lt_zero]
        exact mul_pos (mul_pos hδj hcb_pos) (Real.rpow_pos_of_pos ht _)
      · have hne : x ≠ b.1 := fun heq ↦ hx2 (Finset.mem_singleton.mpr heq)
        rw [hq_split, Finsupp.add_apply, Finsupp.single_eq_of_ne hne, add_zero]
        exact hss_star.2.2.2 x hx1 hx2
    have hcirc : IsCircuitSignomial (q j b t) := by
      have hcirc_star := hqjb.2.1
      rw [isCircuitSignomial_iff_of_hasSignedSupport hss_star] at hcirc_star
      exact (isCircuitSignomial_iff_of_hasSignedSupport hss_t).mpr hcirc_star
    have hqt_star : q j b t_star = extendedCircuitComponent (polytopeVerticesFinset (Δ j))
        (δ j * cft ⟨b.1, Finset.mem_union_right _ b.2⟩) b.1 := by
      rw [hq_split, sub_self, mul_zero, Finsupp.single_zero, add_zero]
    have hineq : ∀ x ∈ Signomial.posOrthant n,
        evalSignomial (q j b t_star) x ≤ evalSignomial (q j b t) x := by
      intro x hx
      rw [hqt_star, hq_split, evalSignomial_add, evalSignomial_single]
      exact le_add_of_nonneg_right (mul_nonneg hdiff_nn (Signomial.monomialRpow_pos b.1 hx).le)
    have hcop_t : IsCopositive (q j b t) := isCopositive_iff.mpr fun x hx ↦
      (isCopositive_iff.mp hqjb.2.2.1 x hx).trans (hqt_star ▸ hineq x hx)
    exact ⟨hcirc, hcop_t, hineq⟩

/-- **Theorem B (introductory SONC theorem, relative-interior form)**
(`main.tex:272-274`): if $f \in \mathcal{S}_n$ has nonseparable
signed support $(\mathcal{A}_+(f), \mathcal{A}_-(f))$ with
$\mathcal{A}_-(f) \subseteq \mathrm{relint}(\mathrm{conv}(\mathcal{A}_+(f)))$, then $f$ is
copositive if and only if it admits a SONC decomposition, proved under standard Lean axioms. -/
theorem thm_alphabetic_sonc_relint {n : ℕ} [DecidableEq (Fin n → ℝ)] (f : RealSignomial n)
    (hns : IsNonseparable (posSupport f) (negSupport f))
    (hrelint : (negSupport f : Set (Fin n → ℝ)) ⊆
      intrinsicInterior ℝ (supportHull (posSupport f))) :
    IsCopositive f ↔ IsSONC f := by
  have hf_supp : f ∈ signomialSet (posSupport f) (negSupport f) :=
    mem_signomialSet_iff.mpr (by rw [hasSignedSupport_def]; exact ⟨rfl, rfl⟩)
  exact ⟨fun hcop ↦
      (isSONCSignedSupport_iff.mp (isSONCSignedSupport_of_isNonseparable_relint hns hrelint))
        f hf_supp hcop,
    IsSONC.isCopositive⟩

/-- **Theorem B (introductory SONC theorem for nonseparable signomials)**
(`main.tex:272-274`): if a signomial $f \in \mathcal{S}_n$ has
nonseparable signed support $(\mathcal{A}_+(f), \mathcal{A}_-(f))$ such that
$\mathcal{A}_-(f) \subseteq \mathrm{int}(\mathrm{conv}(\mathcal{A}_+(f)))$, then $f$ is
copositive if and only if it admits a SONC decomposition, proved under standard Lean axioms. -/
theorem thm_alphabetic_sonc {n : ℕ} [DecidableEq (Fin n → ℝ)] (f : RealSignomial n)
    (hns : IsNonseparable (posSupport f) (negSupport f))
    (hint : (negSupport f : Set (Fin n → ℝ)) ⊆ interior (supportHull (posSupport f))) :
    IsCopositive f ↔ IsSONC f :=
  thm_alphabetic_sonc_relint f hns (hint.trans interior_subset_intrinsicInterior)

end Theorem316AndTheoremB

end Papers.arxiv_2512_07373
