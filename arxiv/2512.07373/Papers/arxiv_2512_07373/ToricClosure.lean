module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisenda Feliu, Joan Ferrer, Máté L.
   Telek, "Copositivity, discriminants and nonseparable signed supports", arXiv:2512.07373 (v3),
   https://arxiv.org/abs/2512.07373. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.RealAlgebraic.PositiveDiscriminant
public import Papers.arxiv_2512_07373.CriticalSystems

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Convex.Exposed

/-!
# Toric Boundary Decomposition, Euclidean Closures, and Chamber Isotopy

Toric geometry of irrational/nonnegative affine toric cones, the Euclidean closure of the signed
$(\mathcal{A}_+, \mathcal{A}_-)$-discriminant via face truncations, compactness of positive zero
loci when negative exponents lie in the relative interior of $\mathrm{conv}(\mathcal{A}_+)$, and
chamber isotopy of positive zero loci, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_07373.toricMonomialMap`, `Papers.arxiv_2512_07373.posToricCone`,
  `Papers.arxiv_2512_07373.nonnegToricCone`, `Papers.arxiv_2512_07373.probSimplex`,
  `Papers.arxiv_2512_07373.isCompact_nonnegToricCone_inter_probSimplex`,
  `Papers.arxiv_2512_07373.exists_face_of_mem_nonnegToricCone_ne_zero`.
- `Papers.arxiv_2512_07373.nonClosedDiscPosSupport`,
  `Papers.arxiv_2512_07373.nonClosedDiscNegSupport`,
  `Papers.arxiv_2512_07373.nonClosedDiscSignomial`,
  `Papers.arxiv_2512_07373.nonClosedDiscCoeff`,
  `Papers.arxiv_2512_07373.not_isClosed_preimage_signedDiscriminant_nonClosedDisc`,
  `Papers.arxiv_2512_07373.restrictSignedCoeff_nonClosedDiscLimitCoeff_mem_signedDiscriminant`.
- `Papers.arxiv_2512_07373.restrictSignedCoeff`,
  `Papers.arxiv_2512_07373.faceSignedDiscriminantUnion`,
  `Papers.arxiv_2512_07373.isClosed_preimage_faceSignedDiscriminantUnion`,
  `Papers.arxiv_2512_07373.closure_signedDiscriminant_inter_posCoeffOrthant_subset`,
  `Papers.arxiv_2512_07373.isCompact_posZeroSet_of_negSupport_subset_intrinsicInterior`,
  `Papers.arxiv_2512_07373.isCompact_posZeroSet_of_negSupport_subset_interior`,
  `Papers.arxiv_2512_07373.exists_ne_zero_negSupport_of_tendsto_posZeroSet_nonempty`.
- `Papers.arxiv_2512_07373.nonempty_homeomorph_posZeroSet_of_sameComponent`.

## Source correspondence

Source: Elisenda Feliu, Joan Ferrer, Máté L. Telek, *Copositivity, discriminants and nonseparable
signed supports*, `arXiv:2512.07373v3` (`main.tex`, updated
2026-07-07).

- Eq. (2.12): `toricMonomialMap`, `posToricCone`, `nonnegToricCone`, `probSimplex`,
  `isCompact_nonnegToricCone_inter_probSimplex`, `exists_face_of_mem_nonnegToricCone_ne_zero`.
- Example 2.3: `nonClosedDiscSignomial`,
  `nonClosedDiscCoeff_mem_signedDiscriminant`, `tendsto_nonClosedDiscCoeff`,
  `nonClosedDiscLimitCoeff_notMem_signedDiscriminant`,
  `not_isClosed_preimage_signedDiscriminant_nonClosedDisc`,
  `restrictSignedCoeff_nonClosedDiscLimitCoeff_mem_signedDiscriminant`.
- Proposition 2.4 (Eq. (2.10), `main.tex:484-501`):
  `faceSignedDiscriminantUnion`, `isClosed_preimage_faceSignedDiscriminantUnion`,
  `closure_signedDiscriminant_inter_posCoeffOrthant_subset`,
  `isCompact_posZeroSet_of_negSupport_subset_intrinsicInterior`,
  `isCompact_posZeroSet_of_negSupport_subset_interior`,
  `exists_ne_zero_negSupport_of_tendsto_posZeroSet_nonempty`.
- Proposition 2.5: `nonempty_homeomorph_posZeroSet_of_sameComponent`.

## Formalization notes

None.
-/

public section

open Set Filter Topology Finset
open scoped BigOperators Pointwise Matrix RealInnerProductSpace

namespace Papers.arxiv_2512_07373

/-! ### 1. Toric monomial parameterization and Pir–Sottile boundary decomposition -/

section ToricBoundary

/-- Toric monomial parameterization
$\varphi_{\hat{A}}(u, x) = (u x^a)_{a \in \mathcal{A}} \in \mathbb{R}^{\mathcal{A}}$. -/
noncomputable def toricMonomialMap {n : ℕ} (A : Finset (Fin n → ℝ)) (u : ℝ)
    (x : Fin n → ℝ) : ↑A → ℝ := fun a ↦ u * Signomial.monomialRpow a.1 x

theorem toricMonomialMap_def {n : ℕ} (A : Finset (Fin n → ℝ)) (u : ℝ) (x : Fin n → ℝ) :
    toricMonomialMap A u x = fun a ↦ u * Signomial.monomialRpow a.1 x := by rfl

@[simp, grind =]
theorem toricMonomialMap_apply {n : ℕ} (A : Finset (Fin n → ℝ)) (u : ℝ) (x : Fin n → ℝ)
    (a : ↑A) : toricMonomialMap A u x a = u * Signomial.monomialRpow a.1 x := by rfl

theorem toricMonomialMap_smul {n : ℕ} (A : Finset (Fin n → ℝ)) (r u : ℝ) (x : Fin n → ℝ) :
    r • toricMonomialMap A u x = toricMonomialMap A (r * u) x := by ext a; simp [mul_assoc]

/-- Positive toric cone $(Y_{\hat{A}})_{>0} = \{\varphi_{\hat{A}}(u, x) \mid u > 0,\;
x \in \mathbb{R}^n_{>0}\} \subseteq \mathbb{R}^{\mathcal{A}}$. -/
def posToricCone {n : ℕ} (A : Finset (Fin n → ℝ)) : Set (↑A → ℝ) :=
  {y | ∃ u > 0, ∃ x ∈ Signomial.posOrthant n, y = toricMonomialMap A u x}

theorem posToricCone_def {n : ℕ} (A : Finset (Fin n → ℝ)) :
    posToricCone A =
      {y | ∃ u > 0, ∃ x ∈ Signomial.posOrthant n, y = toricMonomialMap A u x} := by rfl

@[simp, grind =]
theorem mem_posToricCone_iff {n : ℕ} {A : Finset (Fin n → ℝ)} {y : ↑A → ℝ} :
    y ∈ posToricCone A ↔
      ∃ u > 0, ∃ x ∈ Signomial.posOrthant n, y = toricMonomialMap A u x := Iff.rfl

theorem smul_mem_posToricCone {n : ℕ} {A : Finset (Fin n → ℝ)} {r : ℝ} (hr : 0 < r)
    {y : ↑A → ℝ} (hy : y ∈ posToricCone A) : r • y ∈ posToricCone A := by
  obtain ⟨u, hu, x, hx, rfl⟩ := mem_posToricCone_iff.mp hy
  exact ⟨r * u, mul_pos hr hu, x, hx, toricMonomialMap_smul A r u x⟩

/-- Nonnegative irrational affine toric cone
$(Y_{\hat{A}})_{\ge 0} = \overline{(Y_{\hat{A}})_{>0}} \subseteq \mathbb{R}^{\mathcal{A}}$. -/
def nonnegToricCone {n : ℕ} (A : Finset (Fin n → ℝ)) : Set (↑A → ℝ) := closure (posToricCone A)

theorem nonnegToricCone_def {n : ℕ} (A : Finset (Fin n → ℝ)) :
    nonnegToricCone A = closure (posToricCone A) := by rfl

theorem isClosed_nonnegToricCone {n : ℕ} (A : Finset (Fin n → ℝ)) :
    IsClosed (nonnegToricCone A) := isClosed_closure

theorem subset_nonnegToricCone {n : ℕ} (A : Finset (Fin n → ℝ)) :
    posToricCone A ⊆ nonnegToricCone A := subset_closure

theorem nonneg_of_mem_nonnegToricCone {n : ℕ} {A : Finset (Fin n → ℝ)} {y : ↑A → ℝ}
    (hy : y ∈ nonnegToricCone A) (a : ↑A) : 0 ≤ y a := by
  refine closure_minimal (s := posToricCone A) (t := {z : ↑A → ℝ | 0 ≤ z a}) (fun z hz ↦ ?_)
    (isClosed_le continuous_const (continuous_apply a)) hy
  obtain ⟨u, hu, x, hx, rfl⟩ := mem_posToricCone_iff.mp hz
  exact mul_nonneg hu.le (Signomial.monomialRpow_pos a.1 hx).le

/-- Probability simplex $\Delta_{I} = \{y \in \mathbb{R}^I \mid (\forall i,\; 0 \le y_i) \wedge
\sum_{i \in I} y_i = 1\}$. -/
def probSimplex (I : Type*) [Fintype I] : Set (I → ℝ) := {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1}

theorem probSimplex_def (I : Type*) [Fintype I] :
    probSimplex I = {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1} := by rfl

@[simp, grind =]
theorem mem_probSimplex_iff {I : Type*} [Fintype I] {y : I → ℝ} :
    y ∈ probSimplex I ↔ (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 := Iff.rfl

theorem ne_zero_of_mem_probSimplex {I : Type*} [Fintype I] {y : I → ℝ}
    (hy : y ∈ probSimplex I) : y ≠ 0 := by rintro rfl; have h := hy.2; simp at h

theorem isClosed_probSimplex (I : Type*) [Fintype I] : IsClosed (probSimplex I) := by
  have heq : probSimplex I =
      (⋂ i : I, {y : I → ℝ | 0 ≤ y i}) ∩ {y : I → ℝ | ∑ i : I, y i = 1} := by
    ext y; simp [probSimplex_def]
  rw [heq]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const)

theorem isCompact_probSimplex (I : Type*) [Fintype I] : IsCompact (probSimplex I) := by
  refine (isCompact_univ_pi fun _ : I ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_probSimplex I) fun y hy i _ ↦ ⟨hy.1 i, ?_⟩
  rw [← hy.2]; exact Finset.single_le_sum (fun j _ ↦ hy.1 j) (Finset.mem_univ i)

/-- The intersection $(Y_{\hat{A}})_{\ge 0} \cap \Delta_{m-1}$ is compact. -/
theorem isCompact_nonnegToricCone_inter_probSimplex {n : ℕ} (A : Finset (Fin n → ℝ)) :
    IsCompact (nonnegToricCone A ∩ probSimplex ↑A) :=
  (isCompact_probSimplex ↑A).inter_left (isClosed_nonnegToricCone A)

private lemma inner_symm_euclideanSpace {n : ℕ} (u v : Fin n → ℝ) :
    ⟪(EuclideanSpace.equiv (Fin n) ℝ).symm u, (EuclideanSpace.equiv (Fin n) ℝ).symm v⟫ =
      ∑ i : Fin n, u i * v i := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

private lemma normalized_toric_mem {n : ℕ} {A : Finset (Fin n → ℝ)} (hA : A.Nonempty)
    {x : Fin n → ℝ} (hx : x ∈ Signomial.posOrthant n) :
    let s : ℝ := ∑ a : ↑A, Signomial.monomialRpow a.1 x
    0 < s ∧ toricMonomialMap A s⁻¹ x ∈ nonnegToricCone A ∩ probSimplex ↑A := by
  obtain ⟨a₀, ha₀⟩ := hA; intro s
  have hs : 0 < s := Finset.sum_pos (fun a _ ↦ Signomial.monomialRpow_pos a.1 hx)
    ⟨⟨a₀, ha₀⟩, Finset.mem_univ _⟩
  refine ⟨hs, subset_nonnegToricCone _ ⟨s⁻¹, inv_pos.mpr hs, x, hx, rfl⟩,
    mem_probSimplex_iff.mpr ⟨fun a ↦ mul_nonneg (inv_nonneg.mpr hs.le)
      (Signomial.monomialRpow_pos a.1 hx).le, ?_⟩⟩
  simp only [toricMonomialMap_apply, ← Finset.mul_sum]; exact inv_mul_cancel₀ hs.ne'

/-- **Pir–Sottile toric boundary decomposition**: for every nonzero vector
$y \in (Y_{\hat{A}})_{\ge 0} \setminus \{0\}$, there exist a nonempty face $\Gamma$ of
$\mathrm{conv}(\mathcal{A})$, $u > 0$, and $x \in \mathbb{R}^n_{>0}$ such that $y_a = u x^a$ for
$a \in \Gamma \cap \mathcal{A}$ and $y_a = 0$ otherwise. -/
theorem exists_face_of_mem_nonnegToricCone_ne_zero {n : ℕ} {A : Finset (Fin n → ℝ)}
    {y : ↑A → ℝ} (hy : y ∈ nonnegToricCone A) (hy0 : y ≠ 0) :
    ∃ Γ : Set (Fin n → ℝ),
      Convex.IsFace (supportHull A) Γ ∧ Γ.Nonempty ∧
        ∃ u > 0, ∃ x ∈ Signomial.posOrthant n,
          (∀ a : ↑A, a.1 ∈ Γ → y a = u * Signomial.monomialRpow a.1 x) ∧
            ∀ a : ↑A, a.1 ∉ Γ → y a = 0 := by
  classical
  obtain ⟨yseq, hyseq_mem, hyseq_tend⟩ := mem_closure_iff_seq_limit.mp hy
  choose useq huseq xseq hxseq hyseq_eq using fun k ↦ mem_posToricCone_iff.mp (hyseq_mem k)
  have hy_nn : ∀ a : ↑A, 0 ≤ y a := nonneg_of_mem_nonnegToricCone hy
  have ⟨a₀, ha₀_pos⟩ : ∃ a₀ : ↑A, 0 < y a₀ := by
    by_contra hall; push Not at hall
    exact hy0 (funext fun a ↦ le_antisymm (hall a) (hy_nn a))
  let B : Set ↑A := {a : ↑A | 0 < y a}
  have hy_zero {b : ↑A} (hb : b ∉ B) : y b = 0 := le_antisymm (not_lt.mp hb) (hy_nn b)
  let e : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm
  let wseq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ e (coordLog (xseq k))
  have hyk_ratio (k : ℕ) (d : ↑A) : yseq k d / yseq k a₀ = Real.exp ⟪e (d.1 - a₀.1), wseq k⟫ := by
    rw [hyseq_eq k, toricMonomialMap_apply, toricMonomialMap_apply,
      mul_div_mul_left _ _ (huseq k).ne', monomialRpow_eq_exp_coordLog d.1 (hxseq k),
      monomialRpow_eq_exp_coordLog a₀.1 (hxseq k), ← Real.exp_sub]
    congr 1; dsimp [wseq, e]; rw [inner_symm_euclideanSpace, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [sub_mul]
  have hinner_B {a : ↑A} (ha : a ∈ B) :
      Tendsto (fun k ↦ ⟪e (a.1 - a₀.1), wseq k⟫) atTop (𝓝 (Real.log (y a / y a₀))) := by
    have hrat : Tendsto (fun k ↦ yseq k a / yseq k a₀) atTop (𝓝 (y a / y a₀)) :=
      ((tendsto_pi_nhds.mp hyseq_tend a).div (tendsto_pi_nhds.mp hyseq_tend a₀)
        ha₀_pos.ne').congr fun _ ↦ rfl
    refine ((Real.continuousAt_log (div_pos ha ha₀_pos).ne').tendsto.comp hrat).congr fun k ↦ ?_
    rw [Function.comp_apply, hyk_ratio k a, Real.log_exp]
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    Submodule.span ℝ {z | ∃ a ∈ B, z = e (a.1 - a₀.1)}
  let convSub : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    { carrier := {z | ∃ r : ℝ, Tendsto (fun k ↦ ⟪z, wseq k⟫) atTop (𝓝 r)}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨ru, hu⟩ ⟨rv, hv⟩ ↦
        ⟨ru + rv, by simpa only [inner_add_left] using (hu.add hv).congr fun _ ↦ rfl⟩
      smul_mem' := fun c _ ⟨ru, hu⟩ ↦
        ⟨c * ru, by simpa only [real_inner_smul_left] using
          (tendsto_const_nhds.mul hu).congr fun _ ↦ rfl⟩ }
  have hV_le : V ≤ convSub := Submodule.span_le.mpr fun _ ⟨a, ha, hz⟩ ↦
    hz ▸ ⟨Real.log (y a / y a₀), hinner_B ha⟩
  let bV := stdOrthonormalBasis ℝ V
  choose c_lim hc_lim using fun i : Fin (Module.finrank ℝ V) ↦ hV_le (bV i).2
  let w₀ : EuclideanSpace ℝ (Fin n) := ∑ i, c_lim i • (bV i : EuclideanSpace ℝ (Fin n))
  have hw_par_tend : Tendsto (fun k ↦ V.starProjection (wseq k)) atTop (𝓝 w₀) := by
    have hproj (k : ℕ) : V.starProjection (wseq k) =
        ∑ i, ⟪(bV i : EuclideanSpace ℝ (Fin n)), wseq k⟫ • (bV i : EuclideanSpace ℝ (Fin n)) := by
      rw [Submodule.starProjection_apply, bV.orthogonalProjectionOnto_apply_eq_sum,
        Submodule.coe_sum]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
    simp_rw [hproj]; exact tendsto_finsetSum _ fun i _ ↦ (hc_lim i).smul_const _
  have hinner_w₀ {a : ↑A} (ha : a ∈ B) : ⟪e (a.1 - a₀.1), w₀⟫ = Real.log (y a / y a₀) := by
    have haV : e (a.1 - a₀.1) ∈ V := Submodule.subset_span ⟨a, ha, rfl⟩
    have heq_k (k : ℕ) :
        ⟪e (a.1 - a₀.1), V.starProjection (wseq k)⟫ = ⟪e (a.1 - a₀.1), wseq k⟫ := by
      have horth : ⟪e (a.1 - a₀.1), Vᗮ.starProjection (wseq k)⟫ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal' V _).mp (Vᗮ.starProjection_apply_mem (wseq k)) _ haV
      conv_rhs => rw [← V.starProjection_add_starProjection_orthogonal (wseq k)]
      rw [inner_add_right, horth, add_zero]
    exact tendsto_nhds_unique
      (((continuous_const.inner continuous_id).continuousAt.tendsto.comp hw_par_tend).congr heq_k)
      (hinner_B ha)
  let Bcompl : Finset ↑A := Finset.univ.filter fun b : ↑A ↦ b ∉ B
  have hev_neg : ∀ b ∈ Bcompl,
      ∀ᶠ k in atTop, ⟪e (b.1 - a₀.1), Vᗮ.starProjection (wseq k)⟫ < 0 := fun b hb_mem ↦ by
    have hb : b ∉ B := (Finset.mem_filter.mp hb_mem).2
    let M : ℝ := ⟪e (b.1 - a₀.1), w₀⟫ - 1
    have hrat0 : Tendsto (fun k ↦ yseq k b / yseq k a₀) atTop (𝓝 0) := by
      have hd := (tendsto_pi_nhds.mp hyseq_tend b).div (tendsto_pi_nhds.mp hyseq_tend a₀)
        ha₀_pos.ne'
      rw [hy_zero hb, zero_div] at hd; exact hd.congr fun _ ↦ rfl
    filter_upwards [hrat0.eventually (gt_mem_nhds (Real.exp_pos M)),
      ((continuous_const.inner continuous_id).continuousAt.tendsto.comp hw_par_tend).eventually
        (lt_mem_nhds (show M < ⟪e (b.1 - a₀.1), w₀⟫ by dsimp [M]; linarith))] with k hk1 hk2
    dsimp only [Function.comp_apply, id_eq] at hk2
    rw [hyk_ratio k b, Real.exp_lt_exp,
      ← V.starProjection_add_starProjection_orthogonal (wseq k), inner_add_right] at hk1
    linarith
  obtain ⟨K, hK⟩ := ((Filter.eventually_all_finset Bcompl).mpr hev_neg).exists
  let v : EuclideanSpace ℝ (Fin n) := Vᗮ.starProjection (wseq K)
  let vCoord : Fin n → ℝ := EuclideanSpace.equiv (Fin n) ℝ v
  let l : StrongDual ℝ (Fin n → ℝ) :=
    ∑ i : Fin n, vCoord i • (ContinuousLinearMap.proj i : StrongDual ℝ (Fin n → ℝ))
  have hl_eq (z : Fin n → ℝ) : l z = ⟪e z, v⟫ := by
    rw [← (EuclideanSpace.equiv (Fin n) ℝ).symm_apply_apply v]
    dsimp [l, e]; rw [inner_symm_euclideanSpace]
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hl_on_B {a : ↑A} (ha : a ∈ B) : l a.1 = l a₀.1 := by
    have h0 : ⟪e (a.1 - a₀.1), v⟫ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' V v).mp (Vᗮ.starProjection_apply_mem (wseq K)) _
        (Submodule.subset_span ⟨a, ha, rfl⟩)
    rw [map_sub, inner_sub_left] at h0; rw [hl_eq, hl_eq]; linarith
  have hl_off_B {b : ↑A} (hb : b ∉ B) : l b.1 < l a₀.1 := by
    have hlt : ⟪e (b.1 - a₀.1), v⟫ < 0 := hK b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩)
    rw [map_sub, inner_sub_left] at hlt; rw [hl_eq, hl_eq]; linarith
  have hl_le_hull : ∀ z ∈ supportHull A, l z ≤ l a₀.1 := by
    rw [supportHull_def]
    refine convexHull_min (fun d hd ↦ ?_) ((convex_Iic (l a₀.1)).linear_preimage l.toLinearMap)
    by_cases hdB : (⟨d, hd⟩ : ↑A) ∈ B
    · exact (hl_on_B hdB).le
    · exact (hl_off_B hdB).le
  let Γ : Set (Fin n → ℝ) := l.toExposed (supportHull A)
  have hmem_Γ_iff (a : ↑A) : a.1 ∈ Γ ↔ a ∈ B :=
    ⟨fun haΓ ↦ by
      by_contra ha_notB
      exact not_le_of_gt (hl_off_B ha_notB) (haΓ.2 a₀.1 (subset_supportHull A a₀.2)),
     fun haB ↦ ⟨subset_supportHull A a.2, fun z hz ↦ (hl_on_B haB).symm ▸ hl_le_hull z hz⟩⟩
  let w₀Coord : Fin n → ℝ := EuclideanSpace.equiv (Fin n) ℝ w₀
  let u : ℝ := y a₀ * Real.exp (-⟪e a₀.1, w₀⟫)
  let x : Fin n → ℝ := coordExp w₀Coord
  refine ⟨Γ, fun _ ↦ ⟨l, rfl⟩, ⟨a₀.1, subset_supportHull A a₀.2, hl_le_hull⟩,
    u, mul_pos ha₀_pos (Real.exp_pos _), x, coordExp_mem_posOrthant w₀Coord, ?_, ?_⟩
  · intro a haΓ
    have haB : a ∈ B := (hmem_Γ_iff a).mp haΓ
    have hmon : Signomial.monomialRpow a.1 x = Real.exp ⟪e a.1, w₀⟫ := by
      rw [monomialRpow_coordExp]; congr 1
      rw [← (EuclideanSpace.equiv (Fin n) ℝ).symm_apply_apply w₀]
      exact (inner_symm_euclideanSpace a.1 w₀Coord).symm
    rw [hmon]; dsimp [u]
    calc y a = y a₀ * (y a / y a₀) := (mul_div_cancel₀ (y a) ha₀_pos.ne').symm
      _ = y a₀ * Real.exp (Real.log (y a / y a₀)) := by rw [Real.exp_log (div_pos haB ha₀_pos)]
      _ = y a₀ * Real.exp ⟪e (a.1 - a₀.1), w₀⟫ := by rw [← hinner_w₀ haB]
      _ = y a₀ * Real.exp (-⟪e a₀.1, w₀⟫) * Real.exp ⟪e a.1, w₀⟫ := by
          rw [mul_assoc, ← Real.exp_add, map_sub, inner_sub_left]; ring_nf
  · intro a haΓ
    exact hy_zero (mt (hmem_Γ_iff a).mpr haΓ)

end ToricBoundary

/-! ### 2. Non-closedness of the signed discriminant -/

section NonClosedDiscriminantExample

/-- Positive exponent support $\mathcal{A}_+ = \{(0, 0), (0, 1), (2, 0)\} \subseteq \mathbb{R}^2$
showing that $\nabla_{>0}(\mathcal{A}_+, \mathcal{A}_-)$ need not be closed in
$\mathbb{R}^{\mathcal{A}}_{>0}$. -/
noncomputable def nonClosedDiscPosSupport : Finset (Fin 2 → ℝ) := by
  classical exact {![0, 0], ![0, 1], ![2, 0]}

@[simp, grind =]
theorem mem_nonClosedDiscPosSupport_iff {a : Fin 2 → ℝ} :
    a ∈ nonClosedDiscPosSupport ↔ a = ![0, 0] ∨ a = ![0, 1] ∨ a = ![2, 0] := by
  classical simp [nonClosedDiscPosSupport]

/-- Negative exponent support $\mathcal{A}_- = \{(1, 0), (1, 1), (0, 2)\} \subseteq \mathbb{R}^2$
paired with `nonClosedDiscPosSupport`. -/
noncomputable def nonClosedDiscNegSupport : Finset (Fin 2 → ℝ) := by
  classical exact {![1, 0], ![1, 1], ![0, 2]}

@[simp, grind =]
theorem mem_nonClosedDiscNegSupport_iff {b : Fin 2 → ℝ} :
    b ∈ nonClosedDiscNegSupport ↔ b = ![1, 0] ∨ b = ![1, 1] ∨ b = ![0, 2] := by
  classical simp [nonClosedDiscNegSupport]

theorem disjoint_nonClosedDiscSupport :
    Disjoint nonClosedDiscPosSupport nonClosedDiscNegSupport := by
  rw [Finset.disjoint_left]; intro a ha hb
  rw [mem_nonClosedDiscPosSupport_iff] at ha; rw [mem_nonClosedDiscNegSupport_iff] at hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with h | h | h <;>
    simp [funext_iff, Fin.forall_fin_two] at h

private noncomputable def nonClosedDiscParamSignomial (ε : ℝ) : RealSignomial 2 :=
  Finsupp.single ![0, 0] (1 - ε) + Finsupp.single ![0, 1] (4 + ε) + Finsupp.single ![2, 0] 1 +
    Finsupp.single ![1, 0] (-(2 - ε)) + Finsupp.single ![1, 1] (-4) + Finsupp.single ![0, 2] (-5)

private lemma hasSignedSupport_nonClosedDiscParamSignomial {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) :
    HasSignedSupport (nonClosedDiscParamSignomial ε) nonClosedDiscPosSupport
      nonClosedDiscNegSupport := by
  rw [hasSignedSupport_iff]
  refine ⟨disjoint_nonClosedDiscSupport, fun a ha ↦ ?_, fun b hb ↦ ?_, fun x hx1 hx2 ↦ ?_⟩
  · rcases mem_nonClosedDiscPosSupport_iff.mp ha with rfl | rfl | rfl <;>
      simp [nonClosedDiscParamSignomial, funext_iff, Fin.forall_fin_two] <;> linarith
  · rcases mem_nonClosedDiscNegSupport_iff.mp hb with rfl | rfl | rfl <;>
      simp [nonClosedDiscParamSignomial, funext_iff, Fin.forall_fin_two]
    linarith
  · rw [mem_nonClosedDiscPosSupport_iff, not_or, not_or] at hx1
    rw [mem_nonClosedDiscNegSupport_iff, not_or, not_or] at hx2
    simp only [nonClosedDiscParamSignomial, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_eq_of_ne hx1.1, Finsupp.single_eq_of_ne hx1.2.1,
      Finsupp.single_eq_of_ne hx1.2.2, Finsupp.single_eq_of_ne hx2.1,
      Finsupp.single_eq_of_ne hx2.2.1, Finsupp.single_eq_of_ne hx2.2.2]; norm_num

private lemma evalSignomial_nonClosedDiscParamSignomial (ε : ℝ) (x : Fin 2 → ℝ) :
    evalSignomial (nonClosedDiscParamSignomial ε) x =
      (x 0 + x 1 - 1) * (x 0 - 5 * x 1 - 1 + ε) := by
  simp only [nonClosedDiscParamSignomial, evalSignomial_add, evalSignomial_single,
    Signomial.monomialRpow_def, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.rpow_zero, Real.rpow_one, Real.rpow_two]; ring

/-- One-parameter signomial family
$f_k = (1 - k^{-1}) + (4 + k^{-1}) x_2 + x_1^2 - (2 - k^{-1}) x_1 - 4 x_1 x_2 - 5 x_2^2$. -/
noncomputable def nonClosedDiscSignomial (k : ℝ) : RealSignomial 2 :=
  nonClosedDiscParamSignomial k⁻¹

theorem nonClosedDiscSignomial_def (k : ℝ) :
    nonClosedDiscSignomial k =
      Finsupp.single ![0, 0] (1 - k⁻¹) + Finsupp.single ![0, 1] (4 + k⁻¹) +
        Finsupp.single ![2, 0] 1 + Finsupp.single ![1, 0] (-(2 - k⁻¹)) +
        Finsupp.single ![1, 1] (-4) + Finsupp.single ![0, 2] (-5) := by rfl

/-- Limit signomial $f_\infty = 1 + 4 x_2 + x_1^2 - 2 x_1 - 4 x_1 x_2 - 5 x_2^2 =
(x_1 + x_2 - 1)(x_1 - 5 x_2 - 1)$. -/
noncomputable def nonClosedDiscLimitSignomial : RealSignomial 2 :=
  nonClosedDiscParamSignomial 0

theorem nonClosedDiscLimitSignomial_def :
    nonClosedDiscLimitSignomial =
      Finsupp.single ![0, 0] 1 + Finsupp.single ![0, 1] 4 + Finsupp.single ![2, 0] 1 +
        Finsupp.single ![1, 0] (-2) + Finsupp.single ![1, 1] (-4) +
        Finsupp.single ![0, 2] (-5) := by
  simp [nonClosedDiscLimitSignomial, nonClosedDiscParamSignomial]

/-- Factorization $f_k(x) = (x_1 + x_2 - 1)(x_1 - 5 x_2 - 1 + k^{-1})$ on $\mathbb{R}^2$. -/
theorem evalSignomial_nonClosedDiscSignomial (k : ℝ) (x : Fin 2 → ℝ) :
    evalSignomial (nonClosedDiscSignomial k) x = (x 0 + x 1 - 1) * (x 0 - 5 * x 1 - 1 + k⁻¹) :=
  evalSignomial_nonClosedDiscParamSignomial k⁻¹ x

/-- Factorization $f_\infty(x) = (x_1 + x_2 - 1)(x_1 - 5 x_2 - 1)$ on $\mathbb{R}^2$. -/
theorem evalSignomial_nonClosedDiscLimitSignomial (x : Fin 2 → ℝ) :
    evalSignomial nonClosedDiscLimitSignomial x = (x 0 + x 1 - 1) * (x 0 - 5 * x 1 - 1) := by
  have h := evalSignomial_nonClosedDiscParamSignomial 0 x; simp only [add_zero] at h; exact h

theorem hasSignedSupport_nonClosedDiscSignomial {k : ℝ} (hk : 1 < k) :
    HasSignedSupport (nonClosedDiscSignomial k) nonClosedDiscPosSupport
      nonClosedDiscNegSupport :=
  hasSignedSupport_nonClosedDiscParamSignomial (inv_nonneg.mpr (zero_lt_one.trans hk).le)
    (inv_lt_one_of_one_lt₀ hk)

theorem hasSignedSupport_nonClosedDiscLimitSignomial :
    HasSignedSupport nonClosedDiscLimitSignomial nonClosedDiscPosSupport
      nonClosedDiscNegSupport :=
  hasSignedSupport_nonClosedDiscParamSignomial le_rfl zero_lt_one

/-- Nonsigned coefficient vector $c_k = (1 - k^{-1}, 4 + k^{-1}, 1, 2 - k^{-1}, 4, 5)$. -/
noncomputable def nonClosedDiscCoeff [DecidableEq (Fin 2 → ℝ)] (k : ℝ) :
    ↑(nonClosedDiscPosSupport ∪ nonClosedDiscNegSupport) → ℝ :=
  nonsignedCoeff nonClosedDiscPosSupport nonClosedDiscNegSupport (nonClosedDiscSignomial k)

theorem nonClosedDiscCoeff_def [DecidableEq (Fin 2 → ℝ)] (k : ℝ) :
    nonClosedDiscCoeff k =
      nonsignedCoeff nonClosedDiscPosSupport nonClosedDiscNegSupport
        (nonClosedDiscSignomial k) := by rfl

/-- Limit nonsigned coefficient vector $c_\infty = (1, 4, 1, 2, 4, 5)$. -/
noncomputable def nonClosedDiscLimitCoeff [DecidableEq (Fin 2 → ℝ)] :
    ↑(nonClosedDiscPosSupport ∪ nonClosedDiscNegSupport) → ℝ :=
  nonsignedCoeff nonClosedDiscPosSupport nonClosedDiscNegSupport nonClosedDiscLimitSignomial

theorem nonClosedDiscLimitCoeff_def [DecidableEq (Fin 2 → ℝ)] :
    nonClosedDiscLimitCoeff =
      nonsignedCoeff nonClosedDiscPosSupport nonClosedDiscNegSupport
        nonClosedDiscLimitSignomial := by rfl

/-- For every $k > 1$, $(1 - \frac{1}{6k}, \frac{1}{6k}) \in \mathrm{Sing}_{>0}(f_k)$. -/
theorem singPoint_mem_posSingSet_nonClosedDiscSignomial {k : ℝ} (hk : 1 < k) :
    ![1 - (6 * k)⁻¹, (6 * k)⁻¹] ∈ posSingSet (nonClosedDiscSignomial k) := by
  have hk0 : (0 : ℝ) < k := zero_lt_one.trans hk
  have hinv_pos : (0 : ℝ) < (6 * k)⁻¹ := inv_pos.mpr (by positivity)
  have hinv_lt1 : (6 * k)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  rw [mem_posSingSet_iff]
  refine ⟨Signomial.mem_posOrthant_iff.mpr fun i ↦ ?_, ?_, fun i ↦ ?_⟩
  · fin_cases i
    · simpa using sub_pos.mpr hinv_lt1
    · simpa using hinv_pos
  · rw [evalSignomial_nonClosedDiscSignomial]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hk0.ne']; ring
  · fin_cases i <;>
    · simp only [nonClosedDiscSignomial_def, toricGrad_add, toricGrad_single,
        Signomial.monomialRpow_def, Fin.prod_univ_two, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Real.rpow_zero, Real.rpow_one, Real.rpow_two]
      field_simp [hk0.ne']; ring

private lemma nonsignedCoeff_mem_posCoeffOrthant_of_hasSignedSupport {n : ℕ}
    [DecidableEq (Fin n → ℝ)] {Apos Aneg : Finset (Fin n → ℝ)} {f : RealSignomial n}
    (hf : HasSignedSupport f Apos Aneg) :
    nonsignedCoeff Apos Aneg f ∈ posCoeffOrthant ↑(Apos ∪ Aneg) :=
  mem_posCoeffOrthant_iff.mpr fun a ↦ by
    rw [nonsignedCoeff_apply, abs_pos]
    rcases Finset.mem_union.mp a.2 with ha | hb
    · exact ((hasSignedSupport_iff.mp hf).2.1 a.1 ha).ne'
    · exact ((hasSignedSupport_iff.mp hf).2.2.1 a.1 hb).ne

/-- For every $k > 1$, $c_k \in \nabla_{>0}(\mathcal{A}_+, \mathcal{A}_-)$. -/
theorem nonClosedDiscCoeff_mem_signedDiscriminant [DecidableEq (Fin 2 → ℝ)]
    {k : ℝ} (hk : 1 < k) :
    nonClosedDiscCoeff k ∈
      signedDiscriminant nonClosedDiscPosSupport nonClosedDiscNegSupport := by
  have hf := hasSignedSupport_nonClosedDiscSignomial hk
  rw [mem_signedDiscriminant_iff, nonClosedDiscCoeff_def, signomialOfNonsigned_nonsignedCoeff hf]
  exact ⟨nonsignedCoeff_mem_posCoeffOrthant_of_hasSignedSupport hf,
    ![1 - (6 * k)⁻¹, (6 * k)⁻¹], singPoint_mem_posSingSet_nonClosedDiscSignomial hk⟩

theorem nonClosedDiscLimitCoeff_mem_posCoeffOrthant [DecidableEq (Fin 2 → ℝ)] :
    nonClosedDiscLimitCoeff ∈
      posCoeffOrthant ↑(nonClosedDiscPosSupport ∪ nonClosedDiscNegSupport) :=
  nonsignedCoeff_mem_posCoeffOrthant_of_hasSignedSupport
    hasSignedSupport_nonClosedDiscLimitSignomial

/-- As $k \to \infty$, $c_k \to c_\infty$ in $\mathbb{R}^{\mathcal{A}}$. -/
theorem tendsto_nonClosedDiscCoeff [DecidableEq (Fin 2 → ℝ)] :
    Tendsto nonClosedDiscCoeff atTop (𝓝 nonClosedDiscLimitCoeff) := by
  rw [tendsto_pi_nhds]; intro a
  simp only [nonClosedDiscCoeff_def, nonClosedDiscLimitCoeff_def, nonsignedCoeff_apply]
  refine continuous_abs.continuousAt.tendsto.comp ?_
  simp only [nonClosedDiscSignomial_def, nonClosedDiscLimitSignomial_def, Finsupp.coe_add,
    Pi.add_apply, Finsupp.single_apply]
  have hinv : Tendsto (fun k : ℝ ↦ k⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
  have hite {v : Fin 2 → ℝ} {g : ℝ → ℝ} {r : ℝ} (hg : Tendsto g atTop (𝓝 r)) :
      Tendsto (fun k : ℝ ↦ if v = a.1 then g k else 0) atTop (𝓝 (if v = a.1 then r else 0)) := by
    by_cases h : v = a.1 <;> simp [h, hg]
  exact (((((hite (by simpa using tendsto_const_nhds.sub hinv)).add
    (hite (by simpa using tendsto_const_nhds.add hinv))).add tendsto_const_nhds).add
    (hite (by simpa using (tendsto_const_nhds.sub hinv).neg))).add tendsto_const_nhds).add
    tendsto_const_nhds

/-- The limit signomial $f_\infty$ has no singular zero in $\mathbb{R}^2_{>0}$. -/
theorem posSingSet_nonClosedDiscLimitSignomial_eq_empty :
    posSingSet nonClosedDiscLimitSignomial = ∅ := by
  ext x; simp only [mem_posSingSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx _ hgrad
  have hx0 : 0 < x 0 := Signomial.mem_posOrthant_iff.mp hx 0
  have hx1 : 0 < x 1 := Signomial.mem_posOrthant_iff.mp hx 1
  have hg0 := hgrad 0; have hg1 := hgrad 1
  simp only [nonClosedDiscLimitSignomial_def, toricGrad_add, toricGrad_single,
    Signomial.monomialRpow_def, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.rpow_zero, Real.rpow_one, Real.rpow_two] at hg0 hg1
  have hl0 : 2 * x 0 - 2 - 4 * x 1 = 0 :=
    (mul_eq_zero.mp (show x 0 * (2 * x 0 - 2 - 4 * x 1) = 0 by linarith)).resolve_left hx0.ne'
  have hl1 : 4 - 4 * x 0 - 10 * x 1 = 0 :=
    (mul_eq_zero.mp (show x 1 * (4 - 4 * x 0 - 10 * x 1) = 0 by linarith)).resolve_left hx1.ne'
  linarith

theorem nonClosedDiscLimitCoeff_notMem_signedDiscriminant [DecidableEq (Fin 2 → ℝ)] :
    nonClosedDiscLimitCoeff ∉
      signedDiscriminant nonClosedDiscPosSupport nonClosedDiscNegSupport := by
  rw [mem_signedDiscriminant_iff, nonClosedDiscLimitCoeff_def,
    signomialOfNonsigned_nonsignedCoeff hasSignedSupport_nonClosedDiscLimitSignomial,
    posSingSet_nonClosedDiscLimitSignomial_eq_empty]
  rintro ⟨_, x, hx⟩; exact hx

/-- **Non-closedness of the signed discriminant**: $\nabla_{>0}(\mathcal{A}_+, \mathcal{A}_-)$ is
not closed in the subspace Euclidean topology of $\mathbb{R}^{\mathcal{A}}_{>0}$. -/
theorem not_isClosed_preimage_signedDiscriminant_nonClosedDisc [DecidableEq (Fin 2 → ℝ)] :
    ¬ IsClosed ((Subtype.val :
        posCoeffOrthant ↑(nonClosedDiscPosSupport ∪ nonClosedDiscNegSupport) → _) ⁻¹'
      signedDiscriminant nonClosedDiscPosSupport nonClosedDiscNegSupport) := by
  intro hcl
  have hgt (m : ℕ) : (1 : ℝ) < (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  let seqSub : ℕ → posCoeffOrthant ↑(nonClosedDiscPosSupport ∪ nonClosedDiscNegSupport) :=
    fun m ↦ ⟨nonClosedDiscCoeff ((m : ℝ) + 2),
      (mem_signedDiscriminant_iff.mp (nonClosedDiscCoeff_mem_signedDiscriminant (hgt m))).1⟩
  let limSub : posCoeffOrthant ↑(nonClosedDiscPosSupport ∪ nonClosedDiscNegSupport) :=
    ⟨nonClosedDiscLimitCoeff, nonClosedDiscLimitCoeff_mem_posCoeffOrthant⟩
  have htend : Tendsto (fun m : ℕ ↦ (seqSub m).1) atTop (𝓝 limSub.1) :=
    tendsto_nonClosedDiscCoeff.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact nonClosedDiscLimitCoeff_notMem_signedDiscriminant
    (hcl.mem_of_tendsto (tendsto_subtype_rng.mpr htend)
      (Filter.Eventually.of_forall fun m ↦ nonClosedDiscCoeff_mem_signedDiscriminant (hgt m)))

/-- Bottom edge face $\Gamma = \mathrm{conv}\{(0, 0), (2, 0)\} \subseteq \mathbb{R}^2$. -/
def nonClosedDiscBottomFace : Set (Fin 2 → ℝ) := convexHull ℝ {![0, 0], ![2, 0]}

theorem nonClosedDiscBottomFace_def :
    nonClosedDiscBottomFace = convexHull ℝ {![0, 0], ![2, 0]} := by rfl

private lemma snd_eq_zero_of_mem_nonClosedDiscBottomFace {z : Fin 2 → ℝ}
    (hz : z ∈ nonClosedDiscBottomFace) : z 1 = 0 := by
  have hsub : nonClosedDiscBottomFace ⊆ {w : Fin 2 → ℝ | w 1 = 0} := by
    rw [nonClosedDiscBottomFace_def]
    refine convexHull_min (fun w hw ↦ ?_) fun u hu v hv a b _ _ _ ↦ ?_
    · rcases hw with rfl | hw
      · rfl
      · rw [Set.mem_singleton_iff.mp hw]; rfl
    · simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
      rw [hu, hv]; ring
  exact hsub hz

/-- `nonClosedDiscBottomFace` is a nonempty face of
$\mathrm{conv}(\mathcal{A}_+ \cup \mathcal{A}_-)$. -/
theorem isFace_nonClosedDiscBottomFace [DecidableEq (Fin 2 → ℝ)] :
    Convex.IsFace (supportHull (nonClosedDiscPosSupport ∪ nonClosedDiscNegSupport))
      nonClosedDiscBottomFace := by
  intro _
  let l : StrongDual ℝ (Fin 2 → ℝ) := -ContinuousLinearMap.proj (1 : Fin 2)
  have hle : ∀ w ∈ supportHull (nonClosedDiscPosSupport ∪ nonClosedDiscNegSupport), l w ≤ 0 := by
    rw [supportHull_def]
    refine convexHull_min (fun a ha ↦ ?_) ((convex_Iic 0).linear_preimage l.toLinearMap)
    rw [Finset.mem_coe, Finset.mem_union, mem_nonClosedDiscPosSupport_iff,
      mem_nonClosedDiscNegSupport_iff] at ha
    rcases ha with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> simp [l]
  refine ⟨l, Subset.antisymm ?_ ?_⟩
  · have hsub : nonClosedDiscBottomFace ⊆
        supportHull (nonClosedDiscPosSupport ∪ nonClosedDiscNegSupport) := by
      rw [nonClosedDiscBottomFace_def, supportHull_def]
      refine convexHull_mono fun a ha ↦ ?_
      rcases ha with rfl | ha
      · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (by simp))
      · rw [Set.mem_singleton_iff.mp ha]
        exact Finset.mem_coe.mpr (Finset.mem_union_left _ (by simp))
    exact fun z hz ↦ ⟨hsub hz, fun w hw ↦ by
      simpa [l, snd_eq_zero_of_mem_nonClosedDiscBottomFace hz] using hle w hw⟩
  · rintro z ⟨hzP, hzmax⟩
    have hge0 : (0 : ℝ) ≤ -z 1 := by
      simpa [l] using hzmax ![0, 0] (subset_supportHull _ (Finset.mem_union_left _ (by simp)))
    have hz1 : z 1 = 0 := by have := hle z hzP; simp [l] at this; linarith
    have hz0_bounds : 0 ≤ z 0 ∧ z 0 ≤ 2 := by
      have hbox : supportHull (nonClosedDiscPosSupport ∪ nonClosedDiscNegSupport) ⊆
          {w : Fin 2 → ℝ | 0 ≤ w 0 ∧ w 0 ≤ 2} := by
        rw [supportHull_def]
        refine convexHull_min (fun a ha ↦ ?_) fun u hu v hv a b ha hb hab ↦ ?_
        · rw [Finset.mem_coe, Finset.mem_union, mem_nonClosedDiscPosSupport_iff,
            mem_nonClosedDiscNegSupport_iff] at ha
          rcases ha with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> norm_num
        · simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
          exact ⟨by nlinarith, by nlinarith⟩
      exact hbox hzP
    have heq : z = (1 - z 0 / 2) • (![0, 0] : Fin 2 → ℝ) + (z 0 / 2) • (![2, 0] : Fin 2 → ℝ) := by
      ext i; fin_cases i <;> simp [hz1]
    rw [heq, nonClosedDiscBottomFace_def]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Or.inl rfl))
      (subset_convexHull ℝ _ (Or.inr rfl)) (by linarith) (by linarith) (by ring)

/-- Explicit formula $f_\infty^\Gamma(x) = x_1^2 - 2 x_1 + 1$ for the bottom-face truncation. -/
theorem truncation_nonClosedDiscLimitSignomial_eq :
    truncation nonClosedDiscLimitSignomial nonClosedDiscBottomFace =
      Finsupp.single ![0, 0] 1 + Finsupp.single ![2, 0] 1 + Finsupp.single ![1, 0] (-2) := by
  have h00 : (![0, 0] : Fin 2 → ℝ) ∈ nonClosedDiscBottomFace := subset_convexHull ℝ _ (Or.inl rfl)
  have h20 : (![2, 0] : Fin 2 → ℝ) ∈ nonClosedDiscBottomFace := subset_convexHull ℝ _ (Or.inr rfl)
  have h10 : (![1, 0] : Fin 2 → ℝ) ∈ nonClosedDiscBottomFace := by
    have heq : (![1, 0] : Fin 2 → ℝ) =
        (1 / 2 : ℝ) • (![0, 0] : Fin 2 → ℝ) + (1 / 2 : ℝ) • (![2, 0] : Fin 2 → ℝ) := by
      ext i; fin_cases i <;> norm_num
    rw [heq, nonClosedDiscBottomFace_def]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Or.inl rfl))
      (subset_convexHull ℝ _ (Or.inr rfl)) (by norm_num) (by norm_num) (by norm_num)
  ext a
  by_cases ha : a ∈ nonClosedDiscBottomFace
  · rw [truncation_apply_of_mem _ ha]
    have hne {v : Fin 2 → ℝ} (hv : v 1 ≠ 0) : a ≠ v := fun h ↦
      hv (snd_eq_zero_of_mem_nonClosedDiscBottomFace (h ▸ ha))
    simp only [nonClosedDiscLimitSignomial_def, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_eq_of_ne (hne (v := ![0, 1]) (by norm_num)),
      Finsupp.single_eq_of_ne (hne (v := ![1, 1]) (by norm_num)),
      Finsupp.single_eq_of_ne (hne (v := ![0, 2]) (by norm_num))]; ring
  · rw [truncation_apply_of_notMem _ ha]
    simp only [Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_eq_of_ne (show a ≠ ![0, 0] from fun h ↦ ha (h ▸ h00)),
      Finsupp.single_eq_of_ne (show a ≠ ![2, 0] from fun h ↦ ha (h ▸ h20)),
      Finsupp.single_eq_of_ne (show a ≠ ![1, 0] from fun h ↦ ha (h ▸ h10))]; ring

theorem evalSignomial_truncation_nonClosedDiscLimitSignomial (x : Fin 2 → ℝ) :
    evalSignomial (truncation nonClosedDiscLimitSignomial nonClosedDiscBottomFace) x =
      (x 0) ^ 2 - 2 * x 0 + 1 := by
  rw [truncation_nonClosedDiscLimitSignomial_eq]
  simp only [evalSignomial_add, evalSignomial_single, Signomial.monomialRpow_def,
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.rpow_zero, Real.rpow_one,
    Real.rpow_two]; ring

/-- For every $x_2 > 0$, $(1, x_2) \in \mathrm{Sing}_{>0}(f_\infty^\Gamma)$. -/
theorem mem_posSingSet_truncation_nonClosedDiscLimitSignomial {x₂ : ℝ} (hx₂ : 0 < x₂) :
    ![1, x₂] ∈ posSingSet (truncation nonClosedDiscLimitSignomial nonClosedDiscBottomFace) := by
  rw [mem_posSingSet_iff]
  refine ⟨Signomial.mem_posOrthant_iff.mpr fun i ↦ by fin_cases i <;> simp [hx₂],
    by rw [evalSignomial_truncation_nonClosedDiscLimitSignomial]; norm_num, fun i ↦ ?_⟩
  rw [truncation_nonClosedDiscLimitSignomial_eq]
  fin_cases i <;>
  · simp only [toricGrad_add, toricGrad_single, Signomial.monomialRpow_def, Fin.prod_univ_two,
      Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Real.rpow_zero,
      Real.rpow_one, Real.rpow_two]; ring

end NonClosedDiscriminantExample

/-! ### 3. Euclidean closure of signed discriminants and compactness of positive zero sets -/

section ClosureAndCompactness

theorem truncSupport_union {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (Γ : Set (Fin n → ℝ)) :
    truncSupport (Apos ∪ Aneg) Γ = truncSupport Apos Γ ∪ truncSupport Aneg Γ := by
  ext a; simp [mem_truncSupport_iff, or_and_right]

/-- Natural coordinate projection
$\pi_\Gamma \colon R^{\mathcal{A}_+ \cup \mathcal{A}_-} \to
R^{\mathcal{A}_+^\Gamma \cup \mathcal{A}_-^\Gamma}$ onto a face truncation. -/
def restrictSignedCoeff {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (Γ : Set (Fin n → ℝ)) {R : Type*}
    (c : ↑(Apos ∪ Aneg) → R) : ↑(truncSupport Apos Γ ∪ truncSupport Aneg Γ) → R :=
  fun a ↦ restrictCoeff Γ c ⟨a.1, by rw [truncSupport_union]; exact a.2⟩

theorem restrictSignedCoeff_def {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (Γ : Set (Fin n → ℝ)) {R : Type*}
    (c : ↑(Apos ∪ Aneg) → R) :
    restrictSignedCoeff Γ c =
      fun a ↦ restrictCoeff Γ c ⟨a.1, by rw [truncSupport_union]; exact a.2⟩ := by rfl

@[simp, grind =]
theorem restrictSignedCoeff_apply {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (Γ : Set (Fin n → ℝ)) {R : Type*}
    (c : ↑(Apos ∪ Aneg) → R) (a : ↑(truncSupport Apos Γ ∪ truncSupport Aneg Γ)) :
    restrictSignedCoeff Γ c a =
      c ⟨a.1, by
        rcases Finset.mem_union.mp a.2 with h | h
        · exact Finset.mem_union_left _ (mem_truncSupport_iff.mp h).1
        · exact Finset.mem_union_right _ (mem_truncSupport_iff.mp h).1⟩ := by
  rw [restrictSignedCoeff_def]; exact restrictCoeff_apply Γ c _

theorem continuous_restrictSignedCoeff {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (Γ : Set (Fin n → ℝ)) {R : Type*} [TopologicalSpace R] :
    Continuous (restrictSignedCoeff (Apos := Apos) (Aneg := Aneg) Γ (R := R)) :=
  continuous_pi fun a ↦ by simp only [restrictSignedCoeff_apply]; exact continuous_apply _

theorem signomialOfNonsigned_restrictSignedCoeff {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (Γ : Set (Fin n → ℝ)) (c : ↑(Apos ∪ Aneg) → ℝ) :
    signomialOfNonsigned (truncSupport Apos Γ) (truncSupport Aneg Γ) (restrictSignedCoeff Γ c) =
      truncation (signomialOfNonsigned Apos Aneg c) Γ := by
  ext x
  by_cases hxΓ : x ∈ Γ
  · rw [truncation_apply_of_mem _ hxΓ]
    by_cases hxA : x ∈ Apos ∪ Aneg
    · have hxT : x ∈ truncSupport Apos Γ ∪ truncSupport Aneg Γ := by
        rw [← truncSupport_union]; exact mem_truncSupport_iff.mpr ⟨hxA, hxΓ⟩
      have h1 := signomialOfNonsigned_apply_mem (truncSupport Apos Γ) (truncSupport Aneg Γ)
        (restrictSignedCoeff Γ c) ⟨x, hxT⟩
      have h2 := signomialOfNonsigned_apply_mem Apos Aneg c ⟨x, hxA⟩
      dsimp only at h1 h2; rw [h1, h2, restrictSignedCoeff_apply]
      congr 1; simp [signVec_def, hxΓ]
    · have hxNotT : x ∉ truncSupport Apos Γ ∪ truncSupport Aneg Γ := by
        rw [← truncSupport_union, mem_truncSupport_iff]; exact fun h ↦ hxA h.1
      rw [signomialOfNonsigned_apply_of_notMem _ hxNotT,
        signomialOfNonsigned_apply_of_notMem _ hxA]
  · rw [truncation_apply_of_notMem _ hxΓ]
    exact signomialOfNonsigned_apply_of_notMem _ <| by
      rw [← truncSupport_union, mem_truncSupport_iff]; exact fun h ↦ hxΓ h.2

/-- For `nonClosedDiscLimitCoeff`, restricting to `nonClosedDiscBottomFace` lands in the
truncated signed discriminant $\nabla_{>0}(\mathcal{A}_+^\Gamma, \mathcal{A}_-^\Gamma)$. -/
theorem restrictSignedCoeff_nonClosedDiscLimitCoeff_mem_signedDiscriminant
    [DecidableEq (Fin 2 → ℝ)] :
    restrictSignedCoeff nonClosedDiscBottomFace nonClosedDiscLimitCoeff ∈
      signedDiscriminant (truncSupport nonClosedDiscPosSupport nonClosedDiscBottomFace)
        (truncSupport nonClosedDiscNegSupport nonClosedDiscBottomFace) := by
  rw [mem_signedDiscriminant_iff, signomialOfNonsigned_restrictSignedCoeff,
    nonClosedDiscLimitCoeff_def,
    signomialOfNonsigned_nonsignedCoeff hasSignedSupport_nonClosedDiscLimitSignomial]
  exact ⟨mem_posCoeffOrthant_iff.mpr fun a ↦ by
      rw [restrictSignedCoeff_apply]
      exact mem_posCoeffOrthant_iff.mp nonClosedDiscLimitCoeff_mem_posCoeffOrthant _,
    ![1, 1], mem_posSingSet_truncation_nonClosedDiscLimitSignomial zero_lt_one⟩

/-- Union of preimages of face-truncated signed discriminants inside
$\mathbb{R}^{\mathcal{A}}_{>0}$:
$\bigcup_{\Gamma \neq \varnothing} \pi_\Gamma^{-1}(\nabla_{>0}(\mathcal{A}_+^\Gamma,
\mathcal{A}_-^\Gamma))$. -/
def faceSignedDiscriminantUnion {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) : Set (↑(Apos ∪ Aneg) → ℝ) :=
  {c ∈ posCoeffOrthant ↑(Apos ∪ Aneg) |
    ∃ Γ : Set (Fin n → ℝ),
      Convex.IsFace (supportHull (Apos ∪ Aneg)) Γ ∧ Γ.Nonempty ∧
        restrictSignedCoeff Γ c ∈
          signedDiscriminant (truncSupport Apos Γ) (truncSupport Aneg Γ)}

theorem faceSignedDiscriminantUnion_def {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) :
    faceSignedDiscriminantUnion Apos Aneg =
      {c ∈ posCoeffOrthant ↑(Apos ∪ Aneg) |
        ∃ Γ : Set (Fin n → ℝ),
          Convex.IsFace (supportHull (Apos ∪ Aneg)) Γ ∧ Γ.Nonempty ∧
            restrictSignedCoeff Γ c ∈
              signedDiscriminant (truncSupport Apos Γ) (truncSupport Aneg Γ)} := by rfl

@[simp, grind =]
theorem mem_faceSignedDiscriminantUnion_iff {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} {c : ↑(Apos ∪ Aneg) → ℝ} :
    c ∈ faceSignedDiscriminantUnion Apos Aneg ↔
      c ∈ posCoeffOrthant ↑(Apos ∪ Aneg) ∧
        ∃ Γ : Set (Fin n → ℝ),
          Convex.IsFace (supportHull (Apos ∪ Aneg)) Γ ∧ Γ.Nonempty ∧
            restrictSignedCoeff Γ c ∈
              signedDiscriminant (truncSupport Apos Γ) (truncSupport Aneg Γ) := Iff.rfl

theorem mem_faceSignedDiscriminantUnion_iff_positiveADiscriminantUnion {n : ℕ}
    [DecidableEq (Fin n → ℝ)] {Apos Aneg : Finset (Fin n → ℝ)} {c : ↑(Apos ∪ Aneg) → ℝ}
    (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg)) :
    c ∈ faceSignedDiscriminantUnion Apos Aneg ↔
      signedCoeffOfNonsigned Apos Aneg c ∈
        Signomial.positiveADiscriminantUnion (Apos ∪ Aneg) := by
  rw [mem_faceSignedDiscriminantUnion_iff, and_iff_right hc,
    Signomial.mem_positiveADiscriminantUnion_iff]
  refine exists_congr fun Γ ↦ ?_
  rw [Convex.isFace_iff, supportHull_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [mem_signedDiscriminant_iff, Signomial.mem_truncatedSingularDiscriminant_iff,
    and_iff_right (signedCoeffOfNonsigned_mem_nonzeroCoeffSpace hc),
    and_iff_right (mem_posCoeffOrthant_iff.mpr fun a ↦ by
      rw [restrictSignedCoeff_apply]; exact mem_posCoeffOrthant_iff.mp hc _),
    signomialOfNonsigned_restrictSignedCoeff]
  refine exists_congr fun x ↦ ?_
  rw [mem_posSingSet_iff, ← isPosSingularZero_iff]
  exact isPosSingularZero_truncation_signomialOfNonsigned_iff Apos Aneg Γ c x

/-- Every limit in $\mathbb{R}^{\mathcal{A}}_{>0}$ of points in
$\nabla_{>0}(\mathcal{A}_+, \mathcal{A}_-)$ (for $\mathcal{A} \neq \varnothing$) belongs to
`faceSignedDiscriminantUnion Apos Aneg`. -/
theorem mem_faceSignedDiscriminantUnion_of_mem_closure_signedDiscriminant {n : ℕ}
    [DecidableEq (Fin n → ℝ)] {Apos Aneg : Finset (Fin n → ℝ)}
    (hA : (Apos ∪ Aneg).Nonempty) {c : ↑(Apos ∪ Aneg) → ℝ}
    (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg))
    (hcl : c ∈ closure (signedDiscriminant Apos Aneg)) :
    c ∈ faceSignedDiscriminantUnion Apos Aneg := by
  classical
  obtain ⟨cseq, hcseq_mem, hcseq_tend⟩ := mem_closure_iff_seq_limit.mp hcl
  choose _ xseq hxseq using fun k ↦ mem_signedDiscriminant_iff.mp (hcseq_mem k)
  have hxseq_pos (k : ℕ) : xseq k ∈ Signomial.posOrthant n := (mem_posSingSet_iff.mp (hxseq k)).1
  let sseq : ℕ → ℝ := fun k ↦ ∑ a : ↑(Apos ∪ Aneg), Signomial.monomialRpow a.1 (xseq k)
  let yseq : ℕ → (↑(Apos ∪ Aneg) → ℝ) := fun k ↦
    toricMonomialMap (Apos ∪ Aneg) (sseq k)⁻¹ (xseq k)
  have hnorm (k : ℕ) := normalized_toric_mem hA (hxseq_pos k)
  have hcrit_k (k : ℕ) : critMatrix Apos Aneg *ᵥ (fun a ↦ cseq k a * yseq k a) = 0 := by
    have h0 : critSystem Apos Aneg (cseq k) (xseq k) = 0 :=
      (critSystem_eq_zero_iff (hxseq_pos k)).mpr (hxseq k)
    rw [critSystem_eq_critMatrix_mulVec] at h0
    have hsmul : (fun a : ↑(Apos ∪ Aneg) ↦ cseq k a * yseq k a) =
        (sseq k)⁻¹ • fun a : ↑(Apos ∪ Aneg) ↦
          cseq k a * Signomial.monomialRpow a.1 (xseq k) := by
      ext a; simp only [yseq, toricMonomialMap_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsmul, Matrix.mulVec_smul, h0, smul_zero]
  obtain ⟨y, hy_mem, φ, hφ_mono, hy_tend⟩ :=
    (isCompact_nonnegToricCone_inter_probSimplex (Apos ∪ Aneg)).tendsto_subseq fun k ↦ (hnorm k).2
  have hprod_tend :
      Tendsto (fun k ↦ fun a : ↑(Apos ∪ Aneg) ↦ cseq (φ k) a * yseq (φ k) a)
        atTop (𝓝 fun a : ↑(Apos ∪ Aneg) ↦ c a * y a) :=
    tendsto_pi_nhds.mpr fun a ↦
      ((tendsto_pi_nhds.mp (hcseq_tend.comp hφ_mono.tendsto_atTop) a).mul
        (tendsto_pi_nhds.mp hy_tend a)).congr fun _ ↦ rfl
  have hmat_cont : Continuous (fun v : ↑(Apos ∪ Aneg) → ℝ ↦ critMatrix Apos Aneg *ᵥ v) :=
    continuous_pi fun _ ↦ continuous_finsetSum _ fun a _ ↦
      continuous_const.mul (continuous_apply a)
  have hcrit_lim : critMatrix Apos Aneg *ᵥ (fun a ↦ c a * y a) = 0 :=
    tendsto_nhds_unique ((hmat_cont.continuousAt.tendsto.comp hprod_tend).congr
      fun k ↦ hcrit_k (φ k)) tendsto_const_nhds
  obtain ⟨Γ, hΓ_face, hΓ_ne, u, hu_pos, x, hx_pos, hy_on, hy_off⟩ :=
    exists_face_of_mem_nonnegToricCone_ne_zero hy_mem.1 (ne_zero_of_mem_probSimplex hy_mem.2)
  refine mem_faceSignedDiscriminantUnion_iff.mpr ⟨hc, Γ, hΓ_face, hΓ_ne, ?_⟩
  rw [mem_signedDiscriminant_iff, signomialOfNonsigned_restrictSignedCoeff]
  refine ⟨mem_posCoeffOrthant_iff.mpr fun a ↦ by
      rw [restrictSignedCoeff_apply]; exact mem_posCoeffOrthant_iff.mp hc _,
    x, mem_posSingSet_iff.mpr ⟨hx_pos, ?_, ?_⟩⟩
  · have hrow0 := congrFun hcrit_lim 0
    simp only [critMatrix_def, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.cases_zero,
      one_mul, Pi.zero_apply] at hrow0
    have heval : u * evalSignomial (truncation (signomialOfNonsigned Apos Aneg c) Γ) x =
        ∑ a : ↑(Apos ∪ Aneg), signVec Apos Aneg a * (c a * y a) := by
      classical
      rw [evalSignomial_truncation_signomialOfNonsigned_eq,
        Signomial.signomialTruncEval_eq_sum_ite, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [signedCoeffOfNonsigned_apply]
      by_cases haΓ : a.1 ∈ Γ
      · simp [haΓ, hy_on a haΓ]; ring
      · simp [haΓ, hy_off a haΓ]
    rw [hrow0] at heval
    exact (mul_eq_zero.mp heval).resolve_left hu_pos.ne'
  · intro i
    have hrowi := congrFun hcrit_lim i.succ
    simp only [critMatrix_def, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.cases_succ,
      Pi.zero_apply] at hrowi
    have hsub : (truncation (signomialOfNonsigned Apos Aneg c) Γ).support ⊆ Apos ∪ Aneg := by
      intro d hd; have hd0 := Finsupp.mem_support_iff.mp hd; by_contra hnot
      by_cases hdΓ : d ∈ Γ
      · rw [truncation_apply_of_mem _ hdΓ, signomialOfNonsigned_apply_of_notMem c hnot] at hd0
        exact hd0 rfl
      · rw [truncation_apply_of_notMem _ hdΓ] at hd0; exact hd0 rfl
    have hgrad : u * toricGrad (truncation (signomialOfNonsigned Apos Aneg c) Γ) x i =
        ∑ a : ↑(Apos ∪ Aneg), a.1 i * signVec Apos Aneg a * (c a * y a) := by
      rw [toricGrad_eq_sum_support, Finset.sum_subset hsub
        (fun d _ hd ↦ by simp [Finsupp.notMem_support_iff.mp hd]),
        ← Finset.sum_attach (Apos ∪ Aneg)
          (fun d ↦ truncation (signomialOfNonsigned Apos Aneg c) Γ d * d i *
            Signomial.monomialRpow d x),
        Finset.mul_sum]
      change ∑ a : ↑(Apos ∪ Aneg),
          u * (truncation (signomialOfNonsigned Apos Aneg c) Γ a.1 * a.1 i *
            Signomial.monomialRpow a.1 x) = _
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases haΓ : a.1 ∈ Γ
      · rw [truncation_apply_of_mem _ haΓ, signomialOfNonsigned_apply_mem, hy_on a haΓ]; ring
      · rw [truncation_apply_of_notMem _ haΓ, hy_off a haΓ]; ring
    rw [hrowi] at hgrad
    exact (mul_eq_zero.mp hgrad).resolve_left hu_pos.ne'

/-- **Relative closedness of the face-discriminant union**:
$\bigcup_{\Gamma \neq \varnothing} \pi_\Gamma^{-1}(\nabla_{>0}(\mathcal{A}_+^\Gamma,
\mathcal{A}_-^\Gamma))$ is closed in the Euclidean subspace topology of
$\mathbb{R}^{\mathcal{A}}_{>0}$. -/
theorem isClosed_preimage_faceSignedDiscriminantUnion {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) :
    IsClosed ((Subtype.val : posCoeffOrthant ↑(Apos ∪ Aneg) → _) ⁻¹'
      faceSignedDiscriminantUnion Apos Aneg) := by
  classical
  have hP : Convex.IsPolytope (supportHull (Apos ∪ Aneg)) := isPolytope_supportHull (Apos ∪ Aneg)
  let W : Set (posCoeffOrthant ↑(Apos ∪ Aneg)) :=
    ⋃ Γ ∈ hP.nonemptyFacesFinset,
      (fun c : posCoeffOrthant ↑(Apos ∪ Aneg) ↦
        restrictSignedCoeff (Apos := Apos) (Aneg := Aneg) Γ c.1) ⁻¹'
        closure (signedDiscriminant (truncSupport Apos Γ) (truncSupport Aneg Γ))
  have hW_closed : IsClosed W :=
    isClosed_biUnion_finset fun Γ _ ↦
      isClosed_closure.preimage ((continuous_restrictSignedCoeff Γ).comp continuous_subtype_val)
  suffices heq : ((Subtype.val : posCoeffOrthant ↑(Apos ∪ Aneg) → _) ⁻¹'
      faceSignedDiscriminantUnion Apos Aneg) = W by rwa [heq]
  ext ⟨c, hc⟩
  simp only [Set.mem_preimage, mem_faceSignedDiscriminantUnion_iff, and_iff_right hc, W,
    Set.mem_iUnion]
  refine ⟨fun ⟨Γ, hΓ, hΓne, hmem⟩ ↦
      ⟨Γ, (hP.mem_nonemptyFacesFinset_iff).mpr ⟨hΓ, hΓne⟩, subset_closure hmem⟩,
    fun ⟨Γ, hΓ_fin, hcl⟩ ↦ ?_⟩
  obtain ⟨hΓ, hΓne⟩ := (hP.mem_nonemptyFacesFinset_iff).mp hΓ_fin
  have hΓ_exp : IsExposed ℝ (convexHull ℝ ((Apos ∪ Aneg : Finset (Fin n → ℝ)) : Set _)) Γ := by
    rwa [Convex.isFace_iff, supportHull_def] at hΓ
  obtain ⟨a₀, ha₀A, ha₀Γ⟩ := Signomial.exists_mem_of_isExposed_convexHull hΓ_exp hΓne
  have hB_ne : (truncSupport Apos Γ ∪ truncSupport Aneg Γ).Nonempty := by
    rw [← truncSupport_union]; exact ⟨a₀, mem_truncSupport_iff.mpr ⟨ha₀A, ha₀Γ⟩⟩
  have hc_Γ : restrictSignedCoeff Γ c ∈
      posCoeffOrthant ↑(truncSupport Apos Γ ∪ truncSupport Aneg Γ) :=
    mem_posCoeffOrthant_iff.mpr fun a ↦ by
      rw [restrictSignedCoeff_apply]; exact mem_posCoeffOrthant_iff.mp hc _
  obtain ⟨_, Γ', hΓ'_face, hΓ'_ne, hmem'⟩ := mem_faceSignedDiscriminantUnion_iff.mp
    (mem_faceSignedDiscriminantUnion_of_mem_closure_signedDiscriminant hB_ne hc_Γ hcl)
  have hHull_Γ : supportHull (truncSupport Apos Γ ∪ truncSupport Aneg Γ) = Γ := by
    rw [← truncSupport_union, supportHull_def, truncSupport_def]
    exact Signomial.convexHull_filter_eq_of_isExposed hΓ_exp
  rw [hHull_Γ] at hΓ'_face
  refine ⟨Γ', hΓ.trans hP hΓ'_face, hΓ'_ne, ?_⟩
  rw [mem_signedDiscriminant_iff, signomialOfNonsigned_restrictSignedCoeff] at hmem' ⊢
  rw [signomialOfNonsigned_restrictSignedCoeff] at hmem'
  have htrunc_iter :
      truncation (truncation (signomialOfNonsigned Apos Aneg c) Γ) Γ' =
        truncation (signomialOfNonsigned Apos Aneg c) Γ' := by
    ext d; by_cases hd : d ∈ Γ'
    · rw [truncation_apply_of_mem _ hd, truncation_apply_of_mem _ (hΓ'_face.subset hd),
        truncation_apply_of_mem _ hd]
    · rw [truncation_apply_of_notMem _ hd, truncation_apply_of_notMem _ hd]
  rw [htrunc_iter] at hmem'
  exact ⟨mem_posCoeffOrthant_iff.mpr fun a ↦ by
    rw [restrictSignedCoeff_apply]; exact mem_posCoeffOrthant_iff.mp hc _, hmem'.2⟩

theorem closure_faceSignedDiscriminantUnion_inter_posCoeffOrthant {n : ℕ}
    [DecidableEq (Fin n → ℝ)] (Apos Aneg : Finset (Fin n → ℝ)) :
    posCoeffOrthant ↑(Apos ∪ Aneg) ∩ closure (faceSignedDiscriminantUnion Apos Aneg) =
      faceSignedDiscriminantUnion Apos Aneg := by
  obtain ⟨T, hT_closed, hT_eq⟩ := isClosed_induced_iff.mp
    (isClosed_preimage_faceSignedDiscriminantUnion Apos Aneg)
  refine Subset.antisymm (fun c ⟨hc, hcl⟩ ↦ ?_) (fun c hc ↦ ⟨hc.1, subset_closure hc⟩)
  have hsub : faceSignedDiscriminantUnion Apos Aneg ⊆ T := fun d hd ↦ by
    have hd_pre : (⟨d, hd.1⟩ : posCoeffOrthant ↑(Apos ∪ Aneg)) ∈
        Subtype.val ⁻¹' faceSignedDiscriminantUnion Apos Aneg := hd
    rwa [← hT_eq] at hd_pre
  have hc_pre : (⟨c, hc⟩ : posCoeffOrthant ↑(Apos ∪ Aneg)) ∈ Subtype.val ⁻¹' T :=
    closure_minimal hsub hT_closed hcl
  rwa [hT_eq] at hc_pre

theorem signedDiscriminant_subset_faceSignedDiscriminantUnion {n : ℕ}
    [DecidableEq (Fin n → ℝ)] {Apos Aneg : Finset (Fin n → ℝ)}
    (hA : (Apos ∪ Aneg).Nonempty) :
    signedDiscriminant Apos Aneg ⊆ faceSignedDiscriminantUnion Apos Aneg :=
  fun _ hc ↦ mem_faceSignedDiscriminantUnion_of_mem_closure_signedDiscriminant hA
    (mem_signedDiscriminant_iff.mp hc).1 (subset_closure hc)

theorem closure_signedDiscriminant_inter_posCoeffOrthant_subset {n : ℕ}
    [DecidableEq (Fin n → ℝ)] {Apos Aneg : Finset (Fin n → ℝ)}
    (hA : (Apos ∪ Aneg).Nonempty) :
    posCoeffOrthant ↑(Apos ∪ Aneg) ∩ closure (signedDiscriminant Apos Aneg) ⊆
      faceSignedDiscriminantUnion Apos Aneg :=
  fun _ ⟨hc, hcl⟩ ↦ mem_faceSignedDiscriminantUnion_of_mem_closure_signedDiscriminant hA hc hcl

/-- **Compactness of positive zero sets under relative-interior containment**: if
$\mathcal{A} = \mathcal{A}_+ \cup \mathcal{A}_-$ is full dimensional and
$\mathcal{A}_- \subseteq \mathrm{relint}(\mathrm{conv}(\mathcal{A}_+))$, then for every
$f \in \mathcal{S}(\mathcal{A}_+, \mathcal{A}_-)$ the positive zero set $V_{>0}(f)$ is compact. -/
theorem isCompact_posZeroSet_of_negSupport_subset_intrinsicInterior {n : ℕ}
    [DecidableEq (Fin n → ℝ)] {Apos Aneg : Finset (Fin n → ℝ)}
    (hfull : IsFullDim (Apos ∪ Aneg))
    (hint : (Aneg : Set (Fin n → ℝ)) ⊆ intrinsicInterior ℝ (supportHull Apos))
    {f : RealSignomial n} (hf : f ∈ signomialSet Apos Aneg) :
    IsCompact (posZeroSet f) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact (Set.toFinite (posZeroSet f)).isCompact
  · rw [mem_signomialSet_iff] at hf
    have hAne : (Apos ∪ Aneg).Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hdim := isFullDim_iff.mp hfull
      rw [hemp, supportDim_eq_affineDim_coe, Finset.coe_empty, Convex.affineDim_empty] at hdim
      omega
    have hHull_eq : supportHull (Apos ∪ Aneg) = supportHull Apos := by
      rw [supportHull_def, supportHull_def]
      refine Subset.antisymm (convexHull_min (fun z hz ↦ ?_) (convex_convexHull ℝ _))
        (convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_left))
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hz) with hz_pos | hz_neg
      · exact subset_convexHull ℝ _ hz_pos
      · exact intrinsicInterior_subset (by simpa only [supportHull_def] using hint hz_neg)
    rw [isCompact_iff_isSeqCompact]
    intro xseq hxseq
    have hxseq_pos (k : ℕ) : xseq k ∈ Signomial.posOrthant n := (mem_posZeroSet_iff.mp (hxseq k)).1
    have hxseq_zero (k : ℕ) : evalSignomial f (xseq k) = 0 := (mem_posZeroSet_iff.mp (hxseq k)).2
    obtain ⟨a₀_val, ha₀_mem⟩ := hAne
    let a₀ : ↑(Apos ∪ Aneg) := ⟨a₀_val, ha₀_mem⟩
    let sseq : ℕ → ℝ := fun k ↦ ∑ a : ↑(Apos ∪ Aneg), Signomial.monomialRpow a.1 (xseq k)
    let yseq : ℕ → (↑(Apos ∪ Aneg) → ℝ) := fun k ↦
      toricMonomialMap (Apos ∪ Aneg) (sseq k)⁻¹ (xseq k)
    have hnorm (k : ℕ) := normalized_toric_mem (⟨a₀_val, ha₀_mem⟩ : (Apos ∪ Aneg).Nonempty)
      (hxseq_pos k)
    have hyseq_eval (k : ℕ) : ∑ a : ↑(Apos ∪ Aneg), f a.1 * yseq k a = 0 := by
      have hev := hxseq_zero k
      rw [evalSignomial_eq_sum_support, hf.support_eq,
        ← Finset.sum_attach (Apos ∪ Aneg) (fun d ↦ f d * Signomial.monomialRpow d (xseq k))] at hev
      have hpull : (∑ a : ↑(Apos ∪ Aneg), f a.1 * yseq k a) =
          (sseq k)⁻¹ * ∑ a : ↑(Apos ∪ Aneg), f a.1 * Signomial.monomialRpow a.1 (xseq k) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by simp [yseq]; ring
      rw [hpull]; change (sseq k)⁻¹ * ∑ a ∈ (Apos ∪ Aneg).attach, _ = 0; rw [hev, mul_zero]
    obtain ⟨y, hy_mem, φ, hφ_mono, hy_tend⟩ :=
      (isCompact_nonnegToricCone_inter_probSimplex (Apos ∪ Aneg)).tendsto_subseq fun k ↦ (hnorm k).2
    have hy_eval : ∑ a : ↑(Apos ∪ Aneg), f a.1 * y a = 0 := by
      have hcont : Continuous (fun z : ↑(Apos ∪ Aneg) → ℝ ↦ ∑ a, f a.1 * z a) :=
        continuous_finsetSum _ fun a _ ↦ continuous_const.mul (continuous_apply a)
      exact tendsto_nhds_unique
        ((hcont.continuousAt.tendsto.comp hy_tend).congr fun k ↦ hyseq_eval (φ k))
        tendsto_const_nhds
    obtain ⟨Γ, hΓ_face, hΓ_ne, u, hu_pos, x, hx_pos, hy_on, hy_off⟩ :=
      exists_face_of_mem_nonnegToricCone_ne_zero hy_mem.1 (ne_zero_of_mem_probSimplex hy_mem.2)
    have htrunc_zero : evalSignomial (truncation f Γ) x = 0 := by
      have hsub : (truncation f Γ).support ⊆ Apos ∪ Aneg := by
        intro d hd; have hd0 := Finsupp.mem_support_iff.mp hd; by_contra hnot
        have hf0 : f d = 0 := (hasSignedSupport_iff.mp hf).2.2.2 d
          (Finset.notMem_union.mp hnot).1 (Finset.notMem_union.mp hnot).2
        by_cases hdΓ : d ∈ Γ
        · rw [truncation_apply_of_mem _ hdΓ, hf0] at hd0; exact hd0 rfl
        · rw [truncation_apply_of_notMem _ hdΓ] at hd0; exact hd0 rfl
      have hmul : u * evalSignomial (truncation f Γ) x = ∑ a : ↑(Apos ∪ Aneg), f a.1 * y a := by
        rw [evalSignomial_eq_sum_support, Finset.sum_subset hsub
            (fun d _ hd ↦ by simp [Finsupp.notMem_support_iff.mp hd]),
          ← Finset.sum_attach (Apos ∪ Aneg)
            (fun d ↦ truncation f Γ d * Signomial.monomialRpow d x), Finset.mul_sum]
        change ∑ a : ↑(Apos ∪ Aneg),
            u * (truncation f Γ a.1 * Signomial.monomialRpow a.1 x) = _
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases haΓ : a.1 ∈ Γ
        · rw [truncation_apply_of_mem _ haΓ, hy_on a haΓ]; ring
        · rw [truncation_apply_of_notMem _ haΓ, hy_off a haΓ]; ring
      rw [hy_eval] at hmul; exact (mul_eq_zero.mp hmul).resolve_left hu_pos.ne'
    have hΓ_full : Γ = supportHull (Apos ∪ Aneg) := by
      by_contra hΓ_ne_full
      have hΓ_exp : IsExposed ℝ (supportHull (Apos ∪ Aneg)) Γ := Convex.isFace_iff.mp hΓ_face
      have hΓ_exp' : IsExposed ℝ (convexHull ℝ ((Apos ∪ Aneg : Finset _) : Set _)) Γ := by
        rwa [supportHull_def] at hΓ_exp
      have hAneg_disj : ∀ b ∈ Aneg, b ∉ Γ := fun b hb hbΓ ↦
        hΓ_ne_full (IsExposed.eq_of_mem_intrinsicInterior hΓ_exp hbΓ (hHull_eq.symm ▸ hint hb))
      obtain ⟨p, hpA, hpΓ⟩ := Signomial.exists_mem_of_isExposed_convexHull hΓ_exp' hΓ_ne
      have hfp : 0 < f p := (hasSignedSupport_iff.mp hf).2.1 p
        ((Finset.mem_union.mp hpA).resolve_right fun hp_neg ↦ hAneg_disj p hp_neg hpΓ)
      have hp_supp : p ∈ (truncation f Γ).support := by
        rw [Finsupp.mem_support_iff, truncation_apply_of_mem _ hpΓ]; exact hfp.ne'
      have hpos_eval : 0 < evalSignomial (truncation f Γ) x := by
        rw [evalSignomial_eq_sum_support]
        refine Finset.sum_pos' (fun d _ ↦ ?_) ⟨p, hp_supp, ?_⟩
        · by_cases hdΓ : d ∈ Γ
          · rw [truncation_apply_of_mem _ hdΓ]
            have hfd_nn : 0 ≤ f d := by
              by_contra hlt; push Not at hlt
              exact hAneg_disj d ((hasSignedSupport_def _ _ _ ▸ hf).2 ▸ mem_negSupport_iff.mpr hlt)
                hdΓ
            exact mul_nonneg hfd_nn (Signomial.monomialRpow_pos d hx_pos).le
          · rw [truncation_apply_of_notMem _ hdΓ, zero_mul]
        · rw [truncation_apply_of_mem _ hpΓ]
          exact mul_pos hfp (Signomial.monomialRpow_pos p hx_pos)
      exact hpos_eval.ne' htrunc_zero
    have hy_all (a : ↑(Apos ∪ Aneg)) : y a = u * Signomial.monomialRpow a.1 x :=
      hy_on a (hΓ_full ▸ subset_supportHull _ a.2)
    have hlog_diff {a : Fin n → ℝ} (ha : a ∈ Apos ∪ Aneg) :
        Tendsto (fun k ↦ ∑ i : Fin n, (a i - a₀.1 i) * coordLog (xseq (φ k)) i)
          atTop (𝓝 (∑ i : Fin n, (a i - a₀.1 i) * coordLog x i)) := by
      let aSub : ↑(Apos ∪ Aneg) := ⟨a, ha⟩
      have hy0_pos : 0 < y a₀ := by
        rw [hy_all a₀]; exact mul_pos hu_pos (Signomial.monomialRpow_pos a₀.1 hx_pos)
      have hya_pos : 0 < y aSub := by
        rw [hy_all aSub]; exact mul_pos hu_pos (Signomial.monomialRpow_pos a hx_pos)
      have hrat : Tendsto (fun k ↦ yseq (φ k) aSub / yseq (φ k) a₀) atTop (𝓝 (y aSub / y a₀)) :=
        ((tendsto_pi_nhds.mp hy_tend aSub).div (tendsto_pi_nhds.mp hy_tend a₀)
          hy0_pos.ne').congr fun _ ↦ rfl
      have hlog := (Real.continuousAt_log (div_pos hya_pos hy0_pos).ne').tendsto.comp hrat
      have hlim_eq : Real.log (y aSub / y a₀) = ∑ i : Fin n, (a i - a₀.1 i) * coordLog x i := by
        rw [hy_all aSub, hy_all a₀, mul_div_mul_left _ _ hu_pos.ne',
          monomialRpow_eq_exp_coordLog a hx_pos, monomialRpow_eq_exp_coordLog a₀.1 hx_pos,
          ← Real.exp_sub, Real.log_exp, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hlim_eq] at hlog
      refine hlog.congr fun k ↦ ?_
      simp only [Function.comp_apply, yseq, toricMonomialMap_apply]
      rw [mul_div_mul_left _ _ (inv_ne_zero (hnorm (φ k)).1.ne'),
        monomialRpow_eq_exp_coordLog a (hxseq_pos (φ k)),
        monomialRpow_eq_exp_coordLog a₀.1 (hxseq_pos (φ k)),
        ← Real.exp_sub, Real.log_exp, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    let convSub : Submodule ℝ (Fin n → ℝ) :=
      { carrier := {v | Tendsto (fun k ↦ ∑ i : Fin n, v i * coordLog (xseq (φ k)) i)
          atTop (𝓝 (∑ i : Fin n, v i * coordLog x i))}
        zero_mem' := by simp
        add_mem' := fun {v₁ v₂} hv₁ hv₂ ↦ by
          change Tendsto _ atTop _
          simpa only [Pi.add_apply, add_mul, Finset.sum_add_distrib] using hv₁.add hv₂
        smul_mem' := fun r {v} hv ↦ by
          change Tendsto _ atTop _
          simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] using
            (tendsto_const_nhds (x := r)).mul hv }
    have hvspan_le :
        vectorSpan ℝ ((Apos ∪ Aneg : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) ≤ convSub := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a₁, ha₁, a₂, ha₂, rfl⟩
      have h1 : a₁ - a₀.1 ∈ convSub := hlog_diff ha₁
      have h2 : a₂ - a₀.1 ∈ convSub := hlog_diff ha₂
      simpa [vsub_eq_sub] using convSub.sub_mem h1 h2
    have hvspan_top :
        vectorSpan ℝ ((Apos ∪ Aneg : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [Module.finrank_fin_fun, ← Convex.affineDim_def, ← supportDim_eq_affineDim_coe]
      exact isFullDim_iff.mp hfull
    have hlog_tend : Tendsto (fun k ↦ coordLog (xseq (φ k))) atTop (𝓝 (coordLog x)) := by
      refine tendsto_pi_nhds.mpr fun j ↦ ?_
      have hj : (Pi.single j (1 : ℝ) : Fin n → ℝ) ∈ convSub :=
        hvspan_le (hvspan_top.symm ▸ Submodule.mem_top)
      simpa [convSub, Pi.single_apply] using hj
    have hx_tend : Tendsto (xseq ∘ φ) atTop (𝓝 x) := by
      have hexp := ((continuous_coordExp n).tendsto (coordLog x)).comp hlog_tend
      rw [coordExp_coordLog hx_pos] at hexp
      exact hexp.congr fun k ↦ coordExp_coordLog (hxseq_pos (φ k))
    have hx_zero : evalSignomial f x = 0 :=
      tendsto_nhds_unique ((((continuousOn_evalSignomial f).continuousAt
        ((Signomial.isOpen_posOrthant n).mem_nhds hx_pos)).tendsto.comp hx_tend).congr
        fun k ↦ hxseq_zero (φ k)) tendsto_const_nhds
    exact ⟨x, mem_posZeroSet_iff.mpr ⟨hx_pos, hx_zero⟩, φ, hφ_mono, hx_tend⟩

theorem isCompact_preimage_posZeroSet_of_negSupport_subset_intrinsicInterior {n : ℕ}
    [DecidableEq (Fin n → ℝ)] {Apos Aneg : Finset (Fin n → ℝ)}
    (hfull : IsFullDim (Apos ∪ Aneg))
    (hint : (Aneg : Set (Fin n → ℝ)) ⊆ intrinsicInterior ℝ (supportHull Apos))
    {f : RealSignomial n} (hf : f ∈ signomialSet Apos Aneg) :
    IsCompact ((Subtype.val : Signomial.posOrthant n → _) ⁻¹' posZeroSet f) := by
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
    Set.inter_eq_right.mpr (fun _ hx ↦ (mem_posZeroSet_iff.mp hx).1)]
  exact isCompact_posZeroSet_of_negSupport_subset_intrinsicInterior hfull hint hf

/-- **Compactness of positive zero sets under interior containment**: if
$\mathcal{A} = \mathcal{A}_+ \cup \mathcal{A}_-$ is full dimensional and
$\mathcal{A}_- \subseteq \mathrm{int}(\mathrm{conv}(\mathcal{A}_+))$, then for every
$f \in \mathcal{S}(\mathcal{A}_+, \mathcal{A}_-)$ the positive zero set $V_{>0}(f)$ is compact. -/
theorem isCompact_posZeroSet_of_negSupport_subset_interior {n : ℕ}
    [DecidableEq (Fin n → ℝ)] {Apos Aneg : Finset (Fin n → ℝ)}
    (hfull : IsFullDim (Apos ∪ Aneg))
    (hint : (Aneg : Set (Fin n → ℝ)) ⊆ interior (supportHull Apos))
    {f : RealSignomial n} (hf : f ∈ signomialSet Apos Aneg) :
    IsCompact (posZeroSet f) :=
  isCompact_posZeroSet_of_negSupport_subset_intrinsicInterior hfull
    (hint.trans interior_subset_intrinsicInterior) hf

theorem isCompact_preimage_posZeroSet_of_negSupport_subset_interior {n : ℕ}
    [DecidableEq (Fin n → ℝ)] {Apos Aneg : Finset (Fin n → ℝ)}
    (hfull : IsFullDim (Apos ∪ Aneg))
    (hint : (Aneg : Set (Fin n → ℝ)) ⊆ interior (supportHull Apos))
    {f : RealSignomial n} (hf : f ∈ signomialSet Apos Aneg) :
    IsCompact ((Subtype.val : Signomial.posOrthant n → _) ⁻¹' posZeroSet f) :=
  isCompact_preimage_posZeroSet_of_negSupport_subset_intrinsicInterior hfull
    (hint.trans interior_subset_intrinsicInterior) hf

/-- **Proposition 2.4(iii) (non-vanishing negative-support limit coefficient)**
(`main.tex:496-498`): for disjoint finite sets
$\mathcal{A}_+, \mathcal{A}_- \subseteq \mathbb{R}^n$ with $\mathcal{A} = \mathcal{A}_+ \cup
\mathcal{A}_- \neq \varnothing$, if $\gamma_k \in \mathbb{R}^{\mathcal{A}}_{>0}$ converges to
$c \in \mathbb{R}^{\mathcal{A}}_{\ge 0}$ satisfying $c_a \neq 0$ for all
$a \in \mathrm{vert}(\mathrm{conv}(\mathcal{A}))$, and every signomial
$f_k \in \mathcal{S}(\mathcal{A}_+, \mathcal{A}_-)$ with nonsigned coefficients $\gamma_k$
satisfies $V_{>0}(f_k) \neq \varnothing$, then $c_b \neq 0$ for some $b \in \mathcal{A}_-$,
proved under standard Lean axioms. -/
theorem exists_ne_zero_negSupport_of_tendsto_posZeroSet_nonempty {n : ℕ}
    [DecidableEq (Fin n → ℝ)] {Apos Aneg : Finset (Fin n → ℝ)} (hdisj : Disjoint Apos Aneg)
    (hA : (Apos ∪ Aneg).Nonempty) {γ : ℕ → ↑(Apos ∪ Aneg) → ℝ}
    (hγ : ∀ k, γ k ∈ posCoeffOrthant ↑(Apos ∪ Aneg))
    {c : ↑(Apos ∪ Aneg) → ℝ} (hc_nn : ∀ a, 0 ≤ c a) (htend : Tendsto γ atTop (𝓝 c))
    (hvert : ∀ a : ↑(Apos ∪ Aneg),
      a.1 ∈ polytopeVertices (supportHull (Apos ∪ Aneg)) → c a ≠ 0)
    (hne : ∀ k, (posZeroSet (signomialOfNonsigned Apos Aneg (γ k))).Nonempty) :
    ∃ b : ↑Aneg, c ⟨b.1, Finset.mem_union_right _ b.2⟩ ≠ 0 := by
  classical
  choose xseq hxseq using hne
  have hxseq_pos (k : ℕ) : xseq k ∈ Signomial.posOrthant n := (mem_posZeroSet_iff.mp (hxseq k)).1
  have hxseq_zero (k : ℕ) : evalSignomial (signomialOfNonsigned Apos Aneg (γ k)) (xseq k) = 0 :=
    (mem_posZeroSet_iff.mp (hxseq k)).2
  let sseq : ℕ → ℝ := fun k ↦ ∑ a : ↑(Apos ∪ Aneg), Signomial.monomialRpow a.1 (xseq k)
  let yseq : ℕ → (↑(Apos ∪ Aneg) → ℝ) := fun k ↦
    toricMonomialMap (Apos ∪ Aneg) (sseq k)⁻¹ (xseq k)
  have hnorm (k : ℕ) := normalized_toric_mem hA (hxseq_pos k)
  have hsum_k (k : ℕ) : ∑ a : ↑(Apos ∪ Aneg), signVec Apos Aneg a * (γ k a * yseq k a) = 0 := by
    have hf_k := hasSignedSupport_signomialOfNonsigned hdisj (hγ k)
    have hpull : (∑ a : ↑(Apos ∪ Aneg), signVec Apos Aneg a * (γ k a * yseq k a)) =
        (sseq k)⁻¹ * evalSignomial (signomialOfNonsigned Apos Aneg (γ k)) (xseq k) := by
      rw [evalSignomial_eq_sum_support, hf_k.support_eq,
        ← Finset.sum_attach (Apos ∪ Aneg) (fun d ↦
          signomialOfNonsigned Apos Aneg (γ k) d * Signomial.monomialRpow d (xseq k)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      change signVec Apos Aneg a * (γ k a * yseq k a) =
        (sseq k)⁻¹ * (signomialOfNonsigned Apos Aneg (γ k) a.1 *
          Signomial.monomialRpow a.1 (xseq k))
      dsimp only [yseq]; rw [signomialOfNonsigned_apply_mem, toricMonomialMap_apply]; ring
    rw [hpull, hxseq_zero k, mul_zero]
  obtain ⟨y, hy_mem, φ, hφ_mono, hy_tend⟩ :=
    (isCompact_nonnegToricCone_inter_probSimplex (Apos ∪ Aneg)).tendsto_subseq fun k ↦ (hnorm k).2
  have hsum_lim : ∑ a : ↑(Apos ∪ Aneg), signVec Apos Aneg a * (c a * y a) = 0 := by
    have hprod_tend :
        Tendsto (fun k ↦ ∑ a : ↑(Apos ∪ Aneg), signVec Apos Aneg a * (γ (φ k) a * yseq (φ k) a))
          atTop (𝓝 (∑ a : ↑(Apos ∪ Aneg), signVec Apos Aneg a * (c a * y a))) :=
      tendsto_finsetSum _ fun a _ ↦ tendsto_const_nhds.mul
        ((tendsto_pi_nhds.mp (htend.comp hφ_mono.tendsto_atTop) a).mul
          (tendsto_pi_nhds.mp hy_tend a))
    exact tendsto_nhds_unique (hprod_tend.congr fun k ↦ hsum_k (φ k)) tendsto_const_nhds
  obtain ⟨Γ, hΓ_face, hΓ_ne, u, hu_pos, x, hx_pos, hy_on, _⟩ :=
    exists_face_of_mem_nonnegToricCone_ne_zero hy_mem.1 (ne_zero_of_mem_probSimplex hy_mem.2)
  by_contra hneg0
  push Not at hneg0
  have hext_ne : ((supportHull (Apos ∪ Aneg)).extremePoints ℝ ∩ Γ).Nonempty := by
    by_contra hemp
    have hext := hΓ_face.eq_convexHull_extremePoints (isPolytope_supportHull (Apos ∪ Aneg))
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, convexHull_empty] at hext
    exact hΓ_ne.ne_empty hext
  obtain ⟨v, hv_ext, hv_Γ⟩ := hext_ne
  have hv_mem : v ∈ Apos ∪ Aneg :=
    polytopeVertices_supportHull_subset (Apos ∪ Aneg) (mem_polytopeVertices_iff.mpr hv_ext)
  let vSub : ↑(Apos ∪ Aneg) := ⟨v, hv_mem⟩
  have hv_pos_c : 0 < c vSub :=
    lt_of_le_of_ne (hc_nn vSub) (hvert vSub (mem_polytopeVertices_iff.mpr hv_ext)).symm
  have hv_not_neg : v ∉ Aneg := fun hv_neg ↦
    (hvert vSub (mem_polytopeVertices_iff.mpr hv_ext)) (hneg0 ⟨v, hv_neg⟩)
  have hv_sign : signVec Apos Aneg vSub = 1 :=
    signVec_of_mem_left ((Finset.mem_union.mp hv_mem).resolve_right hv_not_neg)
  have hy_nn : ∀ a : ↑(Apos ∪ Aneg), 0 ≤ y a := nonneg_of_mem_nonnegToricCone hy_mem.1
  have hv_term_pos : 0 < signVec Apos Aneg vSub * (c vSub * y vSub) := by
    rw [hv_sign, one_mul, hy_on vSub hv_Γ]
    exact mul_pos hv_pos_c (mul_pos hu_pos (Signomial.monomialRpow_pos v hx_pos))
  have hsum_pos : 0 < ∑ a : ↑(Apos ∪ Aneg), signVec Apos Aneg a * (c a * y a) := by
    refine Finset.sum_pos' (fun a _ ↦ ?_) ⟨vSub, Finset.mem_univ _, hv_term_pos⟩
    by_cases ha_neg : a.1 ∈ Aneg
    · rw [hneg0 ⟨a.1, ha_neg⟩, zero_mul, mul_zero]
    · have ha_pos : a.1 ∈ Apos := (Finset.mem_union.mp a.2).resolve_right ha_neg
      rw [signVec_of_mem_left ha_pos, one_mul]
      exact mul_nonneg (hc_nn a) (hy_nn a)
  exact hsum_pos.ne' hsum_lim

end ClosureAndCompactness

/-! ### 4. Chamber isotopy of positive zero sets -/

section ChamberIsotopy

/-- **Chamber isotopy for signed supports**: if $f, f' \in \mathcal{S}(\mathcal{A}_+,
\mathcal{A}_-)$ have nonsigned coefficient vectors lying in the same connected component of
$\mathbb{R}^{\mathcal{A}}_{>0} \setminus \bigcup_{\Gamma \neq \varnothing}
\pi_\Gamma^{-1}(\nabla_{>0}(\mathcal{A}_+^\Gamma, \mathcal{A}_-^\Gamma))$, then $V_{>0}(f)$ and
$V_{>0}(f')$ are homeomorphic. -/
theorem nonempty_homeomorph_posZeroSet_of_sameComponent
    {n : ℕ} [DecidableEq (Fin n → ℝ)] {Apos Aneg : Finset (Fin n → ℝ)}
    {f f' : RealSignomial n} (hf : f ∈ signomialSet Apos Aneg)
    (hf' : f' ∈ signomialSet Apos Aneg)
    (hc : nonsignedCoeff Apos Aneg f ∈
      posCoeffOrthant ↑(Apos ∪ Aneg) \ faceSignedDiscriminantUnion Apos Aneg)
    (hc' : nonsignedCoeff Apos Aneg f' ∈
      connectedComponentIn
        (posCoeffOrthant ↑(Apos ∪ Aneg) \ faceSignedDiscriminantUnion Apos Aneg)
        (nonsignedCoeff Apos Aneg f)) :
    Nonempty (posZeroSet f ≃ₜ posZeroSet f') := by
  rw [mem_signomialSet_iff] at hf hf'
  let S : Set (↑(Apos ∪ Aneg) → ℝ) :=
    posCoeffOrthant ↑(Apos ∪ Aneg) \ faceSignedDiscriminantUnion Apos Aneg
  let U : Set (↑(Apos ∪ Aneg) → ℝ) :=
    signedCoeffOfNonsigned Apos Aneg '' connectedComponentIn S (nonsignedCoeff Apos Aneg f)
  have hU_sub : U ⊆ Signomial.positiveDiscriminantComplement (Apos ∪ Aneg) := by
    rintro _ ⟨d, hdC, rfl⟩
    obtain ⟨hd_pos, hd_not⟩ := connectedComponentIn_subset S _ hdC
    refine Signomial.mem_positiveDiscriminantComplement_iff.mpr
      ⟨signedCoeffOfNonsigned_mem_nonzeroCoeffSpace hd_pos, ?_⟩
    rwa [← mem_faceSignedDiscriminantUnion_iff_positiveADiscriminantUnion hd_pos]
  have hhom := Signomial.positiveZeroLocus_homeomorph_of_isPreconnected hU_sub
    (isPreconnected_connectedComponentIn.image _
      (continuous_signedCoeffOfNonsigned Apos Aneg).continuousOn)
    ⟨_, mem_connectedComponentIn hc, rfl⟩ ⟨_, hc', rfl⟩
  rwa [← posZeroSet_signomialOfNonsigned_eq, ← posZeroSet_signomialOfNonsigned_eq,
    signomialOfNonsigned_nonsignedCoeff hf, signomialOfNonsigned_nonsignedCoeff hf'] at hhom

end ChamberIsotopy


end Papers.arxiv_2512_07373
