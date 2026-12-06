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

public import Papers.arxiv_2512_07373.MainSONCTheoremsBase
public import Papers.arxiv_2512_07373.CopositivityExamples

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Homeomorph.Defs
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Main Boundary, Uniqueness, and Square Elimination Theorems (Section 3.4)

Continuation of `MainSONCTheoremsBase`, proving Theorem 3.17, Theorem 3.18, and Example 3.19
from Feliu, Ferrer, and Telek (`arXiv:2512.07373v3`,
`main.tex`), proved completely under standard Lean axioms:

- **Theorem 3.18** (`main.tex:1964-1977`):
  `frontier_copositive_subset_signedDiscriminant`, `signedDiscriminant_eq_frontier`,
  `signedDiscriminant_castSupport_subset_and_eq_frontier`, `thm_boundary`.
- **Theorem 3.17** (`main.tex:1951-1957`):
  `existsUnique_mem_critParamSet_of_isNonseparable`,
  `existsUnique_viroCritSol_of_isNonseparable_signomial`,
  `ncard_laurentCritParamSet_eq_one_of_isNonseparable`,
  `existsUnique_viroCritSol_of_isNonseparable`.
- **Example 3.19** (`main.tex:1980-1985`):
  `isNonseparable_squareSupports`, `laurentInteriorCritParamSet_square_eq_singleton`,
  `example_elimination_square_end`.

## Source correspondence

Source: E. Feliu, J. Ferrer, M. L. Telek, *Copositivity, discriminants and nonseparable signed
supports*, `arXiv:2512.07373v3` (`main.tex`).

- Theorem 3.17 (`main.tex:1951-1957`): `#T = 1` and unique critical solution.
- Theorem 3.18 (`main.tex:1964-1977`): boundary of the copositive cone.
- Example 3.19 (`main.tex:1980-1985`).

## Formalization notes

None.
-/

public section

open Set Filter Topology Finset
open scoped BigOperators Pointwise Matrix

namespace Papers.arxiv_2512_07373

/-! ### 1. Theorem 3.18: Discriminant boundary characterization -/

section Theorem318

private lemma posSingSet_nonempty_of_isCopositive_notMem_interior {n : ℕ}
    [DecidableEq (Fin n → ℝ)] {Apos Aneg : Finset (Fin n → ℝ)}
    (hdisj : Disjoint Apos Aneg) (hpos : Apos.Nonempty)
    (hint : (Aneg : Set (Fin n → ℝ)) ⊆ intrinsicInterior ℝ (supportHull Apos))
    {c : posCoeffOrthant ↑(Apos ∪ Aneg)}
    (hcop : IsCopositive (signomialOfNonsigned Apos Aneg c.1))
    (hnot_int : c ∉ interior {d : posCoeffOrthant ↑(Apos ∪ Aneg) |
      IsCopositive (signomialOfNonsigned Apos Aneg d.1)}) :
    (posSingSet (signomialOfNonsigned Apos Aneg c.1)).Nonempty := by
  classical
  let f := signomialOfNonsigned Apos Aneg c.1
  have hf_supp : HasSignedSupport f Apos Aneg := hasSignedSupport_signomialOfNonsigned hdisj c.2
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hzero_emp : posZeroSet f = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have hxs : x ∈ posSingSet f :=
      (mem_posSingSet_iff_mem_posZeroSet_of_isCopositive hcop).mpr hx
    rw [hemp] at hxs
    exact hxs
  have hAne : (Apos ∪ Aneg).Nonempty := hpos.mono Finset.subset_union_left
  let φ_map : (Fin n → ℝ) → (↑(Apos ∪ Aneg) → ℝ) := fun x d ↦
    Signomial.monomialRpow d.1 x / ∑ e : ↑(Apos ∪ Aneg), Signomial.monomialRpow e.1 x
  let K : Set (↑(Apos ∪ Aneg) → ℝ) := closure (φ_map '' Signomial.posOrthant n)
  have hden_pos {x : Fin n → ℝ} (hx : x ∈ Signomial.posOrthant n) :
      0 < ∑ e : ↑(Apos ∪ Aneg), Signomial.monomialRpow e.1 x := by
    have : Nonempty ↑(Apos ∪ Aneg) := hAne.to_subtype
    exact Finset.sum_pos (fun e _ ↦ Signomial.monomialRpow_pos e.1 hx) Finset.univ_nonempty
  have hbox_cpt : IsCompact (Set.pi Set.univ fun _ : ↑(Apos ∪ Aneg) ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_sub_box : K ⊆ Set.pi Set.univ fun _ : ↑(Apos ∪ Aneg) ↦ Set.Icc (0 : ℝ) 1 :=
    closure_minimal (fun _ ⟨x, hx, heq⟩ d _ ↦ heq ▸
      ⟨div_nonneg (Signomial.monomialRpow_pos d.1 hx).le (hden_pos hx).le,
       (div_le_one (hden_pos hx)).mpr
         (Finset.single_le_sum (fun e _ ↦ (Signomial.monomialRpow_pos e.1 hx).le)
           (Finset.mem_univ d))⟩) hbox_cpt.isClosed
  have hK_cpt : IsCompact K := hbox_cpt.of_isClosed_subset isClosed_closure hK_sub_box
  have h1_mem_K : φ_map 1 ∈ K := subset_closure ⟨1, Signomial.one_mem_posOrthant n, rfl⟩
  have hK_ne : K.Nonempty := ⟨φ_map 1, h1_mem_K⟩
  have hK_nonneg {y} (hy : y ∈ K) (d) : 0 ≤ y d := (hK_sub_box hy d (Set.mem_univ d)).1
  have hK_le_one {y} (hy : y ∈ K) (d) : y d ≤ 1 := (hK_sub_box hy d (Set.mem_univ d)).2
  have hK_sum_one {y} (hy : y ∈ K) : ∑ d : ↑(Apos ∪ Aneg), y d = 1 := by
    refine closure_minimal (t := {z | ∑ d : ↑(Apos ∪ Aneg), z d = 1}) ?_
      (isClosed_eq (continuous_finsetSum _ fun d _ ↦ continuous_apply d) continuous_const) hy
    rintro _ ⟨x, hx, rfl⟩
    simp only [Set.mem_ofPred_eq, φ_map, ← Finset.sum_div, div_self (hden_pos hx).ne']
  let G : (↑(Apos ∪ Aneg) → ℝ) → (↑(Apos ∪ Aneg) → ℝ) → ℝ := fun d y ↦
    ∑ a : ↑(Apos ∪ Aneg), signVec Apos Aneg a * d a * y a
  have hG_eval (d : ↑(Apos ∪ Aneg) → ℝ) {x : Fin n → ℝ} (hx : x ∈ Signomial.posOrthant n) :
      G d (φ_map x) = evalSignomial (signomialOfNonsigned Apos Aneg d) x /
        ∑ e : ↑(Apos ∪ Aneg), Signomial.monomialRpow e.1 x := by
    rw [signomialOfNonsigned_def, evalSignomial_finset_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [evalSignomial_single]; dsimp only [φ_map]; ring
  have hGc_cont : Continuous (G c.1) :=
    continuous_finsetSum _ fun a _ ↦ continuous_const.mul (continuous_apply a)
  let m : ℝ := sInf (G c.1 '' K)
  obtain ⟨y_star, hy_star_K, hGy_star⟩ :=
    (hK_cpt.image hGc_cont).isClosed.csInf_mem (hK_ne.image _) (hK_cpt.image hGc_cont).bddBelow
  have hm_nonneg : 0 ≤ m := by
    have hcl_nn : K ⊆ {y | 0 ≤ G c.1 y} := by
      refine closure_minimal (fun _ ⟨x, hx, heq⟩ ↦ ?_) (isClosed_le continuous_const hGc_cont)
      rw [← heq]; change 0 ≤ G c.1 (φ_map x); rw [hG_eval c.1 hx]
      exact div_nonneg (isCopositive_iff.mp hcop x hx) (hden_pos hx).le
    dsimp only [m]; rw [← hGy_star]; exact hcl_nn hy_star_K
  have hm_pos : 0 < m := by
    refine lt_of_le_of_ne hm_nonneg fun hm0 ↦ ?_
    have hGy0 : G c.1 y_star = 0 := hGy_star.trans hm0.symm
    obtain ⟨seq, hseq_mem, hseq_tend⟩ := mem_closure_iff_seq_limit.mp hy_star_K
    choose x_seq hx_seq hφ_seq using hseq_mem
    let u_seq : ℕ → ℝ := fun k ↦
      (∑ e : ↑(Apos ∪ Aneg), Signomial.monomialRpow e.1 (x_seq k))⁻¹
    have hseq_tend' : Tendsto
        (fun k (d : ↑(Apos ∪ Aneg)) ↦ u_seq k * Signomial.monomialRpow d.1 (x_seq k))
        atTop (𝓝 y_star) :=
      hseq_tend.congr' (Eventually.of_forall fun k ↦ by
        rw [← hφ_seq k]; ext d; dsimp [φ_map, u_seq]; rw [div_eq_inv_mul])
    have hy_star_cone : y_star ∈ nonnegToricCone (Apos ∪ Aneg) :=
      (isClosed_nonnegToricCone (Apos ∪ Aneg)).mem_of_tendsto hseq_tend' (Eventually.of_forall
        fun k ↦ subset_nonnegToricCone _ (mem_posToricCone_iff.mpr ⟨u_seq k,
          inv_pos.mpr (hden_pos (hx_seq k)), x_seq k, hx_seq k,
          (toricMonomialMap_def _ _ _).symm⟩))
    obtain ⟨Γ', hΓ'_face, hΓ'_ne, u_star, hu_star, x_star, hx_star, hy_on, hy_off⟩ :=
      exists_face_of_mem_nonnegToricCone_ne_zero hy_star_cone
        (fun h0 ↦ by have := hK_sum_one hy_star_K; simp [h0] at this)
    have hHull_eq : supportHull (Apos ∪ Aneg) = supportHull Apos :=
      supportHull_union_eq_left (hint.trans intrinsicInterior_subset)
    have hΓ'_full : Γ' = supportHull (Apos ∪ Aneg) := by
      by_contra hΓ'_ne_full
      have hΓ'_exp : IsExposed ℝ (supportHull (Apos ∪ Aneg)) Γ' := Convex.isFace_iff.mp hΓ'_face
      have hΓ'_exp' : IsExposed ℝ (convexHull ℝ ((Apos ∪ Aneg : Finset _) : Set _)) Γ' := by
        rwa [supportHull_def] at hΓ'_exp
      have hAneg_disj : ∀ b ∈ Aneg, b ∉ Γ' := fun b hb hbΓ' ↦
        hΓ'_ne_full (IsExposed.eq_of_mem_intrinsicInterior hΓ'_exp hbΓ' (hHull_eq.symm ▸ hint hb))
      obtain ⟨p, hpA, hpΓ'⟩ := Signomial.exists_mem_of_isExposed_convexHull hΓ'_exp' hΓ'_ne
      have hfp : 0 < f p := (hasSignedSupport_iff.mp hf_supp).2.1 p
        ((Finset.mem_union.mp hpA).resolve_right fun hp_neg ↦ hAneg_disj p hp_neg hpΓ')
      have hu_mul : u_star * evalSignomial (truncation f Γ') x_star = G c.1 y_star := by
        have hsub : (truncation f Γ').support ⊆ Apos ∪ Aneg := by
          intro d hd; have hd0 := Finsupp.mem_support_iff.mp hd; by_contra hnot
          have hf0 : f d = 0 := (hasSignedSupport_iff.mp hf_supp).2.2.2 d
            (Finset.notMem_union.mp hnot).1 (Finset.notMem_union.mp hnot).2
          by_cases hdΓ' : d ∈ Γ'
          · rw [truncation_apply_of_mem _ hdΓ', hf0] at hd0; exact hd0 rfl
          · rw [truncation_apply_of_notMem _ hdΓ'] at hd0; exact hd0 rfl
        rw [evalSignomial_eq_sum_support, Finset.sum_subset hsub
            (fun d _ hd ↦ by simp [Finsupp.notMem_support_iff.mp hd]),
          ← Finset.sum_attach (Apos ∪ Aneg)
            (fun d ↦ truncation f Γ' d * Signomial.monomialRpow d x_star), Finset.mul_sum]
        change ∑ a : ↑(Apos ∪ Aneg),
            u_star * (truncation f Γ' a.1 * Signomial.monomialRpow a.1 x_star) = _
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases haΓ' : a.1 ∈ Γ'
        · rw [truncation_apply_of_mem _ haΓ', hy_on a haΓ', signomialOfNonsigned_apply_mem]
          ring
        · rw [truncation_apply_of_notMem _ haΓ', hy_off a haΓ']; ring
      have htrunc_pos : 0 < evalSignomial (truncation f Γ') x_star := by
        have hp_supp : p ∈ (truncation f Γ').support := by
          rw [Finsupp.mem_support_iff, truncation_apply_of_mem _ hpΓ']; exact hfp.ne'
        rw [evalSignomial_eq_sum_support]
        refine Finset.sum_pos' (fun d _ ↦ ?_) ⟨p, hp_supp, ?_⟩
        · by_cases hdΓ' : d ∈ Γ'
          · rw [truncation_apply_of_mem _ hdΓ']
            have hfd_nn : 0 ≤ f d := by
              by_contra hlt; push Not at hlt
              exact hAneg_disj d
                ((hasSignedSupport_def _ _ _ ▸ hf_supp).2 ▸ mem_negSupport_iff.mpr hlt) hdΓ'
            exact mul_nonneg hfd_nn (Signomial.monomialRpow_pos d hx_star).le
          · rw [truncation_apply_of_notMem _ hdΓ', zero_mul]
        · rw [truncation_apply_of_mem _ hpΓ']
          exact mul_pos hfp (Signomial.monomialRpow_pos p hx_star)
      have hmul0 : u_star * evalSignomial (truncation f Γ') x_star = 0 := hu_mul.trans hGy0
      exact (mul_pos hu_star htrunc_pos).ne' hmul0
    have hy_all : ∀ a : ↑(Apos ∪ Aneg), y_star a = u_star * Signomial.monomialRpow a.1 x_star :=
      fun a ↦ hy_on a (hΓ'_full ▸ subset_supportHull _ a.2)
    have hfev : u_star * evalSignomial f x_star = 0 := by
      dsimp only [f]
      rw [← hGy0, signomialOfNonsigned_def, evalSignomial_finset_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [evalSignomial_single, hy_all a]; ring
    have hx_mem_zero : x_star ∈ posZeroSet f :=
      mem_posZeroSet_iff.mpr ⟨hx_star, (mul_eq_zero.mp hfev).resolve_left hu_star.ne'⟩
    rw [hzero_emp] at hx_mem_zero
    exact hx_mem_zero
  let N : ℕ := Fintype.card ↑(Apos ∪ Aneg)
  let ε : ℝ := m / (2 * ((N : ℝ) + 1))
  have hε_pos : 0 < ε := by positivity
  let U := {d : posCoeffOrthant ↑(Apos ∪ Aneg) |
    IsCopositive (signomialOfNonsigned Apos Aneg d.1)}
  let B : Set (posCoeffOrthant ↑(Apos ∪ Aneg)) :=
    {d | ∀ a : ↑(Apos ∪ Aneg), |d.1 a - c.1 a| < ε}
  have hB_open : IsOpen B := by
    rw [show B = ⋂ a : ↑(Apos ∪ Aneg), {d : posCoeffOrthant ↑(Apos ∪ Aneg) |
        |d.1 a - c.1 a| < ε} by ext; simp [B]]
    refine isOpen_iInter_of_finite fun a ↦ isOpen_lt ?_ continuous_const
    exact (continuous_abs.comp (((continuous_apply a).comp continuous_subtype_val).sub
      continuous_const))
  have hB_sub : B ⊆ U := by
    intro d hd
    rw [Set.mem_ofPred_eq, isCopositive_iff]
    intro x hx
    have hdiff : |G d.1 (φ_map x) - G c.1 (φ_map x)| ≤ m / 2 := by
      have heq : G d.1 (φ_map x) - G c.1 (φ_map x) =
          ∑ a : ↑(Apos ∪ Aneg), signVec Apos Aneg a * (d.1 a - c.1 a) * φ_map x a := by
        dsimp [G]; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
      rw [heq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∑ a : ↑(Apos ∪ Aneg), |signVec Apos Aneg a * (d.1 a - c.1 a) * φ_map x a| ≤
          ∑ _a : ↑(Apos ∪ Aneg), ε := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [abs_mul, abs_mul, abs_signVec, one_mul,
          abs_of_nonneg (hK_nonneg (subset_closure ⟨x, hx, rfl⟩) a)]
        exact (mul_le_of_le_one_right (abs_nonneg _)
          (hK_le_one (subset_closure ⟨x, hx, rfl⟩) a)).trans (hd a).le
      refine hterm.trans ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ε]
      have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      calc (N : ℝ) * (m / (2 * ((N : ℝ) + 1))) ≤ ((N : ℝ) + 1) * (m / (2 * ((N : ℝ) + 1))) := by
            gcongr; linarith
        _ = m / 2 := by field_simp
    have hmc : m ≤ G c.1 (φ_map x) := csInf_le (hK_cpt.image hGc_cont).bddBelow
      ⟨φ_map x, subset_closure ⟨x, hx, rfl⟩, rfl⟩
    have hGd_pos : 0 < G d.1 (φ_map x) := by
      linarith [(abs_sub_le_iff.mp hdiff).2]
    rw [hG_eval d.1 hx, div_pos_iff_of_pos_right (hden_pos hx)] at hGd_pos
    exact hGd_pos.le
  exact hnot_int ((interior_maximal hB_sub hB_open) fun a ↦ by simpa using hε_pos)

private lemma isClosed_copositiveOrthant {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) :
    IsClosed {c : posCoeffOrthant ↑(Apos ∪ Aneg) |
      IsCopositive (signomialOfNonsigned Apos Aneg c.1)} := by
  have heq : {c : posCoeffOrthant ↑(Apos ∪ Aneg) |
      IsCopositive (signomialOfNonsigned Apos Aneg c.1)} =
      ⋂ x : Signomial.posOrthant n, {c : posCoeffOrthant ↑(Apos ∪ Aneg) |
        0 ≤ evalSignomial (signomialOfNonsigned Apos Aneg c.1) x.1} := by
    ext c; simp [isCopositive_iff]
  rw [heq]
  refine isClosed_iInter fun x ↦ isClosed_le continuous_const ?_
  simp_rw [signomialOfNonsigned_def, evalSignomial_finset_sum, evalSignomial_single]
  exact continuous_finsetSum _ fun a _ ↦
    (continuous_const.mul ((continuous_apply a).comp continuous_subtype_val)).mul continuous_const

private lemma copositiveOrthant_eq_univ_of_neg_empty {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos : Finset (Fin n → ℝ)) :
    {c : posCoeffOrthant ↑(Apos ∪ ∅) |
      IsCopositive (signomialOfNonsigned Apos ∅ c.1)} = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun d ↦ by
    refine isCopositive_of_negSupport_empty ?_
    ext a; simp only [mem_negSupport_iff, Finset.notMem_empty, iff_false, not_lt]
    by_cases ha : a ∈ Apos
    · rw [signomialOfNonsigned_apply_of_mem_left _ ha]
      exact (mem_posCoeffOrthant_iff.mp d.2 _).le
    · rw [signomialOfNonsigned_apply_of_notMem _ (by simpa using ha)]

/-- **Theorem 3.18, boundary inclusion (general signomial form)**
(`main.tex:1964-1975`): for any disjoint finite sets
$\mathcal{A}_+, \mathcal{A}_- \subseteq \mathbb{R}^n$ (possibly separable, including
$\mathcal{A}_+ = \varnothing$) with $\mathcal{A}_- \subseteq \mathrm{relint}(\mathrm{conv}(
\mathcal{A}_+))$, inside $\mathbb{R}^{\mathcal{A}}_{>0}$ the boundary of the copositive cone is
contained in the signed discriminant,
$\partial \mathcal{C}(\mathcal{A}_+, \mathcal{A}_-) \subseteq \nabla_{>0}(\mathcal{A}_+,
\mathcal{A}_-)$, proved under standard Lean axioms. -/
theorem frontier_copositive_subset_signedDiscriminant {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hdisj : Disjoint Apos Aneg)
    (hrelint : (Aneg : Set (Fin n → ℝ)) ⊆ intrinsicInterior ℝ (supportHull Apos)) :
    frontier {c : posCoeffOrthant ↑(Apos ∪ Aneg) |
        IsCopositive (signomialOfNonsigned Apos Aneg c.1)} ⊆
      (Subtype.val : posCoeffOrthant ↑(Apos ∪ Aneg) → _) ⁻¹' signedDiscriminant Apos Aneg := by
  classical
  let U : Set (posCoeffOrthant ↑(Apos ∪ Aneg)) :=
    {c | IsCopositive (signomialOfNonsigned Apos Aneg c.1)}
  have hU_closed : IsClosed U := isClosed_copositiveOrthant Apos Aneg
  intro c hc
  rw [frontier_eq_closure_inter_closure, hU_closed.closure_eq, closure_compl] at hc
  rcases hc with ⟨hcU, hc_not_int⟩
  rw [Set.mem_preimage, mem_signedDiscriminant_iff, and_iff_right c.2]
  rcases Aneg.eq_empty_or_nonempty with rfl | hneg_ne
  · exfalso
    apply hc_not_int
    rw [copositiveOrthant_eq_univ_of_neg_empty Apos, interior_univ]
    trivial
  · have hpos_ne : Apos.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      obtain ⟨b, hb⟩ := hneg_ne
      have hbh := intrinsicInterior_subset (hrelint hb)
      rw [hemp, supportHull_def, Finset.coe_empty, convexHull_empty] at hbh
      exact hbh
    exact posSingSet_nonempty_of_isCopositive_notMem_interior hdisj hpos_ne hrelint hcU hc_not_int

/-- **Theorem 3.15 & Theorem 3.18, boundary equality (signomial form)**
(`main.tex:1891-1895, 1964-1977`): for any nonseparable signed support
$(\mathcal{A}_+, \mathcal{A}_-)$ in $\mathbb{R}^n$ with
$\mathcal{A}_- \subseteq \mathrm{relint}(\mathrm{conv}(\mathcal{A}_+))$, inside
$\mathbb{R}^{\mathcal{A}}_{>0}$ the signed discriminant equals the topological boundary
$\partial \mathcal{C}(\mathcal{A}_+, \mathcal{A}_-)$, proved under standard Lean axioms. -/
theorem signedDiscriminant_eq_frontier {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hns : IsNonseparable Apos Aneg)
    (hrelint : (Aneg : Set (Fin n → ℝ)) ⊆ intrinsicInterior ℝ (supportHull Apos)) :
    (Subtype.val : posCoeffOrthant ↑(Apos ∪ Aneg) → _) ⁻¹' signedDiscriminant Apos Aneg =
      frontier {c : posCoeffOrthant ↑(Apos ∪ Aneg) |
        IsCopositive (signomialOfNonsigned Apos Aneg c.1)} := by
  classical
  refine Set.Subset.antisymm ?_
    (frontier_copositive_subset_signedDiscriminant (isNonseparable_iff.mp hns).1 hrelint)
  let U : Set (posCoeffOrthant ↑(Apos ∪ Aneg)) :=
    {c | IsCopositive (signomialOfNonsigned Apos Aneg c.1)}
  have hU_closed : IsClosed U := isClosed_copositiveOrthant Apos Aneg
  intro c hc
  rw [Set.mem_preimage, mem_signedDiscriminant_iff, and_iff_right c.2] at hc
  obtain ⟨x₀, hx₀⟩ := hc
  rw [frontier_eq_closure_inter_closure, hU_closed.closure_eq]
  have hf_sonc : IsSONC (signomialOfNonsigned Apos Aneg c.1) :=
    isSONC_of_isNonseparable_posSingSet_nonempty hns
      (mem_signomialSet_iff.mpr
        (hasSignedSupport_signomialOfNonsigned (isNonseparable_iff.mp hns).1 c.2))
      ⟨x₀, hx₀⟩
  refine ⟨hf_sonc.isCopositive, mem_closure_iff.mpr fun V hV hcV ↦ ?_⟩
  have hAneg_ne : Aneg.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨hx₀_orth, heval0, _⟩ := mem_posSingSet_iff.mp hx₀
    have hsupp := hasSignedSupport_signomialOfNonsigned (isNonseparable_iff.mp hns).1 c.2
    rw [evalSignomial_of_hasSignedSupport hsupp] at heval0
    have hneg0 : ∑ b ∈ Aneg, -signomialOfNonsigned Apos Aneg c.1 b *
        Signomial.monomialRpow b x₀ = 0 :=
      Finset.sum_eq_zero fun b hb ↦ by simp [hemp] at hb
    rw [hneg0, sub_zero] at heval0
    obtain ⟨a₀, ha₀⟩ := hns.apos_nonempty
    have hpos_eval' : 0 < ∑ a ∈ Apos, signomialOfNonsigned Apos Aneg c.1 a *
        Signomial.monomialRpow a x₀ := by
      refine Finset.sum_pos (fun a ha ↦ mul_pos ?_ (Signomial.monomialRpow_pos a hx₀_orth))
        ⟨a₀, ha₀⟩
      rw [signomialOfNonsigned_apply_of_mem_left _ ha]
      exact mem_posCoeffOrthant_iff.mp c.2 _
    exact hpos_eval'.ne' heval0
  obtain ⟨b₀, hb₀⟩ := hAneg_ne
  let b₀Sub : ↑(Apos ∪ Aneg) := ⟨b₀, Finset.mem_union_right _ hb₀⟩
  let γ : ℝ → posCoeffOrthant ↑(Apos ∪ Aneg) := fun ε ↦
    ⟨fun a ↦ if a = b₀Sub then c.1 a + |ε| else c.1 a,
      mem_posCoeffOrthant_iff.mpr fun a ↦ by
        split_ifs
        · linarith [mem_posCoeffOrthant_iff.mp c.2 a, abs_nonneg ε]
        · exact mem_posCoeffOrthant_iff.mp c.2 a⟩
  have hγ_cont : Continuous γ := by
    refine Continuous.subtype_mk (continuous_pi fun a ↦ ?_) _
    by_cases h : a = b₀Sub
    · simp only [h, ↓reduceIte]; exact continuous_const.add continuous_abs
    · simp only [h, ↓reduceIte]; exact continuous_const
  have hγ0 : γ 0 = c := Subtype.ext (funext fun a ↦ by dsimp [γ]; split_ifs <;> simp)
  obtain ⟨ε, hε_pos, hε_mem⟩ := Metric.mem_nhds_iff.mp
    ((hγ_cont.continuousAt (x := (0 : ℝ))).preimage_mem_nhds (hV.mem_nhds (by rwa [hγ0])))
  have hδ_mem : ε / 2 ∈ γ ⁻¹' V := hε_mem (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε_pos)]
    exact half_lt_self hε_pos)
  refine ⟨γ (ε / 2), hδ_mem, ?_⟩
  intro hcop_δ
  have hx₀_orth := (mem_posSingSet_iff.mp hx₀).1
  have hev_c : evalSignomial (signomialOfNonsigned Apos Aneg c.1) x₀ = 0 :=
    (mem_posSingSet_iff.mp hx₀).2.1
  have hev_δ : evalSignomial (signomialOfNonsigned Apos Aneg (γ (ε / 2)).1) x₀ =
      -|ε / 2| * Signomial.monomialRpow b₀ x₀ := by
    have hdiff : signomialOfNonsigned Apos Aneg (γ (ε / 2)).1 -
        signomialOfNonsigned Apos Aneg c.1 = Finsupp.single b₀ (-|ε / 2|) := by
      ext a
      rw [Finsupp.sub_apply]
      by_cases ha : a ∈ Apos ∪ Aneg
      · let aSub : ↑(Apos ∪ Aneg) := ⟨a, ha⟩
        rw [signomialOfNonsigned_apply_mem _ _ _ aSub,
          signomialOfNonsigned_apply_mem _ _ _ aSub]
        by_cases hab : aSub = b₀Sub
        · have hax : a = b₀ := congrArg Subtype.val hab
          subst hax
          rw [Finsupp.single_eq_same]
          have hsv : signVec Apos Aneg aSub = -1 :=
            signVec_of_mem_right (isNonseparable_iff.mp hns).1 hb₀
          rw [hab] at hsv
          dsimp [γ]
          simp only [hab, ↓reduceIte, hsv]; ring
        · have hne : a ≠ b₀ := fun h ↦ hab (Subtype.ext h)
          rw [Finsupp.single_eq_of_ne hne]
          dsimp [γ]; simp only [hab, ↓reduceIte]; ring
      · have hne : a ≠ b₀ := fun h ↦ ha (h ▸ Finset.mem_union_right _ hb₀)
        rw [signomialOfNonsigned_apply_of_notMem _ ha,
          signomialOfNonsigned_apply_of_notMem _ ha, Finsupp.single_eq_of_ne hne, sub_self]
    have hev_diff := congrArg (fun g ↦ evalSignomial g x₀) hdiff
    rw [evalSignomial_sub, hev_c, sub_zero, evalSignomial_single] at hev_diff
    exact hev_diff
  have hlt0 : evalSignomial (signomialOfNonsigned Apos Aneg (γ (ε / 2)).1) x₀ < 0 := by
    rw [hev_δ, neg_mul, neg_lt_zero]
    exact mul_pos (abs_pos.mpr (half_pos hε_pos).ne') (Signomial.monomialRpow_pos b₀ hx₀_orth)
  exact not_lt_of_ge (isCopositive_iff.mp hcop_δ x₀ hx₀_orth) hlt0

/-- **Theorem 3.15 & Theorem 3.18 (cast integer exponents)**: specialization to integer
supports `Apos Aneg : Finset (Fin n → ℤ)` with relative-interior hypothesis. -/
theorem signedDiscriminant_castSupport_subset_and_eq_frontier {n : ℕ}
    [DecidableEq (Fin n → ℝ)] {Apos Aneg : Finset (Fin n → ℤ)}
    (hns : IsNonseparable (castSupport Apos) (castSupport Aneg))
    (hrelint : (castSupport Aneg : Set (Fin n → ℝ)) ⊆
      intrinsicInterior ℝ (supportHull (castSupport Apos))) :
    (signomialOfNonsigned (castSupport Apos) (castSupport Aneg) ''
        signedDiscriminant (castSupport Apos) (castSupport Aneg) ⊆
      soncSupportCone (castSupport Apos) (castSupport Aneg)) ∧
    (Subtype.val : posCoeffOrthant ↑(castSupport Apos ∪ castSupport Aneg) → _) ⁻¹'
        signedDiscriminant (castSupport Apos) (castSupport Aneg) =
      frontier {c : posCoeffOrthant ↑(castSupport Apos ∪ castSupport Aneg) |
        IsCopositive (signomialOfNonsigned (castSupport Apos) (castSupport Aneg) c.1)} :=
  ⟨signedDiscriminant_subset_soncSupportCone hns, signedDiscriminant_eq_frontier hns hrelint⟩

/-- **Theorem 3.18 (boundary of the copositive cone for Laurent polynomials)**
(`main.tex:1964-1977`): for disjoint finite integer supports
$\mathcal{A}_+, \mathcal{A}_- \subseteq \mathbb{Z}^n$ (including $\mathcal{A}_+ = \varnothing$)
with $\mathcal{A}_- \subseteq \mathrm{relint}(\mathrm{conv}(\mathcal{A}_+))$, inside
$\mathbb{R}^{\mathcal{A}}_{>0}$ we have
$\partial \mathcal{C}(\mathcal{A}_+, \mathcal{A}_-) \subseteq \nabla_{>0}(\mathcal{A}_+,
\mathcal{A}_-)$, with equality whenever $(\mathcal{A}_+, \mathcal{A}_-)$ is nonseparable,
proved under standard Lean axioms. -/
theorem thm_boundary {n : ℕ} [DecidableEq (Fin n → ℤ)] [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℤ)} (hdisj : Disjoint Apos Aneg)
    (hrelint : (castSupport Aneg : Set (Fin n → ℝ)) ⊆
      intrinsicInterior ℝ (supportHull (castSupport Apos))) :
    frontier {c : posCoeffOrthant ↑(Apos ∪ Aneg) |
        ∀ x ∈ Signomial.posOrthant n,
          0 ≤ evalLaurent (laurentOfNonsigned Apos Aneg c.1) x} ⊆
      {c : posCoeffOrthant ↑(Apos ∪ Aneg) |
        castSignedFun Apos Aneg c.1 ∈
          signedDiscriminant (castSupport Apos) (castSupport Aneg)} ∧
    (IsNonseparable (castSupport Apos) (castSupport Aneg) →
      frontier {c : posCoeffOrthant ↑(Apos ∪ Aneg) |
          ∀ x ∈ Signomial.posOrthant n,
            0 ≤ evalLaurent (laurentOfNonsigned Apos Aneg c.1) x} =
        {c : posCoeffOrthant ↑(Apos ∪ Aneg) |
          castSignedFun Apos Aneg c.1 ∈
            signedDiscriminant (castSupport Apos) (castSupport Aneg)}) := by
  classical
  have hmem_cast : ∀ {y : Fin n → ℝ},
      y ∈ castSupport Apos ∪ castSupport Aneg → ∃ a ∈ Apos ∪ Aneg, castExp a = y := by
    intro y hy
    rcases Finset.mem_union.mp hy with h | h <;> obtain ⟨a, ha, rfl⟩ := mem_castSupport_iff.mp h
    · exact ⟨a, Finset.mem_union_left _ ha, rfl⟩
    · exact ⟨a, Finset.mem_union_right _ ha, rfl⟩
  let pick : ↑(castSupport Apos ∪ castSupport Aneg) → ↑(Apos ∪ Aneg) := fun y ↦
    ⟨(hmem_cast y.2).choose, (hmem_cast y.2).choose_spec.1⟩
  have hpick_eq (y : ↑(castSupport Apos ∪ castSupport Aneg)) :
      y = ⟨castExp (pick y).1, (hmem_cast y.2).choose_spec.2.symm ▸ y.2⟩ :=
    Subtype.ext (hmem_cast y.2).choose_spec.2.symm
  have hcast_apply (f : ↑(Apos ∪ Aneg) → ℝ) (y : ↑(castSupport Apos ∪ castSupport Aneg)) :
      castSignedFun Apos Aneg f y = f (pick y) := by
    conv_lhs => rw [hpick_eq y]
    exact castSignedFun_castExp Apos Aneg f (pick y).1 (pick y).2 _
  let pushIdx (a : ↑(Apos ∪ Aneg)) : ↑(castSupport Apos ∪ castSupport Aneg) :=
    ⟨castExp a.1, by
      rcases Finset.mem_union.mp a.2 with h | h
      · exact Finset.mem_union_left _ (mem_castSupport_castExp_iff.mpr h)
      · exact Finset.mem_union_right _ (mem_castSupport_castExp_iff.mpr h)⟩
  let e : posCoeffOrthant ↑(Apos ∪ Aneg) ≃ₜ
      posCoeffOrthant ↑(castSupport Apos ∪ castSupport Aneg) :=
    { toFun := fun c ↦ ⟨castSignedFun Apos Aneg c.1, mem_posCoeffOrthant_iff.mpr fun y ↦ by
        rw [hcast_apply]; exact mem_posCoeffOrthant_iff.mp c.2 (pick y)⟩
      invFun := fun d ↦ ⟨fun a ↦ d.1 (pushIdx a), mem_posCoeffOrthant_iff.mpr fun a ↦
        mem_posCoeffOrthant_iff.mp d.2 (pushIdx a)⟩
      left_inv := fun c ↦ Subtype.ext (funext fun a ↦
        castSignedFun_castExp Apos Aneg c.1 a.1 a.2 (pushIdx a).2)
      right_inv := fun d ↦ Subtype.ext (funext fun y ↦ by
        dsimp only
        rw [hcast_apply]
        exact congrArg d.1 (Subtype.ext (hmem_cast y.2).choose_spec.2))
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun y ↦ by
        rw [show (fun c : posCoeffOrthant ↑(Apos ∪ Aneg) ↦ castSignedFun Apos Aneg c.1 y) =
            fun c ↦ c.1 (pick y) from funext fun c ↦ hcast_apply c.1 y]
        exact (continuous_apply (pick y)).comp continuous_subtype_val) _
      continuous_invFun := Continuous.subtype_mk (continuous_pi fun a ↦
        (continuous_apply (pushIdx a)).comp (continuous_subtype_val :
          Continuous fun d : posCoeffOrthant ↑(castSupport Apos ∪ castSupport Aneg) ↦ d.1))
        _ }
  let U_s : Set (posCoeffOrthant ↑(castSupport Apos ∪ castSupport Aneg)) :=
    {d | IsCopositive (signomialOfNonsigned (castSupport Apos) (castSupport Aneg) d.1)}
  let U_l : Set (posCoeffOrthant ↑(Apos ∪ Aneg)) :=
    {c | ∀ x ∈ Signomial.posOrthant n, 0 ≤ evalLaurent (laurentOfNonsigned Apos Aneg c.1) x}
  have hU_eq : e ⁻¹' U_s = U_l := by
    ext c
    change IsCopositive (signomialOfNonsigned (castSupport Apos) (castSupport Aneg)
        (castSignedFun Apos Aneg c.1)) ↔
      ∀ x ∈ Signomial.posOrthant n, 0 ≤ evalLaurent (laurentOfNonsigned Apos Aneg c.1) x
    rw [isCopositive_iff]
    refine forall₂_congr fun x _ ↦ ?_
    rw [← laurentToSignomial_laurentOfNonsigned, evalSignomial_laurentToSignomial]
  let D_s : Set (posCoeffOrthant ↑(castSupport Apos ∪ castSupport Aneg)) :=
    (Subtype.val : posCoeffOrthant ↑(castSupport Apos ∪ castSupport Aneg) → _) ⁻¹'
      signedDiscriminant (castSupport Apos) (castSupport Aneg)
  let D_l : Set (posCoeffOrthant ↑(Apos ∪ Aneg)) :=
    {c | castSignedFun Apos Aneg c.1 ∈ signedDiscriminant (castSupport Apos) (castSupport Aneg)}
  have hD_eq : e ⁻¹' D_s = D_l := rfl
  refine ⟨?_, fun hns ↦ ?_⟩
  · change frontier U_l ⊆ D_l
    rw [← hU_eq, ← e.preimage_frontier U_s, ← hD_eq]
    exact Set.preimage_mono
      (frontier_copositive_subset_signedDiscriminant (disjoint_castSupport_iff.mpr hdisj) hrelint)
  · change frontier U_l = D_l
    rw [← hU_eq, ← e.preimage_frontier U_s, ← hD_eq]
    exact congrArg (Set.preimage e) (signedDiscriminant_eq_frontier hns hrelint).symm

end Theorem318

/-! ### 2. Theorem 3.17: Uniqueness of critical parameter and positive singular zero -/

section Theorem317

/-- **Theorem 3.17 (signomial form)** (`main.tex:1951-1957`): in the
setting of Theorem 2.9, if $\mathcal{A}_- \subseteq \mathrm{relint}(\Gamma)$ for a face $\Gamma$
of $\mathrm{conv}(\mathcal{A}_+)$ and $(\mathcal{A}_+^\Gamma, \mathcal{A}_-^\Gamma)$ is
nonseparable, then for any real lifting height $h \colon \mathcal{A} \to \mathbb{R}$,
`critParamSet Apos Aneg c h` has a unique element (the minimum $t_*$), proved under standard Lean
axioms. -/
theorem existsUnique_mem_critParamSet_of_isNonseparable {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hdisj : Disjoint Apos Aneg)
    (hneg : Aneg.Nonempty) {Γ : Set (Fin n → ℝ)} (hΓ_face : Convex.IsFace (supportHull Apos) Γ)
    (hrelint : (Aneg : Set (Fin n → ℝ)) ⊆ intrinsicInterior ℝ Γ)
    (hnsΓ : IsNonseparable (truncSupport Apos Γ) (truncSupport Aneg Γ))
    {c : ↑(Apos ∪ Aneg) → ℝ} (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg))
    {h : ↑(Apos ∪ Aneg) → ℝ} (hh : IsLiftingHeight {a : ↑(Apos ∪ Aneg) | a.1 ∈ Aneg} h) :
    ∃! t_star : ℝ, t_star ∈ critParamSet Apos Aneg c h := by
  classical
  have hsub_pos : (Aneg : Set (Fin n → ℝ)) ⊆ supportHull Apos :=
    hrelint.trans (intrinsicInterior_subset.trans hΓ_face.subset)
  have hHull_eq : supportHull (Apos ∪ Aneg) = supportHull Apos :=
    supportHull_union_eq_left hsub_pos
  have hvert : polytopeVertices (supportHull (Apos ∪ Aneg)) ⊆ (Apos : Set (Fin n → ℝ)) := by
    rw [hHull_eq]; exact polytopeVertices_supportHull_subset Apos
  obtain ⟨⟨t_star, ht_mem, ht_pos, hisLeast, hcop_iff⟩, _⟩ :=
    copositivity_criterion_signomial hdisj hneg hvert hc hh
  have hP := isPolytope_supportHull (Apos ∪ Aneg)
  have hΓ_faceP : Convex.IsFace (supportHull (Apos ∪ Aneg)) Γ := hHull_eq ▸ hΓ_face
  have hneg_face_eq : negCarrierFace Apos Aneg = Γ := by
    obtain ⟨b₀, hb₀⟩ := hneg
    have hface_in : negCarrierFace Apos Aneg ⊆ Γ :=
      negCarrierFace_def Apos Aneg ▸
        Convex.faceCarrier_minimal hΓ_faceP (hrelint.trans intrinsicInterior_subset)
    have hb₀_in : b₀ ∈ negCarrierFace Apos Aneg := subset_negCarrierFace Apos Aneg hb₀
    have hb₀_intΓ : b₀ ∈ intrinsicInterior ℝ Γ := hrelint hb₀
    have hΓ_min : Γ = Convex.minimalFace (supportHull (Apos ∪ Aneg)) b₀ :=
      (Convex.eq_minimalFace_iff_mem_intrinsicInterior hP hΓ_faceP
        (hΓ_faceP.subset (intrinsicInterior_subset hb₀_intΓ))).mpr hb₀_intΓ
    have hmin_sub : Convex.minimalFace (supportHull (Apos ∪ Aneg)) b₀ ⊆ negCarrierFace Apos Aneg :=
      Convex.minimalFace_subset (isFace_negCarrierFace Apos Aneg) hb₀_in
    rw [← hΓ_min] at hmin_sub
    exact Set.Subset.antisymm hface_in hmin_sub
  have hS_eq : critParamSet Apos Aneg c h =
      interiorCritParamSet (truncSupport Apos Γ) (truncSupport Aneg Γ)
        (restrictSignedCoeff Γ c) (restrictSignedCoeff Γ h) := by
    have hrc (t : ℝ) : restrictSignedCoeff Γ (viroCoeff c h t) =
        viroCoeff (restrictSignedCoeff Γ c) (restrictSignedCoeff Γ h) t := by
      ext a; simp [restrictSignedCoeff_apply, viroCoeff_apply]
    ext t
    rw [mem_critParamSet_iff_posSingSet, mem_interiorCritParamSet_iff_posSingSet]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · rintro ⟨Γ', hΓ', hs⟩
      obtain ⟨b, hbΓ', hb_neg⟩ := (mem_negActiveFaces_iff.mp hΓ').2
      have hΓ'_faceΓ : Convex.IsFace Γ Γ' := hneg_face_eq ▸ (mem_negActiveFaces_iff.mp hΓ').1
      have hΓ'_eq : Γ' = Γ := by
        have hPΓ : Convex.IsPolytope Γ := hP.of_isFace hΓ_faceP
        have hb_intΓ : b ∈ intrinsicInterior ℝ Γ := hrelint hb_neg
        have h1 : Γ = Convex.minimalFace Γ b :=
          (Convex.eq_minimalFace_iff_mem_intrinsicInterior hPΓ (Convex.isFace_self Γ)
            (intrinsicInterior_subset hb_intΓ)).mpr hb_intΓ
        exact Subset.antisymm hΓ'_faceΓ.subset (h1 ▸ Convex.minimalFace_subset hΓ'_faceΓ hbΓ')
      rw [hΓ'_eq, viroSignomial_def, ← signomialOfNonsigned_restrictSignedCoeff, hrc] at hs
      rw [viroSignomial_def]; exact hs
    · intro hs
      obtain ⟨b₀, hb₀⟩ := hneg
      refine ⟨Γ, mem_negActiveFaces_iff.mpr ⟨hneg_face_eq ▸ Convex.isFace_self Γ,
        ⟨b₀, hrelint.trans intrinsicInterior_subset hb₀, hb₀⟩⟩, ?_⟩
      rw [viroSignomial_def] at hs
      rw [viroSignomial_def, ← signomialOfNonsigned_restrictSignedCoeff, hrc]
      exact hs
  refine ⟨t_star, ht_mem, fun t₂ ht₂ ↦ ?_⟩
  refine le_antisymm ?_ (hisLeast.2 ht₂)
  rw [hS_eq] at ht₂
  obtain ⟨ht₂_pos, x₂, hx₂⟩ := mem_interiorCritParamSet_iff_posSingSet.mp ht₂
  have hdisjΓ : Disjoint (truncSupport Apos Γ) (truncSupport Aneg Γ) :=
    (isNonseparable_iff.mp hnsΓ).1
  have hcΓ : restrictSignedCoeff Γ c ∈
      posCoeffOrthant ↑(truncSupport Apos Γ ∪ truncSupport Aneg Γ) :=
    mem_posCoeffOrthant_iff.mpr fun a ↦ by
      rw [restrictSignedCoeff_apply]; exact mem_posCoeffOrthant_iff.mp hc _
  have hft₂_supp :
      viroSignomial (truncSupport Apos Γ) (truncSupport Aneg Γ)
          (restrictSignedCoeff Γ c) (restrictSignedCoeff Γ h) t₂ ∈
        signomialSet (truncSupport Apos Γ) (truncSupport Aneg Γ) :=
    mem_signomialSet_iff.mpr
      (hasSignedSupport_viroSignomial hdisjΓ hcΓ (restrictSignedCoeff Γ h) ht₂_pos)
  have hft₂_sonc : IsSONC
      (viroSignomial (truncSupport Apos Γ) (truncSupport Aneg Γ)
        (restrictSignedCoeff Γ c) (restrictSignedCoeff Γ h) t₂) :=
    isSONC_of_isNonseparable_posSingSet_nonempty hnsΓ hft₂_supp ⟨x₂, hx₂⟩
  have htrunc_cop : IsCopositive (truncation (viroSignomial Apos Aneg c h t₂) Γ) := by
    have heq : truncation (viroSignomial Apos Aneg c h t₂) Γ =
        viroSignomial (truncSupport Apos Γ) (truncSupport Aneg Γ)
          (restrictSignedCoeff Γ c) (restrictSignedCoeff Γ h) t₂ := by
      rw [viroSignomial_def, viroSignomial_def, ← signomialOfNonsigned_restrictSignedCoeff]
      congr 1; ext a; simp [restrictSignedCoeff_apply, viroCoeff_apply]
    rw [heq]; exact hft₂_sonc.isCopositive
  have hft₂_cop : IsCopositive (viroSignomial Apos Aneg c h t₂) :=
    (isCopositive_iff_truncation_of_negSupport_subset
      (hasSignedSupport_viroSignomial hdisj hc h ht₂_pos) hΓ_faceP
      ((Finset.coe_nonempty.mpr hneg).mono (hrelint.trans intrinsicInterior_subset))
      (hrelint.trans intrinsicInterior_subset)).mpr htrunc_cop
  exact (hcop_iff t₂ ht₂_pos).mp hft₂_cop

/-- Unique `(t_*, x_*) ∈ ℝ_{>0} × ℝ^n_{>0}` solving the full-dimensional nonseparable Viro
critical system `critSystem Apos Aneg (viroCoeff c h t) x = 0` when
$\mathcal{A}_- \subseteq \mathrm{relint}(\mathrm{conv}(\mathcal{A}_+))$, proved under standard
Lean axioms. -/
theorem existsUnique_viroCritSol_of_isNonseparable_signomial {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hns : IsNonseparable Apos Aneg)
    (hfull : IsFullDim (Apos ∪ Aneg)) (hneg : Aneg.Nonempty)
    (hrelint : (Aneg : Set (Fin n → ℝ)) ⊆ intrinsicInterior ℝ (supportHull Apos))
    {c : ↑(Apos ∪ Aneg) → ℝ} (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg))
    {h : ↑(Apos ∪ Aneg) → ℝ} (hh : IsLiftingHeight {a : ↑(Apos ∪ Aneg) | a.1 ∈ Aneg} h) :
    ∃! tx : ℝ × (Fin n → ℝ), 0 < tx.1 ∧ tx.2 ∈ Signomial.posOrthant n ∧
      critSystem Apos Aneg (viroCoeff c h tx.1) tx.2 = 0 := by
  have hdisj := (isNonseparable_iff.mp hns).1
  have htrunc_pos : truncSupport Apos (supportHull Apos) = Apos := by
    ext a; simp only [mem_truncSupport_iff, and_iff_left_iff_imp]
    exact fun ha ↦ subset_supportHull Apos ha
  have htrunc_neg : truncSupport Aneg (supportHull Apos) = Aneg := by
    ext b; simp only [mem_truncSupport_iff, and_iff_left_iff_imp]
    exact fun hb ↦ intrinsicInterior_subset (hrelint hb)
  have hnsΓ : IsNonseparable
      (truncSupport Apos (supportHull Apos)) (truncSupport Aneg (supportHull Apos)) := by
    simpa only [htrunc_pos, htrunc_neg] using hns
  obtain ⟨t_star, ht_mem, ht_uniq⟩ := existsUnique_mem_critParamSet_of_isNonseparable hdisj hneg
    (Convex.isFace_self _) hrelint hnsΓ hc hh
  rw [critParamSet_eq_interiorCritParamSet_of_relint hneg hrelint,
    mem_interiorCritParamSet_iff_posSingSet] at ht_mem
  obtain ⟨ht_pos, x_star, hx_sing⟩ := ht_mem
  have hx_orth : x_star ∈ Signomial.posOrthant n := (mem_posSingSet_iff.mp hx_sing).1
  refine ⟨(t_star, x_star), ⟨ht_pos, hx_orth,
    (critSystem_eq_zero_iff hx_orth).mpr (viroSignomial_def Apos Aneg c h t_star ▸ hx_sing)⟩, ?_⟩
  rintro ⟨t, x⟩ ⟨ht_p, hx_p, hcrit⟩
  have ht_mem' : t ∈ critParamSet Apos Aneg c h := by
    rw [critParamSet_eq_interiorCritParamSet_of_relint hneg hrelint, interiorCritParamSet_def]
    exact ⟨ht_p, x, hx_p, hcrit⟩
  have hteq : t = t_star := ht_uniq t ht_mem'
  subst hteq
  have hx_sing' : x ∈ posSingSet (viroSignomial Apos Aneg c h t) := by
    rw [viroSignomial_def]; exact (critSystem_eq_zero_iff hx_p).mp hcrit
  have hft_supp : viroSignomial Apos Aneg c h t ∈ signomialSet Apos Aneg :=
    mem_signomialSet_iff.mpr (hasSignedSupport_viroSignomial hdisj hc h ht_pos)
  have hft_sonc : IsSONC (viroSignomial Apos Aneg c h t) :=
    isSONC_of_isNonseparable_posSingSet_nonempty hns hft_supp ⟨x_star, hx_sing⟩
  have hsub := subsingleton_posSingSet_of_isSONC_intrinsicInterior hfull hrelint hft_supp hft_sonc
  exact Prod.ext rfl (hsub hx_sing' hx_sing)

/-- **Theorem 3.17 (uniqueness of critical parameter)** (
`main.tex:1951-1957`): for disjoint nonempty finite sets $\mathcal{A}_+, \mathcal{A}_- \subseteq
\mathbb{Z}^n$ with $\mathcal{A}_- \subseteq \mathrm{relint}(\Gamma)$ for a face $\Gamma$ of
$\mathrm{conv}(\mathcal{A}_+)$ and $(\mathcal{A}_+^\Gamma, \mathcal{A}_-^\Gamma)$
nonseparable, and any real lifting height $h \colon \mathcal{A} \to \mathbb{R}$,
`laurentCritParamSet Apos Aneg c h` has cardinality $1$ (and has a unique element), proved under
standard Lean axioms. -/
theorem ncard_laurentCritParamSet_eq_one_of_isNonseparable {n : ℕ}
    [DecidableEq (Fin n → ℤ)] [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℤ)} (hdisj : Disjoint Apos Aneg)
    (hneg : Aneg.Nonempty) {Γ : Set (Fin n → ℝ)}
    (hΓ_face : Convex.IsFace (supportHull (castSupport Apos)) Γ)
    (hrelint : (castSupport Aneg : Set (Fin n → ℝ)) ⊆ intrinsicInterior ℝ Γ)
    (hnsΓ : IsNonseparable
      (truncSupport (castSupport Apos) Γ) (truncSupport (castSupport Aneg) Γ))
    {c : ↑(Apos ∪ Aneg) → ℝ} (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg))
    {h : ↑(Apos ∪ Aneg) → ℝ} (hh : IsLiftingHeight {a : ↑(Apos ∪ Aneg) | a.1 ∈ Aneg} h) :
    (laurentCritParamSet Apos Aneg c h).ncard = 1 ∧
      ∃! t_star : ℝ, t_star ∈ laurentCritParamSet Apos Aneg c h := by
  have hdisj' : Disjoint (castSupport Apos) (castSupport Aneg) :=
    disjoint_castSupport_iff.mpr hdisj
  have hneg' : (castSupport Aneg).Nonempty := by
    obtain ⟨b, hb⟩ := hneg; exact ⟨castExp b, mem_castSupport_castExp_iff.mpr hb⟩
  have hc' := castSignedFun_mem_posCoeffOrthant hc
  have hh' := isLiftingHeight_castSignedFun hh
  obtain ⟨t_star, ht_mem, ht_uniq⟩ := existsUnique_mem_critParamSet_of_isNonseparable hdisj' hneg'
    hΓ_face hrelint hnsΓ hc' hh'
  rw [← laurentCritParamSet_def] at ht_mem
  have ht_uniq' : ∀ y, y ∈ laurentCritParamSet Apos Aneg c h → y = t_star := fun y hy ↦
    ht_uniq y (laurentCritParamSet_def Apos Aneg c h ▸ hy)
  have hset_eq : laurentCritParamSet Apos Aneg c h = {t_star} := by
    ext t; exact ⟨fun ht ↦ Set.mem_singleton_iff.mpr (ht_uniq' t ht), fun ht ↦ by
      rwa [Set.mem_singleton_iff.mp ht]⟩
  exact ⟨by rw [hset_eq, Set.ncard_singleton], ⟨t_star, ht_mem, ht_uniq'⟩⟩

/-- Unique positive `(t_*, x_*) ∈ ℝ_{>0} × ℝ^n_{>0}` solving the full-dimensional nonseparable
Laurent critical system `critSystem (castSupport Apos) (castSupport Aneg) ... = 0` when
$\mathcal{A}_- \subseteq \mathrm{relint}(\mathrm{conv}(\mathcal{A}_+))$, proved under standard
Lean axioms. -/
theorem existsUnique_viroCritSol_of_isNonseparable {n : ℕ}
    [DecidableEq (Fin n → ℤ)] [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℤ)}
    (hfull : IsFullDim (castSupport (Apos ∪ Aneg))) (hneg : Aneg.Nonempty)
    (hns : IsNonseparable (castSupport Apos) (castSupport Aneg))
    (hrelint : (castSupport Aneg : Set (Fin n → ℝ)) ⊆
      intrinsicInterior ℝ (supportHull (castSupport Apos)))
    {c : ↑(Apos ∪ Aneg) → ℝ} (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg))
    {h : ↑(Apos ∪ Aneg) → ℝ} (hh : IsLiftingHeight {a : ↑(Apos ∪ Aneg) | a.1 ∈ Aneg} h) :
    ∃! tx : ℝ × (Fin n → ℝ), 0 < tx.1 ∧ tx.2 ∈ Signomial.posOrthant n ∧
      critSystem (castSupport Apos) (castSupport Aneg)
        (viroCoeff (castSignedFun Apos Aneg c) (castSignedFun Apos Aneg h) tx.1) tx.2 = 0 := by
  have hunion : castSupport Apos ∪ castSupport Aneg = castSupport (Apos ∪ Aneg) := by
    convert (castSupport_union Apos Aneg).symm
  have hneg' : (castSupport Aneg).Nonempty := by
    obtain ⟨b, hb⟩ := hneg; exact ⟨castExp b, mem_castSupport_castExp_iff.mpr hb⟩
  have hc' := castSignedFun_mem_posCoeffOrthant hc
  have hh' := isLiftingHeight_castSignedFun hh
  exact existsUnique_viroCritSol_of_isNonseparable_signomial hns
    (by rwa [hunion]) hneg' hrelint hc' hh'

end Theorem317

/-! ### 3. Example 3.19: Square with barycenter -/

section Example319

/-- **Example 3.19 (nonseparability of the square with barycenter)**
(`main.tex:1980-1985`): `(castSupport squarePosSupport,
castSupport squareNegSupport)` is nonseparable, proved under standard Lean axioms. -/
theorem isNonseparable_squareSupports :
    IsNonseparable (castSupport squarePosSupport) (castSupport squareNegSupport) := by
  classical
  have hcast_neg : castSupport squareNegSupport = {castExp ![1, 1]} := by
    ext y
    simp [squareNegSupport_def, mem_castSupport_iff, eq_comm]
  have hb_not : castExp (![1, 1] : Fin 2 → ℤ) ∉ castSupport squarePosSupport := by
    intro hmem
    rw [mem_castSupport_castExp_iff] at hmem
    have hdisj := disjoint_squareSupports
    rw [Finset.disjoint_left] at hdisj
    exact hdisj hmem (by simp [squareNegSupport_def])
  have hb_int : castExp (![1, 1] : Fin 2 → ℤ) ∈
      intrinsicInterior ℝ (supportHull (castSupport squarePosSupport)) :=
    interior_subset_intrinsicInterior <|
      squareNegSupport_subset_interior_supportHull <|
        mem_castSupport_castExp_iff.mpr (by simp [squareNegSupport_def])
  rw [hcast_neg]
  exact isNonseparable_of_singleton_mem_intrinsicInterior hb_not hb_int

/-- In **Example 3.19** (`main.tex:1980-1985`), for every $c \in \mathbb{R}^5_{>0}$, the critical
parameter set for the square with barycenter is the singleton $\{t_+(c)\}$, proved under standard
Lean axioms. -/
theorem laurentInteriorCritParamSet_square_eq_singleton {c : Fin 5 → ℝ} (hc : ∀ i, 0 < c i) :
    laurentInteriorCritParamSet squarePosSupport squareNegSupport (squareCoeff c)
        (unitNegHeight squarePosSupport squareNegSupport) = {squareTPlus c} := by
  have hns : IsNonseparable (castSupport squarePosSupport) (castSupport squareNegSupport) := by
    convert isNonseparable_squareSupports
  have hrelint : (castSupport squareNegSupport : Set (Fin 2 → ℝ)) ⊆
      intrinsicInterior ℝ (supportHull (castSupport squarePosSupport)) :=
    squareNegSupport_subset_interior_supportHull.trans interior_subset_intrinsicInterior
  have htrunc_pos :
      truncSupport (castSupport squarePosSupport) (supportHull (castSupport squarePosSupport)) =
        castSupport squarePosSupport := by
    ext a; simp only [mem_truncSupport_iff, and_iff_left_iff_imp]
    exact fun ha ↦ subset_supportHull _ ha
  have htrunc_neg :
      truncSupport (castSupport squareNegSupport) (supportHull (castSupport squarePosSupport)) =
        castSupport squareNegSupport := by
    ext b; simp only [mem_truncSupport_iff, and_iff_left_iff_imp]
    exact fun hb ↦ intrinsicInterior_subset (hrelint hb)
  have hnsΓ : IsNonseparable
      (truncSupport (castSupport squarePosSupport) (supportHull (castSupport squarePosSupport)))
      (truncSupport (castSupport squareNegSupport)
        (supportHull (castSupport squarePosSupport))) := by
    simpa only [htrunc_pos, htrunc_neg] using hns
  have hc_orth := squareCoeff_mem_posCoeffOrthant hc
  have hh := isLiftingHeight_unitNegHeight squarePosSupport squareNegSupport
  obtain ⟨hncard, t_star, ht_mem, ht_uniq⟩ :=
    ncard_laurentCritParamSet_eq_one_of_isNonseparable disjoint_squareSupports
      ⟨![1, 1], by simp [squareNegSupport_def]⟩ (Convex.isFace_self _) hrelint hnsΓ hc_orth hh
  have hS_eq :
      laurentCritParamSet squarePosSupport squareNegSupport (squareCoeff c)
          (unitNegHeight squarePosSupport squareNegSupport) =
        laurentInteriorCritParamSet squarePosSupport squareNegSupport (squareCoeff c)
          (unitNegHeight squarePosSupport squareNegSupport) := by
    rw [laurentCritParamSet_def, laurentInteriorCritParamSet_def]
    exact critParamSet_eq_interiorCritParamSet_of_relint
      ⟨castExp ![1, 1], mem_castSupport_castExp_iff.mpr (by simp [squareNegSupport_def])⟩
      hrelint _ _
  have htplus_mem := (squareTPlus_mem_critParamSet hc).2
  have huniq : t_star = squareTPlus c :=
    (ht_uniq (squareTPlus c) ((Set.ext_iff.mp hS_eq _).mpr htplus_mem)).symm
  subst huniq
  ext t
  constructor
  · intro ht; exact Set.mem_singleton_iff.mpr (ht_uniq t ((Set.ext_iff.mp hS_eq t).mpr ht))
  · intro ht; rw [Set.mem_singleton_iff.mp ht]; exact htplus_mem

/-- **Example 3.19 (complete copositivity characterization for the square with barycenter)**
(`main.tex:1980-1985`): combining Theorem 3.17 with
Theorem A / Corollary 2.10 shows $T = \{t_+(c)\}$, so $c_0 + c_1 x_1^2 + c_2 x_2^2 + c_3 x_1^2
x_2^2 - c_4 x_1 x_2$ is copositive on $\mathbb{R}^2_{>0}$ if and only if
$c_4^2 \le 4(c_0 c_3 + c_1 c_2) + 8\sqrt{c_0 c_1 c_2 c_3}$, proved under standard Lean axioms. -/
theorem example_elimination_square_end {c : Fin 5 → ℝ} (hc : ∀ i, 0 < c i) :
    laurentInteriorCritParamSet squarePosSupport squareNegSupport (squareCoeff c)
        (unitNegHeight squarePosSupport squareNegSupport) = {squareTPlus c} ∧
      (IsCopositive (squareSignomial c) ↔
        c 4 ^ 2 ≤ 4 * (c 0 * c 3 + c 1 * c 2) + 8 * Real.sqrt (c 0 * c 1 * c 2 * c 3)) := by
  have hS := laurentInteriorCritParamSet_square_eq_singleton hc
  obtain ⟨⟨t_star, ht_mem, _, hisLeast⟩, hiff⟩ := cor_copositivity_interior
    disjoint_squareSupports ⟨![1, 1], by simp [squareNegSupport_def]⟩
    (squareNegSupport_subset_interior_supportHull.trans interior_subset_intrinsicInterior)
    (squareCoeff_mem_posCoeffOrthant hc)
    (isLiftingHeight_unitNegHeight squarePosSupport squareNegSupport)
  rw [hS, Set.mem_singleton_iff] at ht_mem
  subst ht_mem
  have hcop : IsCopositive (squareSignomial c) ↔ 1 ≤ squareTPlus c := by
    have h0 := hiff (squareTPlus c) hisLeast
    simpa [laurentToSignomial_laurentOfNonsigned] using h0
  exact ⟨hS, hcop.trans (one_le_squareTPlus_iff hc)⟩

end Example319

end Papers.arxiv_2512_07373
