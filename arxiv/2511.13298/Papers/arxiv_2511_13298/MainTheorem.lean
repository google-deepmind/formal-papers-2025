module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kazimierz Chomicz, Miłosz Płatek, Konstanty Smolira, Dylan Wyrzykowski, "A Family of Eight-Point
Conics Associated with the Cyclic Quadrilateral", arXiv:2511.13298 (v1),
https://arxiv.org/abs/2511.13298. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2511_13298.Defs
public import Papers.arxiv_2511_13298.ProjectivePrelims
import Papers.arxiv_2511_13298.BarycentricTools
import Papers.arxiv_2511_13298.PencilProjectivity
import Papers.arxiv_2511_13298.DiagramProof

/-!
# Eight-Point Conics Associated with a Cyclic Quadrilateral: Main Theorems & ETC Connections

Complete formalization of the main results of `arXiv:2511.13298v1`
(`A_Family_of_Eight-Point_Conics_arXiv.tex`):

1. **Theorem 2.5**: For any cyclic quadrilateral $ABCD$ and
   points $P_A, P_B, P_C, P_D$ on the Euler lines of $\triangle BCD, \triangle ACD, \triangle ABD,
   \triangle ABC$ sharing the common ratio $P_X H_X : P_X O$ (away from the circumcircle), the
   four vertices $A, B, C, D$ and the four isogonal conjugates $Q_A, Q_B, Q_C, Q_D$ all lie on a
   single conic (`eight_point_conic_of_eulerLineParam`,
   `eight_point_conic_of_sub_orthocenter_ratio`).
2. **Circumcircle exclusion and five-point conic transfer** (`isogonalConjugate_ne_circumcircle_pt`,
   `isAffineOnConic_sixth_of_five_points`).

## Source correspondence
* `A_Family_of_Eight-Point_Conics_arXiv.tex` (`arXiv:2511.13298v1`):
  - Section 2, Theorem 2.5: `eight_point_conic_of_eulerLineParam`,
    `eight_point_conic_of_sub_orthocenter_ratio`.

## Formalization Notes
None.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2511_13298

open EuclideanGeometry Matrix

local notation "P2" => EuclideanSpace ℝ (Fin 2)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

/-! ### Section 1: Polynomial Identity Helpers & Full Eight-Point Theorem -/

section MainEightPointTheorem

private lemma poly_eval_eq_zero_of_notMem_finset :
    ∀ (n : ℕ) (c : Fin (n + 1) → ℝ) (S : Finset ℝ),
      (∀ t ∉ S, ∑ i : Fin (n + 1), c i * t ^ (i : ℕ) = 0) →
      ∀ t : ℝ, ∑ i : Fin (n + 1), c i * t ^ (i : ℕ) = 0
  | 0, c, S, hS, t => by
    obtain ⟨t₀, ht₀⟩ := Infinite.exists_notMem_finset S
    have h0 := hS t₀ ht₀
    simpa [Fin.sum_univ_one] using h0
  | n + 1, c, S, hS, t => by
    obtain ⟨t₀, ht₀⟩ := Infinite.exists_notMem_finset S
    have h0 := hS t₀ ht₀
    let d' : Fin (n + 1) → ℝ := fun j ↦
      ∑ k : Fin (n + 1), if (j : ℕ) ≤ (k : ℕ) then c k.succ * t₀ ^ ((k : ℕ) - (j : ℕ)) else 0
    have hdiff : ∀ s : ℝ,
        ∑ i : Fin (n + 2), c i * s ^ (i : ℕ) - ∑ i : Fin (n + 2), c i * t₀ ^ (i : ℕ) =
          (s - t₀) * ∑ j : Fin (n + 1), d' j * s ^ (j : ℕ) := by
      intro s
      rw [← Finset.sum_sub_distrib, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, sub_self, zero_add, Fin.val_succ]
      have hterm : ∀ k : Fin (n + 1),
          c k.succ * s ^ ((k : ℕ) + 1) - c k.succ * t₀ ^ ((k : ℕ) + 1) =
            (s - t₀) * ∑ j : Fin (n + 1),
              (if (j : ℕ) ≤ (k : ℕ) then c k.succ * t₀ ^ ((k : ℕ) - (j : ℕ)) else 0) *
                s ^ (j : ℕ) := by
        intro k
        have hgeom : (s - t₀) * ∑ j ∈ Finset.range ((k : ℕ) + 1), s ^ j * t₀ ^ ((k : ℕ) - j) =
            s ^ ((k : ℕ) + 1) - t₀ ^ ((k : ℕ) + 1) := by
          rw [mul_comm]; exact geom_sum₂_mul s t₀ ((k : ℕ) + 1)
        have hsplit : ∑ j : Fin (n + 1),
            (if (j : ℕ) ≤ (k : ℕ) then c k.succ * t₀ ^ ((k : ℕ) - (j : ℕ)) else 0) *
              s ^ (j : ℕ) =
            c k.succ * ∑ j ∈ Finset.range ((k : ℕ) + 1), s ^ j * t₀ ^ ((k : ℕ) - j) := by
          rw [Fin.sum_univ_eq_sum_range
            (fun j ↦ (if j ≤ (k : ℕ) then c k.succ * t₀ ^ ((k : ℕ) - j) else 0) * s ^ j)]
          have hsub : Finset.range ((k : ℕ) + 1) ⊆ Finset.range (n + 1) :=
            Finset.range_mono (Nat.succ_le_of_lt k.2)
          rw [← Finset.sum_subset hsub (fun j _ hj ↦ by
            have hnot : ¬ j ≤ (k : ℕ) := by
              rw [Finset.mem_range, Nat.lt_succ_iff] at hj; exact hj
            simp [hnot]), Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hle : j ≤ (k : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          simp only [hle, ↓reduceIte]; ring
        rw [hsplit, ← mul_sub, ← hgeom]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [d']
      rw [Finset.sum_mul]
    have hd'_zero : ∀ s ∉ insert t₀ S, ∑ j : Fin (n + 1), d' j * s ^ (j : ℕ) = 0 := by
      intro s hs
      rw [Finset.mem_insert, not_or] at hs
      have h1 := hdiff s
      rw [hS s hs.2, h0, sub_zero] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left (sub_ne_zero.mpr hs.1)
    have hrec := poly_eval_eq_zero_of_notMem_finset n d' (insert t₀ S) hd'_zero t
    have hfinal := hdiff t
    rw [h0, sub_zero, hrec, mul_zero] at hfinal
    exact hfinal

private lemma poly5_eval_eq_zero {c0 c1 c2 c3 c4 c5 : ℝ} {S : Finset ℝ}
    (hS : ∀ t ∉ S, c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4 + c5 * t ^ 5 = 0)
    (t : ℝ) : c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4 + c5 * t ^ 5 = 0 := by
  let c : Fin 6 → ℝ := ![c0, c1, c2, c3, c4, c5]
  have hsum : ∀ s : ℝ,
      ∑ i : Fin 6, c i * s ^ (i : ℕ) =
        c0 + c1 * s + c2 * s ^ 2 + c3 * s ^ 3 + c4 * s ^ 4 + c5 * s ^ 5 := by
    intro s
    simp [Fin.sum_univ_six, c]
  rw [← hsum t]
  exact poly_eval_eq_zero_of_notMem_finset 5 c S (fun s hs ↦ (hsum s).trans (hS s hs)) t

private lemma affine_fun_ne_zero_finset {α β : ℝ} (h : α ≠ 0 ∨ β ≠ 0) :
    ∃ S : Finset ℝ, ∀ lam ∉ S, (1 - lam) * α + lam * β ≠ 0 := by
  by_cases hslope : β - α = 0
  · have hα : α ≠ 0 := h.elim id (fun hβ ↦ fun hα ↦ hβ (by linarith))
    refine ⟨∅, fun lam _ h0 ↦ hα ?_⟩
    linear_combination h0 - lam * hslope
  · refine ⟨{-α / (β - α)}, fun lam hlam h0 ↦ hlam ?_⟩
    rw [Finset.mem_singleton, eq_div_iff hslope]
    linear_combination h0

private lemma dist_eulerLinePoint_ne_finset {O H : P2} {R : ℝ} (hR : 0 < R) :
    ∃ S : Finset ℝ, ∀ lam ∉ S, dist (eulerLinePoint O H lam) O ≠ R := by
  by_cases hHO : ‖H - O‖ = 0
  · refine ⟨∅, fun lam _ hdist ↦ hR.ne' ?_⟩
    rw [eulerLinePoint_def, dist_eq_norm, add_sub_cancel_left, norm_smul, hHO, mul_zero] at hdist
    exact hdist.symm
  · let r : ℝ := R / ‖H - O‖
    refine ⟨{r, -r}, fun lam hlam hdist ↦ hlam ?_⟩
    rw [Finset.mem_insert, Finset.mem_singleton]
    rw [eulerLinePoint_def, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hdist
    have habs : |lam| = r := by
      dsimp only [r]; rw [eq_div_iff hHO]; linarith
    rcases abs_cases lam with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl (h1 ▸ habs)
    · exact Or.inr (by linarith)

private lemma baryPoint_baryToProj_eq_self {X Y Z : P2}
    (h : AffineIndependent ℝ ![X, Y, Z]) (P : P2) :
    baryPoint X Y Z (baryToProj h P 0) (baryToProj h P 1) (baryToProj h P 2) = P := by
  simpa only [baryToProj_apply] using baryPoint_orthBaryCoord_eq_self h P

private lemma sum_baryToProj_three {X Y Z : P2}
    (h : AffineIndependent ℝ ![X, Y, Z]) (P : P2) :
    baryToProj h P 0 + baryToProj h P 1 + baryToProj h P 2 = 1 := by
  simpa only [Fin.sum_univ_three, add_assoc] using sum_baryToProj h P

private lemma dotProduct_mulVec_conj (S M : M3) (v : Fin 3 → ℝ) :
    dotProduct (S.mulVec v) (M.mulVec (S.mulVec v)) =
      dotProduct v ((Sᵀ * M * S).mulVec v) := by
  simp only [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private lemma baryToProj_O_or_orthocenter_ne_zero {X Y Z O : P2} {R : ℝ}
    (hX : dist X O = R) (hY : dist Y O = R) (hZ : dist Z O = R)
    (hXYZ : AffineIndependent ℝ ![X, Y, Z]) (i : Fin 3) :
    baryToProj hXYZ O i ≠ 0 ∨
      baryToProj hXYZ (Affine.Triangle.orthocenter ⟨![X, Y, Z], hXYZ⟩) i ≠ 0 := by
  by_contra hboth; push Not at hboth
  obtain ⟨hOi, hHi⟩ := hboth
  set H := Affine.Triangle.orthocenter ⟨![X, Y, Z], hXYZ⟩
  have hH_eq : H = O + (X - O) + (Y - O) + (Z - O) := orthocenter_of_dist_eq hX hY hZ hXYZ
  have hsumO := sum_baryToProj_three hXYZ O
  have hsumH := sum_baryToProj_three hXYZ H
  have hO_rec :
      O = baryToProj hXYZ O 0 • X + baryToProj hXYZ O 1 • Y + baryToProj hXYZ O 2 • Z := by
    nth_rw 1 [(baryPoint_baryToProj_eq_self hXYZ O).symm]
    rw [baryPoint_eq_linear_combination X Y Z (hsumO ▸ one_ne_zero), hsumO, inv_one,
      one_mul, one_mul, one_mul]
  have hmid_contra (U V W : P2) (a b : ℝ) (hV : dist V O = R) (hW : dist W O = R)
      (hO_vw : O = a • V + b • W) (hsum_ab : a + b = 1)
      (hH_of_mid : O = (1 / 2 : ℝ) • (V + W) → H = U) (hHU_coord : baryToProj hXYZ H i = 0)
      (hUi_one : baryToProj hXYZ U i = 1) (hVW : V ≠ W) : False := by
    have hsqO : ⟪O - (1 / 2 : ℝ) • (V + W), V - W⟫_ℝ = 0 := by
      have hm : O - (1 / 2 : ℝ) • (V + W) = (1 / 2 : ℝ) • ((O - V) + (O - W)) := by module
      have hvw_eq : V - W = (O - W) - (O - V) := by abel
      rw [hm, hvw_eq, inner_smul_left, RCLike.conj_to_real, inner_add_left,
        inner_sub_right (O - V), inner_sub_right (O - W), real_inner_comm (O - W) (O - V),
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        ← dist_eq_norm, ← dist_eq_norm, dist_comm O V, dist_comm O W, hV, hW]; ring
    have hO_sub : O - (1 / 2 : ℝ) • (V + W) = (a - 1 / 2) • (V - W) := by
      have h1' : O - (1 / 2 : ℝ) • (V + W) = (a - 1 / 2) • V + (b - 1 / 2) • W := by
        rw [hO_vw]; module
      have h2' : b - 1 / 2 = -(a - 1 / 2) := by linarith
      rw [h1', h2']; module
    rw [hO_sub, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      mul_eq_zero] at hsqO
    rcases hsqO with hc | hvw0
    · have hO_mid : O = (1 / 2 : ℝ) • (V + W) := sub_eq_zero.mp (by rw [hO_sub, hc, zero_smul])
      rw [hH_of_mid hO_mid, hUi_one] at hHU_coord; norm_num at hHU_coord
    · exact hVW (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hvw0)))
  have hU_self (U V W : P2) (hUVW : AffineIndependent ℝ ![U, V, W]) :
      baryToProj hUVW U 0 = 1 ∧ baryToProj hUVW V 1 = 1 ∧ baryToProj hUVW W 2 = 1 :=
    ⟨by simp [baryToProj_apply], by simp [baryToProj_apply], by simp [baryToProj_apply]⟩
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hOi hHi
  · exact hmid_contra X Y Z _ _ hY hZ (by rw [hO_rec, hOi, zero_smul, zero_add]) (by linarith)
      (fun hm ↦ by rw [hH_eq, hm]; module) hHi (hU_self X Y Z hXYZ).1
      (hXYZ.injective.ne (by decide : (1 : Fin 3) ≠ 2))
  · exact hmid_contra Y X Z _ _ hX hZ (by rw [hO_rec, hOi, zero_smul]; module) (by linarith)
      (fun hm ↦ by rw [hH_eq, hm]; module) hHi (hU_self X Y Z hXYZ).2.1
      (hXYZ.injective.ne (by decide : (0 : Fin 3) ≠ 2))
  · exact hmid_contra Z X Y _ _ hX hY (by rw [hO_rec, hOi, zero_smul, add_zero]) (by linarith)
      (fun hm ↦ by rw [hH_eq, hm]; module) hHi (hU_self X Y Z hXYZ).2.2
      (hXYZ.injective.ne (by decide : (0 : Fin 3) ≠ 1))

private lemma baryToProj_eulerLinePoint {X Y Z O : P2}
    (hXYZ : AffineIndependent ℝ ![X, Y, Z]) (H : P2) (lam : ℝ) (i : Fin 3) :
    baryToProj hXYZ (eulerLinePoint O H lam) i =
      (1 - lam) * baryToProj hXYZ O i + lam * baryToProj hXYZ H i := by
  have hsumO := sum_baryToProj_three hXYZ O
  have hsumH := sum_baryToProj_three hXYZ H
  let w0 := (1 - lam) * baryToProj hXYZ O 0 + lam * baryToProj hXYZ H 0
  let w1 := (1 - lam) * baryToProj hXYZ O 1 + lam * baryToProj hXYZ H 1
  let w2 := (1 - lam) * baryToProj hXYZ O 2 + lam * baryToProj hXYZ H 2
  have hsumW : w0 + w1 + w2 = 1 := by
    dsimp [w0, w1, w2]; linear_combination (1 - lam) * hsumO + lam * hsumH
  have hO_rec :
      O = baryToProj hXYZ O 0 • X + baryToProj hXYZ O 1 • Y + baryToProj hXYZ O 2 • Z := by
    nth_rw 1 [(baryPoint_baryToProj_eq_self hXYZ O).symm]
    rw [baryPoint_eq_linear_combination X Y Z (hsumO ▸ one_ne_zero), hsumO, inv_one,
      one_mul, one_mul, one_mul]
  have hH_rec :
      H = baryToProj hXYZ H 0 • X + baryToProj hXYZ H 1 • Y + baryToProj hXYZ H 2 • Z := by
    nth_rw 1 [(baryPoint_baryToProj_eq_self hXYZ H).symm]
    rw [baryPoint_eq_linear_combination X Y Z (hsumH ▸ one_ne_zero), hsumH, inv_one,
      one_mul, one_mul, one_mul]
  have hpt : baryPoint X Y Z w0 w1 w2 = eulerLinePoint O H lam := by
    rw [baryPoint_eq_linear_combination X Y Z (hsumW ▸ one_ne_zero), hsumW, inv_one,
      one_mul, one_mul, one_mul, eulerLinePoint_def]
    dsimp [w0, w1, w2]
    calc ((1 - lam) * baryToProj hXYZ O 0 + lam * baryToProj hXYZ H 0) • X +
          ((1 - lam) * baryToProj hXYZ O 1 + lam * baryToProj hXYZ H 1) • Y +
          ((1 - lam) * baryToProj hXYZ O 2 + lam * baryToProj hXYZ H 2) • Z
        = (1 - lam) • (baryToProj hXYZ O 0 • X + baryToProj hXYZ O 1 • Y +
            baryToProj hXYZ O 2 • Z) +
          lam • (baryToProj hXYZ H 0 • X + baryToProj hXYZ H 1 • Y +
            baryToProj hXYZ H 2 • Z) := by module
      _ = (1 - lam) • O + lam • H := by rw [← hO_rec, ← hH_rec]
      _ = O + lam • (H - O) := by module
  have hb := baryToProj_baryPoint hXYZ (hsumW ▸ one_ne_zero)
  rw [hpt] at hb
  have hbi := congrFun hb i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, baryWeights_zero, baryWeights_one,
      baryWeights_two, hsumW, inv_one, one_mul] at hbi ⊢ <;>
    exact hbi

/-- The Euclidean isogonal conjugate of a point off the circumcircle cannot equal any fourth
distinct point on the circumcircle. -/
theorem isogonalConjugate_ne_circumcircle_pt {X Y Z W O P : P2} {R : ℝ}
    (hX : dist X O = R) (hY : dist Y O = R) (hZ : dist Z O = R) (hW : dist W O = R)
    (hXYZ : AffineIndependent ℝ ![X, Y, Z]) (hP : dist P O ≠ R)
    (hWX : W ≠ X) (hWY : W ≠ Y) (hWZ : W ≠ Z) :
    isogonalConjugate hXYZ P ≠ W := by
  intro heq
  have hsumP := sum_baryToProj_three hXYZ P
  have hsumW := sum_baryToProj_three hXYZ W
  let p' := projIsogonal (‖Y -ᵥ Z‖ ^ 2) (‖Z -ᵥ X‖ ^ 2) (‖X -ᵥ Y‖ ^ 2) (baryToProj hXYZ P)
  have hp'sum : p' 0 + p' 1 + p' 2 ≠ 0 := by
    intro h0; apply hP
    rw [← baryPoint_baryToProj_eq_self hXYZ P,
      ← circumcenter_of_dist_eq hX hY hZ hXYZ, ← circumradius_of_dist_eq hX hY hZ hXYZ]
    refine (dist_baryPoint_circumcenter_eq_circumradius_iff
      (Affine.Simplex.mk ![X, Y, Z] hXYZ) (hsumP ▸ one_ne_zero)).mpr ?_
    simp only [p', projIsogonal_zero, projIsogonal_one, projIsogonal_two, Matrix.cons_val,
      dist_eq_norm_vsub P2] at h0 ⊢
    linear_combination h0
  have hQ_bary : baryToProj hXYZ (isogonalConjugate hXYZ P) = baryWeights (p' 0) (p' 1) (p' 2) := by
    have hQ : isogonalConjugate hXYZ P = baryPoint X Y Z (p' 0) (p' 1) (p' 2) := by
      simp only [isogonalConjugate_def, paramIsogonalPoint_def, p', projIsogonal_zero,
        projIsogonal_one, projIsogonal_two, baryToProj_apply]; congr 1; ring
    rw [hQ]; exact baryToProj_baryPoint hXYZ hp'sum
  have hW_circ : ‖Y -ᵥ Z‖ ^ 2 * baryToProj hXYZ W 1 * baryToProj hXYZ W 2 +
      ‖Z -ᵥ X‖ ^ 2 * baryToProj hXYZ W 0 * baryToProj hXYZ W 2 +
      ‖X -ᵥ Y‖ ^ 2 * baryToProj hXYZ W 0 * baryToProj hXYZ W 1 = 0 := by
    have hcircW : dist (baryPoint X Y Z (baryToProj hXYZ W 0) (baryToProj hXYZ W 1)
        (baryToProj hXYZ W 2)) (Affine.Simplex.mk ![X, Y, Z] hXYZ).circumcenter =
        (Affine.Simplex.mk ![X, Y, Z] hXYZ).circumradius := by
      rw [baryPoint_baryToProj_eq_self, circumcenter_of_dist_eq hX hY hZ hXYZ,
        circumradius_of_dist_eq hX hY hZ hXYZ]; exact hW
    simpa only [Matrix.cons_val, dist_eq_norm_vsub P2] using
      (dist_baryPoint_circumcenter_eq_circumradius_iff
        (Affine.Simplex.mk ![X, Y, Z] hXYZ) (hsumW ▸ one_ne_zero)).mp hcircW
  have hb0 := congrFun (congrArg (baryToProj hXYZ) heq) 0
  have hb1 := congrFun (congrArg (baryToProj hXYZ) heq) 1
  have hb2 := congrFun (congrArg (baryToProj hXYZ) heq) 2
  rw [hQ_bary, baryWeights_zero] at hb0
  rw [hQ_bary, baryWeights_one] at hb1
  rw [hQ_bary, baryWeights_two] at hb2
  have ha₂ : ‖Y -ᵥ Z‖ ^ 2 ≠ 0 := by
    rw [← dist_eq_norm_vsub P2]; exact (dist_sq_BC_pos hXYZ).ne'
  have hb₂ : ‖Z -ᵥ X‖ ^ 2 ≠ 0 := by
    rw [← dist_eq_norm_vsub P2]; exact (dist_sq_CA_pos hXYZ).ne'
  have hc₂ : ‖X -ᵥ Y‖ ^ 2 ≠ 0 := by
    rw [← dist_eq_norm_vsub P2]; exact (dist_sq_AB_pos hXYZ).ne'
  let s := p' 0 + p' 1 + p' 2
  have hprod : s⁻¹ ^ 2 * (‖Y -ᵥ Z‖ ^ 2 * ‖Z -ᵥ X‖ ^ 2 * ‖X -ᵥ Y‖ ^ 2 *
      (baryToProj hXYZ P 0 * baryToProj hXYZ P 1 * baryToProj hXYZ P 2) *
      (baryToProj hXYZ P 0 + baryToProj hXYZ P 1 + baryToProj hXYZ P 2)) = 0 := by
    have h1 : ‖Y -ᵥ Z‖ ^ 2 * (s⁻¹ * p' 1) * (s⁻¹ * p' 2) +
        ‖Z -ᵥ X‖ ^ 2 * (s⁻¹ * p' 0) * (s⁻¹ * p' 2) +
        ‖X -ᵥ Y‖ ^ 2 * (s⁻¹ * p' 0) * (s⁻¹ * p' 1) = 0 := by
      dsimp only [s]; rw [hb0, hb1, hb2]; exact hW_circ
    simp only [s, p', projIsogonal_zero, projIsogonal_one, projIsogonal_two] at h1 ⊢
    linear_combination h1
  rw [hsumP, mul_one] at hprod
  have hs_inv2 : s⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hp'sum)
  simp only [mul_eq_zero, hs_inv2, ha₂, hb₂, hc₂, false_or] at hprod
  rcases hprod with (hx0 | hy0) | hz0
  · have hp0 : p' 1 = 0 ∧ p' 2 = 0 := by
      simp only [p', projIsogonal_one, projIsogonal_two, hx0, mul_zero, zero_mul, and_self]
    have hw1 : baryToProj hXYZ W 1 = 0 := by rw [← hb1, hp0.1, mul_zero]
    have hw2 : baryToProj hXYZ W 2 = 0 := by rw [← hb2, hp0.2, mul_zero]
    have hw0 : baryToProj hXYZ W 0 = 1 := by linarith
    exact hWX
      (by rw [← baryPoint_baryToProj_eq_self hXYZ W, hw0, hw1, hw2, baryPoint_one_zero_zero])
  · have hp0 : p' 0 = 0 ∧ p' 2 = 0 := by
      simp only [p', projIsogonal_zero, projIsogonal_two, hy0, mul_zero, zero_mul, and_self]
    have hw0 : baryToProj hXYZ W 0 = 0 := by rw [← hb0, hp0.1, mul_zero]
    have hw2 : baryToProj hXYZ W 2 = 0 := by rw [← hb2, hp0.2, mul_zero]
    have hw1 : baryToProj hXYZ W 1 = 1 := by linarith
    exact hWY
      (by rw [← baryPoint_baryToProj_eq_self hXYZ W, hw0, hw1, hw2, baryPoint_zero_one_zero])
  · have hp0 : p' 0 = 0 ∧ p' 1 = 0 := by
      simp only [p', projIsogonal_zero, projIsogonal_one, hz0, mul_zero, zero_mul, and_self]
    have hw0 : baryToProj hXYZ W 0 = 0 := by rw [← hb0, hp0.1, mul_zero]
    have hw1 : baryToProj hXYZ W 1 = 0 := by rw [← hb1, hp0.2, mul_zero]
    have hw2 : baryToProj hXYZ W 2 = 1 := by linarith
    exact hWZ
      (by rw [← baryPoint_baryToProj_eq_self hXYZ W, hw0, hw1, hw2, baryPoint_zero_zero_one])

/-- Two nonsingular conics sharing five points (no three collinear) coincide on any sixth point. -/
theorem isAffineOnConic_sixth_of_five_points {A B C D Q_D Q_B O : P2} {R : ℝ}
    (h : IsCyclicQuad A B C D O R)
    (hQD_sides : ∀ i : Fin 3, baryToProj h.affineIndependent_ABC Q_D i ≠ 0)
    (hQDD : Q_D ≠ D)
    {M₁ M₂ : M3} (hM₁_sym : M₁.IsSymm) (hM₂_sym : M₂.IsSymm) (hM₂_ne : M₂ ≠ 0)
    (hM₁A : IsAffineOnConic M₁ A) (hM₁B : IsAffineOnConic M₁ B)
    (hM₁C : IsAffineOnConic M₁ C) (hM₁D : IsAffineOnConic M₁ D) (hM₁QD : IsAffineOnConic M₁ Q_D)
    (hM₂A : IsAffineOnConic M₂ A) (hM₂B : IsAffineOnConic M₂ B)
    (hM₂C : IsAffineOnConic M₂ C) (hM₂D : IsAffineOnConic M₂ D) (hM₂QD : IsAffineOnConic M₂ Q_D)
    (hM₂QB : IsAffineOnConic M₂ Q_B) :
    IsAffineOnConic M₁ Q_B := by
  have hABC := h.affineIndependent_ABC
  have hD_sides : ∀ i : Fin 3, baryToProj hABC D i ≠ 0 := by
    intro i hi
    have hsum := sum_baryToProj_three hABC D
    have hD_lin : D = baryToProj hABC D 0 • A + baryToProj hABC D 1 • B +
        baryToProj hABC D 2 • C := by
      nth_rw 1 [(baryPoint_baryToProj_eq_self hABC D).symm]
      rw [baryPoint_eq_linear_combination A B C (hsum ▸ one_ne_zero), hsum, inv_one,
        one_mul, one_mul, one_mul]
    have hnot_col (U V : P2) (t : ℝ) (hD_eq : D = (1 - t) • U + t • V)
        (hUVD : AffineIndependent ℝ ![U, V, D]) : False := by
      have hmem : D ∈ affineSpan ℝ ({U, V} : Set P2) := by
        rw [hD_eq, ← AffineMap.lineMap_apply_module]
        exact AffineMap.lineMap_mem_affineSpan_pair t U V
      have hnc := affineIndependent_iff_not_collinear_set.mp hUVD
      rw [show ({U, V, D} : Set P2) = insert D ({U, V} : Set P2) by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto] at hnc
      exact hnc ((collinear_insert_iff_of_mem_affineSpan hmem).mpr (collinear_pair ℝ U V))
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi
    · refine hnot_col B C (baryToProj hABC D 2) ?_ h.affineIndependent_BCD
      rw [hi, show baryToProj hABC D 1 = 1 - baryToProj hABC D 2 by linarith [hi, hsum]] at hD_lin
      nth_rw 1 [hD_lin]; module
    · refine hnot_col A C (baryToProj hABC D 2) ?_ h.affineIndependent_ACD
      rw [hi, show baryToProj hABC D 0 = 1 - baryToProj hABC D 2 by linarith [hi, hsum]] at hD_lin
      nth_rw 1 [hD_lin]; module
    · refine hnot_col A B (baryToProj hABC D 1) ?_ h.affineIndependent_ABD
      rw [hi, show baryToProj hABC D 0 = 1 - baryToProj hABC D 1 by linarith [hi, hsum]] at hD_lin
      nth_rw 1 [hD_lin]; module
  let N₁ := (baryToProjMatrix A B C)ᵀ * M₁ * baryToProjMatrix A B C
  let N₂ := (baryToProjMatrix A B C)ᵀ * M₂ * baryToProjMatrix A B C
  have hN₁_sym : N₁.IsSymm := by
    dsimp only [Matrix.IsSymm, N₁]
    simp only [Matrix.transpose_mul, transpose_transpose, hM₁_sym.eq, Matrix.mul_assoc]
  have hN₂_sym : N₂.IsSymm := by
    dsimp only [Matrix.IsSymm, N₂]
    simp only [Matrix.transpose_mul, transpose_transpose, hM₂_sym.eq, Matrix.mul_assoc]
  have hN_on (M : M3) (P : P2) (hMP : IsAffineOnConic M P) :
      IsOnConic ((baryToProjMatrix A B C)ᵀ * M * baryToProjMatrix A B C)
        ![baryToProj hABC P 0, baryToProj hABC P 1, baryToProj hABC P 2] := by
    rw [isOnConic_iff, ← dotProduct_mulVec_conj]
    have hb : (baryToProjMatrix A B C).mulVec
        ![baryToProj hABC P 0, baryToProj hABC P 1, baryToProj hABC P 2] = affineToProj P := by
      simpa only [baryToProj_apply] using baryToProjMatrix_mulVec_orthBaryCoord hABC P
    rw [hb]; exact isOnConic_iff.mp (isAffineOnConic_iff.mp hMP)
  have hA_bary : ![baryToProj hABC A 0, baryToProj hABC A 1, baryToProj hABC A 2] =
      ![1, 0, 0] := by ext i; fin_cases i <;> simp [baryToProj_apply]
  have hB_bary : ![baryToProj hABC B 0, baryToProj hABC B 1, baryToProj hABC B 2] =
      ![0, 1, 0] := by ext i; fin_cases i <;> simp [baryToProj_apply]
  have hC_bary : ![baryToProj hABC C 0, baryToProj hABC C 1, baryToProj hABC C 2] =
      ![0, 0, 1] := by ext i; fin_cases i <;> simp [baryToProj_apply]
  have hnp : ¬(baryToProj hABC D 1 * baryToProj hABC Q_D 0 =
        baryToProj hABC D 0 * baryToProj hABC Q_D 1 ∧
      baryToProj hABC D 2 * baryToProj hABC Q_D 1 =
        baryToProj hABC D 1 * baryToProj hABC Q_D 2 ∧
      baryToProj hABC D 0 * baryToProj hABC Q_D 2 =
        baryToProj hABC D 2 * baryToProj hABC Q_D 0) := by
    rintro ⟨h01, h12, h02⟩
    have hsumD := sum_baryToProj_three hABC D
    have hsumQ := sum_baryToProj_three hABC Q_D
    have hq0 : baryToProj hABC Q_D 0 = baryToProj hABC D 0 := by
      have h1 : baryToProj hABC Q_D 0 *
          (baryToProj hABC D 0 + baryToProj hABC D 1 + baryToProj hABC D 2) =
          baryToProj hABC D 0 *
          (baryToProj hABC Q_D 0 + baryToProj hABC Q_D 1 + baryToProj hABC Q_D 2) := by
        linear_combination h01 - h02
      rwa [hsumD, hsumQ, mul_one, mul_one] at h1
    have hq1 : baryToProj hABC Q_D 1 = baryToProj hABC D 1 :=
      mul_left_cancel₀ (hD_sides 0) (by linear_combination -h01 + baryToProj hABC D 1 * hq0)
    have hq2 : baryToProj hABC Q_D 2 = baryToProj hABC D 2 :=
      mul_left_cancel₀ (hD_sides 0) (by linear_combination h02 + baryToProj hABC D 2 * hq0)
    apply hQDD
    rw [← baryPoint_baryToProj_eq_self hABC Q_D, ← baryPoint_baryToProj_eq_self hABC D,
      hq0, hq1, hq2]
  obtain ⟨c₁, hc₁_eq, _⟩ := fivePointCircumconicMatrix_unique
    (hD_sides 0) (hD_sides 1) (hD_sides 2)
    (hQD_sides 0) (hQD_sides 1) (hQD_sides 2) hnp hN₁_sym
    (hA_bary ▸ hN_on M₁ A hM₁A) (hB_bary ▸ hN_on M₁ B hM₁B) (hC_bary ▸ hN_on M₁ C hM₁C)
    (hN_on M₁ D hM₁D) (hN_on M₁ Q_D hM₁QD)
  obtain ⟨c₂, hc₂_eq, _⟩ := fivePointCircumconicMatrix_unique
    (hD_sides 0) (hD_sides 1) (hD_sides 2)
    (hQD_sides 0) (hQD_sides 1) (hQD_sides 2) hnp hN₂_sym
    (hA_bary ▸ hN_on M₂ A hM₂A) (hB_bary ▸ hN_on M₂ B hM₂B) (hC_bary ▸ hN_on M₂ C hM₂C)
    (hN_on M₂ D hM₂D) (hN_on M₂ Q_D hM₂QD)
  have hrec (M : M3) :
      baryConicToCartesianMatrix A B C
        ((baryToProjMatrix A B C)ᵀ * M * baryToProjMatrix A B C) = M := by
    rw [baryConicToCartesianMatrix_def]
    calc (projToBaryMatrix A B C)ᵀ *
          ((baryToProjMatrix A B C)ᵀ * M * baryToProjMatrix A B C) *
          projToBaryMatrix A B C
        = (baryToProjMatrix A B C * projToBaryMatrix A B C)ᵀ * M *
            (baryToProjMatrix A B C * projToBaryMatrix A B C) := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = M := by
            have hR : baryToProjMatrix A B C * projToBaryMatrix A B C = 1 := by
              rw [projToBaryMatrix_def]
              exact Matrix.mul_nonsing_inv _
                (isUnit_iff_ne_zero.mpr (baryToProjMatrix_det_ne_zero hABC))
            rw [hR, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hM₂_eq : M₂ = c₂ • baryConicToCartesianMatrix A B C (fivePointCircumconicMatrix
      (baryToProj hABC D 0) (baryToProj hABC D 1) (baryToProj hABC D 2)
      (baryToProj hABC Q_D 0) (baryToProj hABC Q_D 1) (baryToProj hABC Q_D 2)) := by
    have h1 : baryConicToCartesianMatrix A B C N₂ = M₂ := hrec M₂
    rw [hc₂_eq, baryConicToCartesianMatrix_def, Matrix.mul_smul, Matrix.smul_mul,
      ← baryConicToCartesianMatrix_def] at h1
    exact h1.symm
  have hM₁_eq : M₁ = c₁ • baryConicToCartesianMatrix A B C (fivePointCircumconicMatrix
      (baryToProj hABC D 0) (baryToProj hABC D 1) (baryToProj hABC D 2)
      (baryToProj hABC Q_D 0) (baryToProj hABC Q_D 1) (baryToProj hABC Q_D 2)) := by
    have h1 : baryConicToCartesianMatrix A B C N₁ = M₁ := hrec M₁
    rw [hc₁_eq, baryConicToCartesianMatrix_def, Matrix.mul_smul, Matrix.smul_mul,
      ← baryConicToCartesianMatrix_def] at h1
    exact h1.symm
  have hc₂_ne : c₂ ≠ 0 := fun hc0 ↦ hM₂_ne (by rw [hM₂_eq, hc0, zero_smul])
  rw [isAffineOnConic_iff, hM₂_eq, isOnConic_smul_matrix_iff hc₂_ne] at hM₂QB
  rw [isAffineOnConic_iff, hM₁_eq]
  exact isOnConic_smul_matrix c₁ hM₂QB

private lemma phiA_pencil_isAffineOnConic_isogonal_sub {A B C D O : P2} {R : ℝ}
    (h : IsCyclicQuad A B C D O R)
    {U V W : P2} (hUVW : AffineIndependent ℝ ![U, V, W])
    (hU : dist U O = R) (hV : dist V O = R) (hW : dist W O = R)
    (hgen : ∃ S : Finset ℝ, ∀ lam ∉ S,
      dist (eulerLinePoint O (Affine.Triangle.orthocenter ⟨![U, V, W], hUVW⟩) lam) O ≠ R →
      IsAffineOnConic (phiAPencil h 1 lam)
        (isogonalConjugate hUVW
          (eulerLinePoint O (Affine.Triangle.orthocenter ⟨![U, V, W], hUVW⟩) lam)))
    (lam : ℝ)
    (hP : dist (eulerLinePoint O (Affine.Triangle.orthocenter ⟨![U, V, W], hUVW⟩) lam) O ≠ R) :
    IsAffineOnConic (phiAPencil h 1 lam)
      (isogonalConjugate hUVW
        (eulerLinePoint O (Affine.Triangle.orthocenter ⟨![U, V, W], hUVW⟩) lam)) := by
  obtain ⟨S, hS⟩ := hgen
  let H := Affine.Triangle.orthocenter ⟨![U, V, W], hUVW⟩
  let a₂ := ‖V -ᵥ W‖ ^ 2; let b₂ := ‖W -ᵥ U‖ ^ 2; let c₂ := ‖U -ᵥ V‖ ^ 2
  let x₀ := baryToProj hUVW O 0; let y₀ := baryToProj hUVW O 1; let z₀ := baryToProj hUVW O 2
  let x₁ := baryToProj hUVW H 0; let y₁ := baryToProj hUVW H 1; let z₁ := baryToProj hUVW H 2
  let x : ℝ → ℝ := fun t ↦ (1 - t) * x₀ + t * x₁
  let y : ℝ → ℝ := fun t ↦ (1 - t) * y₀ + t * y₁
  let z : ℝ → ℝ := fun t ↦ (1 - t) * z₀ + t * z₁
  let w0 : ℝ → ℝ := fun t ↦ a₂ * y t * z t
  let w1 : ℝ → ℝ := fun t ↦ b₂ * z t * x t
  let w2 : ℝ → ℝ := fun t ↦ c₂ * x t * y t
  let B := baryToAffineMatrix U V W
  let M₀ := phiAPencil h 1 0
  let M₁ := phiAPencil h 0 1
  let F : ℝ → ℝ := fun t ↦
    dotProduct (B.mulVec ![w0 t, w1 t, w2 t]) ((M₀ + t • M₁).mulVec (B.mulVec ![w0 t, w1 t, w2 t]))
  have hF_eq : ∀ t : ℝ, dist (eulerLinePoint O H t) O ≠ R →
      let s := w0 t + w1 t + w2 t
      s ≠ 0 ∧ F t = s ^ 2 *
        dotProduct (affineToProj (isogonalConjugate hUVW (eulerLinePoint O H t)))
          ((phiAPencil h 1 t).mulVec
            (affineToProj (isogonalConjugate hUVW (eulerLinePoint O H t)))) := by
    intro t ht
    have hsumP := sum_baryToProj_three hUVW (eulerLinePoint O H t)
    have hx_eq : baryToProj hUVW (eulerLinePoint O H t) 0 = x t :=
      baryToProj_eulerLinePoint hUVW H t 0
    have hy_eq : baryToProj hUVW (eulerLinePoint O H t) 1 = y t :=
      baryToProj_eulerLinePoint hUVW H t 1
    have hz_eq : baryToProj hUVW (eulerLinePoint O H t) 2 = z t :=
      baryToProj_eulerLinePoint hUVW H t 2
    have hs_ne : w0 t + w1 t + w2 t ≠ 0 := by
      intro h0; apply ht
      rw [hx_eq, hy_eq, hz_eq] at hsumP
      rw [← baryPoint_baryToProj_eq_self hUVW (eulerLinePoint O H t), hx_eq, hy_eq, hz_eq,
        ← circumcenter_of_dist_eq hU hV hW hUVW, ← circumradius_of_dist_eq hU hV hW hUVW]
      refine (dist_baryPoint_circumcenter_eq_circumradius_iff
        (⟨![U, V, W], hUVW⟩ : Affine.Triangle ℝ P2) (by rw [hsumP]; exact one_ne_zero)).mpr ?_
      dsimp only [w0, w1, w2, a₂, b₂, c₂] at h0
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, dist_eq_norm_vsub P2]
      change ‖V -ᵥ W‖ ^ 2 * y t * z t + ‖W -ᵥ U‖ ^ 2 * x t * z t +
        ‖U -ᵥ V‖ ^ 2 * x t * y t = 0
      linear_combination h0
    have hQ_eq : isogonalConjugate hUVW (eulerLinePoint O H t) =
        baryPoint U V W (w0 t) (w1 t) (w2 t) := by
      nth_rw 1 [← baryPoint_baryToProj_eq_self hUVW (eulerLinePoint O H t)]
      rw [isogonalConjugate_baryPoint hUVW (hsumP ▸ one_ne_zero), hx_eq, hy_eq, hz_eq]
      dsimp only [w0, w1, w2, a₂, b₂, c₂]; congr 1; ring
    have hvec : B.mulVec ![w0 t, w1 t, w2 t] =
        (w0 t + w1 t + w2 t) • affineToProj (isogonalConjugate hUVW (eulerLinePoint O H t)) := by
      have hb := baryToAffineMatrix_mulVec_baryToProj hUVW
        (isogonalConjugate hUVW (eulerLinePoint O H t))
      rw [hQ_eq, baryToProj_baryPoint hUVW hs_ne] at hb
      have hsc := congrArg ((w0 t + w1 t + w2 t) • ·) hb
      have hvec_eq :
          (w0 t + w1 t + w2 t) • baryWeights (w0 t) (w1 t) (w2 t) = ![w0 t, w1 t, w2 t] := by
        ext i; fin_cases i <;>
          (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply,
            baryWeights_zero, baryWeights_one, baryWeights_two,
            smul_eq_mul, mul_inv_cancel_left₀ hs_ne]; rfl)
      rw [← Matrix.mulVec_smul, hvec_eq, ← hQ_eq] at hsc; exact hsc
    have hM_eq : phiAPencil h 1 t = M₀ + t • M₁ := by
      dsimp only [M₀, M₁]; rw [phiA_pencil_linear h 1 t, one_smul]
    refine ⟨hs_ne, ?_⟩
    dsimp only [F]; rw [hvec, ← hM_eq, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul]; ring
  obtain ⟨S_dist, hS_dist⟩ :=
    dist_eulerLinePoint_ne_finset (O := O) (H := H) (isCyclicQuad_iff.mp h).1
  have hF_zero_outside : ∀ t ∉ S ∪ S_dist, F t = 0 := by
    intro t ht
    rw [Finset.mem_union, not_or] at ht
    have hdt := hS_dist t ht.2
    obtain ⟨_, hFeq⟩ := hF_eq t hdt
    have hon := isOnConic_iff.mp (isAffineOnConic_iff.mp (hS t ht.1 hdt))
    rw [hFeq, hon, mul_zero]
  -- Express `F t` as a polynomial of degree at most 5 in `t`
  let u0 : Fin 3 → ℝ := B.mulVec ![a₂ * y₀ * z₀, b₂ * z₀ * x₀, c₂ * x₀ * y₀]
  let u1 : Fin 3 → ℝ := B.mulVec
    ![a₂ * ((y₁ - y₀) * z₀ + y₀ * (z₁ - z₀)),
      b₂ * ((z₁ - z₀) * x₀ + z₀ * (x₁ - x₀)),
      c₂ * ((x₁ - x₀) * y₀ + x₀ * (y₁ - y₀))]
  let u2 : Fin 3 → ℝ := B.mulVec
    ![a₂ * (y₁ - y₀) * (z₁ - z₀),
      b₂ * (z₁ - z₀) * (x₁ - x₀),
      c₂ * (x₁ - x₀) * (y₁ - y₀)]
  have hu_vec : ∀ t : ℝ, B.mulVec ![w0 t, w1 t, w2 t] = u0 + t • u1 + t ^ 2 • u2 := by
    intro t
    have hvec_t : ![w0 t, w1 t, w2 t] =
        ![a₂ * y₀ * z₀, b₂ * z₀ * x₀, c₂ * x₀ * y₀] +
        t • ![a₂ * ((y₁ - y₀) * z₀ + y₀ * (z₁ - z₀)),
              b₂ * ((z₁ - z₀) * x₀ + z₀ * (x₁ - x₀)),
              c₂ * ((x₁ - x₀) * y₀ + x₀ * (y₁ - y₀))] +
        t ^ 2 • ![a₂ * (y₁ - y₀) * (z₁ - z₀),
                  b₂ * (z₁ - z₀) * (x₁ - x₀),
                  c₂ * (x₁ - x₀) * (y₁ - y₀)] := by
      ext i; fin_cases i <;>
        (dsimp [w0, w1, w2, x, y, z]; ring)
    dsimp only [u0, u1, u2]; rw [hvec_t, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul]
  let q (M : M3) (v w : Fin 3 → ℝ) : ℝ := dotProduct v (M.mulVec w)
  let c0 := q M₀ u0 u0
  let c1 := q M₀ u0 u1 + q M₀ u1 u0 + q M₁ u0 u0
  let c2 := q M₀ u0 u2 + q M₀ u1 u1 + q M₀ u2 u0 + q M₁ u0 u1 + q M₁ u1 u0
  let c3 := q M₀ u1 u2 + q M₀ u2 u1 + q M₁ u0 u2 + q M₁ u1 u1 + q M₁ u2 u0
  let c4 := q M₀ u2 u2 + q M₁ u1 u2 + q M₁ u2 u1
  let c5 := q M₁ u2 u2
  have hF_poly :
      ∀ t : ℝ, F t = c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4 + c5 * t ^ 5 := by
    intro t
    dsimp only [F, c0, c1, c2, c3, c4, c5, q]
    rw [hu_vec t]
    simp only [mulVec_add, mulVec_smul, add_mulVec, smul_mulVec, dotProduct_add,
      add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  have hFlam := (hF_poly lam).trans (poly5_eval_eq_zero
    (fun t ht ↦ (hF_poly t).symm.trans (hF_zero_outside t ht)) lam)
  obtain ⟨hs_lam, hFeq_lam⟩ := hF_eq lam hP
  rw [hFlam] at hFeq_lam
  have hdot0 : dotProduct (affineToProj (isogonalConjugate hUVW (eulerLinePoint O H lam)))
      ((phiAPencil h 1 lam).mulVec
        (affineToProj (isogonalConjugate hUVW (eulerLinePoint O H lam)))) = 0 :=
    (mul_eq_zero.mp hFeq_lam.symm).resolve_left (pow_ne_zero 2 hs_lam)
  exact isAffineOnConic_iff.mpr (isOnConic_iff.mpr hdot0)

private lemma baryPoint_congr_weights {X Y Z : P2} {w0 w0' w1 w1' w2 w2' : ℝ}
    (h0 : w0 = w0') (h1 : w1 = w1') (h2 : w2 = w2') :
    baryPoint X Y Z w0 w1 w2 = baryPoint X Y Z w0' w1' w2' := by
  rw [h0, h1, h2]

private lemma baryPoint_swap_AB (X Y Z : P2) (a b c : ℝ) :
    baryPoint Y X Z b a c = baryPoint X Y Z a b c := by
  by_cases hs : b + a + c = 0
  · have hs' : a + b + c = 0 := by linear_combination hs
    simp [baryPoint_def, baryWeights_def, hs, hs', Finset.affineCombination_apply,
      Fin.sum_univ_three]
  · have hs' : a + b + c ≠ 0 := fun h0 ↦ hs (by linear_combination h0)
    rw [baryPoint_eq_linear_combination Y X Z hs, baryPoint_eq_linear_combination X Y Z hs']
    have hinv : (b + a + c)⁻¹ = (a + b + c)⁻¹ := by congr 1; ring
    rw [hinv]; module

private lemma baryPoint_cycle_CAB (X Y Z : P2) (a b c : ℝ) :
    baryPoint Z X Y c a b = baryPoint X Y Z a b c := by
  by_cases hs : c + a + b = 0
  · have hs' : a + b + c = 0 := by linear_combination hs
    simp [baryPoint_def, baryWeights_def, hs, hs', Finset.affineCombination_apply,
      Fin.sum_univ_three]
  · have hs' : a + b + c ≠ 0 := fun h0 ↦ hs (by linear_combination h0)
    rw [baryPoint_eq_linear_combination Z X Y hs, baryPoint_eq_linear_combination X Y Z hs']
    have hinv : (c + a + b)⁻¹ = (a + b + c)⁻¹ := by congr 1; ring
    rw [hinv]; module

private lemma phiA_pencil_isAffineOnConic_QB {A B C D O : P2} {R : ℝ}
    (h : IsCyclicQuad A B C D O R) (lam : ℝ)
    (hPB : dist (eulerLinePoint O h.subTriangleB.orthocenter lam) O ≠ R) :
    IsAffineOnConic (phiAPencil h 1 lam) (isogonalConjugate h.affineIndependent_ACD
      (eulerLinePoint O h.subTriangleB.orthocenter lam)) := by
  rcases isCyclicQuad_iff.mp h with ⟨hR, hA, hB, hC, hD, hAB, hAC, hAD, hBC, hBD, hCD⟩
  have hB_quad : IsCyclicQuad B A C D O R :=
    isCyclicQuad_iff.mpr ⟨hR, hB, hA, hC, hD, hAB.symm, hBC, hBD, hAC, hAD, hCD⟩
  have hABC := h.affineIndependent_ABC
  have hhB_eq : Affine.Triangle.orthocenter ⟨![A, C, D], h.affineIndependent_ACD⟩ =
      h.subTriangleB.orthocenter :=
    (orthocenter_of_dist_eq hA hC hD h.affineIndependent_ACD).trans h.subTriangleB_centers.2.2.symm
  rw [← hhB_eq] at hPB ⊢
  refine phiA_pencil_isAffineOnConic_isogonal_sub h h.affineIndependent_ACD hA hC hD ?_ lam hPB
  obtain ⟨S_A, hS_A⟩ := dist_eulerLinePoint_ne_finset (O := O) (H := h.subTriangleA.orthocenter) hR
  obtain ⟨S_D, hS_D⟩ := dist_eulerLinePoint_ne_finset (O := O) (H := h.subTriangleD.orthocenter) hR
  obtain ⟨S_0, hS_0⟩ := affine_fun_ne_zero_finset
    (baryToProj_O_or_orthocenter_ne_zero hA hB hC hABC 0)
  obtain ⟨S_1, hS_1⟩ := affine_fun_ne_zero_finset
    (baryToProj_O_or_orthocenter_ne_zero hA hB hC hABC 1)
  obtain ⟨S_2, hS_2⟩ := affine_fun_ne_zero_finset
    (baryToProj_O_or_orthocenter_ne_zero hA hB hC hABC 2)
  refine ⟨S_A ∪ S_D ∪ S_0 ∪ S_1 ∪ S_2, fun t ht hPB_t ↦ ?_⟩
  rw [hhB_eq] at hPB_t ⊢
  simp only [Finset.mem_union, not_or] at ht
  obtain ⟨⟨⟨⟨htA, htD⟩, ht0⟩, ht1⟩, ht2⟩ := ht
  have hPA_t := hS_A t htA
  have hPD_t := hS_D t htD
  have hB_subA : hB_quad.subTriangleA.orthocenter = h.subTriangleB.orthocenter := by
    rw [hB_quad.subTriangleA_centers.2.2, h.subTriangleB_centers.2.2]
  have hB_subD : hB_quad.subTriangleD.orthocenter = h.subTriangleD.orthocenter := by
    rw [hB_quad.subTriangleD_centers.2.2, h.subTriangleD_centers.2.2]; module
  obtain ⟨M₂, hM₂_sym, hM₂_ne, hM₂B, hM₂A, hM₂C, hM₂D, hM₂QB, hM₂QD⟩ :=
    exists_conic_six_points_pencil hB_quad t (hB_subA ▸ hPB_t) (hB_subD ▸ hPD_t)
  have hM₂QB' : IsAffineOnConic M₂ (isogonalConjugate h.affineIndependent_ACD
      (eulerLinePoint O h.subTriangleB.orthocenter t)) := by
    rw [hB_subA] at hM₂QB; exact hM₂QB
  have hM₂QD' : IsAffineOnConic M₂
      (isogonalConjugate hABC (eulerLinePoint O h.subTriangleD.orthocenter t)) := by
    have h2 : isogonalConjugate hB_quad.affineIndependent_ABC
        (eulerLinePoint O hB_quad.subTriangleD.orthocenter t) =
        isogonalConjugate hABC (eulerLinePoint O h.subTriangleD.orthocenter t) := by
      rw [hB_subD]
      have hsum := sum_baryToProj_three hABC (eulerLinePoint O h.subTriangleD.orthocenter t)
      have hsum1 : baryToProj hABC (eulerLinePoint O h.subTriangleD.orthocenter t) 1 +
          baryToProj hABC (eulerLinePoint O h.subTriangleD.orthocenter t) 0 +
          baryToProj hABC (eulerLinePoint O h.subTriangleD.orthocenter t) 2 = 1 := by linarith
      have hswap : baryToProj hB_quad.affineIndependent_ABC
          (eulerLinePoint O h.subTriangleD.orthocenter t) =
          ![baryToProj hABC (eulerLinePoint O h.subTriangleD.orthocenter t) 1,
            baryToProj hABC (eulerLinePoint O h.subTriangleD.orthocenter t) 0,
            baryToProj hABC (eulerLinePoint O h.subTriangleD.orthocenter t) 2] := by
        have hpt : baryPoint B A C
            (baryToProj hABC (eulerLinePoint O h.subTriangleD.orthocenter t) 1)
            (baryToProj hABC (eulerLinePoint O h.subTriangleD.orthocenter t) 0)
            (baryToProj hABC (eulerLinePoint O h.subTriangleD.orthocenter t) 2) =
            eulerLinePoint O h.subTriangleD.orthocenter t := by
          rw [baryPoint_eq_linear_combination B A C (hsum1 ▸ one_ne_zero), hsum1,
            inv_one, one_mul, one_mul, one_mul]
          nth_rw 4 [← baryPoint_baryToProj_eq_self hABC
            (eulerLinePoint O h.subTriangleD.orthocenter t)]
          rw [baryPoint_eq_linear_combination A B C (hsum ▸ one_ne_zero), hsum, inv_one,
            one_mul, one_mul, one_mul]; module
        nth_rw 1 [← hpt]
        rw [baryToProj_baryPoint hB_quad.affineIndependent_ABC (hsum1 ▸ one_ne_zero)]
        ext j; fin_cases j <;>
          (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, baryWeights_zero,
            baryWeights_one, baryWeights_two, hsum1, inv_one, one_mul]; rfl)
      simp only [isogonalConjugate_def, paramIsogonalPoint_def, ← baryToProj_apply, hswap,
        Matrix.cons_val, vsub_eq_sub, norm_sub_rev A B, norm_sub_rev B C, norm_sub_rev C A]
      exact (baryPoint_swap_AB A B C _ _ _).trans (baryPoint_congr_weights rfl rfl (by ring))
    rwa [← h2]
  have hhD_eq : Affine.Triangle.orthocenter ⟨![A, B, C], hABC⟩ = h.subTriangleD.orthocenter :=
    (orthocenter_of_dist_eq hA hB hC hABC).trans h.subTriangleD_centers.2.2.symm
  have hQD_sides : ∀ i : Fin 3, baryToProj hABC
      (isogonalConjugate hABC (eulerLinePoint O h.subTriangleD.orthocenter t)) i ≠ 0 := by
    let P_D := eulerLinePoint O h.subTriangleD.orthocenter t
    have hx0 : baryToProj hABC P_D 0 ≠ 0 := by
      rw [baryToProj_eulerLinePoint, ← hhD_eq]; exact hS_0 t ht0
    have hy0 : baryToProj hABC P_D 1 ≠ 0 := by
      rw [baryToProj_eulerLinePoint, ← hhD_eq]; exact hS_1 t ht1
    have hz0 : baryToProj hABC P_D 2 ≠ 0 := by
      rw [baryToProj_eulerLinePoint, ← hhD_eq]; exact hS_2 t ht2
    have hsumP := sum_baryToProj_three hABC P_D
    let p' := projIsogonal (‖B -ᵥ C‖ ^ 2) (‖C -ᵥ A‖ ^ 2) (‖A -ᵥ B‖ ^ 2) (baryToProj hABC P_D)
    have hp'sum : p' 0 + p' 1 + p' 2 ≠ 0 := by
      intro h0; dsimp only [P_D] at *; apply hPD_t
      have hcD' := circumcenter_of_dist_eq hA hB hC hABC
      have hrD' := circumradius_of_dist_eq hA hB hC hABC
      have hdist := (dist_baryPoint_circumcenter_eq_circumradius_iff
        (Affine.Simplex.mk ![A, B, C] hABC) (by rw [hsumP]; exact one_ne_zero)).mpr (by
          simp only [p', projIsogonal_zero, projIsogonal_one, projIsogonal_two, Matrix.cons_val,
            dist_eq_norm_vsub P2] at h0 ⊢; linear_combination h0)
      simpa only [Matrix.cons_val, baryPoint_baryToProj_eq_self hABC, hcD', hrD'] using hdist
    have hQ_eq : isogonalConjugate hABC P_D = baryPoint A B C (p' 0) (p' 1) (p' 2) := by
      simp only [isogonalConjugate_def, paramIsogonalPoint_def, p', projIsogonal_zero,
        projIsogonal_one, projIsogonal_two, baryToProj_apply]; congr 1; ring
    have hbQ : baryToProj hABC (isogonalConjugate hABC P_D) = baryWeights (p' 0) (p' 1) (p' 2) := by
      rw [hQ_eq]; exact baryToProj_baryPoint hABC hp'sum
    have ha₂ : ‖B -ᵥ C‖ ^ 2 ≠ 0 := by rw [← dist_eq_norm_vsub P2]; exact (dist_sq_BC_pos hABC).ne'
    have hb₂ : ‖C -ᵥ A‖ ^ 2 ≠ 0 := by rw [← dist_eq_norm_vsub P2]; exact (dist_sq_CA_pos hABC).ne'
    have hc₂ : ‖A -ᵥ B‖ ^ 2 ≠ 0 := by rw [← dist_eq_norm_vsub P2]; exact (dist_sq_AB_pos hABC).ne'
    intro i; rw [hbQ]
    fin_cases i
    · simp only [Fin.zero_eta, baryWeights_zero]
      refine mul_ne_zero (inv_ne_zero hp'sum) ?_
      simp only [p', projIsogonal_zero]
      exact mul_ne_zero (mul_ne_zero ha₂ hy0) hz0
    · simp only [Fin.mk_one, baryWeights_one]
      refine mul_ne_zero (inv_ne_zero hp'sum) ?_
      simp only [p', projIsogonal_one]
      exact mul_ne_zero (mul_ne_zero hb₂ hz0) hx0
    · simp only [Fin.reduceFinMk, baryWeights_two]
      refine mul_ne_zero (inv_ne_zero hp'sum) ?_
      simp only [p', projIsogonal_two]
      exact mul_ne_zero (mul_ne_zero hc₂ hx0) hy0
  have hQDD := isogonalConjugate_ne_circumcircle_pt hA hB hC hD hABC hPD_t
    hAD.symm hBD.symm hCD.symm
  have h4 := phiA_pencil_four_points h 1 t
  refine isAffineOnConic_sixth_of_five_points h hQD_sides hQDD
    h4.1 hM₂_sym hM₂_ne h4.2.1 h4.2.2.1 h4.2.2.2.1 h4.2.2.2.2
    ?_ hM₂A hM₂B hM₂C hM₂D hM₂QD' hM₂QB'
  have hS2D : 2 * doubleAreaSq (dist B C) (dist C A) (dist A B) ≠ 0 :=
    mul_ne_zero (by norm_num) (doubleAreaSq_dist_pos hABC).ne'
  obtain ⟨c, hc_ne, heq⟩ := phiA_pencil_eq_smul_phiD_pencil h
  have hcD := circumcenter_of_dist_eq hA hB hC hABC
  have hrD := circumradius_of_dist_eq hA hB hC hABC
  rw [heq 1 t, isAffineOnConic_iff, isOnConic_smul_matrix_iff hc_ne, phiD_pencil_at_lam,
    hcD, hhD_eq, isOnConic_smul_matrix_iff hS2D, ← isAffineOnConic_iff]
  exact euclideanLemksMap_isAffineOnConic_isogonalConjugate hABC D _ (by rw [hcD, hrD]; exact hPD_t)

private lemma phiA_pencil_isAffineOnConic_QC {A B C D O : P2} {R : ℝ}
    (h : IsCyclicQuad A B C D O R) (lam : ℝ)
    (hPC : dist (eulerLinePoint O h.subTriangleC.orthocenter lam) O ≠ R) :
    IsAffineOnConic (phiAPencil h 1 lam) (isogonalConjugate h.affineIndependent_ABD
      (eulerLinePoint O h.subTriangleC.orthocenter lam)) := by
  rcases isCyclicQuad_iff.mp h with ⟨hR, hA, hB, hC, hD, hAB, hAC, hAD, hBC, hBD, hCD⟩
  have hC_quad : IsCyclicQuad C A B D O R :=
    isCyclicQuad_iff.mpr ⟨hR, hC, hA, hB, hD, hAC.symm, hBC.symm, hCD, hAB, hAD, hBD⟩
  have hABC := h.affineIndependent_ABC
  have hhC_eq : Affine.Triangle.orthocenter ⟨![A, B, D], h.affineIndependent_ABD⟩ =
      h.subTriangleC.orthocenter :=
    (orthocenter_of_dist_eq hA hB hD h.affineIndependent_ABD).trans h.subTriangleC_centers.2.2.symm
  rw [← hhC_eq] at hPC ⊢
  refine phiA_pencil_isAffineOnConic_isogonal_sub h h.affineIndependent_ABD hA hB hD ?_ lam hPC
  obtain ⟨S_A, hS_A⟩ := dist_eulerLinePoint_ne_finset (O := O) (H := h.subTriangleA.orthocenter) hR
  obtain ⟨S_D, hS_D⟩ := dist_eulerLinePoint_ne_finset (O := O) (H := h.subTriangleD.orthocenter) hR
  obtain ⟨S_0, hS_0⟩ := affine_fun_ne_zero_finset
    (baryToProj_O_or_orthocenter_ne_zero hA hB hC hABC 0)
  obtain ⟨S_1, hS_1⟩ := affine_fun_ne_zero_finset
    (baryToProj_O_or_orthocenter_ne_zero hA hB hC hABC 1)
  obtain ⟨S_2, hS_2⟩ := affine_fun_ne_zero_finset
    (baryToProj_O_or_orthocenter_ne_zero hA hB hC hABC 2)
  refine ⟨S_A ∪ S_D ∪ S_0 ∪ S_1 ∪ S_2, fun t ht hPC_t ↦ ?_⟩
  rw [hhC_eq] at hPC_t ⊢
  simp only [Finset.mem_union, not_or] at ht
  obtain ⟨⟨⟨⟨htA, htD⟩, ht0⟩, ht1⟩, ht2⟩ := ht
  have hPA_t := hS_A t htA
  have hPD_t := hS_D t htD
  have hC_subA : hC_quad.subTriangleA.orthocenter = h.subTriangleC.orthocenter := by
    rw [hC_quad.subTriangleA_centers.2.2, h.subTriangleC_centers.2.2]
  have hC_subD : hC_quad.subTriangleD.orthocenter = h.subTriangleD.orthocenter := by
    rw [hC_quad.subTriangleD_centers.2.2, h.subTriangleD_centers.2.2]; module
  obtain ⟨M₂, hM₂_sym, hM₂_ne, hM₂C, hM₂A, hM₂B, hM₂D, hM₂QC, hM₂QD⟩ :=
    exists_conic_six_points_pencil hC_quad t (hC_subA ▸ hPC_t) (hC_subD ▸ hPD_t)
  have hM₂QC' : IsAffineOnConic M₂ (isogonalConjugate h.affineIndependent_ABD
      (eulerLinePoint O h.subTriangleC.orthocenter t)) := by
    rw [← hC_subA]; exact hM₂QC
  have hM₂QD' : IsAffineOnConic M₂
      (isogonalConjugate hABC (eulerLinePoint O h.subTriangleD.orthocenter t)) := by
    have h2 : isogonalConjugate hC_quad.affineIndependent_ABC
        (eulerLinePoint O hC_quad.subTriangleD.orthocenter t) =
        isogonalConjugate hABC (eulerLinePoint O h.subTriangleD.orthocenter t) := by
      rw [hC_subD]
      have hsum := sum_baryToProj_three hABC (eulerLinePoint O h.subTriangleD.orthocenter t)
      have hsum1 : baryToProj hABC (eulerLinePoint O h.subTriangleD.orthocenter t) 2 +
          baryToProj hABC (eulerLinePoint O h.subTriangleD.orthocenter t) 0 +
          baryToProj hABC (eulerLinePoint O h.subTriangleD.orthocenter t) 1 = 1 := by linarith
      have hcyc : baryToProj hC_quad.affineIndependent_ABC
          (eulerLinePoint O h.subTriangleD.orthocenter t) =
          ![baryToProj hABC (eulerLinePoint O h.subTriangleD.orthocenter t) 2,
            baryToProj hABC (eulerLinePoint O h.subTriangleD.orthocenter t) 0,
            baryToProj hABC (eulerLinePoint O h.subTriangleD.orthocenter t) 1] := by
        have hpt : baryPoint C A B
            (baryToProj hABC (eulerLinePoint O h.subTriangleD.orthocenter t) 2)
            (baryToProj hABC (eulerLinePoint O h.subTriangleD.orthocenter t) 0)
            (baryToProj hABC (eulerLinePoint O h.subTriangleD.orthocenter t) 1) =
            eulerLinePoint O h.subTriangleD.orthocenter t := by
          rw [baryPoint_eq_linear_combination C A B (hsum1 ▸ one_ne_zero), hsum1,
            inv_one, one_mul, one_mul, one_mul]
          nth_rw 4 [← baryPoint_baryToProj_eq_self hABC
            (eulerLinePoint O h.subTriangleD.orthocenter t)]
          rw [baryPoint_eq_linear_combination A B C (hsum ▸ one_ne_zero), hsum, inv_one,
            one_mul, one_mul, one_mul]; module
        nth_rw 1 [← hpt]
        rw [baryToProj_baryPoint hC_quad.affineIndependent_ABC (hsum1 ▸ one_ne_zero)]
        ext j; fin_cases j <;>
          (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, baryWeights_zero,
            baryWeights_one, baryWeights_two, hsum1, inv_one, one_mul]; rfl)
      simp only [isogonalConjugate_def, paramIsogonalPoint_def, ← baryToProj_apply, hcyc,
        Matrix.cons_val, vsub_eq_sub]
      exact (baryPoint_cycle_CAB A B C _ _ _).trans
        (baryPoint_congr_weights (by ring) (by ring) rfl)
    rwa [← h2]
  have hhD_eq : Affine.Triangle.orthocenter ⟨![A, B, C], hABC⟩ = h.subTriangleD.orthocenter :=
    (orthocenter_of_dist_eq hA hB hC hABC).trans h.subTriangleD_centers.2.2.symm
  have hQD_sides : ∀ i : Fin 3, baryToProj hABC
      (isogonalConjugate hABC (eulerLinePoint O h.subTriangleD.orthocenter t)) i ≠ 0 := by
    let P_D := eulerLinePoint O h.subTriangleD.orthocenter t
    have hx0 : baryToProj hABC P_D 0 ≠ 0 := by
      rw [baryToProj_eulerLinePoint, ← hhD_eq]; exact hS_0 t ht0
    have hy0 : baryToProj hABC P_D 1 ≠ 0 := by
      rw [baryToProj_eulerLinePoint, ← hhD_eq]; exact hS_1 t ht1
    have hz0 : baryToProj hABC P_D 2 ≠ 0 := by
      rw [baryToProj_eulerLinePoint, ← hhD_eq]; exact hS_2 t ht2
    have hsumP := sum_baryToProj_three hABC P_D
    let p' := projIsogonal (‖B -ᵥ C‖ ^ 2) (‖C -ᵥ A‖ ^ 2) (‖A -ᵥ B‖ ^ 2) (baryToProj hABC P_D)
    have hp'sum : p' 0 + p' 1 + p' 2 ≠ 0 := by
      intro h0; dsimp only [P_D] at *; apply hPD_t
      have hcD' := circumcenter_of_dist_eq hA hB hC hABC
      have hrD' := circumradius_of_dist_eq hA hB hC hABC
      have hdist := (dist_baryPoint_circumcenter_eq_circumradius_iff
        (Affine.Simplex.mk ![A, B, C] hABC) (hsumP ▸ one_ne_zero)).mpr (by
          simp only [p', projIsogonal_zero, projIsogonal_one, projIsogonal_two, Matrix.cons_val,
            dist_eq_norm_vsub P2] at h0 ⊢; linear_combination h0)
      simpa only [Matrix.cons_val, baryPoint_baryToProj_eq_self hABC, hcD', hrD'] using hdist
    have hQ_eq : isogonalConjugate hABC P_D = baryPoint A B C (p' 0) (p' 1) (p' 2) := by
      simp only [isogonalConjugate_def, paramIsogonalPoint_def, p', projIsogonal_zero,
        projIsogonal_one, projIsogonal_two, baryToProj_apply]; congr 1; ring
    have hbQ : baryToProj hABC (isogonalConjugate hABC P_D) = baryWeights (p' 0) (p' 1) (p' 2) := by
      rw [hQ_eq]; exact baryToProj_baryPoint hABC hp'sum
    have ha₂ : ‖B -ᵥ C‖ ^ 2 ≠ 0 := by rw [← dist_eq_norm_vsub P2]; exact (dist_sq_BC_pos hABC).ne'
    have hb₂ : ‖C -ᵥ A‖ ^ 2 ≠ 0 := by rw [← dist_eq_norm_vsub P2]; exact (dist_sq_CA_pos hABC).ne'
    have hc₂ : ‖A -ᵥ B‖ ^ 2 ≠ 0 := by rw [← dist_eq_norm_vsub P2]; exact (dist_sq_AB_pos hABC).ne'
    intro i; rw [hbQ]
    fin_cases i
    · simp only [Fin.zero_eta, baryWeights_zero]
      refine mul_ne_zero (inv_ne_zero hp'sum) ?_
      simp only [p', projIsogonal_zero]
      exact mul_ne_zero (mul_ne_zero ha₂ hy0) hz0
    · simp only [Fin.mk_one, baryWeights_one]
      refine mul_ne_zero (inv_ne_zero hp'sum) ?_
      simp only [p', projIsogonal_one]
      exact mul_ne_zero (mul_ne_zero hb₂ hz0) hx0
    · simp only [Fin.reduceFinMk, baryWeights_two]
      refine mul_ne_zero (inv_ne_zero hp'sum) ?_
      simp only [p', projIsogonal_two]
      exact mul_ne_zero (mul_ne_zero hc₂ hx0) hy0
  have hQDD := isogonalConjugate_ne_circumcircle_pt hA hB hC hD hABC hPD_t
    hAD.symm hBD.symm hCD.symm
  have h4 := phiA_pencil_four_points h 1 t
  refine isAffineOnConic_sixth_of_five_points h hQD_sides hQDD
    h4.1 hM₂_sym hM₂_ne h4.2.1 h4.2.2.1 h4.2.2.2.1 h4.2.2.2.2
    ?_ hM₂A hM₂B hM₂C hM₂D hM₂QD' hM₂QC'
  have hS2D : 2 * doubleAreaSq (dist B C) (dist C A) (dist A B) ≠ 0 :=
    mul_ne_zero (by norm_num) (doubleAreaSq_dist_pos hABC).ne'
  obtain ⟨c, hc_ne, heq⟩ := phiA_pencil_eq_smul_phiD_pencil h
  have hcD := circumcenter_of_dist_eq hA hB hC hABC
  have hrD := circumradius_of_dist_eq hA hB hC hABC
  rw [heq 1 t, isAffineOnConic_iff, isOnConic_smul_matrix_iff hc_ne, phiD_pencil_at_lam,
    hcD, hhD_eq, isOnConic_smul_matrix_iff hS2D, ← isAffineOnConic_iff]
  exact euclideanLemksMap_isAffineOnConic_isogonalConjugate hABC D _ (by rw [hcD, hrD]; exact hPD_t)

/-- **Main Theorem (Theorem 2.5)**: For any cyclic quadrilateral
`IsCyclicQuad A B C D O R` and points $P_A, P_B, P_C, P_D$ on the Euler lines of $\triangle BCD$,
$\triangle ACD$, $\triangle ABD$, and $\triangle ABC$ sharing a common Euler-line parameter
$\lambda$ (`HasEulerLineParam O H_X P_X lam`, away from the circumcircle), all four vertices
$A, B, C, D$ and all four isogonal conjugates $Q_A, Q_B, Q_C, Q_D$ lie on a single conic. -/
theorem eight_point_conic_of_eulerLineParam
    {A B C D O P_A P_B P_C P_D : P2} {R lam : ℝ}
    (h : IsCyclicQuad A B C D O R)
    (hPA : HasEulerLineParam O h.subTriangleA.orthocenter P_A lam)
    (hPB : HasEulerLineParam O h.subTriangleB.orthocenter P_B lam)
    (hPC : HasEulerLineParam O h.subTriangleC.orthocenter P_C lam)
    (hPD : HasEulerLineParam O h.subTriangleD.orthocenter P_D lam)
    (hPA_circ : dist P_A O ≠ R) (hPB_circ : dist P_B O ≠ R)
    (hPC_circ : dist P_C O ≠ R) (hPD_circ : dist P_D O ≠ R) :
    ∃ M : M3, M.IsSymm ∧ M ≠ 0 ∧
      IsAffineOnConic M A ∧ IsAffineOnConic M B ∧ IsAffineOnConic M C ∧ IsAffineOnConic M D ∧
      IsAffineOnConic M (isogonalConjugate h.affineIndependent_BCD P_A) ∧
      IsAffineOnConic M (isogonalConjugate h.affineIndependent_ACD P_B) ∧
      IsAffineOnConic M (isogonalConjugate h.affineIndependent_ABD P_C) ∧
      IsAffineOnConic M (isogonalConjugate h.affineIndependent_ABC P_D) := by
  have hPA_eq : P_A = eulerLinePoint O h.subTriangleA.orthocenter lam := by
    rw [hasEulerLineParam_iff] at hPA; rw [eulerLinePoint_def]; exact eq_add_of_sub_eq' hPA
  have hPB_eq : P_B = eulerLinePoint O h.subTriangleB.orthocenter lam := by
    rw [hasEulerLineParam_iff] at hPB; rw [eulerLinePoint_def]; exact eq_add_of_sub_eq' hPB
  have hPC_eq : P_C = eulerLinePoint O h.subTriangleC.orthocenter lam := by
    rw [hasEulerLineParam_iff] at hPC; rw [eulerLinePoint_def]; exact eq_add_of_sub_eq' hPC
  have hPD_eq : P_D = eulerLinePoint O h.subTriangleD.orthocenter lam := by
    rw [hasEulerLineParam_iff] at hPD; rw [eulerLinePoint_def]; exact eq_add_of_sub_eq' hPD
  rw [hPA_eq] at hPA_circ ⊢
  rw [hPB_eq] at hPB_circ ⊢
  rw [hPC_eq] at hPC_circ ⊢
  rw [hPD_eq] at hPD_circ ⊢
  have h4 := phiA_pencil_four_points h 1 lam
  have hS2A : 2 * doubleAreaSq (dist C D) (dist D B) (dist B C) ≠ 0 :=
    mul_ne_zero (by norm_num) (doubleAreaSq_dist_pos h.affineIndependent_BCD).ne'
  have hS2D : 2 * doubleAreaSq (dist B C) (dist C A) (dist A B) ≠ 0 :=
    mul_ne_zero (by norm_num) (doubleAreaSq_dist_pos h.affineIndependent_ABC).ne'
  obtain ⟨c, hc_ne, heq⟩ := phiA_pencil_eq_smul_phiD_pencil h
  have hcA := circumcenter_of_dist_eq (isCyclicQuad_iff.mp h).2.2.1
    (isCyclicQuad_iff.mp h).2.2.2.1 (isCyclicQuad_iff.mp h).2.2.2.2.1 h.affineIndependent_BCD
  have hrA := circumradius_of_dist_eq (isCyclicQuad_iff.mp h).2.2.1
    (isCyclicQuad_iff.mp h).2.2.2.1 (isCyclicQuad_iff.mp h).2.2.2.2.1 h.affineIndependent_BCD
  have hhA : Affine.Triangle.orthocenter ⟨![B, C, D], h.affineIndependent_BCD⟩ =
      h.subTriangleA.orthocenter :=
    (orthocenter_of_dist_eq (isCyclicQuad_iff.mp h).2.2.1
      (isCyclicQuad_iff.mp h).2.2.2.1 (isCyclicQuad_iff.mp h).2.2.2.2.1
      h.affineIndependent_BCD).trans h.subTriangleA_centers.2.2.symm
  have hcD := circumcenter_of_dist_eq (isCyclicQuad_iff.mp h).2.1
    (isCyclicQuad_iff.mp h).2.2.1 (isCyclicQuad_iff.mp h).2.2.2.1 h.affineIndependent_ABC
  have hrD := circumradius_of_dist_eq (isCyclicQuad_iff.mp h).2.1
    (isCyclicQuad_iff.mp h).2.2.1 (isCyclicQuad_iff.mp h).2.2.2.1 h.affineIndependent_ABC
  have hhD : Affine.Triangle.orthocenter ⟨![A, B, C], h.affineIndependent_ABC⟩ =
      h.subTriangleD.orthocenter :=
    (orthocenter_of_dist_eq (isCyclicQuad_iff.mp h).2.1
      (isCyclicQuad_iff.mp h).2.2.1 (isCyclicQuad_iff.mp h).2.2.2.1
      h.affineIndependent_ABC).trans h.subTriangleD_centers.2.2.symm
  refine ⟨phiAPencil h 1 lam, h4.1, phiA_pencil_ne_zero h lam,
    h4.2.1, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2,
    ?_, phiA_pencil_isAffineOnConic_QB h lam hPB_circ,
    phiA_pencil_isAffineOnConic_QC h lam hPC_circ, ?_⟩
  · rw [phiA_pencil_at_lam, hcA, hhA, isAffineOnConic_iff,
      isOnConic_smul_matrix_iff hS2A, ← isAffineOnConic_iff]
    exact euclideanLemksMap_isAffineOnConic_isogonalConjugate h.affineIndependent_BCD A _
      (by rw [hcA, hrA]; exact hPA_circ)
  · rw [heq 1 lam, isAffineOnConic_iff, isOnConic_smul_matrix_iff hc_ne, phiD_pencil_at_lam,
      hcD, hhD, isOnConic_smul_matrix_iff hS2D, ← isAffineOnConic_iff]
    exact euclideanLemksMap_isAffineOnConic_isogonalConjugate h.affineIndependent_ABC D _
      (by rw [hcD, hrD]; exact hPD_circ)

/-- **Theorem 2.5** in the paper's ratio form
$P_X - H_X = \mu (P_X - O)$ ($\mu \ne 1$): all four vertices $A, B, C, D$ and all four
isogonal conjugates $Q_A, Q_B, Q_C, Q_D$ lie on a single conic. -/
theorem eight_point_conic_of_sub_orthocenter_ratio
    {A B C D O P_A P_B P_C P_D : P2} {R μ : ℝ}
    (h : IsCyclicQuad A B C D O R) (hμ : μ ≠ 1)
    (hPA : P_A - h.subTriangleA.orthocenter = μ • (P_A - O))
    (hPB : P_B - h.subTriangleB.orthocenter = μ • (P_B - O))
    (hPC : P_C - h.subTriangleC.orthocenter = μ • (P_C - O))
    (hPD : P_D - h.subTriangleD.orthocenter = μ • (P_D - O))
    (hPA_circ : dist P_A O ≠ R) (hPB_circ : dist P_B O ≠ R)
    (hPC_circ : dist P_C O ≠ R) (hPD_circ : dist P_D O ≠ R) :
    ∃ M : M3, M.IsSymm ∧ M ≠ 0 ∧
      IsAffineOnConic M A ∧ IsAffineOnConic M B ∧ IsAffineOnConic M C ∧ IsAffineOnConic M D ∧
      IsAffineOnConic M (isogonalConjugate h.affineIndependent_BCD P_A) ∧
      IsAffineOnConic M (isogonalConjugate h.affineIndependent_ACD P_B) ∧
      IsAffineOnConic M (isogonalConjugate h.affineIndependent_ABD P_C) ∧
      IsAffineOnConic M (isogonalConjugate h.affineIndependent_ABC P_D) :=
  eight_point_conic_of_eulerLineParam h
    ((sub_orthocenter_eq_smul_iff_hasEulerLineParam hμ).mp hPA)
    ((sub_orthocenter_eq_smul_iff_hasEulerLineParam hμ).mp hPB)
    ((sub_orthocenter_eq_smul_iff_hasEulerLineParam hμ).mp hPC)
    ((sub_orthocenter_eq_smul_iff_hasEulerLineParam hμ).mp hPD)
    hPA_circ hPB_circ hPC_circ hPD_circ

end MainEightPointTheorem


end Papers.arxiv_2511_13298
