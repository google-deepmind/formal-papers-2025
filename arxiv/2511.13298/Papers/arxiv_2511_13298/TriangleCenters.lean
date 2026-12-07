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
public import Papers.arxiv_2511_13298.BarycentricTools
import Papers.arxiv_2511_13298.ProjectivePrelims
import Papers.arxiv_2511_13298.MainTheorem

/-!
# Encyclopedia of Triangle Centers, Shinagawa Coefficients & Explicit Conic Equation

Formalization of Section 3 of `arXiv:2511.13298v1`
(`A_Family_of_Eight-Point_Conics_arXiv.tex`):

1. **Proposition 3.4**: Equivalence between the equal Euler-line
   ratio condition and correspondence to the same triangle center with constant Shinagawa
   coefficients (`eulerLine_ratio_iff_same_shinagawaCenter`).
2. **Theorem 3.5**: Eight-point conic $\Phi(u, v)$ for any constant-Shinagawa
   triangle center (`eight_point_conic_shinagawa`) and explicit Table 1
   specializations for $(X_2, X_6)$, $(X_3, X_4)$, $(X_5, X_{54})$ (`etcConstantShinagawaTable`).
3. **Proposition 3.9**: Explicit homogeneous barycentric equation of
   $\Phi(u, v)$ in the affine frame of $\triangle ABC$ (`eightPointConicPhiForm`,
   `eightPointConicPhiMatrix`, `eight_points_on_eightPointConicPhi`).
4. **Intended-domain non-vacuity benchmark** (`nonvacuity_eight_point_conic_witness`).

## Source correspondence
* `A_Family_of_Eight-Point_Conics_arXiv.tex` (`arXiv:2511.13298v1`),
  Section 3.

## Formalization Notes
None.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2511_13298

open EuclideanGeometry Matrix

local notation "P2" => EuclideanSpace ℝ (Fin 2)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

/-! ### Section 2: Encyclopedia of Triangle Centers -/

section ShinagawaConnection

/-- **Proposition 3.4**: For a cyclic quadrilateral whose four
sub-triangles are non-equilateral, four points $P_A, P_B, P_C, P_D$ share a common finite
Euler-line parameter $\lambda$ (`HasEulerLineParam O H_X P_X lam`) if and only if they coincide
with the same constant-Shinagawa triangle center $X(u, v)$ ($3u + v \ne 0$) in their respective
sub-triangles, with $\lambda = \frac{u + v}{3u + v}$ and $u(3\lambda - 1) = v(1 - \lambda)$. -/
theorem eulerLine_ratio_iff_same_shinagawaCenter
    {A B C D O P_A P_B P_C P_D : P2} {R : ℝ}
    (h : IsCyclicQuad A B C D O R)
    (_hnotEqA : ¬ h.subTriangleA.Equilateral)
    (_hnotEqB : ¬ h.subTriangleB.Equilateral)
    (_hnotEqC : ¬ h.subTriangleC.Equilateral)
    (_hnotEqD : ¬ h.subTriangleD.Equilateral) :
    (∃ lam : ℝ,
      HasEulerLineParam O h.subTriangleA.orthocenter P_A lam ∧
      HasEulerLineParam O h.subTriangleB.orthocenter P_B lam ∧
      HasEulerLineParam O h.subTriangleC.orthocenter P_C lam ∧
      HasEulerLineParam O h.subTriangleD.orthocenter P_D lam) ↔
    (∃ u v : ℝ, 3 * u + v ≠ 0 ∧
      P_A = shinagawaCenter B C D u v ∧
      P_B = shinagawaCenter A C D u v ∧
      P_C = shinagawaCenter A B D u v ∧
      P_D = shinagawaCenter A B C u v) := by
  rcases isCyclicQuad_iff.mp h with ⟨_, hA, hB, hC, hD, _, _, _, _, _, _⟩
  have hcenter_eq {X Y Z : P2} (hXYZ : AffineIndependent ℝ ![X, Y, Z])
      (hX : dist X O = R) (hY : dist Y O = R) (hZ : dist Z O = R)
      (H : P2) (hH : H = O + (X - O) + (Y - O) + (Z - O))
      (u v : ℝ) (huv : 3 * u + v ≠ 0) :
      shinagawaCenter X Y Z u v - O = ((u + v) / (3 * u + v)) • (H - O) := by
    have h1 := shinagawaCenter_vsub_circumcenter ⟨![X, Y, Z], hXYZ⟩ huv
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    rw [circumcenter_of_dist_eq hX hY hZ hXYZ, orthocenter_of_dist_eq hX hY hZ hXYZ,
      ← hH, vsub_eq_sub, vsub_eq_sub] at h1
    exact h1
  constructor
  · rintro ⟨lam, hPA, hPB, hPC, hPD⟩
    refine ⟨1 - lam, 3 * lam - 1, by ring_nf; norm_num, ?_, ?_, ?_, ?_⟩
    · have hr : ((1 - lam) + (3 * lam - 1)) / (3 * (1 - lam) + (3 * lam - 1)) = lam := by ring
      have hc := hcenter_eq h.affineIndependent_BCD hB hC hD h.subTriangleA.orthocenter
        h.subTriangleA_centers.2.2 (1 - lam) (3 * lam - 1) (by ring_nf; norm_num)
      rw [hr, ← (hasEulerLineParam_iff).mp hPA] at hc
      exact sub_left_inj.mp hc.symm
    · have hr : ((1 - lam) + (3 * lam - 1)) / (3 * (1 - lam) + (3 * lam - 1)) = lam := by ring
      have hc := hcenter_eq h.affineIndependent_ACD hA hC hD h.subTriangleB.orthocenter
        h.subTriangleB_centers.2.2 (1 - lam) (3 * lam - 1) (by ring_nf; norm_num)
      rw [hr, ← (hasEulerLineParam_iff).mp hPB] at hc
      exact sub_left_inj.mp hc.symm
    · have hr : ((1 - lam) + (3 * lam - 1)) / (3 * (1 - lam) + (3 * lam - 1)) = lam := by ring
      have hc := hcenter_eq h.affineIndependent_ABD hA hB hD h.subTriangleC.orthocenter
        h.subTriangleC_centers.2.2 (1 - lam) (3 * lam - 1) (by ring_nf; norm_num)
      rw [hr, ← (hasEulerLineParam_iff).mp hPC] at hc
      exact sub_left_inj.mp hc.symm
    · have hr : ((1 - lam) + (3 * lam - 1)) / (3 * (1 - lam) + (3 * lam - 1)) = lam := by ring
      have hc := hcenter_eq h.affineIndependent_ABC hA hB hC h.subTriangleD.orthocenter
        h.subTriangleD_centers.2.2 (1 - lam) (3 * lam - 1) (by ring_nf; norm_num)
      rw [hr, ← (hasEulerLineParam_iff).mp hPD] at hc
      exact sub_left_inj.mp hc.symm
  · rintro ⟨u, v, huv, rfl, rfl, rfl, rfl⟩
    refine ⟨(u + v) / (3 * u + v), ?_, ?_, ?_, ?_⟩
    · rw [hasEulerLineParam_iff]
      exact hcenter_eq h.affineIndependent_BCD hB hC hD h.subTriangleA.orthocenter
        h.subTriangleA_centers.2.2 u v huv
    · rw [hasEulerLineParam_iff]
      exact hcenter_eq h.affineIndependent_ACD hA hC hD h.subTriangleB.orthocenter
        h.subTriangleB_centers.2.2 u v huv
    · rw [hasEulerLineParam_iff]
      exact hcenter_eq h.affineIndependent_ABD hA hB hD h.subTriangleC.orthocenter
        h.subTriangleC_centers.2.2 u v huv
    · rw [hasEulerLineParam_iff]
      exact hcenter_eq h.affineIndependent_ABC hA hB hC h.subTriangleD.orthocenter
        h.subTriangleD_centers.2.2 u v huv

/-- **Theorem 3.5**: For any triangle center $X$ with constant Shinagawa
coefficients $(u, v)$ ($3u + v \ne 0$) and any cyclic quadrilateral `IsCyclicQuad A B C D O R`
such that the four $X$-centers $X_A, X_B, X_C, X_D$ do not lie on the circumcircle, the four
vertices $A, B, C, D$ and the four isogonal conjugates $Y_A, Y_B, Y_C, Y_D$ all lie on a single
conic $\Phi(u, v)$. -/
theorem eight_point_conic_shinagawa
    {A B C D O : P2} {R u v : ℝ}
    (h : IsCyclicQuad A B C D O R) (huv : 3 * u + v ≠ 0)
    (hXA_circ : dist (shinagawaCenter B C D u v) O ≠ R)
    (hXB_circ : dist (shinagawaCenter A C D u v) O ≠ R)
    (hXC_circ : dist (shinagawaCenter A B D u v) O ≠ R)
    (hXD_circ : dist (shinagawaCenter A B C u v) O ≠ R) :
    ∃ M : M3, M.IsSymm ∧ M ≠ 0 ∧
      IsAffineOnConic M A ∧ IsAffineOnConic M B ∧ IsAffineOnConic M C ∧ IsAffineOnConic M D ∧
      IsAffineOnConic M (isogonalConjugate h.affineIndependent_BCD (shinagawaCenter B C D u v)) ∧
      IsAffineOnConic M (isogonalConjugate h.affineIndependent_ACD (shinagawaCenter A C D u v)) ∧
      IsAffineOnConic M (isogonalConjugate h.affineIndependent_ABD (shinagawaCenter A B D u v)) ∧
      IsAffineOnConic M
        (isogonalConjugate h.affineIndependent_ABC (shinagawaCenter A B C u v)) := by
  rcases isCyclicQuad_iff.mp h with ⟨_, hA, hB, hC, hD, _, _, _, _, _, _⟩
  have hparam {X Y Z : P2} (hXYZ : AffineIndependent ℝ ![X, Y, Z])
      (hX : dist X O = R) (hY : dist Y O = R) (hZ : dist Z O = R)
      (H : P2) (hH : H = O + (X - O) + (Y - O) + (Z - O)) :
      HasEulerLineParam O H (shinagawaCenter X Y Z u v) ((u + v) / (3 * u + v)) := by
    rw [hasEulerLineParam_iff]
    have h1 := shinagawaCenter_vsub_circumcenter ⟨![X, Y, Z], hXYZ⟩ huv
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    rw [circumcenter_of_dist_eq hX hY hZ hXYZ, orthocenter_of_dist_eq hX hY hZ hXYZ,
      ← hH, vsub_eq_sub, vsub_eq_sub] at h1
    exact h1
  exact eight_point_conic_of_eulerLineParam h
    (hparam h.affineIndependent_BCD hB hC hD h.subTriangleA.orthocenter h.subTriangleA_centers.2.2)
    (hparam h.affineIndependent_ACD hA hC hD h.subTriangleB.orthocenter h.subTriangleB_centers.2.2)
    (hparam h.affineIndependent_ABD hA hB hD h.subTriangleC.orthocenter h.subTriangleC_centers.2.2)
    (hparam h.affineIndependent_ABC hA hB hC h.subTriangleD.orthocenter h.subTriangleD_centers.2.2)
    hXA_circ hXB_circ hXC_circ hXD_circ

/-- The 39 cataloged pairs $(X_n, X_n')$ of constant-Shinagawa triangle centers and their
isogonal conjugates listed in Table 1 of `arXiv:2511.13298v1`. -/
def etcConstantShinagawaTable : List (ℕ × ℕ) :=
  [(2, 6), (3, 4), (5, 54), (20, 64), (30, 74), (381, 3431),
   (140, 1173), (376, 3426), (547, 57714), (382, 11270), (546, 57713), (550, 16835),
   (548, 57715), (549, 14483), (1656, 13472), (631, 3527), (632, 57730), (3091, 14528),
   (1657, 13452), (3090, 43908), (3523, 52518), (3146, 3532), (3522, 22334), (3534, 11738),
   (3524, 3531), (3529, 43719), (3830, 20421), (3543, 43713), (3628, 34567), (5071, 44731),
   (5054, 14491), (5059, 43691), (12100, 14487), (8703, 13603), (10304, 14490), (46853, 46851),
   (33703, 44763), (33923, 46848), (61138, 61137)]

/-- **Table 1 specialization $(X_2, X_6)$**: the four vertices of a cyclic
quadrilateral and the symmedian points $X_6$ of its four sub-triangles lie on a single conic. -/
theorem eight_point_conic_centroid_symmedian {A B C D O : P2} {R : ℝ}
    (h : IsCyclicQuad A B C D O R)
    (hGA : dist h.subTriangleA.centroid O ≠ R) (hGB : dist h.subTriangleB.centroid O ≠ R)
    (hGC : dist h.subTriangleC.centroid O ≠ R) (hGD : dist h.subTriangleD.centroid O ≠ R) :
    ∃ M : M3, M.IsSymm ∧ M ≠ 0 ∧
      IsAffineOnConic M A ∧ IsAffineOnConic M B ∧ IsAffineOnConic M C ∧ IsAffineOnConic M D ∧
      IsAffineOnConic M (isogonalConjugate h.affineIndependent_BCD h.subTriangleA.centroid) ∧
      IsAffineOnConic M (isogonalConjugate h.affineIndependent_ACD h.subTriangleB.centroid) ∧
      IsAffineOnConic M (isogonalConjugate h.affineIndependent_ABD h.subTriangleC.centroid) ∧
      IsAffineOnConic M (isogonalConjugate h.affineIndependent_ABC h.subTriangleD.centroid) := by
  have hcent_sub (T : Affine.Triangle ℝ P2) (X Y Z : P2)
      (hO : T.circumcenter = O) (hH : T.orthocenter = O + (X - O) + (Y - O) + (Z - O)) :
      T.centroid = (1 / 3 : ℝ) • (X + Y + Z) := by
    have h1 := orthocenter_vsub_circumcenter T
    rw [← baryPoint_triangle_one_one_one T, baryPoint_one_one_one, centroid_three_eq_smul_add,
      hO, hH, vsub_eq_sub, vsub_eq_sub] at h1
    rw [← baryPoint_triangle_one_one_one T, baryPoint_one_one_one, centroid_three_eq_smul_add]
    ext i; have hi := congrArg (· i) h1
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  have hcent_simp {X Y Z : P2} (hXYZ : AffineIndependent ℝ ![X, Y, Z]) :
      shinagawaCenter X Y Z 1 0 = (1 / 3 : ℝ) • (X + Y + Z) := by
    let T : Affine.Triangle ℝ P2 := ⟨![X, Y, Z], hXYZ⟩
    have h1 : shinagawaCenter X Y Z 1 0 = T.centroid := shinagawaCenter_centroid T
    rw [h1, ← baryPoint_triangle_one_one_one T, baryPoint_one_one_one, centroid_three_eq_smul_add]
    rfl
  have heqA : shinagawaCenter B C D 1 0 = h.subTriangleA.centroid :=
    (hcent_simp h.affineIndependent_BCD).trans
      (hcent_sub h.subTriangleA B C D h.subTriangleA_centers.1 h.subTriangleA_centers.2.2).symm
  have heqB : shinagawaCenter A C D 1 0 = h.subTriangleB.centroid :=
    (hcent_simp h.affineIndependent_ACD).trans
      (hcent_sub h.subTriangleB A C D h.subTriangleB_centers.1 h.subTriangleB_centers.2.2).symm
  have heqC : shinagawaCenter A B D 1 0 = h.subTriangleC.centroid :=
    (hcent_simp h.affineIndependent_ABD).trans
      (hcent_sub h.subTriangleC A B D h.subTriangleC_centers.1 h.subTriangleC_centers.2.2).symm
  have heqD : shinagawaCenter A B C 1 0 = h.subTriangleD.centroid :=
    (hcent_simp h.affineIndependent_ABC).trans
      (hcent_sub h.subTriangleD A B C h.subTriangleD_centers.1 h.subTriangleD_centers.2.2).symm
  obtain ⟨M, hMsym, hMne, hMA, hMB, hMC, hMD, hYA, hYB, hYC, hYD⟩ :=
    eight_point_conic_shinagawa h (u := 1) (v := 0) (by norm_num)
      (by rwa [heqA]) (by rwa [heqB]) (by rwa [heqC]) (by rwa [heqD])
  rw [heqA] at hYA; rw [heqB] at hYB; rw [heqC] at hYC; rw [heqD] at hYD
  exact ⟨M, hMsym, hMne, hMA, hMB, hMC, hMD, hYA, hYB, hYC, hYD⟩

/-- **Table 1 specialization $(X_3, X_4)$**: the four vertices of a cyclic
quadrilateral and the four orthocenters $H_A, H_B, H_C, H_D$ (as isogonal conjugates of $O$) lie
on a single conic. -/
theorem eight_point_conic_circumcenter_orthocenter {A B C D O : P2} {R : ℝ}
    (h : IsCyclicQuad A B C D O R) :
    ∃ M : M3, M.IsSymm ∧ M ≠ 0 ∧
      IsAffineOnConic M A ∧ IsAffineOnConic M B ∧ IsAffineOnConic M C ∧ IsAffineOnConic M D ∧
      IsAffineOnConic M (isogonalConjugate h.affineIndependent_BCD O) ∧
      IsAffineOnConic M (isogonalConjugate h.affineIndependent_ACD O) ∧
      IsAffineOnConic M (isogonalConjugate h.affineIndependent_ABD O) ∧
      IsAffineOnConic M (isogonalConjugate h.affineIndependent_ABC O) := by
  rcases isCyclicQuad_iff.mp h with ⟨hR, hA, hB, hC, hD, _, _, _, _, _, _⟩
  have hO_circ : dist O O ≠ R := by
    rw [dist_self]; exact hR.ne'.symm
  have heqA : shinagawaCenter B C D 1 (-1) = O := by
    have h1 := shinagawaCenter_circumcenter ⟨![B, C, D], h.affineIndependent_BCD⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    exact h1.trans (circumcenter_of_dist_eq hB hC hD h.affineIndependent_BCD)
  have heqB : shinagawaCenter A C D 1 (-1) = O := by
    have h1 := shinagawaCenter_circumcenter ⟨![A, C, D], h.affineIndependent_ACD⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    exact h1.trans (circumcenter_of_dist_eq hA hC hD h.affineIndependent_ACD)
  have heqC : shinagawaCenter A B D 1 (-1) = O := by
    have h1 := shinagawaCenter_circumcenter ⟨![A, B, D], h.affineIndependent_ABD⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    exact h1.trans (circumcenter_of_dist_eq hA hB hD h.affineIndependent_ABD)
  have heqD : shinagawaCenter A B C 1 (-1) = O := by
    have h1 := shinagawaCenter_circumcenter ⟨![A, B, C], h.affineIndependent_ABC⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    exact h1.trans (circumcenter_of_dist_eq hA hB hC h.affineIndependent_ABC)
  obtain ⟨M, hMsym, hMne, hMA, hMB, hMC, hMD, hYA, hYB, hYC, hYD⟩ :=
    eight_point_conic_shinagawa h (u := 1) (v := -1) (by norm_num)
      (by rwa [heqA]) (by rwa [heqB]) (by rwa [heqC]) (by rwa [heqD])
  rw [heqA] at hYA; rw [heqB] at hYB; rw [heqC] at hYC; rw [heqD] at hYD
  exact ⟨M, hMsym, hMne, hMA, hMB, hMC, hMD, hYA, hYB, hYC, hYD⟩

/-- **Table 1 specialization $(X_5, X_{54})$**: the four vertices of a cyclic
quadrilateral and the Kosnita points $X_{54}$ (isogonal conjugates of the nine-point centers $X_5$)
of its four sub-triangles lie on a single conic. -/
theorem eight_point_conic_ninePointCenter_kosnita {A B C D O : P2} {R : ℝ}
    (h : IsCyclicQuad A B C D O R)
    (hNA : dist (midpoint ℝ h.subTriangleA.circumcenter h.subTriangleA.orthocenter) O ≠ R)
    (hNB : dist (midpoint ℝ h.subTriangleB.circumcenter h.subTriangleB.orthocenter) O ≠ R)
    (hNC : dist (midpoint ℝ h.subTriangleC.circumcenter h.subTriangleC.orthocenter) O ≠ R)
    (hND : dist (midpoint ℝ h.subTriangleD.circumcenter h.subTriangleD.orthocenter) O ≠ R) :
    ∃ M : M3, M.IsSymm ∧ M ≠ 0 ∧
      IsAffineOnConic M A ∧ IsAffineOnConic M B ∧ IsAffineOnConic M C ∧ IsAffineOnConic M D ∧
      IsAffineOnConic M (isogonalConjugate h.affineIndependent_BCD
        (midpoint ℝ h.subTriangleA.circumcenter h.subTriangleA.orthocenter)) ∧
      IsAffineOnConic M (isogonalConjugate h.affineIndependent_ACD
        (midpoint ℝ h.subTriangleB.circumcenter h.subTriangleB.orthocenter)) ∧
      IsAffineOnConic M (isogonalConjugate h.affineIndependent_ABD
        (midpoint ℝ h.subTriangleC.circumcenter h.subTriangleC.orthocenter)) ∧
      IsAffineOnConic M (isogonalConjugate h.affineIndependent_ABC
        (midpoint ℝ h.subTriangleD.circumcenter h.subTriangleD.orthocenter)) := by
  rcases isCyclicQuad_iff.mp h with ⟨_, hA, hB, hC, hD, _, _, _, _, _, _⟩
  have heqA : shinagawaCenter B C D 1 1 =
      midpoint ℝ h.subTriangleA.circumcenter h.subTriangleA.orthocenter := by
    let T : Affine.Triangle ℝ P2 := ⟨![B, C, D], h.affineIndependent_BCD⟩
    have h1 : shinagawaCenter B C D 1 1 = midpoint ℝ T.circumcenter T.orthocenter :=
      shinagawaCenter_ninePointCenter T
    rw [h1]
    dsimp only [T]
    rw [circumcenter_of_dist_eq hB hC hD h.affineIndependent_BCD,
      orthocenter_of_dist_eq hB hC hD h.affineIndependent_BCD,
      h.subTriangleA_centers.1, h.subTriangleA_centers.2.2]
  have heqB : shinagawaCenter A C D 1 1 =
      midpoint ℝ h.subTriangleB.circumcenter h.subTriangleB.orthocenter := by
    let T : Affine.Triangle ℝ P2 := ⟨![A, C, D], h.affineIndependent_ACD⟩
    have h1 : shinagawaCenter A C D 1 1 = midpoint ℝ T.circumcenter T.orthocenter :=
      shinagawaCenter_ninePointCenter T
    rw [h1]
    dsimp only [T]
    rw [circumcenter_of_dist_eq hA hC hD h.affineIndependent_ACD,
      orthocenter_of_dist_eq hA hC hD h.affineIndependent_ACD,
      h.subTriangleB_centers.1, h.subTriangleB_centers.2.2]
  have heqC : shinagawaCenter A B D 1 1 =
      midpoint ℝ h.subTriangleC.circumcenter h.subTriangleC.orthocenter := by
    let T : Affine.Triangle ℝ P2 := ⟨![A, B, D], h.affineIndependent_ABD⟩
    have h1 : shinagawaCenter A B D 1 1 = midpoint ℝ T.circumcenter T.orthocenter :=
      shinagawaCenter_ninePointCenter T
    rw [h1]
    dsimp only [T]
    rw [circumcenter_of_dist_eq hA hB hD h.affineIndependent_ABD,
      orthocenter_of_dist_eq hA hB hD h.affineIndependent_ABD,
      h.subTriangleC_centers.1, h.subTriangleC_centers.2.2]
  have heqD : shinagawaCenter A B C 1 1 =
      midpoint ℝ h.subTriangleD.circumcenter h.subTriangleD.orthocenter := by
    let T : Affine.Triangle ℝ P2 := ⟨![A, B, C], h.affineIndependent_ABC⟩
    have h1 : shinagawaCenter A B C 1 1 = midpoint ℝ T.circumcenter T.orthocenter :=
      shinagawaCenter_ninePointCenter T
    rw [h1]
    dsimp only [T]
    rw [circumcenter_of_dist_eq hA hB hC h.affineIndependent_ABC,
      orthocenter_of_dist_eq hA hB hC h.affineIndependent_ABC,
      h.subTriangleD_centers.1, h.subTriangleD_centers.2.2]
  obtain ⟨M, hMsym, hMne, hMA, hMB, hMC, hMD, hYA, hYB, hYC, hYD⟩ :=
    eight_point_conic_shinagawa h (u := 1) (v := 1) (by norm_num)
      (by rwa [heqA]) (by rwa [heqB]) (by rwa [heqC]) (by rwa [heqD])
  rw [heqA] at hYA; rw [heqB] at hYB; rw [heqC] at hYC; rw [heqD] at hYD
  exact ⟨M, hMsym, hMne, hMA, hMB, hMC, hMD, hYA, hYB, hYC, hYD⟩

end ShinagawaConnection

/-! ### Section 3: Explicit Barycentric Equation of $\Phi(u, v)$ -/

section ExplicitPhiEquation

/-- Homogeneous barycentric quadratic form of $\Phi(u, v)$ in the affine frame of $\triangle ABC$
(Equation (3.7) of `arXiv:2511.13298v1`):
$$\sum_{\mathrm{cyc}} \frac{c^2 r x y}{u S^2 + v S_A S_B}
  \left(\frac{b^2 p}{u S^2 + v S_A S_C} - \frac{a^2 q}{u S^2 + v S_B S_C}\right).$$ -/
noncomputable def eightPointConicPhiForm (a b c u v p q r x y z : ℝ) : ℝ :=
  let S2 := doubleAreaSq a b c
  let SA := halfConwaySA a b c
  let SB := halfConwaySB a b c
  let SC := halfConwaySC a b c
  let dA := u * S2 + v * SB * SC
  let dB := u * S2 + v * SA * SC
  let dC := u * S2 + v * SA * SB
  (c ^ 2 * r * x * y / dC) * (b ^ 2 * p / dB - a ^ 2 * q / dA) +
    (a ^ 2 * p * y * z / dA) * (c ^ 2 * q / dC - b ^ 2 * r / dB) +
    (b ^ 2 * q * z * x / dB) * (a ^ 2 * r / dA - c ^ 2 * p / dC)

/-- Definitional unfolding of `eightPointConicPhiForm`. -/
theorem eightPointConicPhiForm_def (a b c u v p q r x y z : ℝ) :
    eightPointConicPhiForm a b c u v p q r x y z =
      let S2 := doubleAreaSq a b c
      let SA := halfConwaySA a b c
      let SB := halfConwaySB a b c
      let SC := halfConwaySC a b c
      let dA := u * S2 + v * SB * SC
      let dB := u * S2 + v * SA * SC
      let dC := u * S2 + v * SA * SB
      (c ^ 2 * r * x * y / dC) * (b ^ 2 * p / dB - a ^ 2 * q / dA) +
        (a ^ 2 * p * y * z / dA) * (c ^ 2 * q / dC - b ^ 2 * r / dB) +
        (b ^ 2 * q * z * x / dB) * (a ^ 2 * r / dA - c ^ 2 * p / dC) := by rfl

/-- `eightPointConicPhiForm` equals `-fivePointCircumconicForm` applied to $(p : q : r)$ and the
reciprocal Shinagawa weights $(a^2 / d_A : b^2 / d_B : c^2 / d_C)$. -/
theorem eightPointConicPhiForm_eq_neg_fivePointCircumconicForm (a b c u v p q r x y z : ℝ) :
    eightPointConicPhiForm a b c u v p q r x y z =
      -fivePointCircumconicForm p q r
        (a ^ 2 / shinagawaWeight u v a b c)
        (b ^ 2 / shinagawaWeight u v b c a)
        (c ^ 2 / shinagawaWeight u v c a b) x y z := by
  rw [eightPointConicPhiForm_def, fivePointCircumconicForm_apply,
    shinagawaWeight_apply, shinagawaWeight_apply, shinagawaWeight_apply]
  simp only [doubleAreaSq_apply, heronPoly16_apply,
    halfConwaySA_apply, halfConwaySB_apply, halfConwaySC_apply, mul_assoc]
  ring

/-- Symmetric $3 \times 3$ barycentric conic matrix of $\Phi(u, v)$ in the affine frame of
$\triangle ABC$. -/
noncomputable def eightPointConicPhiBaryMatrix (a b c u v p q r : ℝ) : M3 :=
  fivePointCircumconicMatrix p q r
    (a ^ 2 / shinagawaWeight u v a b c)
    (b ^ 2 / shinagawaWeight u v b c a)
    (c ^ 2 / shinagawaWeight u v c a b)

/-- Cartesian symmetric $3 \times 3$ conic matrix of $\Phi(u, v)$ relative to $\triangle ABC$
and fourth vertex $D$. -/
noncomputable def eightPointConicPhiMatrix (A B C D : P2) (u v : ℝ) : M3 :=
  let w := (projToBaryMatrix A B C).mulVec (affineToProj D)
  baryConicToCartesianMatrix A B C
    (eightPointConicPhiBaryMatrix (dist B C) (dist C A) (dist A B) u v (w 0) (w 1) (w 2))

/-- **Proposition 3.9**: In the affine frame of $\triangle ABC$,
the explicit conic $\Phi(u, v)$ defined by Equation (3.7) is a nonzero
conic whose barycentric equation is `eightPointConicPhiForm = 0` and which passes through all
eight points $A, B, C, D, Y_A, Y_B, Y_C, Y_D$. -/
theorem eight_points_on_eightPointConicPhi
    {A B C D O : P2} {R u v : ℝ}
    (h : IsCyclicQuad A B C D O R) (huv : 3 * u + v ≠ 0)
    (hwA : shinagawaWeight u v (dist B C) (dist C A) (dist A B) ≠ 0)
    (hwB : shinagawaWeight u v (dist C A) (dist A B) (dist B C) ≠ 0)
    (hwC : shinagawaWeight u v (dist A B) (dist B C) (dist C A) ≠ 0)
    (hXA_circ : dist (shinagawaCenter B C D u v) O ≠ R)
    (hXB_circ : dist (shinagawaCenter A C D u v) O ≠ R)
    (hXC_circ : dist (shinagawaCenter A B D u v) O ≠ R)
    (hXD_circ : dist (shinagawaCenter A B C u v) O ≠ R) :
    let Φ := eightPointConicPhiMatrix A B C D u v
    let hABC := h.affineIndependent_ABC
    let p := orthBaryCoord hABC 0 D
    let q := orthBaryCoord hABC 1 D
    let r := orthBaryCoord hABC 2 D
    Φ.IsSymm ∧ Φ ≠ 0 ∧
    (∀ X : P2, IsAffineOnConic Φ X ↔
      eightPointConicPhiForm (dist B C) (dist C A) (dist A B) u v p q r
        (orthBaryCoord hABC 0 X) (orthBaryCoord hABC 1 X) (orthBaryCoord hABC 2 X) = 0) ∧
    IsAffineOnConic Φ A ∧ IsAffineOnConic Φ B ∧ IsAffineOnConic Φ C ∧ IsAffineOnConic Φ D ∧
    IsAffineOnConic Φ (isogonalConjugate h.affineIndependent_BCD (shinagawaCenter B C D u v)) ∧
    IsAffineOnConic Φ (isogonalConjugate h.affineIndependent_ACD (shinagawaCenter A C D u v)) ∧
    IsAffineOnConic Φ (isogonalConjugate h.affineIndependent_ABD (shinagawaCenter A B D u v)) ∧
    IsAffineOnConic Φ (isogonalConjugate h.affineIndependent_ABC (shinagawaCenter A B C u v)) := by
  intro Φ hABC p q r
  have hw_eq : (projToBaryMatrix A B C).mulVec (affineToProj D) = ![p, q, r] := by
    rw [projToBaryMatrix_mulVec_affineToProj hABC D]
  have hΦ_eq : Φ = baryConicToCartesianMatrix A B C
      (eightPointConicPhiBaryMatrix (dist B C) (dist C A) (dist A B) u v p q r) := by
    change baryConicToCartesianMatrix A B C (eightPointConicPhiBaryMatrix (dist B C) (dist C A)
      (dist A B) u v ((projToBaryMatrix A B C).mulVec (affineToProj D) 0)
      ((projToBaryMatrix A B C).mulVec (affineToProj D) 1)
      ((projToBaryMatrix A B C).mulVec (affineToProj D) 2)) = _
    rw [hw_eq]; rfl
  have hD_sides : p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 := by
    have hside : ∀ i : Fin 3, orthBaryCoord hABC i D ≠ 0 := by
      intro i hi
      have hsum : orthBaryCoord hABC 0 D + orthBaryCoord hABC 1 D + orthBaryCoord hABC 2 D = 1 := by
        simpa only [Fin.sum_univ_three, add_assoc] using sum_orthBaryCoord hABC D
      have hD_lin : D = orthBaryCoord hABC 0 D • A + orthBaryCoord hABC 1 D • B +
          orthBaryCoord hABC 2 D • C := by
        nth_rw 1 [(baryPoint_orthBaryCoord_eq_self hABC D).symm]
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
      · refine hnot_col B C (orthBaryCoord hABC 2 D) ?_ h.affineIndependent_BCD
        rw [hi, show orthBaryCoord hABC 1 D = 1 - orthBaryCoord hABC 2 D by
          linarith [hi, hsum]] at hD_lin
        nth_rw 1 [hD_lin]; module
      · refine hnot_col A C (orthBaryCoord hABC 2 D) ?_ h.affineIndependent_ACD
        rw [hi, show orthBaryCoord hABC 0 D = 1 - orthBaryCoord hABC 2 D by
          linarith [hi, hsum]] at hD_lin
        nth_rw 1 [hD_lin]; module
      · refine hnot_col A B (orthBaryCoord hABC 1 D) ?_ h.affineIndependent_ABD
        rw [hi, show orthBaryCoord hABC 0 D = 1 - orthBaryCoord hABC 1 D by
          linarith [hi, hsum]] at hD_lin
        nth_rw 1 [hD_lin]; module
    exact ⟨hside 0, hside 1, hside 2⟩
  have ha_ne : dist B C ≠ 0 := dist_ne_zero.mpr (isCyclicQuad_iff.mp h).2.2.2.2.2.2.2.2.1
  have hb_ne : dist C A ≠ 0 := dist_ne_zero.mpr (isCyclicQuad_iff.mp h).2.2.2.2.2.2.1.symm
  have hc_ne : dist A B ≠ 0 := dist_ne_zero.mpr (isCyclicQuad_iff.mp h).2.2.2.2.2.1
  let qa := dist B C ^ 2 / shinagawaWeight u v (dist B C) (dist C A) (dist A B)
  let qb := dist C A ^ 2 / shinagawaWeight u v (dist C A) (dist A B) (dist B C)
  let qc := dist A B ^ 2 / shinagawaWeight u v (dist A B) (dist B C) (dist C A)
  have hqa : qa ≠ 0 := div_ne_zero (pow_ne_zero 2 ha_ne) hwA
  have hqb : qb ≠ 0 := div_ne_zero (pow_ne_zero 2 hb_ne) hwB
  have hqc : qc ≠ 0 := div_ne_zero (pow_ne_zero 2 hc_ne) hwC
  have hYD_eq : isogonalConjugate hABC (shinagawaCenter A B C u v) =
      baryPoint A B C qa qb qc :=
    isogonalConjugate_shinagawaCenter hABC huv hwA hwB hwC
  have hqsum : qa + qb + qc ≠ 0 := by
    intro h0; apply hXD_circ
    let wA := shinagawaWeight u v (dist B C) (dist C A) (dist A B)
    let wB := shinagawaWeight u v (dist C A) (dist A B) (dist B C)
    let wC := shinagawaWeight u v (dist A B) (dist B C) (dist C A)
    have hwsum : wA + wB + wC ≠ 0 := by
      dsimp only [wA, wB, wC]; rw [shinagawaWeight_sum]
      exact mul_ne_zero huv (doubleAreaSq_dist_pos hABC).ne'
    have hmul0 : dist B C ^ 2 * wB * wC + dist C A ^ 2 * wC * wA + dist A B ^ 2 * wA * wB = 0 := by
      have h1 : (qa + qb + qc) * (wA * wB * wC) = 0 := by rw [h0, zero_mul]
      dsimp only [qa, qb, qc, wA, wB, wC] at h1
      field_simp [hwA, hwB, hwC] at h1
      linear_combination h1
    rw [shinagawaCenter_def,
      ← circumcenter_of_dist_eq (isCyclicQuad_iff.mp h).2.1
        (isCyclicQuad_iff.mp h).2.2.1 (isCyclicQuad_iff.mp h).2.2.2.1 hABC,
      ← circumradius_of_dist_eq (isCyclicQuad_iff.mp h).2.1
        (isCyclicQuad_iff.mp h).2.2.1 (isCyclicQuad_iff.mp h).2.2.2.1 hABC]
    refine (dist_baryPoint_circumcenter_eq_circumradius_iff
      (Affine.Simplex.mk ![A, B, C] hABC) hwsum).mpr ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, dist_eq_norm] at hmul0 ⊢
    change ‖B - C‖ ^ 2 * wB * wC + ‖C - A‖ ^ 2 * wA * wC + ‖A - B‖ ^ 2 * wA * wB = 0
    dsimp only [wA, wB, wC] at hmul0
    linear_combination hmul0
  have hYD_bary : baryToProj hABC (isogonalConjugate hABC (shinagawaCenter A B C u v)) =
      baryWeights qa qb qc := by
    rw [hYD_eq]; exact baryToProj_baryPoint hABC hqsum
  have hnp : ¬(q * qa = p * qb ∧ r * qb = q * qc ∧ p * qc = r * qa) := by
    rintro ⟨h01, h12, h02⟩
    have hsumD : p + q + r = 1 := by
      dsimp only [p, q, r]
      simpa only [Fin.sum_univ_three, add_assoc] using sum_orthBaryCoord hABC D
    have hqa_eq : qa = (qa + qb + qc) * p := by
      have h1 : qa * (p + q + r) = (qa + qb + qc) * p := by linear_combination h01 - h02
      rwa [hsumD, mul_one] at h1
    have hqb_eq : qb = (qa + qb + qc) * q :=
      mul_left_cancel₀ hD_sides.1 (by linear_combination -h01 + q * hqa_eq)
    have hqc_eq : qc = (qa + qb + qc) * r :=
      mul_left_cancel₀ hD_sides.1 (by linear_combination h02 + r * hqa_eq)
    have h1 : baryPoint A B C qa qb qc = baryPoint A B C p q r :=
      (congrArg (baryPoint A B C · qb qc) hqa_eq).trans
        ((congrArg (baryPoint A B C ((qa + qb + qc) * p) · qc) hqb_eq).trans
          ((congrArg (baryPoint A B C ((qa + qb + qc) * p) ((qa + qb + qc) * q) ·) hqc_eq).trans
            (baryPoint_smul A B C hqsum p q r)))
    have hYD_is_D : isogonalConjugate hABC (shinagawaCenter A B C u v) = D := by
      rw [hYD_eq, h1]
      dsimp only [p, q, r]
      exact baryPoint_orthBaryCoord_eq_self hABC D
    rcases isCyclicQuad_iff.mp h with ⟨_, hA, hB, hC, hD, _, _, hAD, _, hBD, hCD⟩
    exact isogonalConjugate_ne_circumcircle_pt hA hB hC hD hABC hXD_circ
      hAD.symm hBD.symm hCD.symm hYD_is_D
  have hMb_ne : eightPointConicPhiBaryMatrix (dist B C) (dist C A) (dist A B) u v p q r ≠ 0 :=
    fivePointCircumconicMatrix_ne_zero hD_sides.1 hD_sides.2.1 hD_sides.2.2 hqa hqb hqc hnp
  have hΦ_sym : Φ.IsSymm := by
    rw [hΦ_eq]; exact baryConicToCartesianMatrix_isSymm A B C
      (fivePointCircumconicMatrix_isSymm p q r qa qb qc)
  have hΦ_ne : Φ ≠ 0 := by
    rw [hΦ_eq]; exact (baryConicToCartesianMatrix_ne_zero_iff hABC _).mpr hMb_ne
  have hΦ_iff : ∀ X : P2, IsAffineOnConic Φ X ↔
      eightPointConicPhiForm (dist B C) (dist C A) (dist A B) u v p q r
        (orthBaryCoord hABC 0 X) (orthBaryCoord hABC 1 X) (orthBaryCoord hABC 2 X) = 0 := by
    intro X
    rw [hΦ_eq, isAffineOnConic_iff, isOnConic_baryConicToCartesianMatrix_iff hABC,
      eightPointConicPhiBaryMatrix, isOnConic_fivePointCircumconicMatrix_iff,
      eightPointConicPhiForm_eq_neg_fivePointCircumconicForm, neg_eq_zero]
  obtain ⟨M, hMsym, hMne, hMA, hMB, hMC, hMD, hMYA, hMYB, hMYC, hMYD⟩ :=
    eight_point_conic_shinagawa h huv hXA_circ hXB_circ hXC_circ hXD_circ
  rcases isCyclicQuad_iff.mp h with ⟨_, hA, hB, hC, hD, _, _, hAD, _, hBD, hCD⟩
  have hYD_ne_D := isogonalConjugate_ne_circumcircle_pt hA hB hC hD hABC hXD_circ
    hAD.symm hBD.symm hCD.symm
  have hQD_sides : ∀ i : Fin 3,
      baryToProj hABC (isogonalConjugate hABC (shinagawaCenter A B C u v)) i ≠ 0 := by
    intro i; rw [hYD_bary]
    fin_cases i
    · simp only [Fin.zero_eta, baryWeights_zero]; exact mul_ne_zero (inv_ne_zero hqsum) hqa
    · simp only [Fin.mk_one, baryWeights_one]; exact mul_ne_zero (inv_ne_zero hqsum) hqb
    · simp only [Fin.reduceFinMk, baryWeights_two]; exact mul_ne_zero (inv_ne_zero hqsum) hqc
  have hΦA : IsAffineOnConic Φ A := (hΦ_iff A).mpr (by
    rw [eightPointConicPhiForm_eq_neg_fivePointCircumconicForm, fivePointCircumconicForm_apply]
    simp)
  have hΦB : IsAffineOnConic Φ B := (hΦ_iff B).mpr (by
    rw [eightPointConicPhiForm_eq_neg_fivePointCircumconicForm, fivePointCircumconicForm_apply]
    simp)
  have hΦC : IsAffineOnConic Φ C := (hΦ_iff C).mpr (by
    rw [eightPointConicPhiForm_eq_neg_fivePointCircumconicForm, fivePointCircumconicForm_apply]
    simp)
  have hΦD : IsAffineOnConic Φ D := (hΦ_iff D).mpr (by
    rw [eightPointConicPhiForm_eq_neg_fivePointCircumconicForm, fivePointCircumconicForm_apply]
    ring)
  have hΦYD : IsAffineOnConic Φ (isogonalConjugate hABC (shinagawaCenter A B C u v)) :=
    (hΦ_iff _).mpr (by
      rw [eightPointConicPhiForm_eq_neg_fivePointCircumconicForm, fivePointCircumconicForm_apply]
      simp only [← baryToProj_apply, hYD_bary, baryWeights_zero, baryWeights_one,
        baryWeights_two]; ring)
  have htransfer (Q : P2) (hMQ : IsAffineOnConic M Q) : IsAffineOnConic Φ Q :=
    isAffineOnConic_sixth_of_five_points h hQD_sides hYD_ne_D hΦ_sym hMsym hMne
      hΦA hΦB hΦC hΦD hΦYD hMA hMB hMC hMD hMYD hMQ
  exact ⟨hΦ_sym, hΦ_ne, hΦ_iff, hΦA, hΦB, hΦC, hΦD,
    htransfer _ hMYA, htransfer _ hMYB, htransfer _ hMYC, hΦYD⟩

end ExplicitPhiEquation

/-! ### Section 4: Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete cyclic quadrilateral $(1, 0), (0, 1), (-1, 0), (3/5, 4/5)$ on the unit circle with
centroid Shinagawa coefficients $(1, 0)$ ($\lambda = 1/3$): verifies that the hypotheses of
`eight_point_conic_of_eulerLineParam`, `eight_point_conic_shinagawa`, and
`eight_points_on_eightPointConicPhi` are jointly inhabited on a genuine non-equilateral cyclic
quadrilateral. -/
theorem nonvacuity_eight_point_conic_witness :
    let A : P2 := !₂[1, 0]
    let B : P2 := !₂[0, 1]
    let C : P2 := !₂[-1, 0]
    let D : P2 := !₂[3 / 5, 4 / 5]
    let O : P2 := 0
    ∃ (h : IsCyclicQuad A B C D O 1),
      ¬ h.subTriangleA.Equilateral ∧ ¬ h.subTriangleD.Equilateral ∧
      (3 * (1 : ℝ) + 0 ≠ 0) ∧
      shinagawaWeight 1 0 (dist B C) (dist C A) (dist A B) ≠ 0 ∧
      shinagawaWeight 1 0 (dist C A) (dist A B) (dist B C) ≠ 0 ∧
      shinagawaWeight 1 0 (dist A B) (dist B C) (dist C A) ≠ 0 ∧
      dist (shinagawaCenter B C D 1 0) O ≠ 1 ∧
      dist (shinagawaCenter A C D 1 0) O ≠ 1 ∧
      dist (shinagawaCenter A B D 1 0) O ≠ 1 ∧
      dist (shinagawaCenter A B C 1 0) O ≠ 1 := by
  intro A B C D O
  have hnorm_sq (v : P2) : dist v O ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [dist_zero_right, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hdA : dist A O = 1 :=
    (sq_eq_sq₀ dist_nonneg zero_le_one).mp (by rw [hnorm_sq]; norm_num [A])
  have hdB : dist B O = 1 :=
    (sq_eq_sq₀ dist_nonneg zero_le_one).mp (by rw [hnorm_sq]; norm_num [B])
  have hdC : dist C O = 1 :=
    (sq_eq_sq₀ dist_nonneg zero_le_one).mp (by rw [hnorm_sq]; norm_num [C])
  have hdD : dist D O = 1 :=
    (sq_eq_sq₀ dist_nonneg zero_le_one).mp (by rw [hnorm_sq]; norm_num [D])
  have hne (U V : P2) (h0 : U 0 ≠ V 0 ∨ U 1 ≠ V 1) : U ≠ V := fun heq ↦
    h0.elim (fun h' ↦ h' (congrArg (· 0) heq)) (fun h' ↦ h' (congrArg (· 1) heq))
  have hquad : IsCyclicQuad A B C D O 1 := isCyclicQuad_iff.mpr
    ⟨zero_lt_one, hdA, hdB, hdC, hdD,
     hne A B (Or.inl (by norm_num [A, B])), hne A C (Or.inl (by norm_num [A, C])),
     hne A D (Or.inl (by norm_num [A, D])), hne B C (Or.inl (by norm_num [B, C])),
     hne B D (Or.inl (by norm_num [B, D])), hne C D (Or.inl (by norm_num [C, D]))⟩
  have hS2A := doubleAreaSq_dist_pos hquad.affineIndependent_BCD
  have hS2B := doubleAreaSq_dist_pos hquad.affineIndependent_ACD
  have hS2C := doubleAreaSq_dist_pos hquad.affineIndependent_ABD
  have hS2D := doubleAreaSq_dist_pos hquad.affineIndependent_ABC
  have hcent_eq {X Y Z : P2} (hXYZ : AffineIndependent ℝ ![X, Y, Z]) :
      shinagawaCenter X Y Z 1 0 = (1 / 3 : ℝ) • (X + Y + Z) := by
    have h2 : doubleAreaSq (dist Z X) (dist X Y) (dist Y Z) =
        doubleAreaSq (dist Y Z) (dist Z X) (dist X Y) := doubleAreaSq_cycle _ _ _
    have h3 : doubleAreaSq (dist X Y) (dist Y Z) (dist Z X) =
        doubleAreaSq (dist Y Z) (dist Z X) (dist X Y) := (doubleAreaSq_cycle _ _ _).trans h2
    rw [shinagawaCenter_def, shinagawaWeight_apply, shinagawaWeight_apply, shinagawaWeight_apply,
      h2, h3]
    simp only [one_mul, zero_mul, add_zero]
    have h1 := baryPoint_smul X Y Z (doubleAreaSq_dist_pos hXYZ).ne' 1 1 1
    simp only [mul_one, baryPoint_one_one_one, centroid_three_eq_smul_add] at h1
    exact h1
  have horth_eq_of_eq {T : Affine.Triangle ℝ P2} (heq : T.Equilateral) :
      T.orthocenter = T.circumcenter := by
    rw [← vsub_eq_zero_iff_eq, orthocenter_vsub_circumcenter]
    have hcent3 : (3 : ℝ) • (T.centroid -ᵥ T.circumcenter) =
        (T.points 0 -ᵥ T.circumcenter) + (T.points 1 -ᵥ T.circumcenter) +
          (T.points 2 -ᵥ T.circumcenter) := by
      rw [← baryPoint_triangle_one_one_one, baryPoint_one_one_one, centroid_three_eq_smul_add,
        vsub_eq_sub, vsub_eq_sub, vsub_eq_sub, vsub_eq_sub,
        smul_sub, smul_add, smul_add, smul_smul, smul_smul]
      norm_num
      module
    rw [hcent3]
    have haff : AffineIndependent ℝ ![T.points 0, T.points 1, T.points 2] := by
      convert T.independent using 1
      ext i; fin_cases i <;> rfl
    have harea := (doubleAreaSq_dist_pos haff).ne'
    have hn0 : ‖T.points 0 -ᵥ T.circumcenter‖ = T.circumradius := by
      simpa only [dist_eq_norm_vsub] using T.dist_circumcenter_eq_circumradius 0
    have hn1 : ‖T.points 1 -ᵥ T.circumcenter‖ = T.circumradius := by
      simpa only [dist_eq_norm_vsub] using T.dist_circumcenter_eq_circumradius 1
    have hn2 : ‖T.points 2 -ᵥ T.circumcenter‖ = T.circumradius := by
      simpa only [dist_eq_norm_vsub] using T.dist_circumcenter_eq_circumradius 2
    have hd01 : ‖(T.points 0 -ᵥ T.circumcenter) - (T.points 1 -ᵥ T.circumcenter)‖ =
        ‖(T.points 1 -ᵥ T.circumcenter) - (T.points 2 -ᵥ T.circumcenter)‖ := by
      have hd := heq.dist_eq (i₁ := 0) (i₂ := 1) (i₃ := 1) (i₄ := 2) (by decide) (by decide)
      simpa only [vsub_sub_vsub_cancel_right, dist_eq_norm_vsub] using hd
    have hd02 : ‖(T.points 0 -ᵥ T.circumcenter) - (T.points 2 -ᵥ T.circumcenter)‖ =
        ‖(T.points 1 -ᵥ T.circumcenter) - (T.points 2 -ᵥ T.circumcenter)‖ := by
      have hd := heq.dist_eq (i₁ := 0) (i₂ := 2) (i₃ := 1) (i₄ := 2) (by decide) (by decide)
      simpa only [vsub_sub_vsub_cancel_right, dist_eq_norm_vsub] using hd
    generalize T.circumradius = R_T at hn0 hn1 hn2
    generalize T.circumcenter = O_T at hn0 hn1 hn2 hd01 hd02 ⊢
    generalize T.points 0 = P0 at hn0 hd01 hd02 harea ⊢
    generalize T.points 1 = P1 at hn1 hd01 hd02 harea ⊢
    generalize T.points 2 = P2_pt at hn2 hd01 hd02 harea ⊢
    have hv1 : P1 -ᵥ P0 = (P1 -ᵥ O_T) - (P0 -ᵥ O_T) := (vsub_sub_vsub_cancel_right _ _ _).symm
    have hv2 : P2_pt -ᵥ P0 = (P2_pt -ᵥ O_T) - (P0 -ᵥ O_T) := (vsub_sub_vsub_cancel_right _ _ _).symm
    generalize P0 -ᵥ O_T = u0 at hn0 hd01 hd02 hv1 hv2 ⊢
    generalize P1 -ᵥ O_T = u1 at hn1 hd01 hd02 hv1 ⊢
    generalize P2_pt -ᵥ O_T = u2 at hn2 hd01 hd02 hv2 ⊢
    have hip01 : ⟪u0, u1⟫_ℝ = ⟪u1, u2⟫_ℝ := by
      have hsq := congrArg (· ^ 2) hd01
      simp only [norm_sub_sq_real, hn0, hn1, hn2] at hsq; linarith
    have hip02 : ⟪u0, u2⟫_ℝ = ⟪u1, u2⟫_ℝ := by
      have hsq := congrArg (· ^ 2) hd02
      simp only [norm_sub_sq_real, hn0, hn1, hn2] at hsq; linarith
    have horth1 : ⟪u0 + u1 + u2, P1 -ᵥ P0⟫_ℝ = 0 := by
      rw [hv1, inner_add_left, inner_add_left, inner_sub_right, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn0, hn1]
      linarith [real_inner_comm u1 u0, real_inner_comm u2 u0, real_inner_comm u2 u1, hip01, hip02]
    have horth2 : ⟪u0 + u1 + u2, P2_pt -ᵥ P0⟫_ℝ = 0 := by
      rw [hv2, inner_add_left, inner_add_left, inner_sub_right, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn0, hn2]
      linarith [real_inner_comm u2 u0, real_inner_comm u1 u0, hip01, hip02]
    have hli : (P1 -ᵥ P0) 0 * (P2_pt -ᵥ P0) 1 - (P1 -ᵥ P0) 1 * (P2_pt -ᵥ P0) 0 ≠ 0 := by
      intro hd; apply harea
      have h4 (x : P2) : ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 := by ring
      simp only [vsub_eq_sub, PiLp.sub_apply] at hd
      simp only [doubleAreaSq_apply, heronPoly16_apply, dist_eq_norm, h4,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      linear_combination ((P1 0 - P0 0) * (P2_pt 1 - P0 1) -
        (P1 1 - P0 1) * (P2_pt 0 - P0 0)) * hd
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
      conj_trivial] at horth1 horth2
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, PiLp.zero_apply]
    · exact mul_left_cancel₀ hli
        (by linear_combination (P2_pt -ᵥ P0) 1 * horth1 - (P1 -ᵥ P0) 1 * horth2)
    · exact mul_left_cancel₀ hli
        (by linear_combination -(P2_pt -ᵥ P0) 0 * horth1 + (P1 -ᵥ P0) 0 * horth2)
  have hnotEqA : ¬ hquad.subTriangleA.Equilateral := by
    intro heq
    have h1 := horth_eq_of_eq heq
    rw [hquad.subTriangleA_centers.1, hquad.subTriangleA_centers.2.2] at h1
    have h2 := congrArg (· 0) h1
    simp only [O, B, C, D, PiLp.add_apply, PiLp.sub_apply, Matrix.cons_val,
      PiLp.zero_apply] at h2
    norm_num at h2
  have hnotEqD : ¬ hquad.subTriangleD.Equilateral := by
    intro heq
    have h1 := horth_eq_of_eq heq
    rw [hquad.subTriangleD_centers.1, hquad.subTriangleD_centers.2.2] at h1
    have h2 := congrArg (· 1) h1
    simp only [O, A, B, C, PiLp.add_apply, PiLp.sub_apply, Matrix.cons_val,
      PiLp.zero_apply] at h2
    norm_num at h2
  have hwA : shinagawaWeight 1 0 (dist B C) (dist C A) (dist A B) ≠ 0 := by
    rw [shinagawaWeight_apply]; simp only [one_mul, zero_mul, add_zero]; exact hS2D.ne'
  have hwB : shinagawaWeight 1 0 (dist C A) (dist A B) (dist B C) ≠ 0 := by
    rw [shinagawaWeight_apply, doubleAreaSq_cycle]; simp only [one_mul, zero_mul, add_zero]
    exact hS2D.ne'
  have hwC : shinagawaWeight 1 0 (dist A B) (dist B C) (dist C A) ≠ 0 := by
    rw [shinagawaWeight_apply, doubleAreaSq_cycle, doubleAreaSq_cycle]
    simp only [one_mul, zero_mul, add_zero]; exact hS2D.ne'
  have hcA : dist (shinagawaCenter B C D 1 0) O ≠ 1 := by
    rw [hcent_eq hquad.affineIndependent_BCD]; intro h1
    have h2 := congrArg (· ^ 2) h1
    simp only [hnorm_sq, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, B, C, D] at h2
    norm_num at h2
  have hcB : dist (shinagawaCenter A C D 1 0) O ≠ 1 := by
    rw [hcent_eq hquad.affineIndependent_ACD]; intro h1
    have h2 := congrArg (· ^ 2) h1
    simp only [hnorm_sq, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, A, C, D] at h2
    norm_num at h2
  have hcC : dist (shinagawaCenter A B D 1 0) O ≠ 1 := by
    rw [hcent_eq hquad.affineIndependent_ABD]; intro h1
    have h2 := congrArg (· ^ 2) h1
    simp only [hnorm_sq, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, A, B, D] at h2
    norm_num at h2
  have hcD : dist (shinagawaCenter A B C 1 0) O ≠ 1 := by
    rw [hcent_eq hquad.affineIndependent_ABC]; intro h1
    have h2 := congrArg (· ^ 2) h1
    simp only [hnorm_sq, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, A, B, C] at h2
    norm_num at h2
  exact ⟨hquad, hnotEqA, hnotEqD, by norm_num, hwA, hwB, hwC, hcA, hcB, hcC, hcD⟩

end NonVacuityWitness

end Papers.arxiv_2511_13298
