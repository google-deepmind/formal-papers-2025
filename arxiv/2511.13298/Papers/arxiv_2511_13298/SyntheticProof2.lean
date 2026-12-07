module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kazimierz Chomicz, Miłosz Płatek, Konstanty Smolira, Dylan Wyrzykowski, "A Family of Eight-Point
Conics Associated with the Cyclic Quadrilateral", arXiv:2511.13298 (v1),
https://arxiv.org/abs/2511.13298. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2511_13298.SyntheticProof1

/-!
# Synthetic Proof 2 of the Eight-Point Conic Theorem

Formalization of the second synthetic geometric proof of Theorem 2.5 from
Section 2.2 of `arXiv:2511.13298v1`:

* **Trapezoid and matching asymptotic directions** (`synthetic2_trapezoid_asymptotes`): when the
  line $k$ through $P_D$ in direction $A - D'$ meets the circumcircle $\Omega$ at two distinct
  points $K_1, K_2$, their reflections $L_1, L_2$ across the perpendicular bisector of $BC$ lie on
  $\Omega$ and on $\ell$, form an inscribed trapezoid $K_1 K_2 L_1 L_2$ with bases parallel to
  $BC$, satisfy $D K_2 \parallel A L_1$, and have equal asymptotic isogonal directions: the
  isogonal conjugate of $D K_2$ in $\triangle BCD$ and the isogonal conjugate of $A L_1$ in
  $\triangle ABC$ define the same point at infinity.
* **Hyperbolic conic coincidence** (`synthetic2_conic_of_trapezoid`,
  `synthetic2_conic_of_eulerLine_trapezoid`): when $k$ and its reflection $\ell$ across the
  perpendicular bisector of $BC$ meet $\Omega$ at $K_1, K_2$, the isogonal conjugates of $k$ in
  $\triangle ABC$ and $\ell$ in $\triangle BCD$ share $A, B, C, D$ and their common point at
  infinity, hence coincide and pass through $Q_A$ and $Q_D$.

## Source correspondence
* `A_Family_of_Eight-Point_Conics_arXiv.tex` (`arXiv:2511.13298v1`),
  Section 2.2.

## Formalization Notes
* `synthetic2_conic_of_trapezoid` and `synthetic2_conic_of_eulerLine_trapezoid` capture the
  hyperbolic two-intersection step of Section 2.2 (with explicit finiteness and
  non-vertex-incidence hypotheses); the full extension across all Euler-line parameters is proved
  in `MainTheorem.lean`.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2511_13298

open EuclideanGeometry Matrix

local notation "P2" => EuclideanSpace ℝ (Fin 2)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

/-! ### Synthetic Proof 2 -/

section SyntheticProof2

private lemma baryToProj_dbc_eq_bcd {A B C D : P2}
    (h1 : AffineIndependent ℝ ![D, B, C]) (h2 : AffineIndependent ℝ ![B, C, D]) :
    baryToProj h1 A = ![baryToProj h2 A 2, baryToProj h2 A 0, baryToProj h2 A 1] := by
  have hsum2 : baryToProj h2 A 0 + baryToProj h2 A 1 + baryToProj h2 A 2 = 1 := by
    simpa only [Fin.sum_univ_three, add_assoc] using sum_baryToProj h2 A
  have hsum1 : baryToProj h2 A 2 + baryToProj h2 A 0 + baryToProj h2 A 1 = 1 := by
    linear_combination hsum2
  have hpt : baryPoint D B C (baryToProj h2 A 2) (baryToProj h2 A 0) (baryToProj h2 A 1) = A := by
    rw [baryPoint_eq_linear_combination _ _ _ (hsum1 ▸ one_ne_zero), hsum1, inv_one,
      one_mul, one_mul, one_mul]
    have hself :
        baryPoint B C D (baryToProj h2 A 0) (baryToProj h2 A 1) (baryToProj h2 A 2) = A := by
      simpa only [baryToProj_apply] using baryPoint_orthBaryCoord_eq_self h2 A
    nth_rw 4 [← hself]
    rw [baryPoint_eq_linear_combination _ _ _ (hsum2 ▸ one_ne_zero), hsum2, inv_one,
      one_mul, one_mul, one_mul]; module
  nth_rw 1 [← hpt]
  rw [baryToProj_baryPoint h1 (hsum1 ▸ one_ne_zero), baryWeights_def, hsum1, inv_one]
  ext i; fin_cases i <;> simp

private lemma isogonalAsymptoteDir_dbc_eq_bcd {A B C D : P2}
    (h1 : AffineIndependent ℝ ![D, B, C]) (h2 : AffineIndependent ℝ ![B, C, D]) :
    isogonalAsymptoteDir h1 A = isogonalAsymptoteDir h2 A := by
  rw [isogonalAsymptoteDir_def, isogonalAsymptoteDir_def, baryToProj_dbc_eq_bcd h1 h2]
  simp only [projIsogonal_zero, projIsogonal_one, projIsogonal_two, Matrix.cons_val,
    vsub_eq_sub, norm_sub_rev D B, norm_sub_rev C D]; module

private lemma unit_ne_zero₂ {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 := norm_ne_zero_iff.mp (hz ▸ one_ne_zero)

private lemma unit_star_inv₂ {z : ℂ} (hz : ‖z‖ = 1) : star z = z⁻¹ :=
  mul_left_cancel₀ (unit_ne_zero₂ hz) <|
    (by simpa [Complex.normSq_eq_norm_sq, hz] using Complex.mul_conj z : z * star z = 1).trans
      (mul_inv_cancel₀ (unit_ne_zero₂ hz)).symm

private lemma simNormalize_eucToComplex_ne₂ {O P Q : P2} {R : ℝ} (hR : 0 < R) (hPQ : P ≠ Q) :
    eucToComplex (simNormalize O R P) ≠ eucToComplex (simNormalize O R Q) :=
  fun h0 ↦ hPQ (simNormalize_injective O hR.ne' (eucToComplex_injective h0))

private lemma exists_unitCircle_coords_of_isCyclicQuad₂ {A B C D O : P2} {R : ℝ}
    (h : IsCyclicQuad A B C D O R) :
    ∃ a b c d : ℂ,
      simNormalize O R A = complexToEuc a ∧ simNormalize O R B = complexToEuc b ∧
      simNormalize O R C = complexToEuc c ∧ simNormalize O R D = complexToEuc d ∧
      ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ‖c‖ = 1 ∧ ‖d‖ = 1 ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  rcases isCyclicQuad_iff.mp h with ⟨hR, hA, hB, hC, hD, hAB, hAC, hAD, hBC, hBD, hCD⟩
  refine ⟨eucToComplex (simNormalize O R A), eucToComplex (simNormalize O R B),
    eucToComplex (simNormalize O R C), eucToComplex (simNormalize O R D),
    (complexToEuc_eucToComplex _).symm, (complexToEuc_eucToComplex _).symm,
    (complexToEuc_eucToComplex _).symm, (complexToEuc_eucToComplex _).symm,
    by rw [norm_eucToComplex, norm_simNormalize_eq_one O hR hA],
    by rw [norm_eucToComplex, norm_simNormalize_eq_one O hR hB],
    by rw [norm_eucToComplex, norm_simNormalize_eq_one O hR hC],
    by rw [norm_eucToComplex, norm_simNormalize_eq_one O hR hD],
    simNormalize_eucToComplex_ne₂ hR hAB, simNormalize_eucToComplex_ne₂ hR hAC,
    simNormalize_eucToComplex_ne₂ hR hAD, simNormalize_eucToComplex_ne₂ hR hBC,
    simNormalize_eucToComplex_ne₂ hR hBD, simNormalize_eucToComplex_ne₂ hR hCD⟩

private lemma exists_real_smul_of_mul_star_eq₂ {u w : P2} (hu : u ≠ 0)
    (hrel : eucToComplex w * star (eucToComplex u) = star (eucToComplex w) * eucToComplex u) :
    ∃ r : ℝ, w = r • u := by
  let z := eucToComplex w * star (eucToComplex u)
  have hz_self : star z = z := by simp only [z, star_mul, star_star]; linear_combination -hrel
  have hz_re : ((z.re : ℝ) : ℂ) = z := by
    have hadd := Complex.add_conj z; push_cast at hadd
    change z + star z = 2 * ((z.re : ℝ) : ℂ) at hadd
    rw [hz_self] at hadd; linear_combination -hadd / 2
  have hu2 : ((‖u‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  refine ⟨z.re / ‖u‖ ^ 2, eucToComplex_injective ?_⟩
  rw [eucToComplex_smul, Complex.ofReal_div, hz_re]
  have hu_mul : star (eucToComplex u) * eucToComplex u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm]; change eucToComplex u * starRingEnd ℂ (eucToComplex u) = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_eucToComplex]
  apply mul_right_cancel₀ hu2
  calc eucToComplex w * ((‖u‖ ^ 2 : ℝ) : ℂ)
      = eucToComplex w * (star (eucToComplex u) * eucToComplex u) := by rw [hu_mul]
    _ = z * eucToComplex u := by dsimp [z]; ring
    _ = z / ((‖u‖ ^ 2 : ℝ) : ℂ) * eucToComplex u * ((‖u‖ ^ 2 : ℝ) : ℂ) := by field_simp [hu2]

private lemma baryPoint_baryToProj_eq_self₂ {X Y Z : P2}
    (h : AffineIndependent ℝ ![X, Y, Z]) (P : P2) :
    baryPoint X Y Z (baryToProj h P 0) (baryToProj h P 1) (baryToProj h P 2) = P := by
  simpa only [baryToProj_apply] using baryPoint_orthBaryCoord_eq_self h P

private lemma sum_baryToProj_three₂ {X Y Z : P2}
    (h : AffineIndependent ℝ ![X, Y, Z]) (P : P2) :
    baryToProj h P 0 + baryToProj h P 1 + baryToProj h P 2 = 1 := by
  simpa only [Fin.sum_univ_three] using sum_baryToProj h P

private lemma baryToProj_proof_irrel₂ {X Y Z : P2}
    (h₁ h₂ : AffineIndependent ℝ ![X, Y, Z]) (P : P2) :
    baryToProj h₁ P = baryToProj h₂ P := by
  have hP := (baryPoint_baryToProj_eq_self₂ h₁ P).symm
  have hsum := sum_baryToProj_three₂ h₁ P
  have hb := baryToProj_baryPoint h₂ (hsum ▸ one_ne_zero)
  rw [← hP] at hb

private lemma isogonalAsymptoteDir_proof_irrel₂ {X Y Z : P2}
    (h₁ h₂ : AffineIndependent ℝ ![X, Y, Z]) (P : P2) :
    isogonalAsymptoteDir h₁ P = isogonalAsymptoteDir h₂ P := by
  simp only [isogonalAsymptoteDir_def, baryToProj_proof_irrel₂ h₁ h₂ P]

private lemma isogonalAsymptoteDir_ne_zero_of_isCyclicQuad₂ {A B C D O : P2} {R : ℝ}
    (h : IsCyclicQuad A B C D O R) :
    isogonalAsymptoteDir h.affineIndependent_ABC D ≠ 0 := by
  intro h0
  obtain ⟨a, b, c, d, hAn, hBn, hCn, hDn, ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd⟩ :=
    exists_unitCircle_coords_of_isCyclicQuad₂ h
  obtain ⟨_, hdirC, _⟩ :=
    isogonalAsymptoteDir_unitCircle ha hb hc hd hab hac hbc had.symm hbd.symm hcd.symm
  have h1 := congrArg (fun X ↦ eucToComplex (R⁻¹ ^ 3 • X)) h0
  rw [smul_isogonalAsymptoteDir_eq_simNormalize h, hDn, smul_zero, eucToComplex_zero] at h1
  simp only [hAn, hBn, hCn] at h1
  rw [isogonalAsymptoteDir_proof_irrel₂ _
    (affineIndependent_complexToEuc_of_unit_circle ha hb hc hab hac hbc), hdirC] at h1
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr had.symm))
    (sub_ne_zero.mpr hbd.symm)) (sub_ne_zero.mpr hcd.symm))
    (pow_ne_zero 2 (unit_ne_zero₂ hd)) h1

/-- **Synthetic Proof 2**: when line $k$ meets $\Omega$ at distinct points
$K_1, K_2$ (with $K_1 \notin \{A, B, C, A'\}$ and $K_2 \notin \{B, C, D'\}$) and $L_1, L_2$ are
their reflections across the perpendicular bisector of $BC$, the inscribed quadrilateral
$K_1 K_2 L_1 L_2$ has parallel bases $K_1 L_1 \parallel K_2 L_2 \parallel BC$, $D K_2$ and
$A L_1$ are parallel, and the isogonal directions of $D K_2$ in $\triangle BCD$ and $A L_1$ in
$\triangle ABC$ coincide. -/
theorem synthetic2_trapezoid_asymptotes {A B C D O P_D K₁ K₂ : P2} {R : ℝ}
    (h : IsCyclicQuad A B C D O R)
    (hK1_circ : dist K₁ O = R) (hK2_circ : dist K₂ O = R) (hK12 : K₁ ≠ K₂)
    (hK1_k : K₁ ∈ lineThroughDir P_D (A - reflectPerpBisector B C D))
    (hK2_k : K₂ ∈ lineThroughDir P_D (A - reflectPerpBisector B C D))
    (hK1_ne_A' : K₁ ≠ reflectPerpBisector B C A)
    (hK1_ABC : K₁ ≠ A ∧ K₁ ≠ B ∧ K₁ ≠ C)
    (hK2_BCD' : K₂ ≠ B ∧ K₂ ≠ C ∧ K₂ ≠ reflectPerpBisector B C D) :
    let L₁ := reflectPerpBisector B C K₁
    let L₂ := reflectPerpBisector B C K₂
    dist L₁ O = R ∧ dist L₂ O = R ∧ L₁ ≠ L₂ ∧
    (∃ r₁ : ℝ, K₁ - L₁ = r₁ • (B - C)) ∧
    (∃ r₂ : ℝ, K₂ - L₂ = r₂ • (B - C)) ∧
    (∃ t : ℝ, D - K₂ = t • (A - L₁)) ∧
    (∃ s : ℝ, s ≠ 0 ∧
      isogonalAsymptoteDir h.affineIndependent_BCD L₂ =
        s • isogonalAsymptoteDir h.affineIndependent_ABC K₁) := by
  intro L₁ L₂
  obtain ⟨a, b, c, d, hAn, hBn, hCn, hDn, ha, hb, hc, hd, hab, hac, _, hbc, hbd, hcd⟩ :=
    exists_unitCircle_coords_of_isCyclicQuad₂ h
  rcases isCyclicQuad_iff.mp h with ⟨hR, hA, hB, hC, hD, hAB, hAC, _, hBC, hBD, hCD⟩
  have hO : dist B O = dist C O := hB.trans hC.symm
  have hL1_circ : dist L₁ O = R := (dist_reflectPerpBisector_center hO K₁).trans hK1_circ
  have hL2_circ : dist L₂ O = R := (dist_reflectPerpBisector_center hO K₂).trans hK2_circ
  have hL12 : L₁ ≠ L₂ := fun heq ↦ hK12 (by
    have h1 := congrArg (reflectPerpBisector B C) heq
    simpa only [L₁, L₂, reflectPerpBisector_involutive] using h1)
  have hbase (X : P2) : ∃ r : ℝ, X - reflectPerpBisector B C X = r • (B - C) :=
    ⟨(2 * ⟪X - midpoint ℝ B C, B - C⟫_ℝ) / ‖B - C‖ ^ 2, by rw [reflectPerpBisector_def]; module⟩
  let k₁ := eucToComplex (simNormalize O R K₁); let k₂ := eucToComplex (simNormalize O R K₂)
  have hK1n : simNormalize O R K₁ = complexToEuc k₁ := (complexToEuc_eucToComplex _).symm
  have hK2n : simNormalize O R K₂ = complexToEuc k₂ := (complexToEuc_eucToComplex _).symm
  have hk1 : ‖k₁‖ = 1 := by rw [norm_eucToComplex, norm_simNormalize_eq_one O hR hK1_circ]
  have hk2 : ‖k₂‖ = 1 := by rw [norm_eucToComplex, norm_simNormalize_eq_one O hR hK2_circ]
  have ha0 := unit_ne_zero₂ ha; have hb0 := unit_ne_zero₂ hb
  have hc0 := unit_ne_zero₂ hc; have hd0 := unit_ne_zero₂ hd
  have hk1_0 := unit_ne_zero₂ hk1; have hk2_0 := unit_ne_zero₂ hk2
  have hk12_c : k₁ ≠ k₂ := fun heq ↦
    hK12 (simNormalize_injective O hR.ne' (eucToComplex_injective heq))
  have hsa := unit_star_inv₂ ha; have hsb := unit_star_inv₂ hb
  have hsc := unit_star_inv₂ hc; have hsd := unit_star_inv₂ hd
  have hsk1 := unit_star_inv₂ hk1; have hsk2 := unit_star_inv₂ hk2
  obtain ⟨t₁, ht₁⟩ := mem_lineThroughDir_iff.mp hK1_k
  obtain ⟨t₂, ht₂⟩ := mem_lineThroughDir_iff.mp hK2_k
  have hk12_rel : k₁ - k₂ = ((t₁ - t₂ : ℝ) : ℂ) * (a - b * c * star d) := by
    have hpar : simNormalize O R K₁ - simNormalize O R K₂ =
        (t₁ - t₂) • (simNormalize O R A - simNormalize O R (reflectPerpBisector B C D)) := by
      rw [simNormalize_sub, simNormalize_sub, ht₁, ht₂]; module
    have h1 := congrArg eucToComplex hpar
    rwa [eucToComplex_sub, eucToComplex_smul, eucToComplex_sub,
      simNormalize_reflectPerpBisector O hR.ne', hAn, hBn, hCn, hDn, hK1n, hK2n,
      eucToComplex_complexToEuc, eucToComplex_complexToEuc, eucToComplex_complexToEuc,
      reflectPerpBisector_unitCircle hb hc hbc] at h1
  have hAD'_c_ne : a - b * c * star d ≠ 0 := fun h0 ↦
    sub_ne_zero.mpr hk12_c (by rw [hk12_rel, h0, mul_zero])
  have hk1k2 : k₁ * k₂ = a * b * c / d := by
    have hmul : (k₁ - k₂) * star (a - b * c * star d) = star (k₁ - k₂) * (a - b * c * star d) := by
      rw [hk12_rel]; simp only [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
    simp only [star_sub, star_mul, star_inv₀, inv_inv,
      hsa, hsb, hsc, hsd, hsk1, hsk2] at hmul
    have hdiff_ne : a * d - b * c ≠ 0 := fun h0 ↦ hAD'_c_ne (by
      rw [hsd]; field_simp [hd0]; linear_combination h0)
    have hcross : (k₁ - k₂) * (a * d - b * c) * (d * k₁ * k₂ - a * b * c) = 0 := by
      field_simp [ha0, hb0, hc0, hd0, hk1_0, hk2_0] at hmul
      linear_combination -hmul
    have hprod_eq : d * k₁ * k₂ = a * b * c := sub_eq_zero.mp
      ((mul_eq_zero.mp hcross).resolve_left (mul_ne_zero (sub_ne_zero.mpr hk12_c) hdiff_ne))
    field_simp [hd0]; linear_combination hprod_eq
  let l₁ := eucToComplex (simNormalize O R L₁); let l₂ := eucToComplex (simNormalize O R L₂)
  have hL1n : simNormalize O R L₁ = complexToEuc l₁ := (complexToEuc_eucToComplex _).symm
  have hL2n : simNormalize O R L₂ = complexToEuc l₂ := (complexToEuc_eucToComplex _).symm
  have hl_eq {X : P2} {x : ℂ} (hx0 : x ≠ 0) (hsx : star x = x⁻¹)
      (hXn : simNormalize O R X = complexToEuc x) :
      eucToComplex (simNormalize O R (reflectPerpBisector B C X)) = b * c / x := by
    rw [simNormalize_reflectPerpBisector O hR.ne', hBn, hCn, hXn,
      reflectPerpBisector_unitCircle hb hc hbc, hsx]; field_simp [hx0]
  have hl1_eq : l₁ = b * c / k₁ := hl_eq hk1_0 hsk1 hK1n
  have hl2_eq : l₂ = b * c / k₂ := hl_eq hk2_0 hsk2 hK2n
  have hl1 : ‖l₁‖ = 1 := by rw [norm_eucToComplex, norm_simNormalize_eq_one O hR hL1_circ]
  have hl2 : ‖l₂‖ = 1 := by rw [norm_eucToComplex, norm_simNormalize_eq_one O hR hL2_circ]
  have hl1_0 := unit_ne_zero₂ hl1; have hl2_0 := unit_ne_zero₂ hl2
  have hsl1 := unit_star_inv₂ hl1; have hsl2 := unit_star_inv₂ hl2
  have hAL1_ne : A - L₁ ≠ 0 := fun h0 ↦ hK1_ne_A' (by
    have h1 := congrArg (reflectPerpBisector B C) (sub_eq_zero.mp h0)
    simpa only [L₁, reflectPerpBisector_involutive] using h1.symm)
  have hAL1_n_ne : simNormalize O R A - simNormalize O R L₁ ≠ 0 := fun h0 ↦ hAL1_ne (by
    rw [simNormalize_sub] at h0; have h1 := congrArg (R • ·) h0
    rwa [smul_smul, mul_inv_cancel₀ hR.ne', one_smul, smul_zero] at h1)
  have hdk2_al1 : d * k₂ = a * l₁ := by
    rw [hl1_eq]; field_simp [hk1_0, hd0] at hk1k2 ⊢; linear_combination hk1k2
  have hDK2_AL1 : ∃ t : ℝ, D - K₂ = t • (A - L₁) := by
    have hrel : eucToComplex (simNormalize O R D - simNormalize O R K₂) *
        star (eucToComplex (simNormalize O R A - simNormalize O R L₁)) =
        star (eucToComplex (simNormalize O R D - simNormalize O R K₂)) *
          eucToComplex (simNormalize O R A - simNormalize O R L₁) := by
      rw [eucToComplex_sub, eucToComplex_sub, hDn, hK2n, hAn, hL1n,
        eucToComplex_complexToEuc, eucToComplex_complexToEuc,
        eucToComplex_complexToEuc, eucToComplex_complexToEuc,
        star_sub, star_sub, hsd, hsk2, hsa, hsl1]
      field_simp [ha0, hd0, hk2_0, hl1_0]
      linear_combination (d - k₂) * (l₁ - a) * (sub_eq_zero.mpr hdk2_al1)
    obtain ⟨t, ht⟩ := exists_real_smul_of_mul_star_eq₂ hAL1_n_ne hrel
    rw [simNormalize_sub, simNormalize_sub] at ht
    have h1 := congrArg (R • ·) ht
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul, smul_comm R t, smul_smul, smul_smul,
      mul_inv_cancel_right₀ hR.ne'] at h1
    exact ⟨t, h1⟩
  have hL2_ne {X : P2} {x : ℂ} (hXn : simNormalize O R X = complexToEuc x)
      (hK2X : K₂ ≠ reflectPerpBisector B C X) : l₂ ≠ x := fun h0 ↦ hK2X (by
    have h1 : L₂ = X := simNormalize_injective O hR.ne' (eucToComplex_injective (h0.trans (by
      rw [← eucToComplex_complexToEuc x, ← hXn])))
    have h2 := congrArg (reflectPerpBisector B C) h1
    dsimp [L₂] at h2; rwa [reflectPerpBisector_involutive] at h2)
  have hL2_b : l₂ ≠ b := hL2_ne hBn (by rw [reflectPerpBisector_left]; exact hK2_BCD'.2.1)
  have hL2_c : l₂ ≠ c := hL2_ne hCn (by rw [reflectPerpBisector_right]; exact hK2_BCD'.1)
  have hL2_d : l₂ ≠ d := hL2_ne hDn hK2_BCD'.2.2
  have hk1_ne {X : P2} {x : ℂ} (hXn : simNormalize O R X = complexToEuc x) (hKX : K₁ ≠ X) :
      k₁ ≠ x := by
    have h1 := simNormalize_eucToComplex_ne₂ (O := O) hR hKX
    rwa [hXn, eucToComplex_complexToEuc] at h1
  obtain ⟨_, hdir_K1, _⟩ := isogonalAsymptoteDir_unitCircle ha hb hc hk1 hab hac hbc
    (hk1_ne hAn hK1_ABC.1) (hk1_ne hBn hK1_ABC.2.1) (hk1_ne hCn hK1_ABC.2.2)
  obtain ⟨_, hdir_L2, _⟩ :=
    isogonalAsymptoteDir_unitCircle hb hc hd hl2 hbc hbd hcd hL2_b hL2_c hL2_d
  have hl2_rel : l₂ = d * k₁ / a := by
    rw [hl2_eq]; field_simp [hk1_0, hk2_0, ha0, hd0] at hk1k2 ⊢; linear_combination -hk1k2
  have hquad_K1 : IsCyclicQuad A B C K₁ O R :=
    isCyclicQuad_iff.mpr ⟨hR, hA, hB, hC, hK1_circ, hAB, hAC, hK1_ABC.1.symm, hBC,
      hK1_ABC.2.1.symm, hK1_ABC.2.2.symm⟩
  have hquad_L2 : IsCyclicQuad B C D L₂ O R :=
    isCyclicQuad_iff.mpr ⟨hR, hB, hC, hD, hL2_circ, hBC, hBD,
      fun heq ↦ hL2_b (by dsimp [l₂]; rw [← heq, hBn, eucToComplex_complexToEuc]),
      hCD, fun heq ↦ hL2_c (by dsimp [l₂]; rw [← heq, hCn, eucToComplex_complexToEuc]),
      fun heq ↦ hL2_d (by dsimp [l₂]; rw [← heq, hDn, eucToComplex_complexToEuc])⟩
  have hdir_K1_ne : isogonalAsymptoteDir h.affineIndependent_ABC K₁ ≠ 0 := by
    rw [isogonalAsymptoteDir_proof_irrel₂ _ hquad_K1.affineIndependent_ABC]
    exact isogonalAsymptoteDir_ne_zero_of_isCyclicQuad₂ hquad_K1
  have hdir_L2_ne : isogonalAsymptoteDir h.affineIndependent_BCD L₂ ≠ 0 := by
    rw [isogonalAsymptoteDir_proof_irrel₂ _ hquad_L2.affineIndependent_ABC]
    exact isogonalAsymptoteDir_ne_zero_of_isCyclicQuad₂ hquad_L2
  have hdir_K1_s_ne : R⁻¹ ^ 3 • isogonalAsymptoteDir h.affineIndependent_ABC K₁ ≠ 0 :=
    smul_ne_zero (pow_ne_zero 3 (inv_ne_zero hR.ne')) hdir_K1_ne
  have hrel_dirs :
      eucToComplex (R⁻¹ ^ 3 • isogonalAsymptoteDir h.affineIndependent_BCD L₂) *
        star (eucToComplex (R⁻¹ ^ 3 • isogonalAsymptoteDir h.affineIndependent_ABC K₁)) =
      star (eucToComplex (R⁻¹ ^ 3 • isogonalAsymptoteDir h.affineIndependent_BCD L₂)) *
        eucToComplex (R⁻¹ ^ 3 • isogonalAsymptoteDir h.affineIndependent_ABC K₁) := by
    rw [isogonalAsymptoteDir_proof_irrel₂ h.affineIndependent_BCD hquad_L2.affineIndependent_ABC,
      isogonalAsymptoteDir_proof_irrel₂ h.affineIndependent_ABC hquad_K1.affineIndependent_ABC,
      smul_isogonalAsymptoteDir_eq_simNormalize hquad_L2,
      smul_isogonalAsymptoteDir_eq_simNormalize hquad_K1, hK1n, hL2n]
    simp only [hAn, hBn, hCn, hDn]
    rw [isogonalAsymptoteDir_proof_irrel₂ _
          (affineIndependent_complexToEuc_of_unit_circle ha hb hc hab hac hbc),
        isogonalAsymptoteDir_proof_irrel₂ _
          (affineIndependent_complexToEuc_of_unit_circle hb hc hd hbc hbd hcd),
        hdir_K1, hdir_L2, hl2_rel]
    simp only [star_mul, star_div₀, star_neg, star_sub, star_pow, hsa, hsb, hsc, hsd, hsk1]
    field_simp [ha0, hb0, hc0, hd0, hk1_0]; ring
  obtain ⟨s, hs⟩ := exists_real_smul_of_mul_star_eq₂ hdir_K1_s_ne hrel_dirs
  have hs_eq : isogonalAsymptoteDir h.affineIndependent_BCD L₂ =
      s • isogonalAsymptoteDir h.affineIndependent_ABC K₁ := by
    have h1 := congrArg (R ^ 3 • ·) hs
    have hR3 : R ^ 3 * R⁻¹ ^ 3 = 1 := by field_simp [hR.ne']
    rw [smul_comm (R ^ 3) s, smul_smul, hR3, one_smul, smul_smul, smul_smul,
      mul_assoc, hR3, mul_one] at h1
    exact h1
  exact ⟨hL1_circ, hL2_circ, hL12, hbase K₁, hbase K₂, hDK2_AL1,
    ⟨s, fun hs0 ↦ hdir_L2_ne (by rw [hs_eq, hs0, zero_smul]), hs_eq⟩⟩

private lemma circumcircle_point_bary_ne_zero₂ {A B C D O : P2} {R : ℝ}
    (h : IsCyclicQuad A B C D O R) :
    ∀ i : Fin 3, baryToProj h.affineIndependent_ABC D i ≠ 0 := by
  intro i hi
  have hsum := sum_baryToProj_three₂ h.affineIndependent_ABC D
  have hD_lin : D = baryToProj h.affineIndependent_ABC D 0 • A +
      baryToProj h.affineIndependent_ABC D 1 • B +
      baryToProj h.affineIndependent_ABC D 2 • C := by
    nth_rw 1 [(baryPoint_baryToProj_eq_self₂ h.affineIndependent_ABC D).symm]
    rw [baryPoint_eq_linear_combination _ _ _ (hsum ▸ one_ne_zero), hsum, inv_one,
      one_mul, one_mul, one_mul]
  have hnot_col (X Y : P2) (t : ℝ) (hD_eq : D = (1 - t) • X + t • Y)
      (hXYD : AffineIndependent ℝ ![X, Y, D]) : False := by
    have hmem : D ∈ affineSpan ℝ ({X, Y} : Set P2) := by
      rw [hD_eq, ← AffineMap.lineMap_apply_module]
      exact AffineMap.lineMap_mem_affineSpan_pair t X Y
    have hnc := affineIndependent_iff_not_collinear_set.mp hXYD
    rw [show ({X, Y, D} : Set P2) = insert D ({X, Y} : Set P2) by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto] at hnc
    exact hnc ((collinear_insert_iff_of_mem_affineSpan hmem).mpr (collinear_pair ℝ X Y))
  fin_cases i
  · change baryToProj h.affineIndependent_ABC D 0 = 0 at hi
    refine hnot_col B C (baryToProj h.affineIndependent_ABC D 2) ?_ h.affineIndependent_BCD
    rw [hi, show baryToProj h.affineIndependent_ABC D 1 =
      1 - baryToProj h.affineIndependent_ABC D 2 by linarith] at hD_lin
    nth_rw 1 [hD_lin]; module
  · change baryToProj h.affineIndependent_ABC D 1 = 0 at hi
    refine hnot_col A C (baryToProj h.affineIndependent_ABC D 2) ?_ h.affineIndependent_ACD
    rw [hi, show baryToProj h.affineIndependent_ABC D 0 =
      1 - baryToProj h.affineIndependent_ABC D 2 by linarith] at hD_lin
    nth_rw 1 [hD_lin]; module
  · change baryToProj h.affineIndependent_ABC D 2 = 0 at hi
    refine hnot_col A B (baryToProj h.affineIndependent_ABC D 1) ?_ h.affineIndependent_ABD
    rw [hi, show baryToProj h.affineIndependent_ABC D 0 =
      1 - baryToProj h.affineIndependent_ABC D 1 by linarith] at hD_lin
    nth_rw 1 [hD_lin]; module

private lemma projIsogonal_sum_ne_zero_of_dist_ne₂ {X Y Z O W : P2} {R : ℝ}
    (hXYZ : AffineIndependent ℝ ![X, Y, Z])
    (hX : dist X O = R) (hY : dist Y O = R) (hZ : dist Z O = R) (hW : dist W O ≠ R) :
    (projIsogonal (‖Y -ᵥ Z‖ ^ 2) (‖Z -ᵥ X‖ ^ 2) (‖X -ᵥ Y‖ ^ 2) (baryToProj hXYZ W)) 0 +
    (projIsogonal (‖Y -ᵥ Z‖ ^ 2) (‖Z -ᵥ X‖ ^ 2) (‖X -ᵥ Y‖ ^ 2) (baryToProj hXYZ W)) 1 +
    (projIsogonal (‖Y -ᵥ Z‖ ^ 2) (‖Z -ᵥ X‖ ^ 2) (‖X -ᵥ Y‖ ^ 2) (baryToProj hXYZ W)) 2 ≠ 0 := by
  intro h0; apply hW
  have hsum := sum_baryToProj_three₂ hXYZ W
  rw [← baryPoint_baryToProj_eq_self₂ hXYZ W,
    ← circumcenter_of_dist_eq hX hY hZ hXYZ, ← circumradius_of_dist_eq hX hY hZ hXYZ]
  refine (dist_baryPoint_circumcenter_eq_circumradius_iff
    (Affine.Simplex.mk ![X, Y, Z] hXYZ) (hsum ▸ one_ne_zero)).mpr ?_
  simp only [projIsogonal_zero, projIsogonal_one, projIsogonal_two, Matrix.cons_val,
    dist_eq_norm_vsub P2] at h0 ⊢
  linear_combination h0

private lemma projIsogonal_sum_eq_zero_of_dist_eq₂ {X Y Z O W : P2} {R : ℝ}
    (hXYZ : AffineIndependent ℝ ![X, Y, Z])
    (hX : dist X O = R) (hY : dist Y O = R) (hZ : dist Z O = R) (hW : dist W O = R) :
    (projIsogonal (‖Y -ᵥ Z‖ ^ 2) (‖Z -ᵥ X‖ ^ 2) (‖X -ᵥ Y‖ ^ 2) (baryToProj hXYZ W)) 0 +
    (projIsogonal (‖Y -ᵥ Z‖ ^ 2) (‖Z -ᵥ X‖ ^ 2) (‖X -ᵥ Y‖ ^ 2) (baryToProj hXYZ W)) 1 +
    (projIsogonal (‖Y -ᵥ Z‖ ^ 2) (‖Z -ᵥ X‖ ^ 2) (‖X -ᵥ Y‖ ^ 2) (baryToProj hXYZ W)) 2 = 0 := by
  have hsum := sum_baryToProj_three₂ hXYZ W
  have hcircW : dist (baryPoint X Y Z (baryToProj hXYZ W 0) (baryToProj hXYZ W 1)
      (baryToProj hXYZ W 2)) (Affine.Simplex.mk ![X, Y, Z] hXYZ).circumcenter =
      (Affine.Simplex.mk ![X, Y, Z] hXYZ).circumradius := by
    rw [baryPoint_baryToProj_eq_self₂, circumcenter_of_dist_eq hX hY hZ hXYZ,
      circumradius_of_dist_eq hX hY hZ hXYZ]; exact hW
  have h0 := (dist_baryPoint_circumcenter_eq_circumradius_iff
    (Affine.Simplex.mk ![X, Y, Z] hXYZ) (hsum ▸ one_ne_zero)).mp hcircW
  simp only [projIsogonal_zero, projIsogonal_one, projIsogonal_two, Matrix.cons_val,
    dist_eq_norm_vsub P2] at h0 ⊢
  linear_combination h0

private lemma baryLine_through_point_dir₂ {A B C X D : P2}
    (hABC : AffineIndependent ℝ ![A, B, C])
    (hD_ne : isogonalAsymptoteDir hABC D ≠ 0)
    (hD_sum : (projIsogonal (‖B -ᵥ C‖ ^ 2) (‖C -ᵥ A‖ ^ 2) (‖A -ᵥ B‖ ^ 2) (baryToProj hABC D)) 0 +
      (projIsogonal (‖B -ᵥ C‖ ^ 2) (‖C -ᵥ A‖ ^ 2) (‖A -ᵥ B‖ ^ 2) (baryToProj hABC D)) 1 +
      (projIsogonal (‖B -ᵥ C‖ ^ 2) (‖C -ᵥ A‖ ^ 2) (‖A -ᵥ B‖ ^ 2) (baryToProj hABC D)) 2 = 0) :
    let d := projIsogonal (‖B -ᵥ C‖ ^ 2) (‖C -ᵥ A‖ ^ 2) (‖A -ᵥ B‖ ^ 2) (baryToProj hABC D)
    let x := baryToProj hABC X
    let u := x 1 * d 2 - x 2 * d 1
    let v := x 2 * d 0 - x 0 * d 2
    let w := x 0 * d 1 - x 1 * d 0
    ![u, v, w] ≠ (0 : Fin 3 → ℝ) ∧
    (∀ Y : P2, Y ∈ lineThroughDir X (isogonalAsymptoteDir hABC D) → Y ∈ baryLine hABC u v w) ∧
    u * d 0 + v * d 1 + w * d 2 = 0 := by
  intro d x u v w
  have hx_sum := sum_baryToProj_three₂ hABC X
  have hne : ![u, v, w] ≠ (0 : Fin 3 → ℝ) := by
    intro h0; apply hD_ne
    have hu0 : x 1 * d 2 - x 2 * d 1 = 0 := congrFun h0 0
    have hv0 : x 2 * d 0 - x 0 * d 2 = 0 := congrFun h0 1
    have hw0 : x 0 * d 1 - x 1 * d 0 = 0 := congrFun h0 2
    have hcomp (i : Fin 3) (hrel : d i * (x 0 + x 1 + x 2) = x i * (d 0 + d 1 + d 2)) :
        d i = 0 := by rwa [hx_sum, hD_sum, mul_one, mul_zero] at hrel
    have hd_zero : d = 0 := by
      ext i; fin_cases i
      · exact hcomp 0 (by linear_combination hv0 - hw0)
      · exact hcomp 1 (by linear_combination hw0 - hu0)
      · exact hcomp 2 (by linear_combination hu0 - hv0)
    rw [isogonalAsymptoteDir_def]; change d 0 • A + d 1 • B + d 2 • C = 0
    rw [congrFun hd_zero 0, congrFun hd_zero 1, congrFun hd_zero 2]; simp
  have htop : affineSpan ℝ (Set.range ![A, B, C]) = ⊤ :=
    (hABC.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by simp)
  have hX_rec : X = x 0 • A + x 1 • B + x 2 • C := by
    nth_rw 1 [(baryPoint_baryToProj_eq_self₂ hABC X).symm]
    rw [baryPoint_eq_linear_combination _ _ _ (hx_sum ▸ one_ne_zero), hx_sum, inv_one,
      one_mul, one_mul, one_mul]
  refine ⟨hne, ?_, by dsimp [u, v, w]; ring⟩
  intro Y hY
  obtain ⟨t, rfl⟩ := mem_lineThroughDir_iff.mp hY
  refine (mem_baryLine_iff hABC u v w _).mpr ⟨htop ▸ AffineSubspace.mem_top ℝ _ _, ?_⟩
  have hY_bary : baryToProj hABC (X + t • isogonalAsymptoteDir hABC D) =
      ![x 0 + t * d 0, x 1 + t * d 1, x 2 + t * d 2] := by
    have hsumY : (x 0 + t * d 0) + (x 1 + t * d 1) + (x 2 + t * d 2) = 1 := by
      linear_combination hx_sum + t * hD_sum
    have hpt : baryPoint A B C (x 0 + t * d 0) (x 1 + t * d 1) (x 2 + t * d 2) =
        X + t • isogonalAsymptoteDir hABC D := by
      rw [baryPoint_eq_linear_combination _ _ _ (hsumY ▸ one_ne_zero), hsumY, inv_one,
        one_mul, one_mul, one_mul, hX_rec, isogonalAsymptoteDir_def]
      change _ = (x 0 • A + x 1 • B + x 2 • C) + t • (d 0 • A + d 1 • B + d 2 • C); module
    rw [← hpt, baryToProj_baryPoint hABC (hsumY ▸ one_ne_zero), baryWeights_def, hsumY, inv_one]
    ext i; fin_cases i <;> simp
  have hproj (i : Fin 3) : spanBaryCoord hABC i
      ⟨X + t • isogonalAsymptoteDir hABC D, htop ▸ AffineSubspace.mem_top ℝ _ _⟩ =
      baryToProj hABC (X + t • isogonalAsymptoteDir hABC D) i := by
    rw [baryToProj_apply,
      orthBaryCoord_of_mem_affineSpan hABC (htop ▸ AffineSubspace.mem_top ℝ _ _) i]
  simp only [hproj, hY_bary, Matrix.cons_val]; dsimp [u, v, w]; ring

private lemma isOnConic_cart_bary_iff₂ {A B C X : P2}
    (hABC : AffineIndependent ℝ ![A, B, C]) (α β γ : ℝ) :
    IsAffineOnConic (cartesianCircumconicMatrix A B C α β γ) X ↔
      α * baryToProj hABC X 1 * baryToProj hABC X 2 +
        β * baryToProj hABC X 2 * baryToProj hABC X 0 +
        γ * baryToProj hABC X 0 * baryToProj hABC X 1 = 0 := by
  rw [isAffineOnConic_iff, isOnConic_cartesianCircumconicMatrix_iff hABC,
    isOnConic_circumconicMatrix_iff]

private lemma isOnConic_asymp_cartesianCircumconicMatrix_iff {A B C : P2}
    (hABC : AffineIndependent ℝ ![A, B, C]) (α β γ : ℝ) {v : Fin 3 → ℝ}
    (hv_sum : v 0 + v 1 + v 2 = 0) :
    let w := v 0 • A + v 1 • B + v 2 • C
    IsOnConic (cartesianCircumconicMatrix A B C α β γ) ![w 0, w 1, 0] ↔
      α * (v 1 * v 2) + β * (v 2 * v 0) + γ * (v 0 * v 1) = 0 := by
  intro w
  let S := baryToAffineMatrix A B C
  have hS_mul : S.mulVec v = ![w 0, w 1, 0] := by
    ext i; fin_cases i
    · simp [S, w, baryToAffineMatrix_def, affineToProj_def, mulVec, dotProduct, Fin.sum_univ_three]
      ring
    · simp [S, w, baryToAffineMatrix_def, affineToProj_def, mulVec, dotProduct, Fin.sum_univ_three]
      ring
    · simpa [S, baryToAffineMatrix_def, affineToProj_def, mulVec, dotProduct, Fin.sum_univ_three]
        using hv_sum
  have hinv : S⁻¹ * S = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (baryToAffineMatrix_det_ne_zero hABC))
  have hconj : Sᵀ * ((S⁻¹)ᵀ * circumconicMatrix α β γ * S⁻¹) * S = circumconicMatrix α β γ := by
    calc Sᵀ * ((S⁻¹)ᵀ * circumconicMatrix α β γ * S⁻¹) * S
        = (S⁻¹ * S)ᵀ * circumconicMatrix α β γ * (S⁻¹ * S) := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = circumconicMatrix α β γ := by
          rw [hinv, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  rw [← hS_mul, ← cartesianCircumconicMatrix_eq_of_bary_conj hABC hconj,
    isOnConic_mulVec, hconj, isOnConic_circumconicMatrix_iff]
  simp only [mul_assoc]

private lemma prop_triple_of_cross_ne₂ {α₁ β₁ γ₁ α₂ β₂ γ₂ kα kβ kγ : ℝ}
    (hkα : kα ≠ 0) (h1_ne : α₁ ≠ 0 ∨ β₁ ≠ 0 ∨ γ₁ ≠ 0)
    (h1_ab : α₁ * kβ = β₁ * kα) (h1_ac : α₁ * kγ = γ₁ * kα)
    (h2_ab : α₂ * kβ = β₂ * kα) (h2_ac : α₂ * kγ = γ₂ * kα) :
    ∃ c : ℝ, α₂ = c * α₁ ∧ β₂ = c * β₁ ∧ γ₂ = c * γ₁ := by
  have hα₁ : α₁ ≠ 0 := by
    intro h0; rcases h1_ne with h | h | h
    · exact h h0
    · exact mul_ne_zero h hkα (by rw [← h1_ab, h0, zero_mul])
    · exact mul_ne_zero h hkα (by rw [← h1_ac, h0, zero_mul])
  refine ⟨α₂ / α₁, by field_simp [hα₁], mul_right_cancel₀ hkα ?_, mul_right_cancel₀ hkα ?_⟩
  · calc β₂ * kα = α₂ * kβ := h2_ab.symm
      _ = (α₂ / α₁) * (α₁ * kβ) := by field_simp [hα₁]
      _ = (α₂ / α₁) * (β₁ * kα) := by rw [h1_ab]
      _ = α₂ / α₁ * β₁ * kα := by ring
  · calc γ₂ * kα = α₂ * kγ := h2_ac.symm
      _ = (α₂ / α₁) * (α₁ * kγ) := by field_simp [hα₁]
      _ = (α₂ / α₁) * (γ₁ * kα) := by rw [h1_ac]
      _ = α₂ / α₁ * γ₁ * kα := by ring

private lemma circumconic_eq_of_point_and_infty {A B C D : P2}
    (hABC : AffineIndependent ℝ ![A, B, C])
    (hD : ∀ i : Fin 3, baryToProj hABC D i ≠ 0)
    {v : Fin 3 → ℝ} (hv : ∀ i : Fin 3, v i ≠ 0) (hv_sum : v 0 + v 1 + v 2 = 0)
    {α₁ β₁ γ₁ α₂ β₂ γ₂ : ℝ}
    (h1_ne : α₁ ≠ 0 ∨ β₁ ≠ 0 ∨ γ₁ ≠ 0)
    (h1D : α₁ * (baryToProj hABC D 1 * baryToProj hABC D 2) +
      β₁ * (baryToProj hABC D 2 * baryToProj hABC D 0) +
      γ₁ * (baryToProj hABC D 0 * baryToProj hABC D 1) = 0)
    (h1V : α₁ * (v 1 * v 2) + β₁ * (v 2 * v 0) + γ₁ * (v 0 * v 1) = 0)
    (h2D : α₂ * (baryToProj hABC D 1 * baryToProj hABC D 2) +
      β₂ * (baryToProj hABC D 2 * baryToProj hABC D 0) +
      γ₂ * (baryToProj hABC D 0 * baryToProj hABC D 1) = 0)
    (h2V : α₂ * (v 1 * v 2) + β₂ * (v 2 * v 0) + γ₂ * (v 0 * v 1) = 0) :
    ∃ c : ℝ, α₂ = c * α₁ ∧ β₂ = c * β₁ ∧ γ₂ = c * γ₁ := by
  set d := baryToProj hABC D
  let u₀ := d 1 * d 2; let v₀ := d 2 * d 0; let w₀ := d 0 * d 1
  let u₁ := v 1 * v 2; let v₁ := v 2 * v 0; let w₁ := v 0 * v 1
  have hnonprop : u₀ * v₁ - v₀ * u₁ ≠ 0 ∨ v₀ * w₁ - w₀ * v₁ ≠ 0 ∨ w₀ * u₁ - u₀ * w₁ ≠ 0 := by
    by_contra hprop; push Not at hprop
    obtain ⟨huv, _, hwu⟩ := hprop
    have hr01 : v 0 * d 1 = d 0 * v 1 := sub_eq_zero.mp ((mul_eq_zero.mp (by
      dsimp [u₀, v₀, u₁, v₁] at huv; linear_combination huv :
        (v 0 * d 1 - d 0 * v 1) * (d 2 * v 2) = 0)).resolve_right (mul_ne_zero (hD 2) (hv 2)))
    have hr02 : v 0 * d 2 = d 0 * v 2 := sub_eq_zero.mp ((mul_eq_zero.mp (by
      dsimp [u₀, w₀, u₁, w₁] at hwu; linear_combination -hwu :
        (v 0 * d 2 - d 0 * v 2) * (d 1 * v 1) = 0)).resolve_right (mul_ne_zero (hD 1) (hv 1)))
    have hsum_d := sum_baryToProj_three₂ hABC D
    have h0_eq : v 0 * (d 0 + d 1 + d 2) = d 0 * (v 0 + v 1 + v 2) := by
      linear_combination hr01 + hr02
    rw [hsum_d, hv_sum, mul_one, mul_zero] at h0_eq
    exact hv 0 h0_eq
  let kα := v₀ * w₁ - w₀ * v₁; let kβ := w₀ * u₁ - u₀ * w₁; let kγ := u₀ * v₁ - v₀ * u₁
  have hprop_k (α β γ : ℝ) (eqD : α * (d 1 * d 2) + β * (d 2 * d 0) + γ * (d 0 * d 1) = 0)
      (eqV : α * (v 1 * v 2) + β * (v 2 * v 0) + γ * (v 0 * v 1) = 0) :
      α * kβ = β * kα ∧ α * kγ = γ * kα ∧ β * kγ = γ * kβ :=
    ⟨by dsimp only [kα, kβ, u₀, v₀, w₀, u₁, v₁, w₁]
        linear_combination -v 0 * v 1 * eqD + d 0 * d 1 * eqV,
     by dsimp only [kα, kγ, u₀, v₀, w₀, u₁, v₁, w₁]
        linear_combination v 2 * v 0 * eqD - d 2 * d 0 * eqV,
     by dsimp only [kβ, kγ, u₀, v₀, w₀, u₁, v₁, w₁]
        linear_combination -v 1 * v 2 * eqD + d 1 * d 2 * eqV⟩
  obtain ⟨h1_ab, h1_ac, h1_bc⟩ := hprop_k α₁ β₁ γ₁ h1D h1V
  obtain ⟨h2_ab, h2_ac, h2_bc⟩ := hprop_k α₂ β₂ γ₂ h2D h2V
  rcases hnonprop with hkγ | hkα | hkβ
  · obtain ⟨c, hcγ, hcα, hcβ⟩ := prop_triple_of_cross_ne₂ hkγ
      (h1_ne.elim (Or.inr ∘ Or.inl) fun h23 ↦ h23.elim (Or.inr ∘ Or.inr) Or.inl)
      h1_ac.symm h1_bc.symm h2_ac.symm h2_bc.symm
    exact ⟨c, hcα, hcβ, hcγ⟩
  · exact prop_triple_of_cross_ne₂ hkα h1_ne h1_ab h1_ac h2_ab h2_ac
  · obtain ⟨c, hcβ, hcα, hcγ⟩ := prop_triple_of_cross_ne₂ hkβ
      (h1_ne.elim (Or.inr ∘ Or.inl) fun h23 ↦ h23.elim Or.inl (Or.inr ∘ Or.inr))
      h1_ab.symm h1_bc h2_ab.symm h2_bc
    exact ⟨c, hcα, hcβ, hcγ⟩

/-- **Synthetic Proof 2**: in the hyperbolic case where line $k$ meets $\Omega$
at two distinct points $K_1, K_2$, the isogonal conjugate of $k$ in $\triangle ABC$ and the
isogonal conjugate of $\ell$ in $\triangle BCD$ share $A, B, C, D$ and the common point at infinity
(from `synthetic2_trapezoid_asymptotes`), hence coincide as conics and pass through $Q_A$ and
$Q_D$. -/
theorem synthetic2_conic_of_trapezoid {A B C D O P_A P_D K₁ K₂ : P2} {R : ℝ}
    (h : IsCyclicQuad A B C D O R)
    (hK1_circ : dist K₁ O = R) (hK2_circ : dist K₂ O = R) (hK12 : K₁ ≠ K₂)
    (hK1_k : K₁ ∈ lineThroughDir P_D (A - reflectPerpBisector B C D))
    (hK2_k : K₂ ∈ lineThroughDir P_D (A - reflectPerpBisector B C D))
    (hkl_refl : ∀ X : P2,
      reflectPerpBisector B C X ∈ lineThroughDir P_A (D - reflectPerpBisector B C A) ↔
        X ∈ lineThroughDir P_D (A - reflectPerpBisector B C D))
    (hK1_ne_A' : K₁ ≠ reflectPerpBisector B C A)
    (hK1_ABC : K₁ ≠ A ∧ K₁ ≠ B ∧ K₁ ≠ C)
    (hK2_BCD' : K₂ ≠ B ∧ K₂ ≠ C ∧ K₂ ≠ reflectPerpBisector B C D)
    (hPD_circ : dist P_D O ≠ R) (hPA_circ : dist P_A O ≠ R)
    (hk_novert : ∀ i : Fin 3,
      let d := projIsogonal (‖B -ᵥ C‖ ^ 2) (‖C -ᵥ A‖ ^ 2) (‖A -ᵥ B‖ ^ 2)
        (baryToProj h.affineIndependent_ABC D)
      let x := baryToProj h.affineIndependent_ABC P_D
      ![x 1 * d 2 - x 2 * d 1, x 2 * d 0 - x 0 * d 2, x 0 * d 1 - x 1 * d 0] i ≠ 0)
    (hl_novert : ∀ i : Fin 3,
      let d := projIsogonal (‖C -ᵥ D‖ ^ 2) (‖D -ᵥ B‖ ^ 2) (‖B -ᵥ C‖ ^ 2)
        (baryToProj h.affineIndependent_BCD A)
      let x := baryToProj h.affineIndependent_BCD P_A
      ![x 1 * d 2 - x 2 * d 1, x 2 * d 0 - x 0 * d 2, x 0 * d 1 - x 1 * d 0] i ≠ 0) :
    let Q_D := isogonalConjugate h.affineIndependent_ABC P_D
    let Q_A := isogonalConjugate h.affineIndependent_BCD P_A
    ∃ M : M3, M.IsSymm ∧ M.det ≠ 0 ∧
      IsAffineOnConic M A ∧ IsAffineOnConic M B ∧ IsAffineOnConic M C ∧ IsAffineOnConic M D ∧
      IsAffineOnConic M Q_A ∧ IsAffineOnConic M Q_D := by
  intro Q_D Q_A
  have hABC := h.affineIndependent_ABC; have hBCD := h.affineIndependent_BCD
  have hD_bary := circumcircle_point_bary_ne_zero₂ h
  rcases isCyclicQuad_iff.mp h with ⟨hR, hA, hB, hC, hD, hAB, hAC, hAD, hBC, hBD, hCD⟩
  have hO : dist B O = dist C O := hB.trans hC.symm
  have hswap : IsCyclicQuad D B C A O R :=
    isCyclicQuad_iff.mpr ⟨hR, hD, hB, hC, hA, hBD.symm, hCD.symm, hAD.symm, hBC, hAB.symm, hAC.symm⟩
  have hA_bary_BCD : ∀ i : Fin 3, baryToProj hBCD A i ≠ 0 := by
    have hb := baryToProj_dbc_eq_bcd (A := A) hswap.affineIndependent_ABC hBCD
    intro i h0; fin_cases i
    · change baryToProj hBCD A 0 = 0 at h0
      exact circumcircle_point_bary_ne_zero₂ hswap 1 (by simp only [hb, Matrix.cons_val, h0])
    · change baryToProj hBCD A 1 = 0 at h0
      exact circumcircle_point_bary_ne_zero₂ hswap 2 (by simp only [hb, Matrix.cons_val, h0])
    · change baryToProj hBCD A 2 = 0 at h0
      exact circumcircle_point_bary_ne_zero₂ hswap 0 (by simp only [hb, Matrix.cons_val, h0])
  have hquad_K1 : IsCyclicQuad A B C K₁ O R :=
    isCyclicQuad_iff.mpr ⟨hR, hA, hB, hC, hK1_circ, hAB, hAC, hK1_ABC.1.symm, hBC,
      hK1_ABC.2.1.symm, hK1_ABC.2.2.symm⟩
  have hK1_bary : ∀ i : Fin 3, baryToProj hABC K₁ i ≠ 0 := by
    intro i h0
    have h0' : baryToProj hquad_K1.affineIndependent_ABC K₁ i = 0 := by
      rwa [baryToProj_proof_irrel₂ hquad_K1.affineIndependent_ABC hABC]
    exact circumcircle_point_bary_ne_zero₂ hquad_K1 i h0'
  obtain ⟨_, hL2_circ, _, _, _, _, ⟨s_asymp, hs_asymp_ne, hasymp_eq⟩⟩ :=
    synthetic2_trapezoid_asymptotes h hK1_circ hK2_circ hK12 hK1_k hK2_k
      hK1_ne_A' hK1_ABC hK2_BCD'
  let L₂ := reflectPerpBisector B C K₂
  have hD_sum := projIsogonal_sum_eq_zero_of_dist_eq₂ hABC hA hB hC hD
  have hA_sum_BCD := projIsogonal_sum_eq_zero_of_dist_eq₂ hBCD hB hC hD hA
  have hK1_sum := projIsogonal_sum_eq_zero_of_dist_eq₂ hABC hA hB hC hK1_circ
  have hL2_sum_BCD := projIsogonal_sum_eq_zero_of_dist_eq₂ hBCD hB hC hD hL2_circ
  have hD_dir_ne := isogonalAsymptoteDir_ne_zero_of_isCyclicQuad₂ h
  have hA_dir_ne_BCD : isogonalAsymptoteDir hBCD A ≠ 0 := by
    rw [← isogonalAsymptoteDir_dbc_eq_bcd (A := A) hswap.affineIndependent_ABC hBCD]
    exact isogonalAsymptoteDir_ne_zero_of_isCyclicQuad₂ hswap
  obtain ⟨r_dir, hr_dir⟩ := isogonalAsymptoteDir_D_parallel_sub_refl h
  obtain ⟨r_dirA, hr_dirA⟩ := isogonalAsymptoteDir_A_parallel_sub_refl h
  -- Conic M_k: isogonal conjugate of k in △ABC
  set d_ABC := projIsogonal (‖B -ᵥ C‖ ^ 2) (‖C -ᵥ A‖ ^ 2) (‖A -ᵥ B‖ ^ 2) (baryToProj hABC D)
  set x_PD := baryToProj hABC P_D
  set u₂ := x_PD 1 * d_ABC 2 - x_PD 2 * d_ABC 1
  set v₂ := x_PD 2 * d_ABC 0 - x_PD 0 * d_ABC 2
  set w₂ := x_PD 0 * d_ABC 1 - x_PD 1 * d_ABC 0
  obtain ⟨hne₂, hline₂, hD₂⟩ := baryLine_through_point_dir₂ hABC hD_dir_ne hD_sum (X := P_D)
  have hlem₂ := (isogonalConjugate_mem_line_or_circumconic hABC hne₂).2
    (hk_novert 0) (hk_novert 1) (hk_novert 2)
  set α₂ := u₂ * ‖B -ᵥ C‖ ^ 2; set β₂ := v₂ * ‖C -ᵥ A‖ ^ 2; set γ₂ := w₂ * ‖A -ᵥ B‖ ^ 2
  set M_k := cartesianCircumconicMatrix A B C α₂ β₂ γ₂
  have hQD_on_Mk : IsAffineOnConic M_k Q_D := isAffineOnConic_iff.mpr
    (hlem₂.2.2.2.2.2 P_D (hline₂ P_D (self_mem_lineThroughDir _ _))
      (projIsogonal_sum_ne_zero_of_dist_ne₂ hABC hA hB hC hPD_circ))
  have hD_on_Mk : IsAffineOnConic M_k D :=
    (isOnConic_cart_bary_iff₂ hABC α₂ β₂ γ₂).mpr
      (by simp only [α₂, β₂, γ₂, u₂, v₂, w₂, x_PD, d_ABC, projIsogonal_zero, projIsogonal_one,
            projIsogonal_two, vsub_eq_sub] at hD₂ ⊢
          linear_combination hD₂)
  have hK1_mem_k : K₁ ∈ lineThroughDir P_D (isogonalAsymptoteDir hABC D) := by
    obtain ⟨t, ht⟩ := mem_lineThroughDir_iff.mp hK1_k
    exact mem_lineThroughDir_iff.mpr ⟨t * r_dir, by rw [ht, hr_dir]; module⟩
  have hK1_line_eq : u₂ * baryToProj hABC K₁ 0 + v₂ * baryToProj hABC K₁ 1 +
      w₂ * baryToProj hABC K₁ 2 = 0 := by
    have hm := (mem_baryLine_iff hABC u₂ v₂ w₂ K₁).mp (hline₂ K₁ hK1_mem_k)
    have htop : affineSpan ℝ (Set.range ![A, B, C]) = ⊤ :=
      (hABC.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by simp)
    have hproj (i : Fin 3) : spanBaryCoord hABC i ⟨K₁, htop ▸ AffineSubspace.mem_top ℝ _ _⟩ =
        baryToProj hABC K₁ i := by
      rw [baryToProj_apply,
        orthBaryCoord_of_mem_affineSpan hABC (htop ▸ AffineSubspace.mem_top ℝ _ _) i]
    simpa only [hproj, Matrix.cons_val] using hm.2
  let v_inf := projIsogonal (‖B -ᵥ C‖ ^ 2) (‖C -ᵥ A‖ ^ 2) (‖A -ᵥ B‖ ^ 2) (baryToProj hABC K₁)
  have ha_pos : ‖B -ᵥ C‖ ^ 2 ≠ 0 := by
    rw [← dist_eq_norm_vsub P2]; exact (dist_sq_BC_pos hABC).ne'
  have hb_pos : ‖C -ᵥ A‖ ^ 2 ≠ 0 := by
    rw [← dist_eq_norm_vsub P2]; exact (dist_sq_CA_pos hABC).ne'
  have hc_pos : ‖A -ᵥ B‖ ^ 2 ≠ 0 := by
    rw [← dist_eq_norm_vsub P2]; exact (dist_sq_AB_pos hABC).ne'
  have hv_inf_ne : ∀ i : Fin 3, v_inf i ≠ 0 := by
    intro i; fin_cases i
    · simp only [Fin.zero_eta, v_inf, projIsogonal_zero]
      exact mul_ne_zero (mul_ne_zero ha_pos (hK1_bary 1)) (hK1_bary 2)
    · simp only [Fin.mk_one, v_inf, projIsogonal_one]
      exact mul_ne_zero (mul_ne_zero hb_pos (hK1_bary 2)) (hK1_bary 0)
    · simp only [Fin.reduceFinMk, v_inf, projIsogonal_two]
      exact mul_ne_zero (mul_ne_zero hc_pos (hK1_bary 0)) (hK1_bary 1)
  have hMk_vinf : α₂ * (v_inf 1 * v_inf 2) + β₂ * (v_inf 2 * v_inf 0) +
      γ₂ * (v_inf 0 * v_inf 1) = 0 := by
    have hmul := congrArg (fun z ↦ ‖B -ᵥ C‖ ^ 2 * ‖C -ᵥ A‖ ^ 2 * ‖A -ᵥ B‖ ^ 2 *
      baryToProj hABC K₁ 0 * baryToProj hABC K₁ 1 * baryToProj hABC K₁ 2 * z) hK1_line_eq
    simp only [mul_zero] at hmul
    dsimp only [α₂, β₂, γ₂, v_inf] at hmul ⊢
    simp only [projIsogonal_zero, projIsogonal_one, projIsogonal_two]
    linear_combination hmul
  -- Conic M_l: isogonal conjugate of l in △BCD
  set d_BCD := projIsogonal (‖C -ᵥ D‖ ^ 2) (‖D -ᵥ B‖ ^ 2) (‖B -ᵥ C‖ ^ 2) (baryToProj hBCD A)
  set x_PA := baryToProj hBCD P_A
  set u₃ := x_PA 1 * d_BCD 2 - x_PA 2 * d_BCD 1
  set v₃ := x_PA 2 * d_BCD 0 - x_PA 0 * d_BCD 2
  set w₃ := x_PA 0 * d_BCD 1 - x_PA 1 * d_BCD 0
  obtain ⟨hne₃, hline₃, hA₃⟩ := baryLine_through_point_dir₂ hBCD hA_dir_ne_BCD hA_sum_BCD (X := P_A)
  have hlem₃ := (isogonalConjugate_mem_line_or_circumconic hBCD hne₃).2
    (hl_novert 0) (hl_novert 1) (hl_novert 2)
  set α₃ := u₃ * ‖C -ᵥ D‖ ^ 2; set β₃ := v₃ * ‖D -ᵥ B‖ ^ 2; set γ₃ := w₃ * ‖B -ᵥ C‖ ^ 2
  set M_l := cartesianCircumconicMatrix B C D α₃ β₃ γ₃
  have hQA_on_Ml : IsAffineOnConic M_l Q_A := isAffineOnConic_iff.mpr
    (hlem₃.2.2.2.2.2 P_A (hline₃ P_A (self_mem_lineThroughDir _ _))
      (projIsogonal_sum_ne_zero_of_dist_ne₂ hBCD hB hC hD hPA_circ))
  have hA_on_Ml : IsAffineOnConic M_l A :=
    (isOnConic_cart_bary_iff₂ hBCD α₃ β₃ γ₃).mpr
      (by simp only [α₃, β₃, γ₃, u₃, v₃, w₃, x_PA, d_BCD, projIsogonal_zero, projIsogonal_one,
            projIsogonal_two, vsub_eq_sub] at hA₃ ⊢
          linear_combination hA₃)
  have hL2_mem_l : L₂ ∈ lineThroughDir P_A (isogonalAsymptoteDir hBCD A) := by
    obtain ⟨t, ht⟩ := mem_lineThroughDir_iff.mp ((hkl_refl K₂).mpr hK2_k)
    exact mem_lineThroughDir_iff.mpr ⟨t * r_dirA, by dsimp only [L₂]; rw [ht, hr_dirA]; module⟩
  have hL2_line_eq : u₃ * baryToProj hBCD L₂ 0 + v₃ * baryToProj hBCD L₂ 1 +
      w₃ * baryToProj hBCD L₂ 2 = 0 := by
    have hm := (mem_baryLine_iff hBCD u₃ v₃ w₃ L₂).mp (hline₃ L₂ hL2_mem_l)
    have htop : affineSpan ℝ (Set.range ![B, C, D]) = ⊤ :=
      (hBCD.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by simp)
    have hproj (i : Fin 3) : spanBaryCoord hBCD i ⟨L₂, htop ▸ AffineSubspace.mem_top ℝ _ _⟩ =
        baryToProj hBCD L₂ i := by
      rw [baryToProj_apply,
        orthBaryCoord_of_mem_affineSpan hBCD (htop ▸ AffineSubspace.mem_top ℝ _ _) i]
    simpa only [hproj, Matrix.cons_val] using hm.2
  let w_inf := projIsogonal (‖C -ᵥ D‖ ^ 2) (‖D -ᵥ B‖ ^ 2) (‖B -ᵥ C‖ ^ 2) (baryToProj hBCD L₂)
  have hMl_winf : α₃ * (w_inf 1 * w_inf 2) + β₃ * (w_inf 2 * w_inf 0) +
      γ₃ * (w_inf 0 * w_inf 1) = 0 := by
    have hmul := congrArg (fun z ↦ ‖C -ᵥ D‖ ^ 2 * ‖D -ᵥ B‖ ^ 2 * ‖B -ᵥ C‖ ^ 2 *
      baryToProj hBCD L₂ 0 * baryToProj hBCD L₂ 1 * baryToProj hBCD L₂ 2 * z) hL2_line_eq
    simp only [mul_zero] at hmul
    dsimp only [α₃, β₃, γ₃, w_inf] at hmul ⊢
    simp only [projIsogonal_zero, projIsogonal_one, projIsogonal_two]
    linear_combination hmul
  -- Express M_l in △ABC-barycentric coordinates and compare with M_k
  let M_l_ABC := (baryToAffineMatrix A B C)ᵀ * M_l * baryToAffineMatrix A B C
  let α₀ := M_l_ABC 1 2; let β₀ := M_l_ABC 0 2; let γ₀ := M_l_ABC 0 1
  have hMl_sym : M_l.IsSymm := cartesianCircumconicMatrix_isSymm B C D α₃ β₃ γ₃
  have hMl_ABC_sym : M_l_ABC.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose,
      hMl_sym.eq, ← Matrix.mul_assoc]
  have hdiag_step (v : Fin 3 → ℝ) (P : P2) (hP : IsOnConic M_l (affineToProj P))
      (hv : baryToAffineMatrix A B C *ᵥ v = affineToProj P) : (M_l_ABC *ᵥ v) ⬝ᵥ v = 0 := by
    have he : IsOnConic M_l_ABC v := by rwa [← isOnConic_mulVec, hv]
    rw [isOnConic_iff, dotProduct_comm] at he
    exact he
  have hdiag_zero (i : Fin 3) : M_l_ABC i i = 0 := by
    fin_cases i
    · simpa [mulVec, dotProduct, Fin.sum_univ_three] using
        hdiag_step ![1, 0, 0] A (isAffineOnConic_iff.mp hA_on_Ml)
        (by ext k; fin_cases k <;>
          simp [baryToAffineMatrix_def, affineToProj_def, mulVec, dotProduct, Fin.sum_univ_three])
    · simpa [mulVec, dotProduct, Fin.sum_univ_three] using
        hdiag_step ![0, 1, 0] B hlem₃.2.2.1
        (by ext k; fin_cases k <;>
          simp [baryToAffineMatrix_def, affineToProj_def, mulVec, dotProduct, Fin.sum_univ_three])
    · simpa [mulVec, dotProduct, Fin.sum_univ_three] using
        hdiag_step ![0, 0, 1] C hlem₃.2.2.2.1
        (by ext k; fin_cases k <;>
          simp [baryToAffineMatrix_def, affineToProj_def, mulVec, dotProduct, Fin.sum_univ_three])
  have hs10 : M_l_ABC 1 0 = M_l_ABC 0 1 := congrFun (congrFun hMl_ABC_sym 0) 1
  have hs20 : M_l_ABC 2 0 = M_l_ABC 0 2 := congrFun (congrFun hMl_ABC_sym 0) 2
  have hs21 : M_l_ABC 2 1 = M_l_ABC 1 2 := congrFun (congrFun hMl_ABC_sym 1) 2
  have hMl_ABC_eq : M_l_ABC = circumconicMatrix α₀ β₀ γ₀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [circumconicMatrix_def, α₀, β₀, γ₀, hdiag_zero 0, hdiag_zero 1, hdiag_zero 2,
        hs10, hs20, hs21]
  have hMl_eq_cart : M_l = cartesianCircumconicMatrix A B C α₀ β₀ γ₀ :=
    cartesianCircumconicMatrix_eq_of_bary_conj hABC hMl_ABC_eq
  have hMl_D : α₀ * (baryToProj hABC D 1 * baryToProj hABC D 2) +
      β₀ * (baryToProj hABC D 2 * baryToProj hABC D 0) +
      γ₀ * (baryToProj hABC D 0 * baryToProj hABC D 1) = 0 := by
    have hD_on := (isOnConic_cart_bary_iff₂ hABC α₀ β₀ γ₀).mp (hMl_eq_cart ▸
      isAffineOnConic_iff.mpr hlem₃.2.2.2.2.1)
    linear_combination hD_on
  have hMl_asymp_L2 : IsOnConic M_l
      ![(isogonalAsymptoteDir hBCD L₂) 0, (isogonalAsymptoteDir hBCD L₂) 1, 0] := by
    have h1 := (isOnConic_asymp_cartesianCircumconicMatrix_iff hBCD α₃ β₃ γ₃ hL2_sum_BCD).mpr
      hMl_winf
    simpa only [isogonalAsymptoteDir_def, w_inf] using h1
  have hMl_asymp_K1 : IsOnConic M_l
      ![(isogonalAsymptoteDir hABC K₁) 0, (isogonalAsymptoteDir hABC K₁) 1, 0] := by
    have hvec : ![(isogonalAsymptoteDir hBCD L₂) 0, (isogonalAsymptoteDir hBCD L₂) 1, 0] =
        s_asymp • ![(isogonalAsymptoteDir hABC K₁) 0, (isogonalAsymptoteDir hABC K₁) 1, 0] := by
      dsimp only [L₂]
      ext i; fin_cases i <;> simp [hasymp_eq, smul_eq_mul]
    rw [hvec, isOnConic_smul_iff hs_asymp_ne] at hMl_asymp_L2
    exact hMl_asymp_L2
  have hMl_vinf : α₀ * (v_inf 1 * v_inf 2) + β₀ * (v_inf 2 * v_inf 0) +
      γ₀ * (v_inf 0 * v_inf 1) = 0 := by
    rw [hMl_eq_cart, isogonalAsymptoteDir_def] at hMl_asymp_K1
    have h1 := (isOnConic_asymp_cartesianCircumconicMatrix_iff hABC α₀ β₀ γ₀ hK1_sum).mp
      hMl_asymp_K1
    simpa only [v_inf] using h1
  obtain ⟨c_sc, hcα, hcβ, hcγ⟩ := circumconic_eq_of_point_and_infty hABC hD_bary hv_inf_ne
    hK1_sum (Or.inl (mul_ne_zero (hk_novert 0) ha_pos))
    (by
      have h1 := (isOnConic_cart_bary_iff₂ hABC α₂ β₂ γ₂).mp hD_on_Mk
      dsimp only [α₂, β₂, γ₂, u₂, v₂, w₂] at h1 ⊢
      simp only [Matrix.cons_val] at h1 ⊢
      linear_combination h1)
    hMk_vinf hMl_D hMl_vinf
  have hc_sc_ne : c_sc ≠ 0 := by
    intro hc0; apply hlem₃.2.1
    have hzero : M_l = 0 := by
      rw [hMl_eq_cart, hcα, hcβ, hcγ, hc0, zero_mul, zero_mul, zero_mul,
        cartesianCircumconicMatrix_zero]
    rw [hzero, Matrix.det_zero]
  have hQA_on_Mk : IsAffineOnConic M_k Q_A := by
    have hQA' := (isOnConic_cart_bary_iff₂ hABC α₀ β₀ γ₀).mp (hMl_eq_cart ▸ hQA_on_Ml)
    rw [hcα, hcβ, hcγ] at hQA'
    refine (isOnConic_cart_bary_iff₂ hABC α₂ β₂ γ₂).mpr ((mul_eq_zero.mp ?_).resolve_left hc_sc_ne)
    dsimp only [α₂, β₂, γ₂, u₂, v₂, w₂] at hQA' ⊢
    simp only [Matrix.cons_val] at hQA' ⊢
    linear_combination hQA'
  exact ⟨M_k, hlem₂.1, hlem₂.2.1, isAffineOnConic_iff.mpr hlem₂.2.2.1,
    isAffineOnConic_iff.mpr hlem₂.2.2.2.1, isAffineOnConic_iff.mpr hlem₂.2.2.2.2.1,
    hD_on_Mk, hQA_on_Mk, hQD_on_Mk⟩

/-- **Synthetic Proof 2 (Euler-line form)**: for any common Euler-line parameter `lam : ℝ`
(including `lam ≠ 0`), `reflectPerpBisector_mem_line_k_iff` gives the line-reflection hypothesis of
`synthetic2_conic_of_trapezoid`, yielding a single nonsingular conic through `A, B, C, D, Q_A, Q_D`
whenever `k` meets `Ω` at two generic points `K₁, K₂`. -/
theorem synthetic2_conic_of_eulerLine_trapezoid {A B C D O P_A P_D K₁ K₂ : P2} {R lam : ℝ}
    (h : IsCyclicQuad A B C D O R)
    (hPD : HasEulerLineParam O h.subTriangleD.orthocenter P_D lam)
    (hPA : HasEulerLineParam O h.subTriangleA.orthocenter P_A lam)
    (hK1_circ : dist K₁ O = R) (hK2_circ : dist K₂ O = R) (hK12 : K₁ ≠ K₂)
    (hK1_k : K₁ ∈ lineThroughDir P_D (A - reflectPerpBisector B C D))
    (hK2_k : K₂ ∈ lineThroughDir P_D (A - reflectPerpBisector B C D))
    (hK1_ne_A' : K₁ ≠ reflectPerpBisector B C A)
    (hK1_ABC : K₁ ≠ A ∧ K₁ ≠ B ∧ K₁ ≠ C)
    (hK2_BCD' : K₂ ≠ B ∧ K₂ ≠ C ∧ K₂ ≠ reflectPerpBisector B C D)
    (hPD_circ : dist P_D O ≠ R) (hPA_circ : dist P_A O ≠ R)
    (hk_novert : ∀ i : Fin 3,
      let d := projIsogonal (‖B -ᵥ C‖ ^ 2) (‖C -ᵥ A‖ ^ 2) (‖A -ᵥ B‖ ^ 2)
        (baryToProj h.affineIndependent_ABC D)
      let x := baryToProj h.affineIndependent_ABC P_D
      ![x 1 * d 2 - x 2 * d 1, x 2 * d 0 - x 0 * d 2, x 0 * d 1 - x 1 * d 0] i ≠ 0)
    (hl_novert : ∀ i : Fin 3,
      let d := projIsogonal (‖C -ᵥ D‖ ^ 2) (‖D -ᵥ B‖ ^ 2) (‖B -ᵥ C‖ ^ 2)
        (baryToProj h.affineIndependent_BCD A)
      let x := baryToProj h.affineIndependent_BCD P_A
      ![x 1 * d 2 - x 2 * d 1, x 2 * d 0 - x 0 * d 2, x 0 * d 1 - x 1 * d 0] i ≠ 0) :
    let Q_D := isogonalConjugate h.affineIndependent_ABC P_D
    let Q_A := isogonalConjugate h.affineIndependent_BCD P_A
    ∃ M : M3, M.IsSymm ∧ M.det ≠ 0 ∧
      IsAffineOnConic M A ∧ IsAffineOnConic M B ∧ IsAffineOnConic M C ∧ IsAffineOnConic M D ∧
      IsAffineOnConic M Q_A ∧ IsAffineOnConic M Q_D :=
  synthetic2_conic_of_trapezoid h hK1_circ hK2_circ hK12 hK1_k hK2_k
    (reflectPerpBisector_mem_line_k_iff h hPD hPA)
    hK1_ne_A' hK1_ABC hK2_BCD' hPD_circ hPA_circ hk_novert hl_novert

end SyntheticProof2

end Papers.arxiv_2511_13298
