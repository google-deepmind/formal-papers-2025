module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Schnetz, "Graphical functions with
   spin", arXiv:2504.05850 (v2), https://arxiv.org/abs/2504.05850. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05850.GraphicalIdentities

/-!
# Inversion Symmetries (`1 ↔ z`), $S_3$ Generation, and Product Factorization

Continuation of Section 7 (`arXiv:2504.05850v2`, `gft2.tex:868--915`):
* `pairTensor2_linearIsometryEquiv` and `pairTensor2_smul_both`.
* Section 7.2 (`1 ↔ z` inversion): `graphicalFunction_swap12`, spin-1 matrix `swap12Spin1Mat`,
  spin-2 $5 \times 5$ matrix `swap12Spin2Mat` (`\label{expermext}`), and `S_3` generation
  `perm_fin3_eq_closure_swap01_swap12`.
* Section 7.3 (`\label{sectproduct}`): `graphicalFunction_disjointUnionGraph` and
  `graphicalFunction_disjointUnion_contract`.

## Source correspondence

Corresponds to `gft2.tex` (`arXiv:2504.05850v2`), Sections 7.2
(`1 ↔ z` and `S_3`, lines 868--906) and 7.3 (`\label{sectproduct}`, lines 908--914).

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2504_05850

open MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology Matrix

/-- Orthogonal covariance of `pairTensor2`: rotating vectors by $U \in O(D)$ acts on the tensor
indices by $U$. -/
theorem pairTensor2_linearIsometryEquiv {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    (U : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D))
    (v : Fin 2 → EuclideanSpace ℝ (Fin D)) (π : PairPartition2 I) (α : I → Fin D) :
    pairTensor2 ℝ (fun k ↦ U (v k)) π α = ∑ β : I → Fin D,
      (∏ i : I, U (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) * pairTensor2 ℝ v π β := by
  classical
  let eI := Fintype.equivFin I
  let S := Finset.univ.filter fun x : I ↦ eI x < eI (π.pair x)
  let F := Finset.univ.filter fun x : I ↦ π.pair x = x
  have hinv : ∀ x, π.pair (π.pair x) = x := π.apply_apply
  have hmem_S : ∀ x : I, x ∉ F → (π.pair x ∈ S ↔ x ∉ S) := fun x hxF ↦ by
    have hne : π.pair x ≠ x := by simpa [F] using hxF
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hinv x, not_lt]
    exact ⟨fun h ↦ le_of_lt h, fun hle ↦ lt_of_le_of_ne hle fun heq ↦ hne (eI.injective heq)⟩
  have hdisj_SF : Disjoint S F := by
    rw [Finset.disjoint_left]; intro x hxS hxF
    simp only [S, F, Finset.mem_filter, Finset.mem_univ, true_and] at hxS hxF
    rw [hxF] at hxS; exact lt_irrefl _ hxS
  have hdisj_ImF : Disjoint (S.image π.pair) F := by
    rw [Finset.disjoint_left]; intro y hyIm hyF
    rcases Finset.mem_image.mp hyIm with ⟨x, hxS, rfl⟩
    simp only [S, F, Finset.mem_filter, Finset.mem_univ, true_and] at hxS hyF
    rw [hinv x] at hyF; rw [← hyF] at hxS; exact lt_irrefl _ hxS
  have hdisj_SIm : Disjoint S (S.image π.pair) := by
    rw [Finset.disjoint_left]; intro y hyS hyIm
    rcases Finset.mem_image.mp hyIm with ⟨x, hxS, rfl⟩
    have hxF : x ∉ F := fun hx ↦ Finset.disjoint_left.mp hdisj_SF hxS hx
    exact (hmem_S x hxF).mp hyS hxS
  have hunion : S ∪ S.image π.pair ∪ F = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true]
    by_cases hxF : x ∈ F
    · exact Or.inr hxF
    · by_cases hxS : x ∈ S
      · exact Or.inl (Or.inl hxS)
      · exact Or.inl (Or.inr ⟨π.pair x, (hmem_S x hxF).mpr hxS, hinv x⟩)
  let slotVec (x : F) : EuclideanSpace ℝ (Fin D) :=
    v (fixedSlot π ⟨x.1, (Finset.mem_filter.mp x.2).2⟩)
  let e_pair : {β : I → Fin D // ∀ x, β (π.pair x) = β x} ≃ (S → Fin D) × (F → Fin D) :=
    { toFun := fun β ↦ (fun x ↦ β.1 x.1, fun x ↦ β.1 x.1)
      invFun := fun ⟨gS, gF⟩ ↦ ⟨fun i ↦
        if hS : i ∈ S then gS ⟨i, hS⟩
        else if hF : i ∈ F then gF ⟨i, hF⟩
        else gS ⟨π.pair i, (hmem_S i hF).mpr hS⟩, fun i ↦ by
          dsimp only
          by_cases hS : i ∈ S
          · have hxF : i ∉ F := fun h ↦ Finset.disjoint_left.mp hdisj_SF hS h
            have hMS : π.pair i ∉ S := fun h ↦ (hmem_S i hxF).mp h hS
            have hMF : π.pair i ∉ F := fun h ↦ Finset.disjoint_left.mp hdisj_ImF
              (Finset.mem_image_of_mem _ hS) h
            rw [dite_eq_right hMS, dite_eq_right hMF, dite_eq_left hS]
            exact congrArg gS (Subtype.ext (hinv i))
          · by_cases hF : i ∈ F
            · have hi_eq : π.pair i = i := (Finset.mem_filter.mp hF).2
              have hMS : π.pair i ∉ S := fun h ↦ hS (hi_eq ▸ h)
              have hMF : π.pair i ∈ F := by rw [hi_eq]; exact hF
              rw [dite_eq_right hMS, dite_eq_left hMF, dite_eq_right hS, dite_eq_left hF]
              exact congrArg gF (Subtype.ext hi_eq)
            · have hMS : π.pair i ∈ S := (hmem_S i hF).mpr hS
              rw [dite_eq_left hMS, dite_eq_right hS, dite_eq_right hF]⟩
      left_inv := fun ⟨β, hβ⟩ ↦ Subtype.ext (funext fun i ↦ by
        dsimp only
        by_cases hS : i ∈ S
        · rw [dite_eq_left hS]
        · by_cases hF : i ∈ F
          · rw [dite_eq_right hS, dite_eq_left hF]
          · rw [dite_eq_right hS, dite_eq_right hF]; exact hβ i)
      right_inv := fun ⟨gS, gF⟩ ↦ Prod.ext
        (funext fun ⟨x, hx⟩ ↦ dite_eq_left hx)
        (funext fun ⟨x, hx⟩ ↦ by
          dsimp only
          have hxS : x ∉ S := fun h ↦ Finset.disjoint_left.mp hdisj_SF h hx
          rw [dite_eq_right hxS, dite_eq_left hx]) }
  have hsplit_prod : ∀ w : I → ℝ, (∏ i : I, w i) =
      (∏ x ∈ S, w x * w (π.pair x)) * ∏ x ∈ F, w x := fun w ↦ by
    conv_lhs => rw [← hunion]
    rw [Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hdisj_SF, hdisj_ImF⟩),
      Finset.prod_union hdisj_SIm, Finset.prod_image (fun x _ y _ h ↦ π.pair.injective h),
      ← Finset.prod_mul_distrib]
  symm
  have hite : ∀ β : I → Fin D, (∏ i : I, U (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) *
      pairTensor2 ℝ v π β = if ∀ x, β (π.pair x) = β x then
        (∏ i : I, U (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) *
          ∏ x : F, slotVec x (β x.1) else 0 := fun β ↦ by
    rw [pairTensor2_def, pairTensor_eq_ite]
    split_ifs with h
    · rw [one_mul]; congr 1
      rw [← Finset.prod_coe_sort F]; refine Finset.prod_congr rfl fun x _ ↦ ?_
      have hx : π.pair x.1 = x.1 := (Finset.mem_filter.mp x.2).2
      rw [dite_eq_left hx]
    · simp
  simp_rw [hite, ← Finset.sum_filter]
  have hbij : (∑ β ∈ Finset.univ.filter (fun β : I → Fin D ↦ ∀ x, β (π.pair x) = β x),
        (∏ i : I, U (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) *
          ∏ x : F, slotVec x (β x.1)) =
      ∑ p : (S → Fin D) × (F → Fin D),
        (∏ x : S, U (EuclideanSpace.single (p.1 x) (1 : ℝ)) (α x.1) *
          U (EuclideanSpace.single (p.1 x) (1 : ℝ)) (α (π.pair x.1))) *
        ∏ x : F, U (EuclideanSpace.single (p.2 x) (1 : ℝ)) (α x.1) * slotVec x (p.2 x) := by
    conv_rhs => rw [← e_pair.sum_comp]
    symm
    refine Finset.sum_bij (fun β _ ↦ β.1)
      (fun β _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, β.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun β hβ ↦ ⟨⟨β, (Finset.mem_filter.mp hβ).2⟩, Finset.mem_univ _, rfl⟩)
      fun β _ ↦ ?_
    change (∏ x : S, U (EuclideanSpace.single (β.1 x.1) (1 : ℝ)) (α x.1) *
        U (EuclideanSpace.single (β.1 x.1) (1 : ℝ)) (α (π.pair x.1))) *
      (∏ x : F, U (EuclideanSpace.single (β.1 x.1) (1 : ℝ)) (α x.1) * slotVec x (β.1 x.1)) = _
    rw [hsplit_prod (fun i ↦ U (EuclideanSpace.single (β.1 i) (1 : ℝ)) (α i))]
    have hS_prod : (∏ x ∈ S, U (EuclideanSpace.single (β.1 x) (1 : ℝ)) (α x) *
        U (EuclideanSpace.single (β.1 (π.pair x)) (1 : ℝ)) (α (π.pair x))) =
        ∏ x : S, U (EuclideanSpace.single (β.1 x.1) (1 : ℝ)) (α x.1) *
          U (EuclideanSpace.single (β.1 x.1) (1 : ℝ)) (α (π.pair x.1)) := by
      rw [← Finset.prod_coe_sort S]; refine Finset.prod_congr rfl fun x _ ↦ ?_; rw [β.2 x.1]
    have hF_prod : (∏ x ∈ F, U (EuclideanSpace.single (β.1 x) (1 : ℝ)) (α x)) *
        (∏ x : F, slotVec x (β.1 x.1)) =
        ∏ x : F, U (EuclideanSpace.single (β.1 x.1) (1 : ℝ)) (α x.1) * slotVec x (β.1 x.1) := by
      rw [← Finset.prod_coe_sort F, ← Finset.prod_mul_distrib]
    rw [mul_assoc (∏ x ∈ S, _), hS_prod, hF_prod]
  rw [hbij, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hS_sum : (∑ gS : S → Fin D, ∏ x : S,
        U (EuclideanSpace.single (gS x) (1 : ℝ)) (α x.1) *
          U (EuclideanSpace.single (gS x) (1 : ℝ)) (α (π.pair x.1))) =
      pairTensor ℝ π.pair π.involutive D α := by
    have horth_row : ∀ a₁ a₂ : Fin D,
        (∑ b : Fin D, U (EuclideanSpace.single b (1 : ℝ)) a₁ *
          U (EuclideanSpace.single b (1 : ℝ)) a₂) = if a₁ = a₂ then 1 else 0 := fun a₁ a₂ ↦ by
      have hswap : ∀ a b : Fin D, U (EuclideanSpace.single b (1 : ℝ)) a =
          U.symm (EuclideanSpace.single a (1 : ℝ)) b := fun a b ↦ by
        have h1 : ⟪EuclideanSpace.single a (1 : ℝ), U (EuclideanSpace.single b (1 : ℝ))⟫ =
            U (EuclideanSpace.single b (1 : ℝ)) a := by
          rw [EuclideanSpace.inner_single_left]; simp
        have h2 : ⟪U.symm (EuclideanSpace.single a (1 : ℝ)), EuclideanSpace.single b (1 : ℝ)⟫ =
            U.symm (EuclideanSpace.single a (1 : ℝ)) b := by
          rw [EuclideanSpace.inner_single_right]; simp
        have hadj := U.inner_map_map (U.symm (EuclideanSpace.single a (1 : ℝ)))
          (EuclideanSpace.single b (1 : ℝ))
        rw [U.apply_symm_apply] at hadj; exact h1.symm.trans (hadj.trans h2)
      simp_rw [hswap]
      have h12 : ⟪U.symm (EuclideanSpace.single a₁ (1 : ℝ)),
          U.symm (EuclideanSpace.single a₂ (1 : ℝ))⟫ =
          ∑ b : Fin D, U.symm (EuclideanSpace.single a₁ (1 : ℝ)) b *
            U.symm (EuclideanSpace.single a₂ (1 : ℝ)) b := by
        rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [RCLike.inner_apply, conj_trivial, mul_comm]
      rw [← h12, U.symm.inner_map_map, EuclideanSpace.inner_single_left]; simp [PiLp.single_apply]
    rw [← Fintype.prod_sum (fun x : S ↦ fun b : Fin D ↦
      U (EuclideanSpace.single b (1 : ℝ)) (α x.1) *
        U (EuclideanSpace.single b (1 : ℝ)) (α (π.pair x.1)))]
    simp_rw [horth_row]; rw [pairTensor_eq_ite]
    split_ifs with h
    · refine Finset.prod_eq_one fun x _ ↦ ite_eq_left (h x.1).symm
    · push Not at h; obtain ⟨x, hx⟩ := h
      have hxF : x ∉ F := by
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun heq ↦ hx (congrArg α heq)
      by_cases hxS : x ∈ S
      · refine Finset.prod_eq_zero (Finset.mem_univ ⟨x, hxS⟩) (ite_eq_right (Ne.symm hx))
      · have hpx : π.pair x ∈ S := (hmem_S x hxF).mpr hxS
        refine Finset.prod_eq_zero (Finset.mem_univ ⟨π.pair x, hpx⟩) ?_
        rw [hinv x]; exact ite_eq_right hx
  have hF_sum : (∑ gF : F → Fin D, ∏ x : F,
        U (EuclideanSpace.single (gF x) (1 : ℝ)) (α x.1) * slotVec x (gF x)) =
      ∏ x : F, U (slotVec x) (α x.1) := by
    rw [← Fintype.prod_sum (fun (x : F) (b : Fin D) ↦
      U (EuclideanSpace.single b (1 : ℝ)) (α x.1) * slotVec x b)]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    have h1 : ⟪EuclideanSpace.single (α x.1) (1 : ℝ), U (slotVec x)⟫ = U (slotVec x) (α x.1) := by
      rw [EuclideanSpace.inner_single_left]; simp
    have hdecomp : slotVec x =
        ∑ b : Fin D, slotVec x b • EuclideanSpace.single b (1 : ℝ) := by
      ext ν; rw [show (∑ b : Fin D, slotVec x b • EuclideanSpace.single b (1 : ℝ)) ν =
        ∑ b : Fin D, (slotVec x b • EuclideanSpace.single b (1 : ℝ)) ν from
        map_sum (EuclideanSpace.proj (𝕜 := ℝ) ν) _ _]; simp [PiLp.single_apply]
    conv_rhs => rw [← h1, hdecomp, map_sum U]
    rw [inner_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [U.map_smul, inner_smul_right, EuclideanSpace.inner_single_left]; simp [mul_comm]
  rw [hS_sum, hF_sum, pairTensor2_def]; congr 1
  rw [← Finset.prod_coe_sort F]; refine Finset.prod_congr rfl fun x _ ↦ ?_
  have hx : π.pair x.1 = x.1 := (Finset.mem_filter.mp x.2).2
  rw [dite_eq_left hx]

/-- Simultaneous scaling of both frame vectors in `pairTensor2`. -/
theorem pairTensor2_smul_both {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ} (c : ℝ)
    (v : Fin 2 → EuclideanSpace ℝ (Fin D)) (π : PairPartition2 I) (α : I → Fin D) :
    pairTensor2 ℝ (fun k ↦ c • v k) π α =
      c ^ (π.slot0Count + π.slot1Count) * pairTensor2 ℝ v π α := by
  classical
  let F := Finset.univ.filter fun x : I ↦ π.pair x = x
  let S0 := Finset.univ.filter fun x : I ↦ π.slot x = some 0
  let S1 := Finset.univ.filter fun x : I ↦ π.slot x = some 1
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]; intro x hx0 hx1
    simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hx0 hx1
    rw [hx0] at hx1; exact absurd hx1 (by decide)
  have hunion : S0 ∪ S1 = F := by
    ext x; simp only [S0, S1, F, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h) <;> exact π.pair_eq_self_of_slot_eq_some h
    · exact fun h ↦ π.slot_eq_some_zero_or_one h
  have hcard : F.card = π.slot0Count + π.slot1Count := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj,
      PairPartition2.slot0Count_def, PairPartition2.slot1Count_def]
  rw [pairTensor2_def, pairTensor2_def, mul_left_comm]
  congr 1
  calc (∏ x ∈ F, if hx : π.pair x = x then (c • v (fixedSlot π ⟨x, hx⟩)) (α x) else 1)
      = ∏ x ∈ F, c * (if hx : π.pair x = x then v (fixedSlot π ⟨x, hx⟩) (α x) else 1) := by
        refine Finset.prod_congr rfl fun x hx ↦ ?_
        have hpx : π.pair x = x := (Finset.mem_filter.mp hx).2
        simp [hpx]
    _ = c ^ F.card * ∏ x ∈ F,
          if hx : π.pair x = x then v (fixedSlot π ⟨x, hx⟩) (α x) else 1 := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ = c ^ (π.slot0Count + π.slot1Count) * _ := by rw [hcard]

/-- Swapping external labels `1` and `z` transforms `graphicalFunction` by $z \mapsto z^{-1}$,
scaling prefactor $(z\bar z)^{-\lambda N_G - (|\pi^1| + |\pi^2|)/2}$, and frame vector swap
$\hat z_1 \leftrightarrow \hat z_2$ (`gft2.tex:868--872`). -/
theorem graphicalFunction_swap12 {Vint E I C : Type*} {D : ℕ} (hD : 2 ≤ D) (hD2 : D ≠ 2)
    [Fintype Vint] [Fintype E] [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (hD' : 2 + Fintype.card I / 2 ≤ D) (G : SpinFeynmanGraph (Fin 3) Vint E I C)
    {z : ℂ} (hz : z.im ≠ 0)
    (hint : ∀ β : I → Fin D, Integrable (feynmanIntegrand D
      (permuteExternal G (Equiv.swap 1 2)) ![0, frameZ1 D hD, frameZ2 D hD z⁻¹] β))
    (α : I → Fin D) :
    graphicalFunction D hD G z α =
      ((z * starRingEnd ℂ z).re) ^ (-(lambdaDim D * scalingWeight D G)) *
        ∑ π : PairPartition2 I,
          graphicalFunctionCoeff D hD (permuteExternal G (Equiv.swap 1 2)) z⁻¹ π *
            ((z * starRingEnd ℂ z).re) ^ (-((π.slot0Count + π.slot1Count : ℕ) : ℝ) / 2) *
            pairTensor2 ℝ ![frameZ2 D hD z, frameZ1 D hD] π α := by
  let G' := permuteExternal G (Equiv.swap 1 2)
  have hzz_pos : 0 < (z * starRingEnd ℂ z).re := by
    have hsq : (z * starRingEnd ℂ z).re = z.re ^ 2 + z.im ^ 2 := by simp; ring
    rw [hsq]; positivity
  have hz2_ne : frameZ2 D hD z ≠ 0 := by
    intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin D) ↦ v ⟨1, by omega⟩) h
    have h10 : (⟨1, by omega⟩ : Fin D) ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne Nat.one_ne_zero
    rw [frameZ2_apply] at h1
    simp only [h10, ↓reduceIte, zero_add, PiLp.zero_apply] at h1
    exact hz h1
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hzinv_im : z⁻¹.im ≠ 0 := by
    simp only [Complex.inv_im, ne_eq, div_eq_zero_iff, neg_eq_zero, map_eq_zero, not_or]
    exact ⟨hz, hz_ne⟩
  have hzz_real : z * starRingEnd ℂ z = (((z * starRingEnd ℂ z).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp; ring
  have hinv0 : ‖frameZ1 D hD‖ ^ 2 / ‖frameZ2 D hD z‖ ^ 2 = (z⁻¹ * starRingEnd ℂ z⁻¹).re := by
    rw [norm_frameZ1, one_pow, ← real_inner_self_eq_norm_sq, inner_frameZ2]
    have hconj : starRingEnd ℂ z⁻¹ = (starRingEnd ℂ z)⁻¹ := map_inv₀ (starRingEnd ℂ) z
    have hre_inv : (z⁻¹ * starRingEnd ℂ z⁻¹).re = ((z * starRingEnd ℂ z).re)⁻¹ := by
      rw [hconj, show z⁻¹ * (starRingEnd ℂ z)⁻¹ = (z * starRingEnd ℂ z)⁻¹ by ring,
        hzz_real, ← Complex.ofReal_inv, Complex.ofReal_re]; simp
    rw [one_div, hre_inv]
  have hinv1 : ‖frameZ1 D hD - frameZ2 D hD z‖ ^ 2 / ‖frameZ2 D hD z‖ ^ 2 =
      ((z⁻¹ - 1) * (starRingEnd ℂ z⁻¹ - 1)).re := by
    rw [norm_sub_rev, ← real_inner_self_eq_norm_sq (frameZ2 D hD z), inner_frameZ2]
    have hsq := norm_sq_frameZ2_sub_frameZ1 D hD z
    rw [norm_frameZ1, one_pow, div_one] at hsq
    rw [hsq]
    have h1 : ((z - 1) * (starRingEnd ℂ z - 1)) / (z * starRingEnd ℂ z) =
        (z⁻¹ - 1) * (starRingEnd ℂ z⁻¹ - 1) := by
      rw [map_inv₀ (starRingEnd ℂ) z]
      have hconj : starRingEnd ℂ z ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hz_ne
      field_simp [hz_ne, hconj]; ring
    have hdiv_re : (((z - 1) * (starRingEnd ℂ z - 1)) / (z * starRingEnd ℂ z)).re =
        ((z - 1) * (starRingEnd ℂ z - 1)).re / (z * starRingEnd ℂ z).re := by
      rw [hzz_real, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
    rw [← h1, hdiv_re]
  obtain ⟨U, hU1, hU2⟩ := exists_orth_frame_of_invariants hD hz2_ne hinv0 hinv1
  have hs0 : (Equiv.swap (1 : Fin 3) 2).symm 0 = 0 := by decide
  have hs1 : (Equiv.swap (1 : Fin 3) 2).symm 1 = 2 := by decide
  have hs2 : (Equiv.swap (1 : Fin 3) 2).symm 2 = 1 := by decide
  have hperm_pt : (![0, frameZ2 D hD z, frameZ1 D hD] : Fin 3 → EuclideanSpace ℝ (Fin D)) =
      (![0, frameZ1 D hD, frameZ2 D hD z] ∘ (Equiv.swap (1 : Fin 3) 2).symm) := by
    funext v; fin_cases v
    · exact show _ = ![0, frameZ1 D hD, frameZ2 D hD z] ((Equiv.swap (1 : Fin 3) 2).symm 0) by
        rw [hs0]; rfl
    · exact show _ = ![0, frameZ1 D hD, frameZ2 D hD z] ((Equiv.swap (1 : Fin 3) 2).symm 1) by
        rw [hs1]; rfl
    · exact show _ = ![0, frameZ1 D hD, frameZ2 D hD z] ((Equiv.swap (1 : Fin 3) 2).symm 2) by
        rw [hs2]; rfl
  have hstart : graphicalFunction D hD G z α =
      threePointIntegral D G' 0 (frameZ2 D hD z) (frameZ1 D hD) α := by
    rw [graphicalFunction_def, threePointIntegral_def, threePointIntegral_def, hperm_pt]
    exact (threePointIntegral_permuteExternal D G (Equiv.swap 1 2)
      ![0, frameZ1 D hD, frameZ2 D hD z] α).symm
  rw [hstart, threePointIntegral_eq_smul_graphicalFunction hD hD2 G' hz2_ne U hU1 hU2 hint α]
  have hnorm_eq : ‖frameZ2 D hD z‖ = Real.sqrt ((z * starRingEnd ℂ z).re) := by
    have hsq := real_inner_self_eq_norm_sq (frameZ2 D hD z)
    rw [inner_frameZ2] at hsq
    rw [hsq, Real.sqrt_sq (norm_nonneg _)]
  have hnorm_rpow : ‖frameZ2 D hD z‖ ^ (-(2 * lambdaDim D * scalingWeight D G')) =
      ((z * starRingEnd ℂ z).re) ^ (-(lambdaDim D * scalingWeight D G)) := by
    rw [hnorm_eq, Real.sqrt_eq_rpow, ← Real.rpow_mul hzz_pos.le, scalingWeight_permuteExternal]
    congr 1; ring
  rw [hnorm_rpow]; congr 1
  simp_rw [graphicalFunction_eq_sum_pairTensor2 hD' G' hzinv_im hint, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hpulled : (∑ β : I → Fin D,
        (∏ i : I, U.symm (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) *
          (graphicalFunctionCoeff D hD G' z⁻¹ π *
            pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD z⁻¹] π β)) =
      graphicalFunctionCoeff D hD G' z⁻¹ π *
        ∑ β : I → Fin D, (∏ i : I, U.symm (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) *
          pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD z⁻¹] π β := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_; ring
  rw [hpulled, ← pairTensor2_linearIsometryEquiv U.symm ![frameZ1 D hD, frameZ2 D hD z⁻¹] π α]
  have hUvec : (fun k : Fin 2 ↦ U.symm (![frameZ1 D hD, frameZ2 D hD z⁻¹] k)) =
      fun k ↦ ‖frameZ2 D hD z‖⁻¹ • ![frameZ2 D hD z, frameZ1 D hD] k := by
    ext k μ; fin_cases k
    · change (U.symm (frameZ1 D hD)) μ = _; rw [← hU1, U.symm_apply_apply]; rfl
    · change (U.symm (frameZ2 D hD z⁻¹)) μ = _; rw [← hU2, U.symm_apply_apply]; rfl
  rw [hUvec, pairTensor2_smul_both]
  have hinv_pow : ‖frameZ2 D hD z‖⁻¹ ^ (π.slot0Count + π.slot1Count) =
      ((z * starRingEnd ℂ z).re) ^ (-((π.slot0Count + π.slot1Count : ℕ) : ℝ) / 2) := by
    rw [hnorm_eq, Real.sqrt_eq_rpow, ← Real.rpow_neg hzz_pos.le,
      ← Real.rpow_natCast _ (π.slot0Count + π.slot1Count), ← Real.rpow_mul hzz_pos.le]
    congr 1; ring
  rw [hinv_pow]; ring

/-- Spin-1 `1 ↔ z` transformation matrix $(z\bar z)^{-\lambda N_G - 1/2}
\begin{pmatrix}0 & 1 \\ 1 & 0\end{pmatrix}$ (`gft2.tex:881`). -/
def swap12Spin1Mat (D : ℕ) (N_G : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (((z * starRingEnd ℂ z).re) ^ (-(lambdaDim D * N_G + 1 / 2))) • !![0, 1; 1, 0]

/-- Spin-2 `1 ↔ z` transformation matrix (`\label{expermext}`, `gft2.tex:899`). -/
def swap12Spin2Mat (D : ℕ) (N_G : ℝ) (z : ℂ) : Matrix (Fin 5) (Fin 5) ℝ :=
  let pre := ((z * starRingEnd ℂ z).re) ^ (-(lambdaDim D * N_G + 1))
  let zz := (z * starRingEnd ℂ z).re
  pre • !![zz, 0, 0, 0, 0;
           0,  0, 0, 0, 1;
           0,  0, 0, 1, 0;
           0,  0, 1, 0, 0;
           0,  1, 0, 0, 0]

private lemma fin2Basis_pairTensor2_swap {D : ℕ} (v₀ v₁ : EuclideanSpace ℝ (Fin D))
    (α : Fin 2 → Fin D) :
    pairTensor2 ℝ ![v₁, v₀] fin2Basis0 α = pairTensor2 ℝ ![v₀, v₁] fin2Basis0 α ∧
    pairTensor2 ℝ ![v₁, v₀] fin2Basis1 α = pairTensor2 ℝ ![v₀, v₁] fin2Basis4 α ∧
    pairTensor2 ℝ ![v₁, v₀] fin2Basis2 α = pairTensor2 ℝ ![v₀, v₁] fin2Basis3 α ∧
    pairTensor2 ℝ ![v₁, v₀] fin2Basis3 α = pairTensor2 ℝ ![v₀, v₁] fin2Basis2 α ∧
    pairTensor2 ℝ ![v₁, v₀] fin2Basis4 α = pairTensor2 ℝ ![v₀, v₁] fin2Basis1 α := by
  have h1 : ∀ w : Fin 2 → EuclideanSpace ℝ (Fin D),
      pairTensor2 ℝ w fin2Basis1 α = w 0 (α 0) * w 0 (α 1) := fun w ↦ by
    have hpt : pairTensor ℝ fin2Basis1.pair fin2Basis1.involutive D α = 1 := by
      rw [pairTensor_eq_ite]; simp
    have hf : (Finset.univ.filter fun x : Fin 2 ↦ fin2Basis1.pair x = x) = Finset.univ := by
      ext x; simp
    rw [pairTensor2_def, hpt, one_mul, hf, Fin.prod_univ_two]; simp [fixedSlot_def]
  have h2 : ∀ w : Fin 2 → EuclideanSpace ℝ (Fin D),
      pairTensor2 ℝ w fin2Basis2 α = w 0 (α 0) * w 1 (α 1) := fun w ↦ by
    have hpt : pairTensor ℝ fin2Basis2.pair fin2Basis2.involutive D α = 1 := by
      rw [pairTensor_eq_ite]; simp
    have hf : (Finset.univ.filter fun x : Fin 2 ↦ fin2Basis2.pair x = x) = Finset.univ := by
      ext x; simp
    rw [pairTensor2_def, hpt, one_mul, hf, Fin.prod_univ_two]; simp [fixedSlot_def]
  have h3 : ∀ w : Fin 2 → EuclideanSpace ℝ (Fin D),
      pairTensor2 ℝ w fin2Basis3 α = w 1 (α 0) * w 0 (α 1) := fun w ↦ by
    have hpt : pairTensor ℝ fin2Basis3.pair fin2Basis3.involutive D α = 1 := by
      rw [pairTensor_eq_ite]; simp
    have hf : (Finset.univ.filter fun x : Fin 2 ↦ fin2Basis3.pair x = x) = Finset.univ := by
      ext x; simp
    rw [pairTensor2_def, hpt, one_mul, hf, Fin.prod_univ_two]; simp [fixedSlot_def]
  have h4 : ∀ w : Fin 2 → EuclideanSpace ℝ (Fin D),
      pairTensor2 ℝ w fin2Basis4 α = w 1 (α 0) * w 1 (α 1) := fun w ↦ by
    have hpt : pairTensor ℝ fin2Basis4.pair fin2Basis4.involutive D α = 1 := by
      rw [pairTensor_eq_ite]; simp
    have hf : (Finset.univ.filter fun x : Fin 2 ↦ fin2Basis4.pair x = x) = Finset.univ := by
      ext x; simp
    rw [pairTensor2_def, hpt, one_mul, hf, Fin.prod_univ_two]; simp [fixedSlot_def]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [pairTensor2_def, pairTensor2_def]
    have he : (Finset.univ.filter fun x : Fin 2 ↦ fin2Basis0.pair x = x) = ∅ := by
      ext i; fin_cases i <;> simp
    rw [he, Finset.prod_empty, Finset.prod_empty]
  · rw [h1, h4]; rfl
  · rw [h2, h3]; rfl
  · rw [h3, h2]; rfl
  · rw [h4, h1]; rfl

/-- Explicit spin-2 `1 ↔ z` coefficient transformation (`\label{expermext}`, `gft2.tex:893--902`).
-/
theorem graphicalFunction_swap12_spin2 {Vint E C : Type*} {D : ℕ} (hD : 2 ≤ D) (hD2 : D ≠ 2)
    [Fintype Vint] [Fintype E] [Fintype C] [DecidableEq C] (hD' : 3 ≤ D)
    (G : SpinFeynmanGraph (Fin 3) Vint E (Fin 2) C) {z : ℂ} (hz : z.im ≠ 0)
    (hint : ∀ β : Fin 2 → Fin D, Integrable (feynmanIntegrand D
      (permuteExternal G (Equiv.swap 1 2)) ![0, frameZ1 D hD, frameZ2 D hD z⁻¹] β))
    (α : Fin 2 → Fin D) :
    let G' := permuteExternal G (Equiv.swap 1 2)
    let c := graphicalFunctionCoeff D hD G' z⁻¹
    let M := swap12Spin2Mat D (scalingWeight D G) z
    let v : Fin 5 → ℝ := ![c fin2Basis0, c fin2Basis1, c fin2Basis2, c fin2Basis3, c fin2Basis4]
    graphicalFunction D hD G z α =
      (∑ j : Fin 5, M 0 j * v j) * pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD z] fin2Basis0 α +
      (∑ j : Fin 5, M 1 j * v j) * pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD z] fin2Basis1 α +
      (∑ j : Fin 5, M 2 j * v j) * pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD z] fin2Basis2 α +
      (∑ j : Fin 5, M 3 j * v j) * pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD z] fin2Basis3 α +
      (∑ j : Fin 5, M 4 j * v j) * pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD z] fin2Basis4 α := by
  have hD'' : 2 + Fintype.card (Fin 2) / 2 ≤ D := by
    simpa only [Fintype.card_fin, Nat.reduceDiv, Nat.reduceAdd] using hD'
  rw [graphicalFunction_swap12 hD hD2 hD'' G hz hint α]
  have hzz_pos : 0 < (z * starRingEnd ℂ z).re := by
    have hsq : (z * starRingEnd ℂ z).re = z.re ^ 2 + z.im ^ 2 := by simp; ring
    rw [hsq]; positivity
  have huniv : (Finset.univ : Finset (PairPartition2 (Fin 2))) =
      {fin2Basis0, fin2Basis1, fin2Basis2, fin2Basis3, fin2Basis4} := by
    ext ρ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> [left; right] <;> rfl
    have hp : ρ.pair = 1 ∨ ρ.pair = Equiv.swap 0 1 := by
      rcases hfin2 (ρ.pair 0) with h0 | h0
      · left; refine Equiv.ext fun i ↦ by
          fin_cases i
          · exact h0
          · rcases hfin2 (ρ.pair 1) with h1 | h1
            · exact absurd (by have h := congrArg ρ.pair h1; rwa [ρ.apply_apply, h0] at h)
                (by decide)
            · exact h1
      · right; refine Equiv.ext fun i ↦ by
          fin_cases i
          · exact h0
          · have h := congrArg ρ.pair h0; rw [ρ.apply_apply] at h; exact h.symm
    rcases hp with hp1 | hp01
    · right
      have hs0 := ρ.slot_eq_some_zero_or_one (x := 0) (by simp [hp1])
      have hs1 := ρ.slot_eq_some_zero_or_one (x := 1) (by simp [hp1])
      rcases hs0 with h0 | h0 <;> rcases hs1 with h1 | h1
      · left; exact PairPartition2.ext (by simp [hp1])
          (funext fun i ↦ by fin_cases i <;> simp [h0, h1])
      · right; left; exact PairPartition2.ext (by simp [hp1])
          (funext fun i ↦ by fin_cases i <;> simp [h0, h1])
      · right; right; left; exact PairPartition2.ext (by simp [hp1])
          (funext fun i ↦ by fin_cases i <;> simp [h0, h1])
      · right; right; right; exact PairPartition2.ext (by simp [hp1])
          (funext fun i ↦ by fin_cases i <;> simp [h0, h1])
    · left; refine PairPartition2.ext (by simp [hp01]) (funext fun i ↦ ?_)
      have hnone : ∀ x : Fin 2, ρ.slot x = none := by
        intro x
        cases h : ρ.slot x with
        | none => rfl
        | some a =>
          exfalso
          have hpx : ρ.pair x = x := ρ.pair_eq_self_of_slot_eq_some h
          rw [hp01] at hpx
          fin_cases x <;> exact absurd hpx (by decide)
      exact (hnone i).trans (fin2Basis0_slot i).symm
  have hne01 : fin2Basis0 ≠ fin2Basis1 := fun h ↦ by
    have := congrArg (fun ρ : PairPartition2 (Fin 2) ↦ ρ.pair 0) h; simp at this
  have hne02 : fin2Basis0 ≠ fin2Basis2 := fun h ↦ by
    have := congrArg (fun ρ : PairPartition2 (Fin 2) ↦ ρ.pair 0) h; simp at this
  have hne03 : fin2Basis0 ≠ fin2Basis3 := fun h ↦ by
    have := congrArg (fun ρ : PairPartition2 (Fin 2) ↦ ρ.pair 0) h; simp at this
  have hne04 : fin2Basis0 ≠ fin2Basis4 := fun h ↦ by
    have := congrArg (fun ρ : PairPartition2 (Fin 2) ↦ ρ.pair 0) h; simp at this
  have hne12 : fin2Basis1 ≠ fin2Basis2 := fun h ↦ by
    have := congrArg (fun ρ : PairPartition2 (Fin 2) ↦ ρ.slot 1) h; simp at this
  have hne13 : fin2Basis1 ≠ fin2Basis3 := fun h ↦ by
    have := congrArg (fun ρ : PairPartition2 (Fin 2) ↦ ρ.slot 0) h; simp at this
  have hne14 : fin2Basis1 ≠ fin2Basis4 := fun h ↦ by
    have := congrArg (fun ρ : PairPartition2 (Fin 2) ↦ ρ.slot 0) h; simp at this
  have hne23 : fin2Basis2 ≠ fin2Basis3 := fun h ↦ by
    have := congrArg (fun ρ : PairPartition2 (Fin 2) ↦ ρ.slot 0) h; simp at this
  have hne24 : fin2Basis2 ≠ fin2Basis4 := fun h ↦ by
    have := congrArg (fun ρ : PairPartition2 (Fin 2) ↦ ρ.slot 0) h; simp at this
  have hne34 : fin2Basis3 ≠ fin2Basis4 := fun h ↦ by
    have := congrArg (fun ρ : PairPartition2 (Fin 2) ↦ ρ.slot 1) h; simp at this
  rw [huniv, Finset.sum_insert (by simp [hne01, hne02, hne03, hne04]),
    Finset.sum_insert (by simp [hne12, hne13, hne14]),
    Finset.sum_insert (by simp [hne23, hne24]),
    Finset.sum_pair hne34]
  have hc0 : fin2Basis0.slot0Count + fin2Basis0.slot1Count = 0 := by
    simp [PairPartition2.slot0Count_def, PairPartition2.slot1Count_def]
  have hc1 : fin2Basis1.slot0Count + fin2Basis1.slot1Count = 2 := by
    simp [PairPartition2.slot0Count_def, PairPartition2.slot1Count_def]
  have hc2 : fin2Basis2.slot0Count + fin2Basis2.slot1Count = 2 := by
    rw [PairPartition2.slot0Count_def, PairPartition2.slot1Count_def]
    have f0 : (Finset.univ.filter fun x : Fin 2 ↦ fin2Basis2.slot x = some 0) = {0} := by
      ext i; fin_cases i <;> simp
    have f1 : (Finset.univ.filter fun x : Fin 2 ↦ fin2Basis2.slot x = some 1) = {1} := by
      ext i; fin_cases i <;> simp
    rw [f0, f1]; simp
  have hc3 : fin2Basis3.slot0Count + fin2Basis3.slot1Count = 2 := by
    rw [PairPartition2.slot0Count_def, PairPartition2.slot1Count_def]
    have f0 : (Finset.univ.filter fun x : Fin 2 ↦ fin2Basis3.slot x = some 0) = {1} := by
      ext i; fin_cases i <;> simp
    have f1 : (Finset.univ.filter fun x : Fin 2 ↦ fin2Basis3.slot x = some 1) = {0} := by
      ext i; fin_cases i <;> simp
    rw [f0, f1]; simp
  have hc4 : fin2Basis4.slot0Count + fin2Basis4.slot1Count = 2 := by
    simp [PairPartition2.slot0Count_def, PairPartition2.slot1Count_def]
  obtain ⟨ht0, ht1, ht2, ht3, ht4⟩ :=
    fin2Basis_pairTensor2_swap (frameZ1 D hD) (frameZ2 D hD z) α
  rw [hc0, hc1, hc2, hc3, hc4, ht0, ht1, ht2, ht3, ht4]
  have hrp1 : ((z * starRingEnd ℂ z).re) ^ (-(lambdaDim D * scalingWeight D G)) *
      ((z * starRingEnd ℂ z).re) ^ (-((2 : ℕ) : ℝ) / 2) =
      ((z * starRingEnd ℂ z).re) ^ (-(lambdaDim D * scalingWeight D G + 1)) := by
    rw [← Real.rpow_add hzz_pos]; congr 1; norm_num; ring
  have hrp0 : ((z * starRingEnd ℂ z).re) ^ (-(lambdaDim D * scalingWeight D G)) =
      ((z * starRingEnd ℂ z).re) ^ (-(lambdaDim D * scalingWeight D G + 1)) *
        (z * starRingEnd ℂ z).re := by
    rw [← Real.rpow_add_one hzz_pos.ne']; congr 1; ring
  let pre := ((z * starRingEnd ℂ z).re) ^ (-(lambdaDim D * scalingWeight D G + 1))
  let zz := (z * starRingEnd ℂ z).re
  let M := swap12Spin2Mat D (scalingWeight D G) z
  let c := graphicalFunctionCoeff D hD (permuteExternal G (Equiv.swap 1 2)) z⁻¹
  let v : Fin 5 → ℝ := ![c fin2Basis0, c fin2Basis1, c fin2Basis2, c fin2Basis3, c fin2Basis4]
  have hM00 : M 0 0 = pre * zz := by unfold M swap12Spin2Mat; rfl
  have hM01 : M 0 1 = 0 := (show M 0 1 = pre * 0 by unfold M swap12Spin2Mat; rfl).trans (mul_zero _)
  have hM02 : M 0 2 = 0 := (show M 0 2 = pre * 0 by unfold M swap12Spin2Mat; rfl).trans (mul_zero _)
  have hM03 : M 0 3 = 0 := (show M 0 3 = pre * 0 by unfold M swap12Spin2Mat; rfl).trans (mul_zero _)
  have hM04 : M 0 4 = 0 := (show M 0 4 = pre * 0 by unfold M swap12Spin2Mat; rfl).trans (mul_zero _)
  have hM10 : M 1 0 = 0 := (show M 1 0 = pre * 0 by unfold M swap12Spin2Mat; rfl).trans (mul_zero _)
  have hM11 : M 1 1 = 0 := (show M 1 1 = pre * 0 by unfold M swap12Spin2Mat; rfl).trans (mul_zero _)
  have hM12 : M 1 2 = 0 := (show M 1 2 = pre * 0 by unfold M swap12Spin2Mat; rfl).trans (mul_zero _)
  have hM13 : M 1 3 = 0 := (show M 1 3 = pre * 0 by unfold M swap12Spin2Mat; rfl).trans (mul_zero _)
  have hM14 : M 1 4 = pre :=
    (show M 1 4 = pre * 1 by unfold M swap12Spin2Mat; rfl).trans (mul_one _)
  have hM20 : M 2 0 = 0 := (show M 2 0 = pre * 0 by unfold M swap12Spin2Mat; rfl).trans (mul_zero _)
  have hM21 : M 2 1 = 0 := (show M 2 1 = pre * 0 by unfold M swap12Spin2Mat; rfl).trans (mul_zero _)
  have hM22 : M 2 2 = 0 := (show M 2 2 = pre * 0 by unfold M swap12Spin2Mat; rfl).trans (mul_zero _)
  have hM23 : M 2 3 = pre :=
    (show M 2 3 = pre * 1 by unfold M swap12Spin2Mat; rfl).trans (mul_one _)
  have hM24 : M 2 4 = 0 := (show M 2 4 = pre * 0 by unfold M swap12Spin2Mat; rfl).trans (mul_zero _)
  have hM30 : M 3 0 = 0 := (show M 3 0 = pre * 0 by unfold M swap12Spin2Mat; rfl).trans (mul_zero _)
  have hM31 : M 3 1 = 0 := (show M 3 1 = pre * 0 by unfold M swap12Spin2Mat; rfl).trans (mul_zero _)
  have hM32 : M 3 2 = pre :=
    (show M 3 2 = pre * 1 by unfold M swap12Spin2Mat; rfl).trans (mul_one _)
  have hM33 : M 3 3 = 0 := (show M 3 3 = pre * 0 by unfold M swap12Spin2Mat; rfl).trans (mul_zero _)
  have hM34 : M 3 4 = 0 := (show M 3 4 = pre * 0 by unfold M swap12Spin2Mat; rfl).trans (mul_zero _)
  have hM40 : M 4 0 = 0 := (show M 4 0 = pre * 0 by unfold M swap12Spin2Mat; rfl).trans (mul_zero _)
  have hM41 : M 4 1 = pre :=
    (show M 4 1 = pre * 1 by unfold M swap12Spin2Mat; rfl).trans (mul_one _)
  have hM42 : M 4 2 = 0 := (show M 4 2 = pre * 0 by unfold M swap12Spin2Mat; rfl).trans (mul_zero _)
  have hM43 : M 4 3 = 0 := (show M 4 3 = pre * 0 by unfold M swap12Spin2Mat; rfl).trans (mul_zero _)
  have hM44 : M 4 4 = 0 := (show M 4 4 = pre * 0 by unfold M swap12Spin2Mat; rfl).trans (mul_zero _)
  have hv0 : v 0 = c fin2Basis0 := rfl
  have hv1 : v 1 = c fin2Basis1 := rfl
  have hv2 : v 2 = c fin2Basis2 := rfl
  have hv3 : v 3 = c fin2Basis3 := rfl
  have hv4 : v 4 = c fin2Basis4 := rfl
  dsimp only
  simp only [Fin.sum_univ_five]
  change ((z * starRingEnd ℂ z).re) ^ (-(lambdaDim D * scalingWeight D G)) *
      (c fin2Basis0 * ((z * starRingEnd ℂ z).re) ^ (-((0 : ℕ) : ℝ) / 2) *
          pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD z] fin2Basis0 α +
        (c fin2Basis1 * ((z * starRingEnd ℂ z).re) ^ (-((2 : ℕ) : ℝ) / 2) *
            pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD z] fin2Basis4 α +
          (c fin2Basis2 * ((z * starRingEnd ℂ z).re) ^ (-((2 : ℕ) : ℝ) / 2) *
              pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD z] fin2Basis3 α +
            (c fin2Basis3 * ((z * starRingEnd ℂ z).re) ^ (-((2 : ℕ) : ℝ) / 2) *
                pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD z] fin2Basis2 α +
              c fin2Basis4 * ((z * starRingEnd ℂ z).re) ^ (-((2 : ℕ) : ℝ) / 2) *
                pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD z] fin2Basis1 α)))) =
    (M 0 0 * v 0 + M 0 1 * v 1 + M 0 2 * v 2 + M 0 3 * v 3 + M 0 4 * v 4) *
        pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD z] fin2Basis0 α +
      (M 1 0 * v 0 + M 1 1 * v 1 + M 1 2 * v 2 + M 1 3 * v 3 + M 1 4 * v 4) *
        pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD z] fin2Basis1 α +
      (M 2 0 * v 0 + M 2 1 * v 1 + M 2 2 * v 2 + M 2 3 * v 3 + M 2 4 * v 4) *
        pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD z] fin2Basis2 α +
      (M 3 0 * v 0 + M 3 1 * v 1 + M 3 2 * v 2 + M 3 3 * v 3 + M 3 4 * v 4) *
        pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD z] fin2Basis3 α +
      (M 4 0 * v 0 + M 4 1 * v 1 + M 4 2 * v 2 + M 4 3 * v 3 + M 4 4 * v 4) *
        pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD z] fin2Basis4 α
  rw [hM00, hM01, hM02, hM03, hM04, hM10, hM11, hM12, hM13, hM14, hM20, hM21, hM22, hM23, hM24,
    hM30, hM31, hM32, hM33, hM34, hM40, hM41, hM42, hM43, hM44, hv0, hv1, hv2, hv3, hv4]
  simp only [Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, mul_one]
  linear_combination
    c fin2Basis0 * pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD z] fin2Basis0 α * hrp0 +
    c fin2Basis1 * pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD z] fin2Basis4 α * hrp1 +
    c fin2Basis2 * pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD z] fin2Basis3 α * hrp1 +
    c fin2Basis3 * pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD z] fin2Basis2 α * hrp1 +
    c fin2Basis4 * pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD z] fin2Basis1 α * hrp1

/-- The swaps $0 \leftrightarrow 1$ and $1 \leftrightarrow z$ generate
$S_3 = \mathrm{Perm}(\mathrm{Fin}\,3)$ (`gft2.tex:905`). -/
theorem perm_fin3_eq_closure_swap01_swap12 :
    Subgroup.closure ({Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2} : Set (Equiv.Perm (Fin 3))) =
      ⊤ := by
  rw [eq_top_iff]; intro σ _
  let H := Subgroup.closure ({Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2} :
    Set (Equiv.Perm (Fin 3)))
  have s01 : Equiv.swap (0 : Fin 3) 1 ∈ H := Subgroup.subset_closure (by simp)
  have s12 : Equiv.swap (1 : Fin 3) 2 ∈ H := Subgroup.subset_closure (by simp)
  have s02 : Equiv.swap (0 : Fin 3) 2 ∈ H := by
    have heq : Equiv.swap (0 : Fin 3) 2 =
        Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
    rw [heq]; exact H.mul_mem (H.mul_mem s01 s12) s01
  have c012 : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ∈ H := H.mul_mem s01 s12
  have c021 : Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 ∈ H := H.mul_mem s12 s01
  have hc : σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 1 2 ∨ σ = Equiv.swap 0 2 ∨
      σ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ σ = Equiv.swap 1 2 * Equiv.swap 0 1 := by
    have h0 : σ 0 = 0 ∨ σ 0 = 1 ∨ σ 0 = 2 := by omega
    have h1 : σ 1 = 0 ∨ σ 1 = 1 ∨ σ 1 = 2 := by omega
    have h2 : σ 2 = 0 ∨ σ 2 = 1 ∨ σ 2 = 2 := by omega
    have h01 : σ 0 ≠ σ 1 := fun h ↦ by have := σ.injective h; omega
    have h02 : σ 0 ≠ σ 2 := fun h ↦ by have := σ.injective h; omega
    have h12 : σ 1 ≠ σ 2 := fun h ↦ by have := σ.injective h; omega
    have eq_of_vals : ∀ τ : Equiv.Perm (Fin 3),
        σ 0 = τ 0 → σ 1 = τ 1 → σ 2 = τ 2 → σ = τ := fun τ a0 a1 a2 ↦
      Equiv.ext fun x ↦ by match x with | 0 => exact a0 | 1 => exact a1 | 2 => exact a2
    rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;>
      rcases h2 with h2 | h2 | h2 <;>
      first
      | exact False.elim (h01 (h0.trans h1.symm))
      | exact False.elim (h02 (h0.trans h2.symm))
      | exact False.elim (h12 (h1.trans h2.symm))
      | exact Or.inl (eq_of_vals 1 (by rw [h0]; decide) (by rw [h1]; decide) (by rw [h2]; decide))
      | exact Or.inr (Or.inl (eq_of_vals (Equiv.swap 0 1)
          (by rw [h0]; decide) (by rw [h1]; decide) (by rw [h2]; decide)))
      | exact Or.inr (Or.inr (Or.inl (eq_of_vals (Equiv.swap 1 2)
          (by rw [h0]; decide) (by rw [h1]; decide) (by rw [h2]; decide))))
      | exact Or.inr (Or.inr (Or.inr (Or.inl (eq_of_vals (Equiv.swap 0 2)
          (by rw [h0]; decide) (by rw [h1]; decide) (by rw [h2]; decide)))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (eq_of_vals
          (Equiv.swap 0 1 * Equiv.swap 1 2)
          (by rw [h0]; decide) (by rw [h1]; decide) (by rw [h2]; decide))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (eq_of_vals
          (Equiv.swap 1 2 * Equiv.swap 0 1)
          (by rw [h0]; decide) (by rw [h1]; decide) (by rw [h2]; decide))))))
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact H.one_mem
  · exact s01
  · exact s12
  · exact s02
  · exact c012
  · exact c021

/-! ### Section 7.3: Product factorization (`\label{sectproduct}`) -/

/-- Product factorization of graphical functions upon removing external vertices `{0, 1, z}`
(`gft2.tex:908--914`). -/
theorem graphicalFunction_disjointUnionGraph {Vint₁ Vint₂ E₁ E₂ I₁ I₂ C₁ C₂ : Type*}
    {D : ℕ} (hD : 2 ≤ D) [Fintype Vint₁] [Fintype Vint₂] [Fintype E₁] [Fintype E₂]
    [Fintype C₁] [DecidableEq C₁] [Fintype C₂] [DecidableEq C₂]
    (G₁ : SpinFeynmanGraph (Fin 3) Vint₁ E₁ I₁ C₁)
    (G₂ : SpinFeynmanGraph (Fin 3) Vint₂ E₂ I₂ C₂)
    (z : ℂ) (α₁ : I₁ → Fin D) (α₂ : I₂ → Fin D) :
    graphicalFunction D hD (disjointUnionGraph G₁ G₂) z (Sum.elim α₁ α₂) =
      graphicalFunction D hD G₁ z α₁ * graphicalFunction D hD G₂ z α₂ := by
  rw [graphicalFunction_def, graphicalFunction_def, graphicalFunction_def,
    threePointIntegral_def, threePointIntegral_def, threePointIntegral_def]
  exact feynmanIntegral_disjointUnionGraph D G₁ G₂ ![0, frameZ1 D hD, frameZ2 D hD z] α₁ α₂

/-- Product factorization with shared contracted indices $K$ eliminated from $\beta_1, \beta_2$
(`gft2.tex:912--914`). -/
theorem graphicalFunction_disjointUnion_contract {Vint₁ Vint₂ E₁ E₂ I₁ I₂ K C₁ C₂ : Type*}
    {D : ℕ} (hD : 2 ≤ D) [Fintype Vint₁] [Fintype Vint₂] [Fintype E₁] [Fintype E₂]
    [Fintype K] [DecidableEq K] [Fintype C₁] [DecidableEq C₁] [Fintype C₂] [DecidableEq C₂]
    (G₁ : SpinFeynmanGraph (Fin 3) Vint₁ E₁ (I₁ ⊕ K) C₁)
    (G₂ : SpinFeynmanGraph (Fin 3) Vint₂ E₂ (I₂ ⊕ K) C₂)
    (z : ℂ) (α₁ : I₁ → Fin D) (α₂ : I₂ → Fin D) :
    (∑ γ : K → Fin D, graphicalFunction D hD (disjointUnionGraph G₁ G₂) z
        (Sum.elim (Sum.elim α₁ γ) (Sum.elim α₂ γ))) =
      ∑ γ : K → Fin D, graphicalFunction D hD G₁ z (Sum.elim α₁ γ) *
        graphicalFunction D hD G₂ z (Sum.elim α₂ γ) := by
  refine Finset.sum_congr rfl fun γ _ ↦
    graphicalFunction_disjointUnionGraph hD G₁ G₂ z (Sum.elim α₁ γ) (Sum.elim α₂ γ)

end Papers.arxiv_2504_05850
end
