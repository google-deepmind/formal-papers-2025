module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim L. Alderson, "When Arcs Extend
   Uniquely: A Higher-Dimensional Generalization of Barlotti's Result", arXiv:2511.06193,
   https://arxiv.org/abs/2511.06193, DOI: https://doi.org/10.1007/s10623-026-01807-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06193.PlanarAndLongArcs
public import Mathlib.FieldTheory.Finite.GaloisField

import PaperLib.Combinatorics.Design.ProjectiveArc.Barlotti
import PaperLib.Combinatorics.Design.ProjectiveArc.Denniston
import PaperLib.Combinatorics.Design.ProjectiveArc.PlanarIncidence
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Unique Extension of Near-Maximal Arcs in Higher-Dimensional Projective Spaces

Formalizes Lemma 4 (`lem_main_result`), Caffiero–Barlotti–Thas maximal-arc nonexistence for
`4 ≤ k` (`not_isMaximalProjectiveArc_of_four_le`), the inductive quotient-line and quotient-plane
extension (`exists_unique_secant_avoiding_extension`), Corollary 1
(`cor_barlotti_bound_on_maxProjectiveArcSize`), the sharp `4 ≤ k` bound
(`maxProjectiveArcSize_le_near_maximal_pred_of_four_le`), and `𝔽₈` counterexample/witnesses from
Tim L. Alderson, `arXiv:2511.06193v1` (lines 146–180), under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2511_06193
open scoped LinearAlgebra.Projectivization
open Projectivization PaperLib.Projectivization

section PencilsAndQuotientTransport
variable {F : Type*} [Field F] [Finite F]

private lemma exists_unique_pos_of_sum_eq_one {α : Type*} (s : Finset α) (f : α → ℕ)
    (hsum : ∑ x ∈ s, f x = 1) : ∃ x₀ ∈ s, f x₀ = 1 ∧ ∀ x ∈ s, x ≠ x₀ → f x = 0 := by
  classical
  obtain ⟨x₀, hx₀s, hx₀pos⟩ : ∃ x₀ ∈ s, 0 < f x₀ := by
    by_contra hnone; push Not at hnone
    have := Finset.sum_eq_zero fun x hx ↦ Nat.eq_zero_of_le_zero (hnone x hx); omega
  have hx₀le : f x₀ ≤ 1 := by
    have := Finset.single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) hx₀s; omega
  refine ⟨x₀, hx₀s, by omega, fun x hxs hxne ↦ ?_⟩
  have h2 : f x₀ + f x ≤ ∑ y ∈ s, f y := by
    rw [← Finset.sum_pair hxne.symm]; exact Finset.sum_le_sum_of_subset
      (Finset.insert_subset_iff.mpr ⟨hx₀s, Finset.singleton_subset_iff.mpr hxs⟩)
  omega
private lemma codim2_pencil_equiv {k n s : ℕ} (hk : 3 ≤ k) {K : Set (ℙ F (Fin k → F))}
    (hK : IsProjectiveArc K n (k + s - 1)) (hgt : s * (Nat.card F + 1) + k - 1 < n)
    {S : Set (ℙ F (Fin k → F))} (hSK : S ⊆ K) (hScard : S.ncard = k - 2) :
    ∃ (e : {H : Projectivization.Subspace F (Fin k → F) // IsProjectiveHyperplane H ∧ S ⊆ H} ≃
        Fin (Nat.card F + 1)) (f : Fin (Nat.card F + 1) → ℕ),
      (∀ i, f i + (k - 2) = (K ∩ ((e.symm i).1 : Set _)).ncard ∧ f i ≤ s + 1) ∧
      (∑ i, f i) + (k - 2) = n := by
  classical
  have hK_iff := isProjectiveArc_iff.mp hK; have : Finite (Fin k → F) := Module.finite_of_finite F
  let _ : Fintype (ℙ F (Fin k → F)) := Fintype.ofFinite _
  obtain ⟨hW_dim, hKW⟩ :=
    finrank_span_eq_ncard_of_subset_of_isProjectiveArc_of_gt hk hK hgt hSK (by omega)
  let W := (Subspace.span S).submodule
  have hW_proj : W.projectivization = Subspace.span S := Subspace.submodule.symm_apply_apply _
  have hcodim : Module.finrank F W + 2 = Module.finrank F (Fin k → F) := by
    rw [Module.finrank_fin_fun, hW_dim, hScard]; omega
  have : Finite ((Fin k → F) ⧸ W) := Module.finite_of_finite F
  let _ : Fintype (ℙ F ((Fin k → F) ⧸ W)) := Fintype.ofFinite _
  have hcard : Fintype.card (ℙ F ((Fin k → F) ⧸ W)) = Nat.card F + 1 := by
    rw [← Nat.card_eq_fintype_card]; apply card_of_finrank_two F
    have := W.finrank_quotient_add_finrank; omega
  let eS : {H : Projectivization.Subspace F (Fin k → F) // IsProjectiveHyperplane H ∧ S ⊆ H} ≃
      {H : Projectivization.Subspace F (Fin k → F) |
        IsProjectiveHyperplane H ∧ W.projectivization ≤ H} :=
    Equiv.subtypeEquivRight fun H ↦ and_congr_right fun _ ↦ by
      rw [hW_proj, Subspace.span_le_subspace_iff]
  let eQ := hyperplaneThroughCodim2Equiv (F := F) (V := Fin k → F) hcodim
  let eF := Fintype.equivFinOfCardEq hcard; let M := pointMultisetOfSet K
  have hW_ncard : (K ∩ (W.projectivization : Set _)).ncard = k - 2 := by rw [hW_proj, hKW, hScard]
  refine ⟨(eS.trans eQ).trans eF, fun i ↦ (M.project W) (eF.symm i), fun i ↦ ?_, ?_⟩
  · dsimp only; have hev := hyperplaneThroughCodim2Equiv_eval K hcodim (eF.symm i)
    have hle := hK_iff.2.2.2.1 _ (eQ.symm (eF.symm i)).2.1; rw [hW_ncard] at hev
    change (M.project W) (eF.symm i) + (k - 2) =
      (K ∩ ((eQ.symm (eF.symm i)).1 : Set _)).ncard at hev
    exact ⟨hev, by omega⟩
  · rw [Equiv.sum_comp eF.symm (M.project W), ← TauCeti.PointMultiset.card_eq_sum]
    have hca := M.card_project_add (K := W)
    rwa [card_pointMultisetOfSet, evalSubspace_pointMultisetOfSet, hW_ncard, hK_iff.2.2.1] at hca

/-- **Quotient-pencil tangent uniqueness**: for `3 ≤ k`, every `(k - 2)`-subset `S ⊆ K` of an
`((s + 1)(q + 1) + k - 3, k + s - 1)`-arc `K` lies in a unique tangent hyperplane `H₀` (meeting `K`
in `k + s - 2` points), and every other hyperplane `H ≠ H₀` through `S` is secant. -/
theorem exists_unique_tangent_of_subset_of_isProjectiveArc {k s : ℕ} {K : Set (ℙ F (Fin k → F))}
    (hk : 3 ≤ k) (hK : IsProjectiveArc K ((s + 1) * (Nat.card F + 1) + k - 3) (k + s - 1))
    {S : Set (ℙ F (Fin k → F))} (hSK : S ⊆ K) (hScard : S.ncard = k - 2) :
    ∃! H₀ : Projectivization.Subspace F (Fin k → F),
      IsProjectiveHyperplane H₀ ∧ S ⊆ H₀ ∧ IsTangentHyperplane K (k + s - 1) H₀ ∧
      (K ∩ H₀).ncard = k + s - 2 ∧
      ∀ H : Projectivization.Subspace F (Fin k → F),
        IsProjectiveHyperplane H → S ⊆ H → H ≠ H₀ →
        IsSecantHyperplane K (k + s - 1) H := by
  have hq2 : 2 ≤ Nat.card F := Finite.one_lt_card
  obtain ⟨e, f, hf, hsum⟩ := codim2_pencil_equiv hk hK (by rw [Nat.add_one_mul]; omega) hSK hScard
  have hgap : ∑ i : Fin (Nat.card F + 1), (s + 1 - f i) = 1 := by
    have h1 := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ ↦ Nat.sub_add_cancel (hf i).2
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_comm (Nat.card F + 1)] at h1
    have : 3 ≤ (s + 1) * (Nat.card F + 1) := by nlinarith
    omega
  obtain ⟨i₀, -, hi₀, huniq⟩ := exists_unique_pos_of_sum_eq_one Finset.univ _ hgap
  let H₀ := (e.symm i₀).1
  have hH₀_eval : (K ∩ H₀).ncard = k + s - 2 := by
    dsimp only [H₀]; have := (hf i₀).1; have := (hf i₀).2; omega
  have hsec : ∀ H : Projectivization.Subspace F (Fin k → F),
      IsProjectiveHyperplane H → S ⊆ H → H ≠ H₀ →
      IsSecantHyperplane K (k + s - 1) H := fun H hH hSH hne ↦ by
    let i := e ⟨H, hH, hSH⟩
    have hz := huniq i (Finset.mem_univ i)
      (fun heq ↦ hne (by simpa [i, H₀] using congrArg (e.symm · |>.1) heq))
    have hev := (hf i).1; have hle := (hf i).2; rw [show (e.symm i).1 = H by simp [i]] at hev
    exact isSecantHyperplane_iff.mpr ⟨hH, by omega⟩
  refine ⟨H₀, ⟨(e.symm i₀).2.1, (e.symm i₀).2.2,
    isTangentHyperplane_iff.mpr ⟨(e.symm i₀).2.1, by omega, by omega⟩, hH₀_eval, hsec⟩, ?_⟩
  rintro H ⟨hH, hSH, hHtan, -, -⟩; by_contra hne
  exact absurd (isSecantHyperplane_iff.mp (hsec H hH hSH hne)).2
    (ne_of_lt (isTangentHyperplane_iff.mp hHtan).2.2)

/-- For `3 ≤ k` and `(s + 1)(q + 1) + k - 3 ≤ n`, every `(≤ k - 2)`-subset `S ⊆ K` of an
`(n, k + s - 1)`-arc `K` lies in a secant hyperplane of `K`. -/
theorem exists_secant_containing_subset_of_isProjectiveArc {k n s : ℕ} {K : Set (ℙ F (Fin k → F))}
    (hk : 3 ≤ k) (hK : IsProjectiveArc K n (k + s - 1))
    (hge : (s + 1) * (Nat.card F + 1) + k - 3 ≤ n) {S : Set (ℙ F (Fin k → F))} (hSK : S ⊆ K)
    (hScard : S.ncard ≤ k - 2) :
    ∃ H : Projectivization.Subspace F (Fin k → F), IsSecantHyperplane K (k + s - 1) H ∧ S ⊆ H := by
  have : Finite (Fin k → F) := Module.finite_of_finite F
  have hq2 : 2 ≤ Nat.card F := Finite.one_lt_card
  have hrem : k - 2 - S.ncard ≤ (K \ S).ncard := by
    have hdisj : Disjoint S (K \ S) := Set.disjoint_iff.mpr fun P ⟨hPS, hPd⟩ ↦ hPd.2 hPS
    have hc := Set.ncard_union_eq hdisj (Set.toFinite S) (Set.toFinite _)
    rw [Set.union_sdiff_cancel hSK, (isProjectiveArc_iff.mp hK).2.2.1] at hc
    have : 3 ≤ (s + 1) * (Nat.card F + 1) := by nlinarith
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Set.exists_subset_card_eq (s := K \ S) hrem
  have hST : Disjoint S T := Set.disjoint_iff.mpr fun P ⟨hPS, hPT⟩ ↦ (hTsub hPT).2 hPS
  have hS'card : (S ∪ T).ncard = k - 2 := by
    rw [Set.ncard_union_eq hST (Set.toFinite S) (Set.toFinite T), hTcard]; omega
  obtain ⟨e, f, hf, hsum⟩ := codim2_pencil_equiv hk hK (by rw [Nat.add_one_mul] at hge; omega)
    (Set.union_subset hSK (hTsub.trans Set.sdiff_subset)) hS'card
  obtain ⟨i, hi⟩ : ∃ i, s + 1 ≤ f i := by
    by_contra hnone; push Not at hnone
    have hle := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ Nat.lt_succ_iff.mp (hnone i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm] at hle
    have h1 : 1 ≤ (s + 1) * (Nat.card F + 1) := by nlinarith
    rw [Nat.add_one_mul] at hge h1; omega
  have hev := (hf i).1; have hle := (hf i).2
  exact ⟨(e.symm i).1, isSecantHyperplane_iff.mpr ⟨(e.symm i).2.1, by omega⟩,
    Set.subset_union_left.trans (e.symm i).2.2⟩
omit [Finite F] in
private lemma ncard_mapEquiv_inter_subspaceMap {V W : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (e : V ≃ₗ[F] W) (K : Set (ℙ F V))
    (H : Projectivization.Subspace F V) :
    (mapEquiv e '' K ∩ (Subspace.map e.toLinearMap e.injective H : Set _)).ncard =
      (K ∩ H).ncard := by
  have heq : (Subspace.map e.toLinearMap e.injective H : Set _) = mapEquiv e '' (H : Set _) :=
    Set.ext fun y ↦ by simp only [SetLike.mem_coe, Subspace.mem_map_iff, mapEquiv_apply]; rfl
  rw [heq, ← Set.image_inter (mapEquiv e).injective,
    Set.ncard_image_of_injective _ (mapEquiv e).injective]
omit [Finite F] in
private lemma existsUnique_notMem_secant_of_mapEquiv {V W : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (e : V ≃ₗ[F] W) {K : Set (ℙ F V)} {r : ℕ}
    (h : ∃! y : ℙ F W, y ∉ mapEquiv e '' K ∧
      ∀ H'', IsSecantHyperplane (mapEquiv e '' K) r H'' → y ∉ H'') :
    ∃! x : ℙ F V, x ∉ K ∧ ∀ H', IsSecantHyperplane K r H' → x ∉ H' := by
  obtain ⟨y₀, ⟨hy₀_not, hy₀_sec⟩, hy₀_uniq⟩ := h
  refine ⟨(mapEquiv e).symm y₀, ⟨fun hm ↦ hy₀_not ⟨_, hm, (mapEquiv e).apply_symm_apply _⟩,
    fun H' hH' hm ↦ hy₀_sec (Subspace.map e.toLinearMap e.injective H')
      ((isSecantHyperplane_map_iff e K r H').mpr hH')
      (by rw [← (mapEquiv e).apply_symm_apply y₀, mapEquiv_apply, Subspace.mem_map_iff]
          exact ⟨_, hm, rfl⟩)⟩, fun x ⟨hx_not, hx_sec⟩ ↦ ?_⟩
  have hx_map : ∀ H'', IsSecantHyperplane (mapEquiv e '' K) r H'' → mapEquiv e x ∉ H'' :=
    fun H'' hH'' hm ↦ by
      let H' := Subspace.comap e.toLinearMap e.injective H''
      have hH''_eq : H'' = Subspace.map e.toLinearMap e.injective H' :=
        Subspace.submodule.injective (by
          rw [Subspace.submodule_map, Subspace.submodule_comap, Submodule.map_comap_eq,
            LinearMap.range_eq_top.mpr e.surjective, top_inf_eq])
      rw [hH''_eq] at hH'' hm; rw [mapEquiv_apply, Subspace.mem_map_iff] at hm
      rcases hm with ⟨z, hz, hzeq⟩
      exact hx_sec H' ((isSecantHyperplane_map_iff e K r H').mp hH'')
        ((mapEquiv e).injective hzeq ▸ hz)
  exact (mapEquiv e).symm_apply_apply x ▸ congrArg (mapEquiv e).symm (hy₀_uniq (mapEquiv e x)
    ⟨fun ⟨w, hw, hweq⟩ ↦ hx_not ((mapEquiv e).injective hweq ▸ hw), hx_map⟩)
private noncomputable def quotToFinEquiv {k d m : ℕ} {W : Submodule F (Fin k → F)}
    (hW : Module.finrank F W = d) (hdm : d + m = k) : ((Fin k → F) ⧸ W) ≃ₗ[F] (Fin m → F) :=
  LinearEquiv.ofFinrankEq _ _ (by
    have hq := W.finrank_quotient_add_finrank
    rw [Module.finrank_fin_fun, hW] at hq; rw [Module.finrank_fin_fun]; omega)
private lemma ncard_quotient_hyperplane_eq {k n s d : ℕ} {K : Set (ℙ F (Fin k → F))}
    (hk : 3 ≤ k) (hK : IsProjectiveArc K n (k + s - 1))
    (hgt : s * (Nat.card F + 1) + k - 1 < n) {Λ : Projectivization.Subspace F (Fin k → F)}
    (hWdim : Module.finrank F Λ.submodule = d) (hd : d + 3 ≤ k)
    (hKW : (K ∩ (Λ : Set (ℙ F (Fin k → F)))).ncard = d)
    {H : Projectivization.Subspace F (Fin k → F)} (hΛH : Λ ≤ H) :
    have : Nonempty (ℙ F ((Fin k → F) ⧸ Λ.submodule)) :=
      nonempty_quotient_projectivization (by rw [Module.finrank_fin_fun]; omega)
    ((linearProjection Λ.submodule.mkQ '' (K \ (Λ : Set _))) ∩
        (quotientSubspaceOrderIso Λ ⟨H, hΛH⟩ : Set _)).ncard + d = (K ∩ H).ncard := by
  intro _; have : Finite (Fin k → F) := Module.finite_of_finite F
  have hWlt : Module.finrank F Λ.submodule < Module.finrank F (Fin k → F) := by
    rw [Module.finrank_fin_fun]; omega
  have hΛ_proj : Λ.submodule.projectivization = Λ := Subspace.submodule.symm_apply_apply Λ
  have hKW' : (K ∩ (Λ.submodule.projectivization : Set _)).ncard = d := hΛ_proj.symm ▸ hKW
  have hinj : Set.InjOn (linearProjection Λ.submodule.mkQ)
      (K \ (Λ.submodule.projectivization : Set _)) :=
    injOn_linearProjection_sdiff (Set.toFinite K) hWlt hKW' fun x _ ↦ by
      have hg := Submodule.finrank_sup_add_finrank_inf_eq x.submodule Λ.submodule
      rw [x.finrank_submodule, hWdim] at hg
      exact (ncard_inter_le_finrank_of_isProjectiveArc_of_gt hk hK hgt (by omega)).trans (by omega)
  let H' := quotientSubspaceOrderIso Λ ⟨H, hΛH⟩
  have hnc := ncard_inter_hyperplane_linearProjection_sdiff (Set.toFinite K) hWlt hKW' hinj H'
  have hH_eq : (((Submodule.quotPointEquiv Λ.submodule).symm H'.submodule :
      Submodule F _).projectivization) = H := Subspace.submodule.injective <| by
    rw [Subspace.submodule.apply_symm_apply, submodule_quotientSubspaceOrderIso_apply Λ ⟨H, hΛH⟩]
    exact congrArg Subtype.val ((Submodule.quotPointEquiv Λ.submodule).symm_apply_apply
      ⟨H.submodule, Subspace.submodule.monotone hΛH⟩)
  rwa [hH_eq, hΛ_proj] at hnc
private lemma quotient_arc_of_subset {k n s d : ℕ} (hd : d + 3 ≤ k) {K : Set (ℙ F (Fin k → F))}
    (hK : IsProjectiveArc K n (k + s - 1)) (hge : (s + 1) * (Nat.card F + 1) + k - 3 ≤ n)
    {S : Set (ℙ F (Fin k → F))} (hSK : S ⊆ K) (hScard : S.ncard = d) :
    let Λ := Subspace.span S
    ∃ hWdim : Module.finrank F Λ.submodule = d,
      K ∩ (Λ : Set _) = S ∧ (K ∩ (Λ : Set _)).ncard = d ∧
      have : Nonempty (ℙ F ((Fin k → F) ⧸ Λ.submodule)) :=
        nonempty_quotient_projectivization (by rw [Module.finrank_fin_fun, hWdim]; omega)
      IsProjectiveArc (linearProjection Λ.submodule.mkQ '' (K \ (Λ : Set _)))
        (n - d) (k - d + s - 1) := by
  have : Finite (Fin k → F) := Module.finite_of_finite F
  have hq2 : 2 ≤ Nat.card F := Finite.one_lt_card
  have hgt : s * (Nat.card F + 1) + k - 1 < n := by rw [Nat.add_one_mul] at hge; omega
  let Λ := Subspace.span S
  have hΛ_proj : Λ.submodule.projectivization = Λ := Subspace.submodule.symm_apply_apply Λ
  obtain ⟨hWdim₀, hKΛ⟩ := finrank_span_eq_ncard_of_subset_of_isProjectiveArc_of_gt
    (by omega) hK hgt hSK (by omega)
  have hWdim : Module.finrank F Λ.submodule = d := hWdim₀.trans hScard
  have hKW : (K ∩ (Λ : Set _)).ncard = d := by
    change (K ∩ (Subspace.span S : Set _)).ncard = d; rw [hKΛ, hScard]
  obtain ⟨Hsec, hHsec, hSHsec⟩ := exists_secant_containing_subset_of_isProjectiveArc
    (by omega) hK hge hSK (by omega)
  have hΛHsec : Λ.submodule.projectivization ≤ Hsec := by
    rwa [hΛ_proj, Subspace.span_le_subspace_iff]
  refine ⟨hWdim, hKΛ, hKW, ?_⟩; intro _
  simpa only [show K \ (Λ.submodule.projectivization : Set _) = K \ (Λ : Set _) by rw [hΛ_proj]]
    using isProjectiveArc_quotient_of_gt (by omega) hK hgt hWdim hd
      (hΛ_proj.symm ▸ hKW) ⟨Hsec, hHsec, hΛHsec⟩
private lemma exists_point_quotient_arc {k n s : ℕ} (hk : 4 ≤ k) {K : Set (ℙ F (Fin k → F))}
    (hK : IsProjectiveArc K n (k + s - 1)) (hge : (s + 1) * (Nat.card F + 1) + k - 3 ≤ n)
    {P : ℙ F (Fin k → F)} (hPK : P ∈ K) :
    ∃ K' : Set (ℙ F (Fin (k - 1) → F)), IsProjectiveArc K' (n - 1) (k - 1 + s - 1) ∧
      ∀ H : Projectivization.Subspace F (Fin k → F), IsProjectiveHyperplane H → P ∈ H →
        ∃ H'' : Projectivization.Subspace F (Fin (k - 1) → F),
          IsProjectiveHyperplane H'' ∧ (K' ∩ H'').ncard + 1 = (K ∩ H).ncard := by
  have hq2 : 2 ≤ Nat.card F := Finite.one_lt_card
  let ΛP := Subspace.span ({P} : Set (ℙ F (Fin k → F)))
  obtain ⟨hWdim, -, hKΛP, harc_q'⟩ := quotient_arc_of_subset (d := 1) (by omega) hK hge
    (Set.singleton_subset_iff.mpr hPK) (Set.ncard_singleton P)
  have : Nonempty (ℙ F ((Fin k → F) ⧸ ΛP.submodule)) :=
    nonempty_quotient_projectivization (by rw [Module.finrank_fin_fun, hWdim]; omega)
  let K_q := linearProjection ΛP.submodule.mkQ '' (K \ (ΛP : Set _))
  let e := quotToFinEquiv hWdim (show 1 + (k - 1) = k by omega)
  refine ⟨mapEquiv e '' K_q, (isProjectiveArc_image_map_iff e K_q _ _).mpr harc_q',
    fun H hH hPH ↦ ?_⟩
  have hΛH : ΛP ≤ H := Subspace.span_le_subspace_iff.mpr (Set.singleton_subset_iff.mpr hPH)
  let H' := quotientSubspaceOrderIso ΛP ⟨H, hΛH⟩
  have hH' := (isProjectiveHyperplane_quotientSubspaceOrderIso_symm_iff ΛP H').mp
    (by simpa [H'] using hH)
  refine ⟨Subspace.map e.toLinearMap e.injective H',
    (isProjectiveHyperplane_map_iff e H').mpr hH', ?_⟩
  rw [ncard_mapEquiv_inter_subspaceMap e K_q H']
  exact ncard_quotient_hyperplane_eq (by omega) hK (by rw [Nat.add_one_mul] at hge; omega) hWdim
    (by omega) hKΛP hΛH
end PencilsAndQuotientTransport

section CaffieroBarlottiThas
variable {F : Type*} [Field F] [Finite F]
private lemma not_isMaximalProjectiveArc_fin_four {s : ℕ} (hs_pos : 0 < s)
    (hs_lt : s < Nat.card F - 2) {K : Set (ℙ F (Fin 4 → F))} :
    ¬ IsMaximalProjectiveArc F K s := by
  classical
  rintro hmax
  have : Finite (Fin 4 → F) := Module.finite_of_finite F
  let _ : Fintype (ℙ F (Fin 4 → F)) := Fintype.ofFinite _
  have : Finite (Projectivization.Subspace F (Fin 4 → F)) := Finite.of_injective
    (SetLike.coe : Projectivization.Subspace F (Fin 4 → F) → Set _) SetLike.coe_injective
  let _ : Fintype (Projectivization.Subspace F (Fin 4 → F)) := Fintype.ofFinite _
  let q := Nat.card F; have hq2 : 2 ≤ q := Finite.one_lt_card; let n := (s + 1) * (q + 1) + 2
  have hn4 : (s + 1) * (Nat.card F + 1) + 4 - 2 = n := by dsimp [n, q]; omega
  have hK : IsProjectiveArc K n (4 + s - 1) := by
    simpa [hn4] using isMaximalProjectiveArc_iff.mp hmax
  have hK_card : K.ncard = n := (isProjectiveArc_iff.mp hK).2.2.1
  have hthree_val : ∀ H : Projectivization.Subspace F (Fin 4 → F), IsProjectiveHyperplane H →
      (K ∩ H).ncard = 0 ∨ (K ∩ H).ncard = 1 ∨ (K ∩ H).ncard = s + 3 := fun H hH ↦ by
    by_cases h0 : (K ∩ H).ncard = 0
    · exact Or.inl h0
    · obtain ⟨P, hPK, hPH⟩ := (Set.ncard_pos (Set.toFinite _)).mp (Nat.pos_of_ne_zero h0)
      obtain ⟨K', hK'_arc, hK'_hyp⟩ :=
        exists_point_quotient_arc (by omega : 4 ≤ 4) hK (by dsimp [n, q]; omega) hPK
      have hn3 : n - 1 = (s + 1) * (Nat.card F + 1) + 3 - 2 := by dsimp [n, q]; omega
      have hK'_max : IsMaximalProjectiveArc F K' s :=
        isMaximalProjectiveArc_iff.mpr (by simpa [hn3] using hK'_arc)
      obtain ⟨H'', hH'', hnc⟩ := hK'_hyp H hH hPH
      rcases ncard_inter_mem_zero_or_secant_of_isMaximalProjectiveArc_fin_three hK'_max hH'' with
        hz | hs2 <;> [exact Or.inr (Or.inl (by omega)); exact Or.inr (Or.inr (by omega))]
  let hyps := Finset.univ.filter fun H : Projectivization.Subspace F (Fin 4 → F) ↦
    IsProjectiveHyperplane H
  have hhyps : ∀ H, H ∈ hyps ↔ IsProjectiveHyperplane H := fun H ↦ by simp [hyps]
  have hhyps_card : hyps.card = q ^ 3 + q ^ 2 + q + 1 := by
    have hc : hyps.card =
        {H : Projectivization.Subspace F (Fin 4 → F) | IsProjectiveHyperplane H}.ncard := by
      rw [← Set.ncard_coe_finset]; congr 1; ext H; simp [hyps]
    rw [hc, ncard_hyperplanes 4]; simp [q, Finset.sum_range_succ]; ring
  have hS1 := sum_hyperplanes_inter_ncard K hyps hhyps
  have hS2 := sum_hyperplanes_inter_pair_ncard K hyps hhyps; rw [hK_card] at hS1 hS2
  have hsum_le : (s + 3) * ∑ H ∈ hyps, (K ∩ (H : Set _)).ncard ≤
      (∑ H ∈ hyps, (K ∩ (H : Set _)).ncard * ((K ∩ (H : Set _)).ncard - 1)) +
        hyps.card * (s + 3) := by
    rw [Finset.mul_sum, ← Finset.sum_const_nat (fun _ _ ↦ rfl), ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun H hH ↦ ?_
    rcases hthree_val H ((hhyps H).mp hH) with h0 | h1 | hs3
    · rw [h0]; simp
    · rw [h1]; simp
    · rw [hs3, show s + 3 - 1 = s + 2 by omega]; exact le_of_eq (by ring)
  rw [hS1, hS2, hhyps_card] at hsum_le
  simp only [show 4 - 1 = 3 from rfl, show 4 - 2 = 2 from rfl, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one] at hsum_le
  change (s + 3) * (n * (1 + q + q ^ 2)) ≤
    n * (n - 1) * (1 + q) + (q ^ 3 + q ^ 2 + q + 1) * (s + 3) at hsum_le
  zify [show 1 ≤ n by dsimp [n]; omega] at hsum_le; dsimp only [n] at hsum_le; push_cast at hsum_le
  have hid : ((s : ℤ) + 3) * ((((s : ℤ) + 1) * (q + 1) + 2) * (1 + q + q ^ 2)) -
      ((((s : ℤ) + 1) * (q + 1) + 2) * (((s : ℤ) + 1) * (q + 1) + 2 - 1) * (1 + q) +
        (q ^ 3 + q ^ 2 + q + 1) * (s + 3)) =
      (q : ℤ) * ((q : ℤ) - (s + 2)) * (((s : ℤ) - 1) * q + (s + 1)) := by ring
  have hlin : (0 : ℤ) < ((s : ℤ) - 1) * q + (s + 1) := by
    have : (0 : ℤ) ≤ (s : ℤ) - 1 := by omega
    nlinarith
  have := mul_pos (mul_pos (by omega : (0 : ℤ) < q) (by omega : (0 : ℤ) < q - (s + 2))) hlin
  linarith

/-- **Caffiero–Barlotti–Thas theorem**: for `4 ≤ k` and `0 < s < Nat.card F - 2`, no maximal
projective arc of defect parameter `s` exists in `ℙ F (Fin k → F)`. -/
theorem not_isMaximalProjectiveArc_of_four_le {k s : ℕ} (hk : 4 ≤ k) (hs_pos : 0 < s)
    (hs_lt : s < Nat.card F - 2) {K : Set (ℙ F (Fin k → F))} :
    ¬ IsMaximalProjectiveArc F K s := by
  induction k, hk using Nat.le_induction with
  | base => exact not_isMaximalProjectiveArc_fin_four hs_pos hs_lt
  | succ k hk ih =>
    rintro hmax
    have : Finite (Fin (k + 1) → F) := Module.finite_of_finite F
    have hK := isMaximalProjectiveArc_iff.mp hmax
    obtain ⟨P, hPK⟩ := (Set.ncard_pos (Set.toFinite K)).mp
      (by rw [(isProjectiveArc_iff.mp hK).2.2.1]; omega)
    obtain ⟨K', hK'_arc, -⟩ := exists_point_quotient_arc (by omega : 4 ≤ k + 1) hK (by omega) hPK
    have hnk : (s + 1) * (Nat.card F + 1) + (k + 1) - 2 - 1 =
      (s + 1) * (Nat.card F + 1) + k - 2 := by omega
    exact ih (isMaximalProjectiveArc_iff.mpr (by simpa [hnk] using hK'_arc))
end CaffieroBarlottiThas

section HigherDimensionalHelpers
variable {F : Type*} [Field F] [Finite F]
omit [Finite F] in
private lemma sup_point_plane_facts {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {L : Projectivization.Subspace F V} {Q : ℙ F V}
    (hL : Module.finrank F L.submodule = 2) (hQ : Q ∉ L) :
    let U := (L.submodule ⊔ Q.submodule).projectivization
    Module.finrank F U.submodule = 3 ∧ L ≤ U ∧ Q ∈ U := by
  let U := (L.submodule ⊔ Q.submodule).projectivization
  have hℓU : L ≤ U := Subspace.submodule.map_rel_iff.mp <| by
    change L.submodule ≤ U.submodule; rw [Subspace.submodule.apply_symm_apply]; exact le_sup_left
  have hQU : Q ∈ U := by
    rw [← Subspace.submodule.symm_apply_apply U, Subspace.submodule.apply_symm_apply,
      Submodule.mem_projectivization_iff_submodule_le]; exact le_sup_right
  refine ⟨?_, hℓU, hQU⟩; rw [Subspace.submodule.apply_symm_apply]
  have hg := Submodule.finrank_sup_add_finrank_inf_eq L.submodule Q.submodule
  have hinf0 : Module.finrank F ↥(L.submodule ⊓ Q.submodule) = 0 := by
    by_contra hpos
    have hle1 := Submodule.finrank_mono (inf_le_right : L.submodule ⊓ Q.submodule ≤ Q.submodule)
    have hQ1 := Q.finrank_submodule
    have h1 : Module.finrank F ↥(L.submodule ⊓ Q.submodule) = 1 := by omega
    have hle : Q.submodule ≤ L.submodule :=
      (Submodule.eq_of_le_of_finrank_eq inf_le_right (h1.trans hQ1.symm)).symm ▸ inf_le_left
    exact hQ ((Subspace.submodule.symm_apply_apply L) ▸
      (Submodule.mem_projectivization_iff_submodule_le _ Q).mpr hle)
  rw [hL, Q.finrank_submodule, hinf0] at hg; omega
omit [Finite F] in
private lemma exists_unique_mem_inf_lines_in_plane {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {L₁ L₂ E₀ : Projectivization.Subspace F V}
    (h1 : Module.finrank F L₁.submodule = 2) (h2 : Module.finrank F L₂.submodule = 2)
    (hE : Module.finrank F E₀.submodule = 3) (h1E : L₁ ≤ E₀) (h2E : L₂ ≤ E₀) (hne : L₁ ≠ L₂) :
    ∃! X : ℙ F V, X ∈ L₁ ∧ X ∈ L₂ := by
  have hsup_le : L₁.submodule ⊔ L₂.submodule ≤ E₀.submodule :=
    sup_le (Subspace.submodule.monotone h1E) (Subspace.submodule.monotone h2E)
  have hsup_dim : Module.finrank F ↥(L₁.submodule ⊔ L₂.submodule) = 3 := by
    have hle3 := hE ▸ Submodule.finrank_mono hsup_le
    have hge2 := h1 ▸ Submodule.finrank_mono
      (le_sup_left : L₁.submodule ≤ L₁.submodule ⊔ L₂.submodule)
    by_contra hne3; have heq2 : Module.finrank F ↥(L₁.submodule ⊔ L₂.submodule) = 2 := by omega
    have he1 := Submodule.eq_of_le_of_finrank_eq
      (le_sup_left : L₁.submodule ≤ L₁.submodule ⊔ L₂.submodule) (h1.trans heq2.symm)
    have he2 := Submodule.eq_of_le_of_finrank_eq
      (le_sup_right : L₂.submodule ≤ L₁.submodule ⊔ L₂.submodule) (h2.trans heq2.symm)
    exact hne (Subspace.submodule.injective (he1.trans he2.symm))
  have hinf : Module.finrank F ↥(L₁.submodule ⊓ L₂.submodule) = 1 := by
    have hg := Submodule.finrank_sup_add_finrank_inf_eq L₁.submodule L₂.submodule
    rw [hsup_dim, h1, h2] at hg; omega
  obtain ⟨⟨v, hv⟩, hv0⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := F)
    (M := ↥(L₁.submodule ⊓ L₂.submodule))).mp (by omega)
  have hv0' : v ≠ 0 := fun h0 ↦ hv0 (Subtype.ext h0)
  have hv1 := (Subspace.mem_submodule_iff L₁ hv0').mp hv.1
  have hv2 := (Subspace.mem_submodule_iff L₂ hv0').mp hv.2
  refine ⟨mk F v hv0', ⟨hv1, hv2⟩, fun Y ⟨hY1, hY2⟩ ↦ ?_⟩; by_contra hYX
  have hle := Submodule.finrank_mono (show (joinLine Y (mk F v hv0')).submodule ≤
      L₁.submodule ⊓ L₂.submodule from le_inf
        (Subspace.submodule.monotone (joinLine_le_iff.mpr ⟨hY1, hv1⟩))
        (Subspace.submodule.monotone (joinLine_le_iff.mpr ⟨hY2, hv2⟩)))
  rw [finrank_submodule_joinLine_eq_two_iff.mpr hYX, hinf] at hle; omega
omit [Finite F] in
private lemma exists_common_point_of_pairwise_coplanar {V α : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (L : α → Projectivization.Subspace F V)
    (hdim : ∀ i, Module.finrank F (L i).submodule = 2) (hne : ∀ {i j}, i ≠ j → L i ≠ L j)
    (hcopl : ∀ {i j}, i ≠ j → ∃ E₀ : Projectivization.Subspace F V,
      Module.finrank F E₀.submodule = 3 ∧ L i ≤ E₀ ∧ L j ≤ E₀)
    {i₁ i₂ i₃ : α} {E₁₂ : Projectivization.Subspace F V} (hi₁₂ : i₁ ≠ i₂)
    (hE₁₂ : Module.finrank F E₁₂.submodule = 3) (h1E : L i₁ ≤ E₁₂) (h2E : L i₂ ≤ E₁₂)
    (h3not : ¬ L i₃ ≤ E₁₂) : ∃ X : ℙ F V, ∀ i, X ∈ L i := by
  obtain ⟨X, ⟨hX₁, hX₂⟩, hX_uniq⟩ := exists_unique_mem_inf_lines_in_plane
    (hdim i₁) (hdim i₂) hE₁₂ h1E h2E (hne hi₁₂)
  have hmeet : ∀ {i j}, i ≠ j → ∃ Y : ℙ F V, Y ∈ L i ∧ Y ∈ L j := fun {i j} hij ↦ by
    obtain ⟨E₀, hEd, hiE, hjE⟩ := hcopl hij
    obtain ⟨Y, hY, -⟩ := exists_unique_mem_inf_lines_in_plane (hdim i) (hdim j) hEd hiE hjE
      (hne hij)
    exact ⟨Y, hY⟩
  have heq_of_mem_inf : ∀ {i} (hnot : ¬ L i ≤ E₁₂) {Y Z : ℙ F V},
      Y ∈ L i → Y ∈ E₁₂ → Z ∈ L i → Z ∈ E₁₂ → Y = Z := fun {i} hnot {Y Z} hYi hYE hZi hZE ↦ by
    by_contra hYZ
    have hlt : (L i).submodule ⊓ E₁₂.submodule < (L i).submodule := lt_of_le_of_ne inf_le_left
      fun heq ↦ hnot (Subspace.submodule.map_rel_iff.mp (inf_eq_left.mp heq))
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt; rw [hdim i] at h1
    have h2 := Submodule.finrank_mono (show (joinLine Y Z).submodule ≤
      (L i).submodule ⊓ E₁₂.submodule from le_inf
        (Subspace.submodule.monotone (joinLine_le_iff.mpr ⟨hYi, hZi⟩))
        (Subspace.submodule.monotone (joinLine_le_iff.mpr ⟨hYE, hZE⟩)))
    rw [finrank_submodule_joinLine_eq_two_iff.mpr hYZ] at h2; omega
  have hout : ∀ {i}, ¬ L i ≤ E₁₂ → X ∈ L i := fun {i} hnot ↦ by
    obtain ⟨Y, hYi, hY₁⟩ := hmeet (fun h : i = i₁ ↦ hnot (h ▸ h1E))
    obtain ⟨Z, hZi, hZ₂⟩ := hmeet (fun h : i = i₂ ↦ hnot (h ▸ h2E))
    exact (hX_uniq Y ⟨hY₁, heq_of_mem_inf hnot hYi (h1E hY₁) hZi (h2E hZ₂) ▸ hZ₂⟩) ▸ hYi
  have hX₃ : X ∈ L i₃ := hout h3not
  refine ⟨X, fun i ↦ ?_⟩; by_cases hiE : L i ≤ E₁₂
  · obtain ⟨W, hWi, hW₃⟩ := hmeet (fun h : i = i₃ ↦ h3not (h ▸ hiE))
    exact (heq_of_mem_inf h3not hW₃ (hiE hWi) hX₃ (h1E hX₁)) ▸ hWi
  · exact hout hiE
private lemma isMaximalProjectiveArc_insert_iff_forall_secant {k s : ℕ} (hk : 3 ≤ k)
    {K : Set (ℙ F (Fin k → F))}
    (hK : IsProjectiveArc K ((s + 1) * (Nat.card F + 1) + k - 3) (k + s - 1))
    {Y : ℙ F (Fin k → F)} (hYK : Y ∉ K) :
    IsMaximalProjectiveArc F (insert Y K) s ↔ ∀ H : Projectivization.Subspace F (Fin k → F),
      IsSecantHyperplane K (k + s - 1) H → Y ∉ H := by
  have : Finite (Fin k → F) := Module.finite_of_finite F
  have hq2 : 2 ≤ Nat.card F := Finite.one_lt_card
  have hn1 : ((s + 1) * (Nat.card F + 1) + k - 3) + 1 = (s + 1) * (Nat.card F + 1) + k - 2 := by
    rw [Nat.add_one_mul]; omega
  rw [isMaximalProjectiveArc_iff, ← hn1]
  refine ⟨fun hins H hsec hYH ↦ ?_, fun hsec ↦ isProjectiveArc_insert_of_notMem_secant hK hYK hsec⟩
  have hsec_iff := isSecantHyperplane_iff.mp hsec
  have hle := (isProjectiveArc_iff.mp hins).2.2.2.1 H hsec_iff.1
  have heq : insert Y K ∩ (H : Set _) = insert Y (K ∩ (H : Set _)) := Set.ext fun Z ↦
    ⟨fun ⟨h1, h2⟩ ↦ h1.elim Or.inl (fun hZK ↦ Or.inr ⟨hZK, h2⟩),
     fun h ↦ h.elim (fun hZ ↦ ⟨Or.inl hZ, hZ ▸ hYH⟩) (fun ⟨hZK, h2⟩ ↦ ⟨Or.inr hZK, h2⟩)⟩
  have hYnot : Y ∉ K ∩ (H : Set _) := fun h ↦ hYK h.1
  rw [heq, Set.ncard_insert_of_notMem hYnot (Set.toFinite _), hsec_iff.2] at hle; omega
private lemma exists_unique_lifted_secant_avoiding_flat {k s d : ℕ} (hd : d + 3 ≤ k)
    {K : Set (ℙ F (Fin k → F))}
    (hK : IsProjectiveArc K ((s + 1) * (Nat.card F + 1) + k - 3) (k + s - 1))
    {S : Set (ℙ F (Fin k → F))} (hSK : S ⊆ K) (hScard : S.ncard = d)
    (hext : ∀ {K' : Set (ℙ F (Fin (k - d) → F))},
      IsProjectiveArc K' ((s + 1) * (Nat.card F + 1) + (k - d) - 3) (k - d + s - 1) →
      ∃! x : ℙ F (Fin (k - d) → F),
        x ∉ K' ∧ ∀ H', IsSecantHyperplane K' (k - d + s - 1) H' → x ∉ H') :
    ∃! U : Projectivization.Subspace F (Fin k → F),
      Module.finrank F U.submodule = d + 1 ∧ Subspace.span S ≤ U ∧ K ∩ (U : Set _) = S ∧
      ∀ H : Projectivization.Subspace F (Fin k → F),
        IsSecantHyperplane K (k + s - 1) H → Subspace.span S ≤ H → ¬ U ≤ H := by
  have : Finite (Fin k → F) := Module.finite_of_finite F
  have hq2 : 2 ≤ Nat.card F := Finite.one_lt_card
  have hgt : s * (Nat.card F + 1) + k - 1 < (s + 1) * (Nat.card F + 1) + k - 3 := by
    rw [Nat.add_one_mul]; omega
  let Λ := Subspace.span S
  obtain ⟨hWdim, hKΛ, hKW, harc_q'⟩ := quotient_arc_of_subset hd hK le_rfl hSK hScard
  have hWlt : Module.finrank F Λ.submodule < Module.finrank F (Fin k → F) := by
    rw [Module.finrank_fin_fun, hWdim]; omega
  have : Nonempty (ℙ F ((Fin k → F) ⧸ Λ.submodule)) := nonempty_quotient_projectivization hWlt
  let K_q := linearProjection Λ.submodule.mkQ '' (K \ (Λ : Set _))
  let e := quotToFinEquiv hWdim (show d + (k - d) = k by omega)
  have harc_fin : IsProjectiveArc (mapEquiv e '' K_q)
      ((s + 1) * (Nat.card F + 1) + (k - d) - 3) (k - d + s - 1) := by
    rw [isProjectiveArc_image_map_iff e]
    rwa [show (s + 1) * (Nat.card F + 1) + (k - d) - 3 =
      (s + 1) * (Nat.card F + 1) + k - 3 - d by rw [Nat.add_one_mul]; omega]
  obtain ⟨q₀, ⟨hq₀_not, hq₀_sec⟩, hq₀_uniq⟩ :=
    existsUnique_notMem_secant_of_mapEquiv e (hext harc_fin)
  let liftQ (q : ℙ F ((Fin k → F) ⧸ Λ.submodule)) : Projectivization.Subspace F (Fin k → F) :=
    ((quotientSubspaceOrderIso Λ).symm (Subspace.span {q})).1
  have hlift_inter : ∀ q, K ∩ (liftQ q : Set _) = S ↔ q ∉ K_q := fun q ↦
    ⟨fun hinter ⟨Z, ⟨hZK, hZnot⟩, hZeq⟩ ↦ by
      have hm : linearProjection Λ.submodule.mkQ Z ∈ Subspace.span {q} := by
        rw [hZeq]; exact Subspace.subset_span _ (Set.mem_singleton q)
      have hZU := (linearProjection_mem_iff_mem_quotientSubspaceOrderIso_symm hWlt hZnot _).mp hm
      exact hZnot (Subspace.subset_span _ (hinter ▸ ⟨hZK, hZU⟩)),
     fun hqnot ↦ Set.ext fun Z ↦ ⟨fun ⟨hZK, hZU⟩ ↦ by
      by_cases hZΛ : Z ∈ Λ
      · rw [← hKΛ]; exact ⟨hZK, hZΛ⟩
      · exfalso
        have hm := (linearProjection_mem_iff_mem_quotientSubspaceOrderIso_symm hWlt hZΛ _).mpr hZU
        have hle : (linearProjection Λ.submodule.mkQ Z).submodule ≤ q.submodule := by
          simpa only [Subspace.submodule_span_singleton] using Subspace.submodule.monotone
            (Subspace.span_le_subspace_iff.mpr (Set.singleton_subset_iff.mpr hm))
        exact hqnot ⟨Z, ⟨hZK, hZΛ⟩, submodule_injective (Submodule.eq_of_le_of_finrank_eq hle
          ((linearProjection Λ.submodule.mkQ Z).finrank_submodule.trans q.finrank_submodule.symm))⟩,
      fun hZS ↦ ⟨hSK hZS, ((quotientSubspaceOrderIso Λ).symm _).2 (Subspace.subset_span _ hZS)⟩⟩⟩
  have hlift_sec : ∀ q, (∀ H, IsSecantHyperplane K (k + s - 1) H → Λ ≤ H → ¬ liftQ q ≤ H) ↔
      (∀ H', IsSecantHyperplane K_q (k - d + s - 1) H' → q ∉ H') := fun q ↦
    ⟨fun hsec H' hH'sec hqH' ↦ by
      let H := ((quotientSubspaceOrderIso Λ).symm H').1
      have hΛH : Λ ≤ H := ((quotientSubspaceOrderIso Λ).symm H').2
      have hH_hyp := (isProjectiveHyperplane_quotientSubspaceOrderIso_symm_iff Λ H').mpr
        (isSecantHyperplane_iff.mp hH'sec).1
      have hnc : (K_q ∩ (quotientSubspaceOrderIso Λ ⟨H, hΛH⟩ : Set _)).ncard + d = (K ∩ H).ncard :=
        ncard_quotient_hyperplane_eq (by omega) hK hgt hWdim hd hKW hΛH
      rw [(quotientSubspaceOrderIso Λ).apply_symm_apply H',
        (isSecantHyperplane_iff.mp hH'sec).2] at hnc
      exact hsec H (isSecantHyperplane_iff.mpr ⟨hH_hyp, by omega⟩) hΛH
        ((mem_quotientSubspace_iff_le Λ q H').mp hqH'),
     fun hqsec H hHsec hΛH hUH ↦ by
      let H' := quotientSubspaceOrderIso Λ ⟨H, hΛH⟩
      have hH'_hyp := (isProjectiveHyperplane_quotientSubspaceOrderIso_symm_iff Λ H').mp
        (by simpa [H'] using (isSecantHyperplane_iff.mp hHsec).1)
      have hnc : (K_q ∩ (H' : Set _)).ncard + d = (K ∩ H).ncard :=
        ncard_quotient_hyperplane_eq (by omega) hK hgt hWdim hd hKW hΛH
      rw [(isSecantHyperplane_iff.mp hHsec).2] at hnc
      apply hqsec H' (isSecantHyperplane_iff.mpr ⟨hH'_hyp, by omega⟩)
      have hH_eq : ((quotientSubspaceOrderIso Λ).symm H').1 = H :=
        congrArg Subtype.val ((quotientSubspaceOrderIso Λ).symm_apply_apply ⟨H, hΛH⟩)
      rwa [mem_quotientSubspace_iff_le Λ q H', hH_eq]⟩
  have hU₀_dim : Module.finrank F (liftQ q₀).submodule = d + 1 := by
    rw [finrank_quotientSubspaceOrderIso_symm, Subspace.submodule_span_singleton,
      q₀.finrank_submodule, hWdim]; omega
  refine ⟨liftQ q₀, ⟨hU₀_dim, ((quotientSubspaceOrderIso Λ).symm _).2,
    (hlift_inter q₀).mpr hq₀_not, (hlift_sec q₀).mpr hq₀_sec⟩, fun U ⟨hUdim, hΛU, hKU, hUsec⟩ ↦ ?_⟩
  let N := quotientSubspaceOrderIso Λ ⟨U, hΛU⟩
  have hNU : ((quotientSubspaceOrderIso Λ).symm N).1 = U :=
    congrArg Subtype.val ((quotientSubspaceOrderIso Λ).symm_apply_apply ⟨U, hΛU⟩)
  have hN_dim : Module.finrank F N.submodule = 1 := by
    have hf := finrank_quotientSubspaceOrderIso_symm Λ N; rw [hNU, hUdim, hWdim] at hf; omega
  let qU := mk'' N.submodule hN_dim
  have hU_eq : U = liftQ qU := hNU.symm.trans (congrArg
    (fun M ↦ ((quotientSubspaceOrderIso Λ).symm M).1)
    (Subspace.submodule.injective (by rw [Subspace.submodule_span_singleton, submodule_mk''])))
  rw [hU_eq] at hKU hUsec
  exact hU_eq.trans (congrArg liftQ
    (hq₀_uniq qU ⟨(hlift_inter qU).mp hKU, (hlift_sec qU).mp hUsec⟩))
end HigherDimensionalHelpers

section MainResultAndCorollaries
private lemma exists_unique_secant_avoiding_point {F : Type*} [Field F] [Finite F] {k s : ℕ}
    (hk : 3 ≤ k) (hdvd : (s + 2) ∣ Nat.card F) {K : Set (ℙ F (Fin k → F))}
    (hK : IsProjectiveArc K ((s + 1) * (Nat.card F + 1) + k - 3) (k + s - 1)) :
    ∃! X : ℙ F (Fin k → F), X ∉ K ∧ ∀ H : Projectivization.Subspace F (Fin k → F),
      IsSecantHyperplane K (k + s - 1) H → X ∉ H := by
  classical
  revert K; induction k using Nat.strongRecOn with
  | ind k ih =>
    rintro K hK
    rcases eq_or_lt_of_le hk with rfl | hk4
    · have hn3 : (s + 1) * (Nat.card F + 1) + 3 - 3 = (s + 1) * (Nat.card F + 1) := by omega
      have hr3 : 3 + s - 1 = s + 2 := by omega
      obtain ⟨X, ⟨hXK, -, hsec, -, hYuniq⟩, -⟩ :=
        exists_unique_extension_of_isProjectiveArc_fin_three hdvd (by simpa [hn3, hr3] using hK)
      refine ⟨X, ⟨hXK, by simpa [hr3] using hsec⟩, fun Y ⟨hYK, hYs⟩ ↦
        hYuniq Y hYK ((isMaximalProjectiveArc_insert_iff_forall_secant le_rfl hK hYK).mpr hYs)⟩
    · have : Finite (Fin k → F) := Module.finite_of_finite F
      let _ : Fintype (ℙ F (Fin k → F)) := Fintype.ofFinite _
      let q := Nat.card F; have hq2 : 2 ≤ q := Finite.one_lt_card
      let n := (s + 1) * (q + 1) + k - 3
      have hK_card : K.ncard = n := (isProjectiveArc_iff.mp hK).2.2.1
      have hgt : s * (q + 1) + k - 1 < n := by dsimp [n]; rw [Nat.add_one_mul]; omega
      have hline_at : ∀ P ∈ K, ∃! L : Projectivization.Subspace F (Fin k → F),
          Module.finrank F L.submodule = 2 ∧ P ∈ L ∧ K ∩ (L : Set _) = {P} ∧
          ∀ H, IsSecantHyperplane K (k + s - 1) H → P ∈ H → ¬ L ≤ H := fun P hPK ↦ by
        simpa only [Subspace.span_le_subspace_iff, Set.singleton_subset_iff, SetLike.mem_coe]
          using exists_unique_lifted_secant_avoiding_flat (d := 1) (by omega) hK
            (Set.singleton_subset_iff.mpr hPK) (Set.ncard_singleton P)
            (fun harc' ↦ ih (k - 1) (by omega) (by omega) harc')
      let ℓ := fun (P : ℙ F (Fin k → F)) (hP : P ∈ K) ↦ (hline_at P hP).choose
      have hℓ_spec := fun P (hP : P ∈ K) ↦ (hline_at P hP).choose_spec.1
      have hℓ_ne : ∀ {P Q} (hP : P ∈ K) (hQ : Q ∈ K), P ≠ Q → ℓ P hP ≠ ℓ Q hQ :=
        fun {P Q} hP hQ hPQ heq ↦ hPQ.symm <| Set.mem_singleton_iff.mp <| by
          have h1 : Q ∈ K ∩ (ℓ Q hQ : Set _) := ⟨hQ, (hℓ_spec Q hQ).2.1⟩
          rwa [← heq, (hℓ_spec P hP).2.2.1] at h1
      have hQ_not_ℓ : ∀ {P Q} (hP : P ∈ K) (hQ : Q ∈ K), P ≠ Q → Q ∉ ℓ P hP :=
        fun {P Q} hP hQ hPQ hQℓ ↦
          hPQ (Set.mem_singleton_iff.mp ((hℓ_spec P hP).2.2.1 ▸ ⟨hQ, hQℓ⟩)).symm
      obtain ⟨S₂, hS₂K, hS₂card⟩ := Set.exists_subset_card_eq (s := K)
        (show 2 ≤ K.ncard by rw [hK_card]; dsimp [n]; rw [Nat.add_one_mul]; omega)
      obtain ⟨P₁, P₂, hP₁₂, hS₂eq⟩ := Set.ncard_eq_two.mp hS₂card
      have hP₁ : P₁ ∈ K := hS₂K (hS₂eq ▸ Or.inl rfl)
      have hP₂ : P₂ ∈ K := hS₂K (hS₂eq ▸ Or.inr (Set.mem_singleton P₂))
      have hex_plane : ∃ E : (A B : ↥K) → A ≠ B → Projectivization.Subspace F (Fin k → F),
          ∀ (A B : ↥K) (hAB : A ≠ B), Module.finrank F (E A B hAB).submodule = 3 ∧
            ℓ A.1 A.2 ≤ E A B hAB ∧ ℓ B.1 B.2 ≤ E A B hAB ∧ (K ∩ E A B hAB).ncard ≤ s + 2 := by
        rcases eq_or_lt_of_le (show 4 ≤ k by omega) with rfl | hk5
        · have htan := fun {P Q : ℙ F (Fin 4 → F)} (hP : P ∈ K) (hQ : Q ∈ K) (hPQ : P ≠ Q) ↦
            exists_unique_tangent_of_subset_of_isProjectiveArc (by omega) hK
              (Set.insert_subset_iff.mpr ⟨hP, Set.singleton_subset_iff.mpr hQ⟩) (Set.ncard_pair hPQ)
          have hℓ_tan : ∀ {P Q} (hP : P ∈ K) (hQ : Q ∈ K) (hPQ : P ≠ Q) {E₀},
              IsProjectiveHyperplane E₀ → ({P, Q} : Set _) ⊆ E₀ →
              IsTangentHyperplane K (4 + s - 1) E₀ →
              ℓ P hP ≤ E₀ := fun {P Q} hP hQ hPQ {E₀} hEhyp hPQE hEtan ↦ by
            let H := ((ℓ P hP).submodule ⊔ Q.submodule).projectivization
            obtain ⟨hHd, hℓH, hQH⟩ : Module.finrank F H.submodule = 3 ∧ ℓ P hP ≤ H ∧ Q ∈ H :=
              sup_point_plane_facts (hℓ_spec P hP).1 (hQ_not_ℓ hP hQ hPQ)
            have hH_hyp : IsProjectiveHyperplane H := by
              rw [isProjectiveHyperplane_iff, hHd, Module.finrank_fin_fun]
            have hPQH := Set.insert_subset_iff.mpr
              ⟨hℓH (hℓ_spec P hP).2.1, Set.singleton_subset_iff.mpr hQH⟩
            obtain ⟨E₁, ⟨-, -, -, -, hE₁sec⟩, -⟩ := htan hP hQ hPQ
            have hE_eq : E₀ = E₁ := by
              by_contra hne; exact absurd (isSecantHyperplane_iff.mp (hE₁sec E₀ hEhyp hPQE hne)).2
                (ne_of_lt (isTangentHyperplane_iff.mp hEtan).2.2)
            have hH_eq : H = E₁ := by
              by_contra hne
              exact (hℓ_spec P hP).2.2.2 H (hE₁sec H hH_hyp hPQH hne) (hPQH (Or.inl rfl)) hℓH
            rwa [hE_eq, ← hH_eq]
          refine ⟨fun A B hAB ↦ (htan A.2 B.2 (fun h ↦ hAB (Subtype.ext h))).choose,
            fun A B hAB ↦ ?_⟩
          have hne' : A.1 ≠ B.1 := fun h ↦ hAB (Subtype.ext h)
          have hsp := (htan A.2 B.2 hne').choose_spec.1
          have hEd : Module.finrank F (htan A.2 B.2 hne').choose.submodule = 3 := by
            have := isProjectiveHyperplane_iff.mp hsp.1; rw [Module.finrank_fin_fun] at this; omega
          exact ⟨hEd, hℓ_tan A.2 B.2 hne' hsp.1 hsp.2.1 hsp.2.2.1,
            hℓ_tan B.2 A.2 hne'.symm hsp.1 (Set.pair_comm A.1 B.1 ▸ hsp.2.1) hsp.2.2.1,
            by rw [hsp.2.2.2.1]; omega⟩
        · have hplane_at : ∀ {P Q} (hP : P ∈ K) (hQ : Q ∈ K), P ≠ Q →
              ∃! E₀ : Projectivization.Subspace F (Fin k → F), Module.finrank F E₀.submodule = 3 ∧
                ({P, Q} : Set _) ⊆ E₀ ∧ K ∩ (E₀ : Set _) = {P, Q} ∧
                ∀ H, IsSecantHyperplane K (k + s - 1) H → ({P, Q} : Set _) ⊆ H → ¬ E₀ ≤ H :=
            fun {P Q} hP hQ hPQ ↦ by
              simpa only [Subspace.span_le_subspace_iff] using
                exists_unique_lifted_secant_avoiding_flat (d := 2) (by omega) hK
                  (Set.insert_subset_iff.mpr ⟨hP, Set.singleton_subset_iff.mpr hQ⟩)
                  (Set.ncard_pair hPQ) (fun harc' ↦ ih (k - 2) (by omega) (by omega) harc')
          have hℓ_plane : ∀ {P Q} (hP : P ∈ K) (hQ : Q ∈ K) (hPQ : P ≠ Q),
              ℓ P hP ≤ (hplane_at hP hQ hPQ).choose := fun {P Q} hP hQ hPQ ↦ by
            let U := ((ℓ P hP).submodule ⊔ Q.submodule).projectivization
            obtain ⟨hU_dim, hℓU, hQU⟩ : Module.finrank F U.submodule = 3 ∧ ℓ P hP ≤ U ∧ Q ∈ U :=
              sup_point_plane_facts (hℓ_spec P hP).1 (hQ_not_ℓ hP hQ hPQ)
            have hPQU := Set.insert_subset_iff.mpr
              ⟨hℓU (hℓ_spec P hP).2.1, Set.singleton_subset_iff.mpr hQU⟩
            have hU_sec : ∀ H, IsSecantHyperplane K (k + s - 1) H →
                ({P, Q} : Set _) ⊆ H → ¬ U ≤ H := fun H hHsec hPQH hUH ↦
              (hℓ_spec P hP).2.2.2 H hHsec (hPQH (Or.inl rfl)) (hℓU.trans hUH)
            have hKU : K ∩ (U : Set _) = {P, Q} := Set.ext fun Z ↦
              ⟨fun ⟨hZK, hZU⟩ ↦ by
                by_contra hZnot
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hZnot
                let S₃ : Set (ℙ F (Fin k → F)) := {Z, P, Q}
                have hS₃K : S₃ ⊆ K := Set.insert_subset_iff.mpr ⟨hZK,
                  Set.insert_subset_iff.mpr ⟨hP, Set.singleton_subset_iff.mpr hQ⟩⟩
                have hS₃c : S₃.ncard = 3 := by
                  rw [Set.ncard_insert_of_notMem (by simp [hZnot.1, hZnot.2]), Set.ncard_pair hPQ]
                have hS₃_dim : Module.finrank F (Subspace.span S₃).submodule = 3 :=
                  (finrank_span_eq_ncard_of_subset_of_isProjectiveArc_of_gt (by omega) hK hgt
                    hS₃K (by omega)).1.trans hS₃c
                have hU_eq : U = Subspace.span S₃ := Subspace.submodule.injective
                  (Submodule.eq_of_le_of_finrank_eq (Subspace.submodule.monotone
                    (Subspace.span_le_subspace_iff.mpr (Set.insert_subset_iff.mpr ⟨hZU, hPQU⟩)))
                    (hS₃_dim.trans hU_dim.symm)).symm
                obtain ⟨H, hHsec, hS₃H⟩ := exists_secant_containing_subset_of_isProjectiveArc
                  (by omega) hK le_rfl hS₃K (by omega)
                exact (hℓ_spec P hP).2.2.2 H hHsec (hS₃H (Or.inr (Or.inl rfl)))
                  (hℓU.trans (hU_eq ▸ Subspace.span_le_subspace_iff.mpr hS₃H)),
               fun hZ ↦ hZ.elim (fun hZP ↦ hZP ▸ ⟨hP, hℓU (hℓ_spec P hP).2.1⟩)
                 (fun hZQ ↦ Set.mem_singleton_iff.mp hZQ ▸ ⟨hQ, hQU⟩)⟩
            exact ((hplane_at hP hQ hPQ).choose_spec.2 U ⟨hU_dim, hPQU, hKU, hU_sec⟩) ▸ hℓU
          refine ⟨fun A B hAB ↦ (hplane_at A.2 B.2 (fun h ↦ hAB (Subtype.ext h))).choose,
            fun A B hAB ↦ ?_⟩
          have hne' : A.1 ≠ B.1 := fun h ↦ hAB (Subtype.ext h)
          have hspA := (hplane_at A.2 B.2 hne').choose_spec.1
          have hspB := (hplane_at B.2 A.2 hne'.symm).choose_spec.1
          have hsymm : (hplane_at A.2 B.2 hne').choose = (hplane_at B.2 A.2 hne'.symm).choose :=
            ((hplane_at A.2 B.2 hne').choose_spec.2 _
              ⟨hspB.1, Set.pair_comm B.1 A.1 ▸ hspB.2.1, Set.pair_comm B.1 A.1 ▸ hspB.2.2.1,
                fun H hHs hABH ↦ hspB.2.2.2 H hHs (Set.pair_comm A.1 B.1 ▸ hABH)⟩).symm
          exact ⟨hspA.1, hℓ_plane A.2 B.2 hne',
            by dsimp only; rw [hsymm]; exact hℓ_plane B.2 A.2 hne'.symm,
            by rw [hspA.2.2.1, Set.ncard_pair hne']; omega⟩
      obtain ⟨E, hE⟩ := hex_plane
      have h12_ne : (⟨P₁, hP₁⟩ : ↥K) ≠ ⟨P₂, hP₂⟩ := fun h ↦ hP₁₂ (congrArg Subtype.val h)
      let E₁₂ := E ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩ h12_ne
      obtain ⟨P₃, hP₃, hP₃_not⟩ : ∃ P₃ ∈ K, P₃ ∉ E₁₂ := by
        by_contra hall; push Not at hall
        have hle := Set.ncard_le_ncard
          (show K ⊆ K ∩ (E₁₂ : Set _) from fun Z hZ ↦ ⟨hZ, hall Z hZ⟩) (Set.toFinite _)
        have hc := (hE ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩ h12_ne).2.2.2; rw [hK_card] at hle; dsimp [n, E₁₂] at hle
        have : (s + 1) * (q + 1) ≥ s + 3 := by rw [Nat.add_one_mul]; nlinarith
        omega
      obtain ⟨X, hX⟩ := exists_common_point_of_pairwise_coplanar (fun A : ↥K ↦ ℓ A.1 A.2)
        (fun A ↦ (hℓ_spec A.1 A.2).1) (fun {A B} hAB ↦ hℓ_ne A.2 B.2 (fun h ↦ hAB (Subtype.ext h)))
        (fun {A B} hAB ↦ ⟨E A B hAB, (hE A B hAB).1, (hE A B hAB).2.1, (hE A B hAB).2.2.1⟩)
        (i₁ := ⟨P₁, hP₁⟩) (i₂ := ⟨P₂, hP₂⟩) (i₃ := ⟨P₃, hP₃⟩) (E₁₂ := E₁₂) h12_ne
        (hE _ _ h12_ne).1 (hE _ _ h12_ne).2.1 (hE _ _ h12_ne).2.2.1
        (fun hle ↦ hP₃_not (hle (hℓ_spec P₃ hP₃).2.1))
      have hX_all : ∀ P (hP : P ∈ K), X ∈ ℓ P hP := fun P hP ↦ hX ⟨P, hP⟩
      have hXK : X ∉ K := fun hXmem ↦ by
        by_cases hXP₁ : X = P₁
        · exact hP₁₂ (hXP₁ ▸ Set.mem_singleton_iff.mp
            ((hℓ_spec P₂ hP₂).2.2.1 ▸ ⟨hXmem, hX_all P₂ hP₂⟩))
        · exact hXP₁ (Set.mem_singleton_iff.mp ((hℓ_spec P₁ hP₁).2.2.1 ▸ ⟨hXmem, hX_all P₁ hP₁⟩))
      have hX_sec : ∀ H, IsSecantHyperplane K (k + s - 1) H → X ∉ H := fun H hHsec hXH ↦ by
        obtain ⟨P, hPK, hPH⟩ := (Set.ncard_pos (Set.toFinite _)).mp
          (by rw [(isSecantHyperplane_iff.mp hHsec).2]; omega)
        have hXP : X ≠ P := fun heq ↦ hXK (heq ▸ hPK)
        have hjoin_eq : ℓ P hPK = joinLine X P := Subspace.submodule.injective
          (Submodule.eq_of_le_of_finrank_eq (Subspace.submodule.monotone
            (joinLine_le_iff.mpr ⟨hX_all P hPK, (hℓ_spec P hPK).2.1⟩))
            (by rw [finrank_submodule_joinLine_eq_two_iff.mpr hXP, (hℓ_spec P hPK).1])).symm
        have hℓH : ℓ P hPK ≤ H := by rw [hjoin_eq]; exact joinLine_le_iff.mpr ⟨hXH, hPH⟩
        exact (hℓ_spec P hPK).2.2.2 H hHsec hPH hℓH
      refine ⟨X, ⟨hXK, hX_sec⟩, fun Y ⟨hYK, hY_sec⟩ ↦ ?_⟩
      have hY_ins := isProjectiveArc_insert_of_notMem_secant hK hYK hY_sec
      have hY_mem_ℓ : ∀ P (hP : P ∈ K), Y ∈ ℓ P hP := fun P hP ↦ by
        have hYP : Y ≠ P := fun heq ↦ hYK (heq ▸ hP)
        let L := joinLine P Y; have hL_dim := finrank_submodule_joinLine_eq_two_iff.mpr hYP.symm
        have hKL : K ∩ (L : Set _) = {P} := Set.ext fun Z ↦
          ⟨fun ⟨hZK, hZL⟩ ↦ Set.mem_singleton_iff.mpr <| by
            by_contra hZP
            have hcap := evalSubspace_joinLine_le_two_of_isProjectiveMultiArc_of_gt
              (by omega : 4 ≤ k) hY_ins.toIsProjectiveMultiArc (by rw [Nat.add_one_mul]; omega)
              hYP.symm
            rw [evalSubspace_pointMultisetOfSet, Subspace.submodule.symm_apply_apply] at hcap
            have hZY : Z ≠ Y := fun heq ↦ hYK (heq ▸ hZK)
            have h3_sub : ({Z, P, Y} : Set _) ⊆ insert Y K ∩ (joinLine P Y : Set _) :=
              Set.insert_subset_iff.mpr ⟨⟨Or.inr hZK, hZL⟩, Set.insert_subset_iff.mpr
                ⟨⟨Or.inr hP, mem_joinLine_left P Y⟩,
                  Set.singleton_subset_iff.mpr ⟨Or.inl rfl, mem_joinLine_right P Y⟩⟩⟩
            have hle := Set.ncard_le_ncard h3_sub (Set.toFinite _)
            rw [Set.ncard_insert_of_notMem (by simp [hZP, hZY]), Set.ncard_pair hYP.symm] at hle
            omega, fun hZ ↦ Set.mem_singleton_iff.mp hZ ▸ ⟨hP, mem_joinLine_left P Y⟩⟩
        have hL_eq : L = ℓ P hP := (hline_at P hP).choose_spec.2 L
          ⟨hL_dim, mem_joinLine_left P Y, hKL,
            fun H hHs _ hLH ↦ hY_sec H hHs (hLH (mem_joinLine_right P Y))⟩
        exact hL_eq ▸ mem_joinLine_right P Y
      by_contra hYX
      have heq_join : ∀ {P} (hP : P ∈ K), ℓ P hP = joinLine X Y := fun {P} hP ↦
        Subspace.submodule.injective (Submodule.eq_of_le_of_finrank_eq
          (Subspace.submodule.monotone (joinLine_le_iff.mpr ⟨hX_all P hP, hY_mem_ℓ P hP⟩))
          (by rw [finrank_submodule_joinLine_eq_two_iff.mpr (Ne.symm hYX), (hℓ_spec P hP).1])).symm
      exact hℓ_ne hP₁ hP₂ hP₁₂ ((heq_join hP₁).trans (heq_join hP₂).symm)

/-- **Inductive secant-avoiding unique extension theorem**: for all `3 ≤ k` and `(s + 2) ∣ q`,
every `((s + 1)(q + 1) + k - 3, k + s - 1)`-arc `K` in `ℙ F (Fin k → F)` admits a unique point
`X ∉ K` avoiding all secants of `K`, and `insert X K` is the unique maximal arc extending `K`. -/
theorem exists_unique_secant_avoiding_extension {F : Type*} [Field F] [Finite F] {k s : ℕ}
    (hk : 3 ≤ k) (hdvd : (s + 2) ∣ Nat.card F) {K : Set (ℙ F (Fin k → F))}
    (hK : IsProjectiveArc K ((s + 1) * (Nat.card F + 1) + k - 3) (k + s - 1)) :
    ∃! X : ℙ F (Fin k → F), X ∉ K ∧
      (∀ H : Projectivization.Subspace F (Fin k → F),
        IsSecantHyperplane K (k + s - 1) H → X ∉ H) ∧
      IsMaximalProjectiveArc F (insert X K) s ∧
      (∀ Y : ℙ F (Fin k → F), Y ∉ K → IsMaximalProjectiveArc F (insert Y K) s → Y = X) := by
  obtain ⟨X, ⟨hXK, hXsec⟩, hXuniq⟩ := exists_unique_secant_avoiding_point hk hdvd hK
  have hYuniq : ∀ Y ∉ K, IsMaximalProjectiveArc F (insert Y K) s → Y = X := fun Y hYK hYm ↦
    hXuniq Y ⟨hYK, (isMaximalProjectiveArc_insert_iff_forall_secant hk hK hYK).mp hYm⟩
  exact ⟨X, ⟨hXK, hXsec, (isMaximalProjectiveArc_insert_iff_forall_secant hk hK hXK).mpr hXsec,
    hYuniq⟩, fun Y ⟨hYK, _, hYm, _⟩ ↦ hYuniq Y hYK hYm⟩

/-- **Lemma 4 (`\label{lem: main result}`)**: let `K` be an `((s + 1)(q + 1) + k - 3, k + s - 1)`-
arc in `ℙ F (Fin k → F)` with `3 ≤ k`, `0 < s < q - 2`, and `(s + 2) ∣ q`. Then there exists a
unique point `X ∉ K` incident with all tangents to `K` and avoiding all secants of `K`, and
`insert X K` is the unique maximal arc extending `K`. -/
theorem lem_main_result {F : Type*} [Field F] [Finite F] {k s : ℕ} (hk : 3 ≤ k)
    (hs_pos : 0 < s) (hs_lt : s < Nat.card F - 2) (hdvd : (s + 2) ∣ Nat.card F)
    {K : Set (ℙ F (Fin k → F))}
    (hK : IsProjectiveArc K ((s + 1) * (Nat.card F + 1) + k - 3) (k + s - 1)) :
    ¬ IsCompleteProjectiveArc K (k + s - 1) ∧
      ∃! X : ℙ F (Fin k → F), X ∉ K ∧
        (∀ H : Projectivization.Subspace F (Fin k → F),
          IsTangentHyperplane K (k + s - 1) H → X ∈ H) ∧
        (∀ H : Projectivization.Subspace F (Fin k → F),
          IsSecantHyperplane K (k + s - 1) H → X ∉ H) ∧
        IsMaximalProjectiveArc F (insert X K) s ∧
        (∀ K' : Set (ℙ F (Fin k → F)), K ⊆ K' →
          IsMaximalProjectiveArc F K' s → K' = insert X K) := by
  rcases eq_or_lt_of_le hk with rfl | hk4
  · have hn3 : (s + 1) * (Nat.card F + 1) + 3 - 3 = (s + 1) * (Nat.card F + 1) := by omega
    have hr3 : 3 + s - 1 = s + 2 := by omega
    obtain ⟨X, hX, hXu⟩ := lem_barlotti_extension_dim_three hdvd (by simpa [hn3, hr3] using hK)
    have hncomp : ¬ IsCompleteProjectiveArc K (3 + s - 1) := fun hcomp ↦ by
      have : Finite (Fin 3 → F) := Module.finite_of_finite F
      have hc1 : K.ncard + 1 = (s + 1) * (Nat.card F + 1) + 3 - 2 := by
        rw [(isProjectiveArc_iff.mp hK).2.2.1, Nat.add_one_mul]; omega
      exact (isCompleteProjectiveArc_iff.mp hcomp) X hX.1
        (hc1.symm ▸ isMaximalProjectiveArc_iff.mp hX.2.2.2.1)
    exact ⟨hncomp, X, by simpa [hr3] using hX, fun Y hY ↦ hXu Y (by simpa [hr3] using hY)⟩
  · obtain ⟨X, ⟨-, -, hmax, -⟩, -⟩ := exists_unique_secant_avoiding_extension hk hdvd hK
    exact False.elim (not_isMaximalProjectiveArc_of_four_le hk4 hs_pos hs_lt hmax)

/-- **Corollary 1 (`\label{cor: Barlotti bound on m^s(k,q)}`, repaired antecedent)**: if `3 ≤ k`,
`0 < s < q - 2`, `(s + 2) ∣ q`, and `m^s(k, q) ≥ (s + 1)(q + 1) + k - 3`, then
`m^s(k, q) = (s + 1)(q + 1) + k - 2`. -/
theorem cor_barlotti_bound_on_maxProjectiveArcSize {F : Type*} [Field F] [Finite F] {k s : ℕ}
    (hk : 3 ≤ k) (hs_pos : 0 < s) (hs_lt : s < Nat.card F - 2) (hdvd : (s + 2) ∣ Nat.card F)
    (hle : (s + 1) * (Nat.card F + 1) + k - 3 ≤ maxProjectiveArcSize F k s) :
    maxProjectiveArcSize F k s = (s + 1) * (Nat.card F + 1) + k - 2 := by
  have hub := maxProjectiveArcSize_le F (by omega : 2 ≤ k) s
  by_contra hne; have : 2 ≤ Nat.card F := Finite.one_lt_card
  have heq : maxProjectiveArcSize F k s = (s + 1) * (Nat.card F + 1) + k - 3 := by omega
  obtain ⟨K, hK, hcomp⟩ := exists_complete_isProjectiveArc_of_le_maxProjectiveArcSize
    (by omega : 2 ≤ k) (by rw [Nat.add_one_mul]; omega) hle
  rw [heq] at hK; exact (lem_main_result hk hs_pos hs_lt hdvd hK).1 hcomp

/-- **Sharp higher-dimensional upper bound (`4 ≤ k`)**: for `4 ≤ k` and `0 < s < q - 2`,
`maxProjectiveArcSize F k s ≤ (s + 1) * (Nat.card F + 1) + k - 4`. -/
theorem maxProjectiveArcSize_le_near_maximal_pred_of_four_le {F : Type*} [Field F] [Finite F]
    {k s : ℕ} (hk : 4 ≤ k) (hs_pos : 0 < s) (hs_lt : s < Nat.card F - 2) :
    maxProjectiveArcSize F k s ≤ (s + 1) * (Nat.card F + 1) + k - 4 := by
  by_contra hgt; have : 2 ≤ Nat.card F := Finite.one_lt_card
  have : Finite (Fin k → F) := Module.finite_of_finite F
  have hge : (s + 1) * (Nat.card F + 1) + k - 3 ≤ maxProjectiveArcSize F k s := by
    rw [Nat.add_one_mul] at hgt ⊢; omega
  obtain ⟨K, hK, -⟩ := exists_complete_isProjectiveArc_of_le_maxProjectiveArcSize
    (by omega : 2 ≤ k) (by rw [Nat.add_one_mul]; omega) hge
  obtain ⟨S, hSK, hScard⟩ := Set.exists_subset_card_eq (s := K) (show k - 3 ≤ K.ncard by
    rw [(isProjectiveArc_iff.mp hK).2.2.1]; rw [Nat.add_one_mul] at hge; omega)
  obtain ⟨hWdim, -, -, harc_q⟩ := quotient_arc_of_subset (d := k - 3) (by omega) hK hge hSK hScard
  have : Nonempty (ℙ F ((Fin k → F) ⧸ (Subspace.span S).submodule)) :=
    nonempty_quotient_projectivization (by rw [Module.finrank_fin_fun, hWdim]; omega)
  let e := quotToFinEquiv hWdim (show k - 3 + 3 = k by omega)
  have hr3 : k - (k - 3) + s - 1 = 3 + s - 1 := by omega
  have hK₃ : IsProjectiveArc (mapEquiv e '' (linearProjection (Subspace.span S).submodule.mkQ ''
      (K \ (Subspace.span S : Set _)))) (maxProjectiveArcSize F k s - (k - 3)) (3 + s - 1) :=
    (isProjectiveArc_image_map_iff e _ _ _).mpr (hr3 ▸ harc_q)
  have hm3 := le_maxProjectiveArcSize_of_isProjectiveArc (by decide : 2 ≤ 3) hK₃
  have hdvd : (s + 2) ∣ Nat.card F := Classical.byContradiction fun hndvd ↦ by
    have := maxProjectiveArcSize_le_of_not_dvd hs_pos hs_lt hndvd
    rw [Nat.add_one_mul] at hge this; omega
  have heq := cor_barlotti_bound_on_maxProjectiveArcSize (by omega) hs_pos hs_lt hdvd hge
  exact not_isMaximalProjectiveArc_of_four_le hk hs_pos hs_lt
    (isMaximalProjectiveArc_iff.mpr (heq ▸ hK))

/-- **Genuine-carrier counterexample to the literal `m^s(3, q)` antecedent in Corollary 1**: over
`F = GaloisField 2 3` (`q = 8`) at `k = 4, s = 2`, all standing assumptions hold (`3 ≤ 4`,
`0 < 2 < 8 - 2`, `(2 + 2) ∣ 8`) and `m^2(3, 8) = 28 ≥ (2 + 1)(8 + 1) + 4 - 3 = 28`, yet
`m^2(4, 8) ≤ 27 ≠ 29 = (2 + 1)(8 + 1) + 4 - 2`. -/
theorem counterexample_cor_one_literal_typo :
    3 ≤ (4 : ℕ) ∧ 0 < (2 : ℕ) ∧ 2 < Nat.card (GaloisField 2 3) - 2 ∧
    (2 + 2) ∣ Nat.card (GaloisField 2 3) ∧
    (2 + 1) * (Nat.card (GaloisField 2 3) + 1) + 4 - 3 ≤
      maxProjectiveArcSize (GaloisField 2 3) 3 2 ∧
    maxProjectiveArcSize (GaloisField 2 3) 4 2 ≠
      (2 + 1) * (Nat.card (GaloisField 2 3) + 1) + 4 - 2 := by
  have hq : Nat.card (GaloisField 2 3) = 8 := GaloisField.card 2 3 (by decide : 3 ≠ 0)
  have hm3 := maxProjectiveArcSize_galoisField_two_three_two
  have hm4 := maxProjectiveArcSize_le_near_maximal_pred_of_four_le
    (F := GaloisField 2 3) (k := 4) (s := 2) (by decide) (by decide) (by omega)
  omega

/-- **Intended-domain non-vacuity witness for Lemma 4**: over `GaloisField 2 3` (`q = 8, k = 3,
s = 2`), deleting one point from Denniston's maximal `(28, 4)`-arc produces a concrete `(27, 4)`-
arc `K` jointly satisfying every hypothesis of `lem_main_result`. -/
theorem exists_intended_domain_arc_gf8 :
    ∃ K : Set (ℙ (GaloisField 2 3) (Fin 3 → GaloisField 2 3)),
      3 ≤ (3 : ℕ) ∧ 0 < (2 : ℕ) ∧ 2 < Nat.card (GaloisField 2 3) - 2 ∧
      (2 + 2) ∣ Nat.card (GaloisField 2 3) ∧
      IsProjectiveArc K ((2 + 1) * (Nat.card (GaloisField 2 3) + 1) + 3 - 3) (3 + 2 - 1) := by
  have : Finite (Fin 3 → GaloisField 2 3) := Module.finite_of_finite (GaloisField 2 3)
  have hq : Nat.card (GaloisField 2 3) = 8 := GaloisField.card 2 3 (by decide : 3 ≠ 0)
  obtain ⟨K₀, hK₀⟩ := exists_isMaximalProjectiveArc_galoisField_two_three
  have hK₀_card := (isProjectiveArc_iff.mp (isMaximalProjectiveArc_iff.mp hK₀)).2.2.1
  obtain ⟨P, hPK₀⟩ := (Set.ncard_pos (Set.toFinite K₀)).mp (by rw [hK₀_card, hq]; decide)
  have hK := isProjectiveArc_sdiff_singleton_of_isMaximalProjectiveArc_fin_three hK₀ hPK₀
  have hn3 : (2 + 1) * (Nat.card (GaloisField 2 3) + 1) + 3 - 3 =
    (2 + 1) * (Nat.card (GaloisField 2 3) + 1) := by omega
  exact ⟨K₀ \ {P}, le_rfl, by decide, by omega, by rw [hq]; decide, by simpa [hn3] using hK⟩
end MainResultAndCorollaries
end Papers.arxiv_2511_06193
