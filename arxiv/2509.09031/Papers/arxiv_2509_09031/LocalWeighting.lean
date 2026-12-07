module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung Nguyen, Alex Scott, Paul Seymour,
   "Asymptotic structure. II. Path-width and additive quasi-isometry", arXiv:2509.09031 (v3),
   https://arxiv.org/abs/2509.09031v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_09031.Defs
public import Papers.arxiv_2509_09031.GetWeights
public import Papers.arxiv_2509_09031.MapGeo

import Mathlib.Order.Int.LeastGreatest

/-!
# Local Weighting Along a Geodesic (`as2.tex` Section 2.2, 2.4, 2.5)

Formalizes the local weighting theorems (`2.2` `fixgeo0`, `2.5` `fixgeo`, and the infinite
specialization `mapgeo_infinite` of `2.4`) together with the `pathGraph 2 → completeGraph (Fin 1)`
disproofs (`not_mapgeo_literal`, `not_fixgeo0_literal`).
-/

public section

namespace Papers.arxiv_2509_09031

open SimpleGraph

private lemma reachable_ne_exists_adj {W : Type*} {H : SimpleGraph W} {u v : W}
    (hr : H.Reachable u v) (hne : u ≠ v) : ∃ x : W, H.Adj u x := by
  obtain ⟨p⟩ := hr; cases p with
  | nil => exact absurd rfl hne
  | @cons _ x _ hadj _ => exact ⟨x, hadj⟩

/-- Unconditional infinite-interval specialization of `2.4` (`mapgeo`). -/
theorem mapgeo_infinite {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {C : ℕ} (hC : 2 ≤ C) {φ : V → W} (hφ : G.IsNatGraphQuasiIsometry H (C - 1) C φ)
    {I : Set ℤ} {P : IndexedPath G I} (hP : IsIndexedGeodesic P) (hI : I.Infinite) :
    ∃ (K : Set ℤ) (Q : IndexedPath H K) (J : Set ℤ) (hJI : J ⊆ I) (k : J → K),
      IsIntInterval K ∧ IsIntCofinal J I ∧ StrictMono (fun j : J ↦ (k j).1) ∧
      (∀ t : K, ∃ i j : J, (k i).1 ≤ t.1 ∧ t.1 ≤ (k j).1) ∧
      (∀ ⦃i j : J⦄, i.1 ≤ j.1 → (∀ m : ℤ, i.1 < m → m < j.1 → m ∉ J) →
        j.1 - i.1 ≤ 2 * C ^ 2 ∧ (k j).1 - (k i).1 ≤ 2 * C) ∧
      (∀ ⦃i j : J⦄, i.1 < j.1 →
        ((j.1 - i.1).natAbs : ℕ∞) ≤ (4 * C ^ 2 - 1) * H.edist (Q.vert (k i)) (Q.vert (k j))) ∧
      (∀ ⦃i j : J⦄, i.1 < j.1 → (k j).1 - (k i).1 ≤ 2 * C * (j.1 - i.1)) ∧
      (∀ j : J, H.edist (φ (P.vert ⟨j.1, hJI j.2⟩)) (Q.vert (k j)) ≤ 2 * C) ∧
      (∀ v : K, ∃ j : J, H.edist (Q.vert v) (φ (P.vert ⟨j.1, hJI j.2⟩)) ≤ C) := by
  have hguard : I = ∅ ∨ I.Subsingleton ∨
      ∀ (i : ℤ) (hi : i ∈ I), ∃ x : W, H.Adj (φ (P.vert ⟨i, hi⟩)) x := by
    right; right; intro i hi
    obtain ⟨j, hjI, hjnot⟩ := Set.not_subset.mp fun hsub ↦
      hI ((Finset.finite_toSet (Finset.Icc (i - 2 * C) (i + 2 * C))).subset hsub)
    simp only [Finset.coe_Icc, Set.mem_Icc, not_and, not_le] at hjnot
    have hdist_ge : 2 * C < (j - i).natAbs :=
      (lt_or_ge j (i - 2 * C)).elim (fun _ ↦ by omega) fun h1 ↦ by have := hjnot h1; omega
    have hne : φ (P.vert ⟨i, hi⟩) ≠ φ (P.vert ⟨j, hjI⟩) := fun heq ↦ by
      have h2 := (isNatGraphQuasiIsometry_iff.mp hφ).2.1 (P.vert ⟨i, hi⟩) (P.vert ⟨j, hjI⟩)
        (by rw [heq, H.edist_self]; exact WithTop.coe_lt_top 0)
      rw [heq, H.edist_self, mul_zero, zero_add,
        (isIndexedGeodesic_iff.mp hP).2 ⟨i, hi⟩ ⟨j, hjI⟩] at h2
      have hnat : (j - i).natAbs ≤ C := by exact_mod_cast h2
      omega
    exact reachable_ne_exists_adj (H.reachable_of_edist_ne_top
      (lt_of_le_of_lt (geodesic_qi_dist_le hφ hP hi hjI) (WithTop.coe_lt_top _)).ne) hne
  obtain ⟨K, Q, J, hJI, k, hK, hcof, rest⟩ := mapgeo hC hφ hP hguard
  exact ⟨K, Q, J, hJI, k, hK, hcof hI.nonempty, rest⟩

private lemma path2_to_K1_no_cofinal :
    ∃ (I : Set ℤ) (P : IndexedPath (pathGraph 2) I),
      I.Nonempty ∧ IsIndexedGeodesic P ∧
      (pathGraph 2).IsNatGraphQuasiIsometry (completeGraph (Fin 1)) 3 4 (fun _ ↦ 0) ∧
      ∀ {K : Set ℤ} (_Q : IndexedPath (completeGraph (Fin 1)) K) {J : Set ℤ},
        IsIntCofinal J I → ∀ k : J → K, ¬ StrictMono (fun j : J ↦ (k j).1) := by
  let I : Set ℤ := Set.Icc 0 1
  let P : IndexedPath (pathGraph 2) I :=
    { vert := fun t ↦ ⟨t.1.toNat, by have := t.2; simp only [I, Set.mem_Icc] at this; omega⟩
      injective := fun a b hab ↦ Subtype.ext (by
        have ha := a.2; have hb := b.2; simp only [I, Set.mem_Icc] at ha hb
        have := congrArg Fin.val hab; dsimp at this; omega)
      adj_succ := fun i hi hi1 ↦ by
        simp only [I, Set.mem_Icc] at hi hi1; rw [pathGraph_adj]; left; dsimp; omega }
  have hP : IsIndexedGeodesic P := (isIndexedGeodesic_iff).mpr ⟨isIntInterval_Icc 0 1, fun a b ↦ by
    have ha := a.2; have hb := b.2; simp only [I, Set.mem_Icc] at ha hb
    rcases (by omega : a.1 = b.1 ∨ (a.1 = 0 ∧ b.1 = 1) ∨ (a.1 = 1 ∧ b.1 = 0)) with
      heq | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Subtype.ext heq, SimpleGraph.edist_self]; simp
    · have hadj : (pathGraph 2).Adj (P.vert a) (P.vert b) := by
        rw [pathGraph_adj]; left; dsimp [P]; omega
      rw [edist_eq_one_of_adj hadj, h1, h2]; norm_num
    · have hadj : (pathGraph 2).Adj (P.vert a) (P.vert b) := by
        rw [pathGraph_adj]; right; dsimp [P]; omega
      rw [edist_eq_one_of_adj hadj, h1, h2]; norm_num⟩
  have hqi : (pathGraph 2).IsNatGraphQuasiIsometry (completeGraph (Fin 1)) 3 4 (fun _ ↦ 0) := by
    rw [isNatGraphQuasiIsometry_iff]
    refine ⟨fun u v _ ↦ by simp, fun u v _ ↦ ?_, fun y ↦ ⟨0, by simp [Subsingleton.elim y 0]⟩⟩
    rcases eq_or_ne u v with rfl | huv
    · simp
    · have hadj : (pathGraph 2).Adj u v := by rw [pathGraph_adj]; omega
      exact (edist_eq_one_of_adj hadj).le.trans (by simp)
  refine ⟨I, P, ⟨0, by simp [I]⟩, hP, hqi, fun {K} Q J hJ k hk ↦ ?_⟩
  rcases (isIntCofinal_iff J I).mp hJ with ⟨_, _, hmin, hmax⟩
  have h0J : (0 : ℤ) ∈ J := ((hmin 0).mp ⟨by simp [I], fun z hz ↦ hz.1⟩).1
  have h1J : (1 : ℤ) ∈ J := ((hmax 1).mp ⟨by simp [I], fun z hz ↦ hz.2⟩).1
  have hlt := hk (show (⟨0, h0J⟩ : J) < ⟨1, h1J⟩ from by change (0 : ℤ) < 1; omega)
  exact (fun heq ↦ hlt.ne (congrArg Subtype.val heq)) (Q.injective (Subsingleton.elim _ _))

/-- Disproof of literal `2.4` (`as2.tex:369-384`): mapping `pathGraph 2` onto
`completeGraph (Fin 1)` forces `J = {0, 1}` when `J` is cofinal with `I = {0, 1}`, impossible in
`Fin 1`. -/
theorem not_mapgeo_literal :
    ¬ (∀ {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {C : ℕ} (_hC : 2 ≤ C)
      {φ : V → W} (_hφ : G.IsNatGraphQuasiIsometry H (C - 1) C φ)
      {I : Set ℤ} {P : IndexedPath G I} (_hP : IsIndexedGeodesic P),
      ∃ (K : Set ℤ) (_Q : IndexedPath H K) (J : Set ℤ) (_hJI : J ⊆ I) (k : J → K),
        IsIntInterval K ∧ (I.Nonempty → IsIntCofinal J I) ∧
        StrictMono (fun j : J ↦ (k j).1)) := by
  intro hlit
  obtain ⟨I, P, hIne, hP, hqi, hno⟩ := path2_to_K1_no_cofinal
  obtain ⟨K, Q, J, _, k, _, hcof, hk⟩ := hlit (by omega : 2 ≤ 4) hqi hP
  exact hno Q (hcof hIne) k hk

/-! ### 4. `fixgeo0` (`2.2`) and `fixgeo` (`2.5`) -/

/-- Disproof of literal `2.2` (`as2.tex:295-309`): mapping `pathGraph 2` onto
`completeGraph (Fin 1)` forces `J = {0, 1}` when `J` is cofinal with `I = {0, 1}`, impossible for
distinct vertices in `Fin 1`. -/
theorem not_fixgeo0_literal :
    ¬ (∀ {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {C : ℕ} (_hC : 4 ≤ C)
      {φ : V → W} (_hφ : G.IsNatGraphQuasiIsometry H (C - 1) C φ)
      {I : Set ℤ} (_hI : I.Nonempty) {P : IndexedPath G I} (_hP : IsIndexedGeodesic P),
      ∃ (w : Sym2 W → ℕ) (K : Set ℤ) (_Q : IndexedPath H K) (J : Set ℤ) (_hJI : J ⊆ I) (k : J → K),
        HasWeightSizeLe H w (32 * C ^ 4) ∧ IsIntCofinal J I ∧
        StrictMono (fun j : J ↦ (k j).1)) := by
  intro hlit
  obtain ⟨I, P, hIne, hP, hqi, hno⟩ := path2_to_K1_no_cofinal
  obtain ⟨_, K, Q, J, _, k, _, hcof, hk⟩ := hlit (by omega : 4 ≤ 4) hqi hIne hP
  exact hno Q hcof k hk

private lemma fixgeo_guarded {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {C : ℕ} (hC : 2 ≤ C) {φ : V → W} (hφ : G.IsNatGraphQuasiIsometry H (C - 1) C φ)
    {I : Set ℤ} (hI : I.Nonempty) {P : IndexedPath G I} (hP : IsIndexedGeodesic P)
    (hguard : I.Subsingleton ∨
      ∀ (i : ℤ) (hi : i ∈ I), ∃ x : W, H.Adj (φ (P.vert ⟨i, hi⟩)) x) :
    ∃ (w : Sym2 W → ℕ) (K : Set ℤ) (Q : IndexedPath H K) (J : Set ℤ) (hJI : J ⊆ I) (k : J → K),
      HasWeightSizeLe H w (32 * C ^ 4) ∧ IsIntInterval K ∧ IsIntCofinal J I ∧
      StrictMono (fun j : J ↦ (k j).1) ∧
      (∀ t : K, ∃ i j : J, (k i).1 ≤ t.1 ∧ t.1 ≤ (k j).1) ∧
      IsWeightedPathGeodesic w Q ∧
      (∀ ⦃i j : J⦄, i.1 ≤ j.1 →
        H.edistWeight w (Q.vert (k i)) (Q.vert (k j)) = ((j.1 - i.1).natAbs : ℕ∞)) ∧
      (∀ i : I, ∃ j : J, (j.1 - i.1).natAbs ≤ C ^ 2 ∧
        H.edist (φ (P.vert i)) (Q.vert (k j)) < C ^ 3) ∧
      (∀ j : J, H.edist (φ (P.vert ⟨j.1, hJI j.2⟩)) (Q.vert (k j)) ≤ 2 * C) ∧
      (∀ v : K, ∃ j : J, H.edist (Q.vert v) (φ (P.vert ⟨j.1, hJI j.2⟩)) ≤ C) := by
  classical
  obtain ⟨K, Q, J, hJI, k, hcof, hK, hk_mono, hcov, hcons, hedist, hdistQ, hPQ, hQK⟩ :=
    mapgeo_strong hC hφ hP (Or.inr hguard)
  have hcofI : IsIntCofinal J I := hcof hI
  let L : ℕ := 4 * C ^ 2 - 1
  have hC2_4 : 4 ≤ C ^ 2 := by nlinarith
  have hL : 1 ≤ L := by dsimp [L]; omega
  have h4C : 4 * C ≤ 2 * C ^ 2 := by nlinarith
  have h2C_L : 2 * C ≤ L := by dsimp [L]; omega
  obtain ⟨w, hwsize, hwgeo, hwt⟩ := getweights hL hK Q k hk_mono hcov
    (fun i j hij hno ↦ hij.eq_or_lt.elim (fun h ↦ by omega) fun hlt ↦ by
      have hgap := (hcons hlt hno).1
      have hL_ge : 2 * C ^ 2 - C ≤ L := by dsimp [L]; omega
      omega)
    (fun i j hij hno ↦ (hcons hij hno).2.1.trans (by exact_mod_cast h2C_L))
    (fun i j hij ↦ (hedist hij).trans (mul_le_mul_of_nonneg_right le_rfl (by simp)))
    (fun i j hij ↦ (hdistQ hij).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast h2C_L) (by omega)))
  have hL1 : L ≤ 4 * C ^ 2 := by dsimp [L]; omega
  have hL2 : 2 * L + 1 ≤ 8 * C ^ 2 := by dsimp [L]; omega
  have hw_bd : L * (2 * L + 1) ≤ 32 * C ^ 4 :=
    (Nat.mul_le_mul hL1 hL2).trans_eq (by ring)
  have h2C3 : 2 * C < C ^ 3 := by
    have : 4 * C ≤ C ^ 3 := by nlinarith
    omega
  refine ⟨w, K, Q, J, hJI, k, hwsize.mono hw_bd, hK, hcofI, hk_mono, hcov, hwgeo, hwt, ?_, hPQ,
    hQK⟩
  intro i; by_cases hiJ : i.1 ∈ J
  · exact ⟨⟨i.1, hiJ⟩, by simp, (hPQ ⟨i.1, hiJ⟩).trans_lt (Nat.cast_lt.mpr h2C3)⟩
  · obtain ⟨a, haJ, b, hbJ, hai, hib⟩ := isIntCofinal_exists_bounds hcofI i.2
    obtain ⟨j₁, ⟨hj₁J, hj₁_le⟩, hj₁_max⟩ := Int.exists_greatest_of_bdd
      (P := fun x ↦ x ∈ J ∧ x ≤ i.1) ⟨i.1, fun _ h ↦ h.2⟩ ⟨a, haJ, hai⟩
    obtain ⟨j₂, ⟨hj₂J, hj₂_ge⟩, hj₂_min⟩ := Int.exists_least_of_bdd
      (P := fun x ↦ x ∈ J ∧ i.1 ≤ x) ⟨i.1, fun _ h ↦ h.2⟩ ⟨b, hbJ, hib⟩
    have hij1 : j₁ < i.1 := lt_of_le_of_ne hj₁_le fun h ↦ hiJ (h ▸ hj₁J)
    have hij2 : i.1 < j₂ := lt_of_le_of_ne hj₂_ge fun h ↦ hiJ (h.symm ▸ hj₂J)
    have hno : ∀ m : ℤ, j₁ < m → m < j₂ → m ∉ J := fun m hm1 hm2 hmJ ↦ (le_or_gt m i.1).elim
      (fun hmi ↦ absurd (hj₁_max m ⟨hmJ, hmi⟩) (not_le_of_gt hm1))
      (fun him ↦ absurd (hj₂_min m ⟨hmJ, him.le⟩) (not_le_of_gt hm2))
    obtain ⟨hgap, _, hsum1, hsum2⟩ := hcons (i := ⟨j₁, hj₁J⟩) (j := ⟨j₂, hj₂J⟩)
      (by change j₁ < j₂; omega) hno
    let j : J := if i.1 - j₁ ≤ j₂ - i.1 then ⟨j₁, hj₁J⟩ else ⟨j₂, hj₂J⟩
    have hj_dist : (j.1 - i.1).natAbs ≤ C ^ 2 := by
      dsimp only at hgap; dsimp only [j]; split_ifs <;> dsimp only <;> omega
    have hsum_j : H.edist (φ (P.vert ⟨j₁, hJI hj₁J⟩)) (Q.vert (k j)) +
        H.edist (Q.vert (k j)) (φ (P.vert ⟨j₂, hJI hj₂J⟩)) ≤ ((2 * C : ℕ) : ℕ∞) := by
      dsimp only [j]; split_ifs <;> [exact hsum1; exact hsum2]
    set e := H.edist (φ (P.vert i)) (Q.vert (k j))
    have he1 : e ≤ H.edist (φ (P.vert i)) (φ (P.vert ⟨j₁, hJI hj₁J⟩)) +
        H.edist (φ (P.vert ⟨j₁, hJI hj₁J⟩)) (Q.vert (k j)) := H.edist_triangle
    have he2 : e ≤ H.edist (φ (P.vert i)) (φ (P.vert ⟨j₂, hJI hj₂J⟩)) +
        H.edist (Q.vert (k j)) (φ (P.vert ⟨j₂, hJI hj₂J⟩)) := by
      rw [H.edist_comm (u := Q.vert (k j))]; exact H.edist_triangle
    have h2e : e + e ≤ (((C - 1) * (2 * C ^ 2 - C) + 4 * C : ℕ) : ℕ∞) := by
      have hd1 := geodesic_qi_dist_le hφ hP i.2 (hJI hj₁J)
      have hd2 := geodesic_qi_dist_le hφ hP i.2 (hJI hj₂J)
      have hsum_abs : (j₁ - i.1).natAbs + (j₂ - i.1).natAbs ≤ 2 * C ^ 2 - C := by
        dsimp only at hgap; omega
      calc e + e
          ≤ (H.edist (φ (P.vert i)) (φ (P.vert ⟨j₁, hJI hj₁J⟩)) +
              H.edist (φ (P.vert i)) (φ (P.vert ⟨j₂, hJI hj₂J⟩))) +
            (H.edist (φ (P.vert ⟨j₁, hJI hj₁J⟩)) (Q.vert (k j)) +
              H.edist (Q.vert (k j)) (φ (P.vert ⟨j₂, hJI hj₂J⟩))) :=
            (add_le_add he1 he2).trans_eq (by ac_rfl)
        _ ≤ (((C - 1) * ((j₁ - i.1).natAbs + (j₂ - i.1).natAbs) + 4 * C : ℕ) : ℕ∞) :=
            (add_le_add (add_le_add hd1 hd2) hsum_j).trans_eq (by push_cast; ring)
        _ ≤ _ := by gcongr
    have he_eq : e = e.toNat := edist_eq_toNat (le_self_add.trans h2e)
    rw [he_eq] at h2e
    have h2e_nat : 2 * e.toNat ≤ (C - 1) * (2 * C ^ 2 - C) + 4 * C :=
      Nat.cast_le.mp ((by simpa [two_mul] using h2e :
        ((2 * e.toNat : ℕ) : ℕ∞) ≤ (((C - 1) * (2 * C ^ 2 - C) + 4 * C : ℕ) : ℕ∞)))
    have hstrict : (C - 1) * (2 * C ^ 2 - C) + 4 * C < 2 * C ^ 3 := by
      zify [show 1 ≤ C by omega, show C ≤ 2 * C ^ 2 by nlinarith]
      nlinarith [show (2 : ℤ) ≤ C by exact_mod_cast hC]
    exact ⟨j, hj_dist, by change e < C ^ 3; rw [he_eq]; exact Nat.cast_lt.mpr (by omega)⟩

/-- Repaired `2.2` (`as2.tex:295-309`): local weighting along a geodesic `P` with cofinal
`J ⊆ I` for `4 ≤ C` under nonemptiness and the 2-vertex image-component/subsingleton guard. -/
theorem fixgeo0 {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {C : ℕ} (hC : 4 ≤ C) {φ : V → W} (hφ : G.IsNatGraphQuasiIsometry H (C - 1) C φ)
    {I : Set ℤ} (hI : I.Nonempty) {P : IndexedPath G I} (hP : IsIndexedGeodesic P)
    (hguard : I.Subsingleton ∨
      ∀ (i : ℤ) (hi : i ∈ I), ∃ x : W, H.Adj (φ (P.vert ⟨i, hi⟩)) x) :
    ∃ (w : Sym2 W → ℕ) (K : Set ℤ) (Q : IndexedPath H K) (J : Set ℤ) (hJI : J ⊆ I) (k : J → K),
      HasWeightSizeLe H w (32 * C ^ 4) ∧ IsIntInterval K ∧ IsIntCofinal J I ∧
      StrictMono (fun j : J ↦ (k j).1) ∧
      (∀ t : K, ∃ i j : J, (k i).1 ≤ t.1 ∧ t.1 ≤ (k j).1) ∧
      IsWeightedPathGeodesic w Q ∧
      (∀ ⦃i j : J⦄, i.1 ≤ j.1 →
        H.edistWeight w (Q.vert (k i)) (Q.vert (k j)) = ((j.1 - i.1).natAbs : ℕ∞)) ∧
      (∀ i : I, ∃ j : J, (j.1 - i.1).natAbs ≤ C ^ 2 ∧
        H.edist (φ (P.vert i)) (Q.vert (k j)) < C ^ 3) ∧
      (∀ j : J, H.edist (φ (P.vert ⟨j.1, hJI j.2⟩)) (Q.vert (k j)) ≤ 2 * C) ∧
      (∀ v : K, ∃ j : J, H.edist (Q.vert v) (φ (P.vert ⟨j.1, hJI j.2⟩)) ≤ C) :=
  fixgeo_guarded (by omega) hφ hI hP hguard

/-- Unconditional Theorem `2.5` (`as2.tex:467-505`): for all `2 ≤ C` and any integer-interval
geodesic `P` under a `(C - 1, C)`-quasi-isometry `φ : G → H`, produces a `32 * C ^ 4`-bounded
weighting `w`, a `w`-geodesic path `Q`, and a monotonic sub-index `J ⊆ I` (dropping cofinality
when `φ(P)` collapses to an isolated vertex). -/
theorem fixgeo {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {C : ℕ} (hC : 2 ≤ C) {φ : V → W} (hφ : G.IsNatGraphQuasiIsometry H (C - 1) C φ)
    {I : Set ℤ} {P : IndexedPath G I} (hP : IsIndexedGeodesic P) :
    ∃ (w : Sym2 W → ℕ) (K : Set ℤ) (Q : IndexedPath H K) (J : Set ℤ) (hJI : J ⊆ I) (k : J → K),
      HasWeightSizeLe H w (32 * C ^ 4) ∧ IsIntInterval K ∧
      StrictMono (fun j : J ↦ (k j).1) ∧
      (∀ t : K, ∃ i j : J, (k i).1 ≤ t.1 ∧ t.1 ≤ (k j).1) ∧
      IsWeightedPathGeodesic w Q ∧
      (∀ ⦃i j : J⦄, i.1 ≤ j.1 →
        H.edistWeight w (Q.vert (k i)) (Q.vert (k j)) = ((j.1 - i.1).natAbs : ℕ∞)) ∧
      (∀ i : I, ∃ j : J, (j.1 - i.1).natAbs ≤ C ^ 2 ∧
        H.edist (φ (P.vert i)) (Q.vert (k j)) < C ^ 3) ∧
      (∀ j : J, H.edist (φ (P.vert ⟨j.1, hJI j.2⟩)) (Q.vert (k j)) ≤ 2 * C) ∧
      (∀ v : K, ∃ j : J, H.edist (Q.vert v) (φ (P.vert ⟨j.1, hJI j.2⟩)) ≤ C) := by
  classical
  rcases I.eq_empty_or_nonempty with rfl | hIne
  · refine ⟨fun _ ↦ 0, ∅, emptyIndexedPath H, ∅, Set.Subset.rfl, fun j ↦ False.elim j.2,
      (hasWeightSizeLe_iff).mpr fun _ _ ↦ Nat.zero_le _, isIntInterval_empty,
      fun a ↦ False.elim a.2, fun t ↦ False.elim t.2,
      (isWeightedPathGeodesic_iff).mpr ⟨isIntInterval_empty, fun a ↦ False.elim a.2⟩,
      fun a ↦ False.elim a.2, fun i ↦ False.elim i.2, fun j ↦ False.elim j.2,
      fun v ↦ False.elim v.2⟩
  · by_cases hguard : I.Subsingleton ∨
        ∀ (i : ℤ) (hi : i ∈ I), ∃ x : W, H.Adj (φ (P.vert ⟨i, hi⟩)) x
    · obtain ⟨w, K, Q, J, hJI, k, hw, hK, _, hmono, hcov, hwgeo, hwt, hIJ, hPQ, hQK⟩ :=
        fixgeo_guarded hC hφ hIne hP hguard
      exact ⟨w, K, Q, J, hJI, k, hw, hK, hmono, hcov, hwgeo, hwt, hIJ, hPQ, hQK⟩
    · push Not at hguard
      obtain ⟨_, ⟨i₀, hi₀, hno⟩⟩ := hguard
      have hreach_eq : ∀ {x y : W}, H.Reachable x y → (∀ z, ¬ H.Adj x z) → x = y := by
        rintro x y ⟨p⟩ hp; cases p with | nil => rfl | @cons _ z _ ha _ => exact absurd ha (hp z)
      have hconst : ∀ i : I, φ (P.vert i) = φ (P.vert ⟨i₀, hi₀⟩) := fun i ↦ (hreach_eq
        (H.reachable_of_edist_ne_top
          (lt_of_le_of_lt (geodesic_qi_dist_le hφ hP hi₀ i.2) (WithTop.coe_lt_top _)).ne) hno).symm
      let Q := singletonIndexedPath H (φ (P.vert ⟨i₀, hi₀⟩))
      let k : ({i₀} : Set ℤ) → ({0} : Set ℤ) := fun _ ↦ ⟨0, rfl⟩
      refine ⟨fun _ ↦ 0, {0}, Q, {i₀}, Set.singleton_subset_iff.mpr hi₀, k,
        (hasWeightSizeLe_iff).mpr fun _ _ ↦ Nat.zero_le _, isIntInterval_singleton 0,
        fun a b hab ↦ by
          have ha : a.1 = i₀ := a.2; have hb : b.1 = i₀ := b.2; change a.1 < b.1 at hab; omega,
        fun t ↦ ⟨⟨i₀, rfl⟩, ⟨i₀, rfl⟩, by have ht : t.1 = 0 := t.2; simp [k, ht]⟩,
        (isWeightedPathGeodesic_iff).mpr ⟨isIntInterval_singleton 0, fun a b _ ↦ by
          obtain rfl : a = ⟨0, rfl⟩ := Subtype.ext a.2
          obtain rfl : b = ⟨0, rfl⟩ := Subtype.ext b.2; simp [Q]⟩,
        fun a b _ ↦ by
          have ha : a.1 = i₀ := a.2; have hb : b.1 = i₀ := b.2
          rw [ha, hb]; simp [Q],
        fun i ↦ ⟨⟨i₀, rfl⟩, ?_, ?_⟩,
        fun j ↦ by obtain rfl : j = ⟨i₀, rfl⟩ := Subtype.ext j.2; simp [Q],
        fun _ ↦ ⟨⟨i₀, rfl⟩, by simp [Q]⟩⟩
      · have h2 := (isNatGraphQuasiIsometry_iff.mp hφ).2.1 (P.vert ⟨i₀, hi₀⟩) (P.vert i)
          (by rw [hconst i, H.edist_self]; exact WithTop.coe_lt_top 0)
        rw [hconst i, H.edist_self, mul_zero, zero_add,
          (isIndexedGeodesic_iff.mp hP).2 ⟨i₀, hi₀⟩ i] at h2
        have hnat : (i.1 - i₀).natAbs ≤ C := by exact_mod_cast h2
        exact (by omega : (i₀ - i.1).natAbs ≤ C).trans (by nlinarith)
      · simp only [Q, k, singletonIndexedPath_vert]
        rw [hconst i, H.edist_self]; exact Nat.cast_lt.mpr (by positivity)


end Papers.arxiv_2509_09031
