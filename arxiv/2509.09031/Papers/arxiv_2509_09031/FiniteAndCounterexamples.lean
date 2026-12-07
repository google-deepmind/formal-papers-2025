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
public import Mathlib.Data.Set.Card

import Mathlib.Data.Finset.Sort

/-!
# Short Jump, Finite Line-Decompositions, and the Section 6 Counterexample

Formalizes Sections 4.2, 4.3, and the Section 6 example of Nguyen, Scott, and Seymour
(*Asymptotic structure. II. Path-width and additive quasi-isometry*, `arXiv:2509.09031v3`) under
standard Lean axioms:
- Short jump (`as2.tex:876-891`): `shortjump_walk`, `shortjump_general`, `shortjump`,
  `shortjump_preimage_le`, `shortjump_preimage_le_sub_one`.
- Finite decompositions (`as2.tex:896-910`): `not_finiteend_literal` and `finiteend`.
- Section 6 example (`as2.tex:1034-1047`): `not_exampleGraphLiteral_qi`, `exampleGraphRepaired_qi`
  (`(1, 3)`-QI), `not_exampleGraphRepaired_qi_one_two`, `not_exampleGraphRepaired_qi_one_one`,
  `exampleGraphRepaired_geodesic_at_most_two_centers`,
  `exampleGraphRepaired_no_spanning_geodesic`.
-/

public section

namespace Papers.arxiv_2509_09031

open SimpleGraph

/-! ### 1. Geodesics from shortest walks and preimage distance bounds -/

private lemma walk_subwalk_length {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    ∀ {i j : ℕ}, i ≤ j → j ≤ p.length →
      ∃ q : G.Walk (p.getVert i) (p.getVert j), q.length = j - i := by
  induction p with
  | nil =>
    intro i j hij hj; simp only [Walk.length_nil] at hj
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    exact ⟨.nil, rfl⟩
  | @cons a b c hab tail ih =>
    intro i j hij hj; rcases i with _ | i <;> rcases j with _ | j
    · exact ⟨.nil, rfl⟩
    · obtain ⟨q, hq⟩ := ih (Nat.zero_le j) (Nat.le_of_succ_le_succ hj)
      let w : G.Walk a (tail.getVert j) := Walk.cons hab (q.copy (Walk.getVert_zero tail) rfl)
      have hw : w.length = j + 1 - 0 := by rw [Walk.length_cons, Walk.length_copy, hq]; omega
      exact ⟨w, hw⟩
    · omega
    · obtain ⟨q, hq⟩ := ih (Nat.le_of_succ_le_succ hij) (Nat.le_of_succ_le_succ hj)
      exact ⟨q, by simpa [Nat.succ_sub_succ] using hq⟩

private lemma exists_indexedGeodesic_of_walk {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : (p.length : ℕ∞) = G.edist u v) :
    ∃ (I : Set ℤ) (P : IndexedPath G I),
      IsIndexedGeodesic P ∧ ∀ x ∈ p.support, x ∈ Set.range P.vert := by
  let n : ℕ := p.length
  let I : Set ℤ := {i : ℤ | 0 ≤ i ∧ i ≤ (n : ℤ)}
  have hed : ∀ {a b : ℕ}, a ≤ b → b ≤ n →
      G.edist (p.getVert a) (p.getVert b) = ((b - a : ℕ) : ℕ∞) := by
    intro a b hab hbn
    obtain ⟨q2, hq2⟩ := walk_subwalk_length p hab hbn
    have hupper : G.edist (p.getVert a) (p.getVert b) ≤ ((b - a : ℕ) : ℕ∞) :=
      (edist_le q2).trans_eq (by simp [hq2])
    obtain ⟨d, hd⟩ :=
      ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hupper)
    obtain ⟨q1, hq1⟩ := walk_subwalk_length p (Nat.zero_le a) (hab.trans hbn)
    obtain ⟨q3, hq3⟩ := walk_subwalk_length p hbn le_rfl
    have hsum : (n : ℕ∞) ≤ (a : ℕ∞) + ((d : ℕ∞) + ((n - b : ℕ) : ℕ∞)) :=
      (hp.trans_le (SimpleGraph.edist_triangle.trans
        (add_le_add le_rfl SimpleGraph.edist_triangle))).trans (by
          rw [← hd]; exact add_le_add (by simpa [Walk.getVert_zero, hq1] using edist_le q1)
            (add_le_add le_rfl (by simpa [n, Walk.getVert_length, hq3] using edist_le q3)))
    have hsum_nat : n ≤ a + (d + (n - b)) := by exact_mod_cast hsum
    have hd_le : d ≤ b - a := by
      exact_mod_cast (hd.symm ▸ hupper : (d : ℕ∞) ≤ ((b - a : ℕ) : ℕ∞))
    rw [← hd, show d = b - a by omega]
  have hed_any : ∀ i j : I, G.edist (p.getVert i.1.toNat) (p.getVert j.1.toNat) =
      (Int.natAbs (j.1 - i.1) : ℕ∞) := fun i j ↦ by
    have := i.2.1; have := j.2.1; have := i.2.2; have := j.2.2
    rcases le_total i.1 j.1 with hij | hji
    · rw [hed (Int.toNat_le_toNat hij) (by omega),
        show j.1.toNat - i.1.toNat = Int.natAbs (j.1 - i.1) by omega]
    · rw [edist_comm, hed (Int.toNat_le_toNat hji) (by omega),
        show i.1.toNat - j.1.toNat = Int.natAbs (j.1 - i.1) by omega]
  let P : IndexedPath G I :=
    { vert := fun i ↦ p.getVert i.1.toNat
      injective := fun i j hij ↦ Subtype.ext (by
        dsimp only at hij
        have hz : (Int.natAbs (j.1 - i.1) : ℕ∞) = 0 := by rw [← hed_any i j, hij, edist_self]
        have : Int.natAbs (j.1 - i.1) = 0 := by exact_mod_cast hz
        omega)
      adj_succ := fun i ⟨hi0, _⟩ ⟨_, hi1n⟩ ↦ by
        dsimp only; dsimp only [n] at hi1n
        rw [show (i + 1).toNat = i.toNat + 1 by omega]; exact p.adj_getVert_succ (by omega) }
  refine ⟨I, P, isIndexedGeodesic_iff.mpr
    ⟨(isIntInterval_iff I).mpr fun _ _ _ ⟨hi0, _⟩ ⟨_, hkn⟩ hij hjk ↦ ⟨by omega, by omega⟩,
      hed_any⟩, fun x hx ↦ ?_⟩
  obtain ⟨k, hkx, hkn⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  exact ⟨⟨(k : ℤ), by omega, by omega⟩, by simpa [P] using hkx⟩

/-- Preimage distance bound from a set-to-set bound under a `(C - 1, C)`-quasi-isometry with
surjective `φ`: if `H.vertexSetEdist {φ x} S ≤ d`, then
`G.vertexSetEdist {x} (φ ⁻¹' S) ≤ (C - 1) * d + C`. -/
theorem setEdist_preimage_le_of_setEdist_le {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {C : ℕ} {φ : V → W}
    (hφ : G.IsNatGraphQuasiIsometry H (C - 1) C φ) (hφ_surj : Function.Surjective φ)
    {x : V} {S : Set W} {d : ℕ} (hd : H.vertexSetEdist {φ x} S ≤ (d : ℕ∞)) :
    G.vertexSetEdist {x} (φ ⁻¹' S) ≤ (((C - 1) * d + C : ℕ) : ℕ∞) := by
  rw [vertexSetEdist_le_iff_exists] at hd ⊢
  obtain ⟨a, ha, y, hy, hay⟩ := hd; rw [Set.mem_singleton_iff] at ha; subst ha
  obtain ⟨z, rfl⟩ := hφ_surj y; refine ⟨x, Set.mem_singleton x, z, hy, ?_⟩
  have hb :=
    (isNatGraphQuasiIsometry_iff.mp hφ).2.1 x z (lt_of_le_of_lt hay (ENat.natCast_lt_top d))
  calc G.edist x z ≤ ((C - 1 : ℕ) : ℕ∞) * H.edist (φ x) (φ z) + (C : ℕ∞) := hb
    _ ≤ ((C - 1 : ℕ) : ℕ∞) * (d : ℕ∞) + (C : ℕ∞) := by gcongr
    _ = (((C - 1) * d + C : ℕ) : ℕ∞) := by norm_cast

/-! ### 2. Short jump (`as2.tex:876-891`) -/

/-- Walk form of the short-jump theorem (`as2.tex:876-891`), without requiring `φ` to be
surjective. -/
theorem shortjump_walk {V W T : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [LinearOrder T] [Nonempty T] {B : T → Set W} (hB : H.IsLineDecomposition T B) {C : ℕ}
    (hC : 1 ≤ C) {φ : V → W} (hφ : G.IsNatGraphQuasiIsometry H (C - 1) C φ)
    {t' t t'' : T} (ht1 : t' ≤ t) (ht2 : t ≤ t'')
    {u v : V} (hu : φ u ∈ B t') (hv : φ v ∈ B t'') (p : G.Walk u v) :
    ∃ x ∈ p.support, H.vertexSetEdist {φ x} (B t) ≤ ((C - 1 : ℕ) : ℕ∞) := by
  classical
  induction p generalizing t' with
  | @nil a =>
    exact ⟨a, Walk.start_mem_support _, (H.vertexSetEdist_le_edist (Set.mem_singleton (φ a))
      (hB.inter_subset_of_le ht1 ht2 ⟨hu, hv⟩)).trans (by simp)⟩
  | @cons u u' v hadj tail ih =>
    obtain ⟨te, hu'te⟩ := hB.exists_mem_of_vertex (φ u')
    rcases le_total te t with hte | hte
    · obtain ⟨x, hx_mem, hx_dist⟩ := ih hte hu'te hv
      exact ⟨x, List.mem_cons_of_mem u hx_mem, hx_dist⟩
    · have hphi_ed : H.edist (φ u) (φ u') ≤ ((2 * C - 1 : ℕ) : ℕ∞) := by
        have hb := (isNatGraphQuasiIsometry_iff.mp hφ).1 u u'
          ((edist_eq_one_iff_adj.mpr hadj).trans_lt ENat.one_lt_top)
        rw [edist_eq_one_iff_adj.mpr hadj, mul_one] at hb
        exact hb.trans_eq (by norm_cast; omega)
      obtain ⟨q, hq_len⟩ :=
        exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hphi_ed)
      obtain ⟨w, hw_mem, hw_bag⟩ := hB.exists_mem_support_mem_bag ht1 hte hu hu'te q
      have hsum : (q.takeUntil w hw_mem).length + (q.dropUntil w hw_mem).length ≤ 2 * C - 1 := by
        have hlen_eq :
            ((q.takeUntil w hw_mem).length + (q.dropUntil w hw_mem).length : ℕ∞) = q.length := by
          norm_cast; rw [← Walk.length_append, Walk.take_spec]
        exact_mod_cast (hq_len ▸ hlen_eq) ▸ hphi_ed
      rcases le_or_gt (q.takeUntil w hw_mem).length (C - 1) with hle | hgt
      · exact ⟨u, List.mem_cons_self, (H.vertexSetEdist_le_edist (Set.mem_singleton _) hw_bag).trans
          ((edist_le _).trans (by exact_mod_cast hle))⟩
      · have hdrop : (q.dropUntil w hw_mem).length ≤ C - 1 := by omega
        exact ⟨u', List.mem_cons_of_mem u (Walk.start_mem_support tail),
          (H.vertexSetEdist_le_edist (Set.mem_singleton _) hw_bag).trans
            (edist_comm.symm ▸ (edist_le _).trans (by exact_mod_cast hdrop))⟩

/-- Connected-subgraph form of the short-jump theorem (`as2.tex:876-891`), without requiring
`Function.Surjective φ`. -/
theorem shortjump_general {V W T : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [LinearOrder T] [Nonempty T] {B : T → Set W} (hB : H.IsLineDecomposition T B) {C : ℕ}
    (hC : 1 ≤ C) {φ : V → W} (hφ : G.IsNatGraphQuasiIsometry H (C - 1) C φ)
    {t' t t'' : T} (ht1 : t' ≤ t) (ht2 : t ≤ t'')
    {K : G.Subgraph} (hK : K.Connected)
    (ht' : (K.verts ∩ φ ⁻¹' B t').Nonempty) (ht'' : (K.verts ∩ φ ⁻¹' B t'').Nonempty) :
    ∃ x ∈ K.verts, H.vertexSetEdist {φ x} (B t) ≤ ((C - 1 : ℕ) : ℕ∞) := by
  obtain ⟨u, huK, huB⟩ := ht'; obtain ⟨v, hvK, hvB⟩ := ht''
  obtain ⟨q⟩ := hK.coe ⟨u, huK⟩ ⟨v, hvK⟩
  obtain ⟨x, hx_sup, hx_dist⟩ := shortjump_walk hB hC hφ ht1 ht2
    (u := K.hom ⟨u, huK⟩) (v := K.hom ⟨v, hvK⟩) huB hvB (q.map K.hom)
  rw [Walk.support_map, List.mem_map] at hx_sup; obtain ⟨y, _, rfl⟩ := hx_sup
  exact ⟨y.1, y.2, hx_dist⟩

/-- The short-jump theorem (`as2.tex:876-882`): for a surjective `(C - 1, C)`-quasi-isometry `φ`
(`C ≥ 1`) and a connected subgraph `K` meeting `φ ⁻¹' B t'` and `φ ⁻¹' B t''` with
`t' ≤ t ≤ t''`, there is `x ∈ K.verts` with `H.vertexSetEdist {φ x} (B t) ≤ C - 1`. -/
theorem shortjump {V W T : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [LinearOrder T] [Nonempty T] {B : T → Set W} (hB : H.IsLineDecomposition T B) {C : ℕ}
    (hC : 1 ≤ C) {φ : V → W} (_hφ_surj : Function.Surjective φ)
    (hφ : G.IsNatGraphQuasiIsometry H (C - 1) C φ)
    {t' t t'' : T} (ht1 : t' ≤ t) (ht2 : t ≤ t'')
    {K : G.Subgraph} (hK : K.Connected)
    (ht' : (K.verts ∩ φ ⁻¹' B t').Nonempty) (ht'' : (K.verts ∩ φ ⁻¹' B t'').Nonempty) :
    ∃ x ∈ K.verts, H.vertexSetEdist {φ x} (B t) ≤ ((C - 1 : ℕ) : ℕ∞) :=
  shortjump_general hB hC hφ ht1 ht2 hK ht' ht''

/-- Preimage consequence of `shortjump` for `1 ≤ C` (`G.vertexSetEdist {x} (φ ⁻¹' B t) ≤ C ^ 2`). -/
theorem shortjump_preimage_le {V W T : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [LinearOrder T] [Nonempty T] {B : T → Set W} (hB : H.IsLineDecomposition T B) {C : ℕ}
    (hC : 1 ≤ C) {φ : V → W} (hφ_surj : Function.Surjective φ)
    (hφ : G.IsNatGraphQuasiIsometry H (C - 1) C φ)
    {t' t t'' : T} (ht1 : t' ≤ t) (ht2 : t ≤ t'')
    {K : G.Subgraph} (hK : K.Connected)
    (ht' : (K.verts ∩ φ ⁻¹' B t').Nonempty) (ht'' : (K.verts ∩ φ ⁻¹' B t'').Nonempty) :
    ∃ x ∈ K.verts, G.vertexSetEdist {x} (φ ⁻¹' B t) ≤ ((C ^ 2 : ℕ) : ℕ∞) := by
  obtain ⟨x, hxK, hxd⟩ := shortjump_general hB hC hφ ht1 ht2 hK ht' ht''
  exact ⟨x, hxK, (setEdist_preimage_le_of_setEdist_le hφ hφ_surj hxd).trans
    (Nat.cast_le.mpr (by nlinarith [Nat.sub_add_cancel hC]))⟩

/-- Preimage consequence of `shortjump` for `2 ≤ C` (`G.vertexSetEdist {x} (φ ⁻¹' B t) ≤ C ^ 2 - 1`,
as used in `as2.tex:1259-1260`). -/
theorem shortjump_preimage_le_sub_one {V W T : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [LinearOrder T] [Nonempty T] {B : T → Set W} (hB : H.IsLineDecomposition T B) {C : ℕ}
    (hC : 2 ≤ C) {φ : V → W} (hφ_surj : Function.Surjective φ)
    (hφ : G.IsNatGraphQuasiIsometry H (C - 1) C φ)
    {t' t t'' : T} (ht1 : t' ≤ t) (ht2 : t ≤ t'')
    {K : G.Subgraph} (hK : K.Connected)
    (ht' : (K.verts ∩ φ ⁻¹' B t').Nonempty) (ht'' : (K.verts ∩ φ ⁻¹' B t'').Nonempty) :
    ∃ x ∈ K.verts, G.vertexSetEdist {x} (φ ⁻¹' B t) ≤ ((C ^ 2 - 1 : ℕ) : ℕ∞) := by
  obtain ⟨x, hxK, hxd⟩ := shortjump_general hB (by omega) hφ ht1 ht2 hK ht' ht''
  refine ⟨x, hxK, (setEdist_preimage_le_of_setEdist_le hφ hφ_surj hxd).trans (Nat.cast_le.mpr ?_)⟩
  zify [show 1 ≤ C by omega, show 1 ≤ C ^ 2 by nlinarith]; nlinarith

/-! ### 3. Finite line-decompositions (`as2.tex:896-910`) -/

/-- Counterexample refuting the literal statement of `finiteend` (`as2.tex:896-902`) when
`Function.Surjective φ` is omitted: `G = completeGraph (Fin 1)`, `H = pathGraph 2`,
`φ _ = 0`, `B 0 = {0, 1}`, and `B 1 = {1}` (`φ ⁻¹' B 1 = ∅`). -/
theorem not_finiteend_literal :
    ¬ ∀ {V W T : Type} [LinearOrder T] [Nonempty T] [Finite W]
        {G : SimpleGraph V} {H : SimpleGraph W} {C k : ℕ} {φ : V → W} {B : T → Set W},
        G.Connected → 1 ≤ C → G.IsNatGraphQuasiIsometry H (C - 1) C φ →
        H.IsNowhereNullLineDecomposition T B → H.IsLineDecompositionOfWidthLe T B k →
        ∃ (I : Set ℤ) (P : IndexedPath G I),
          IsIndexedGeodesic P ∧
          ∀ t : T, G.vertexSetEdist (Set.range P.vert) (φ ⁻¹' B t) ≤ ((C ^ 2 : ℕ) : ℕ∞) := by
  intro hlit
  let G : SimpleGraph (Fin 1) := completeGraph (Fin 1)
  let H : SimpleGraph (Fin 2) := pathGraph 2
  let φ : Fin 1 → Fin 2 := fun _ ↦ 0
  let B : Fin 2 → Set (Fin 2) := fun t ↦ if t = 0 then {0, 1} else {1}
  have hφ : G.IsNatGraphQuasiIsometry H (2 - 1) 2 φ := isNatGraphQuasiIsometry_iff.mpr
    ⟨fun u v _ ↦ by obtain rfl := Subsingleton.elim u v; simp,
     fun u v _ ↦ by obtain rfl := Subsingleton.elim u v; simp,
     fun y ↦ ⟨0, by fin_cases y <;> simp [φ, H, edist_eq_one_iff_adj.mpr, pathGraph_adj]⟩⟩
  have hLD : H.IsLineDecomposition (Fin 2) B := (isLineDecomposition_iff).mpr
    ⟨Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr ⟨0, by fin_cases x <;> simp [B]⟩,
     fun u v _ ↦ ⟨0, by fin_cases u <;> fin_cases v <;> simp [B]⟩,
     fun t₁ t₂ t₃ h12 h23 x ⟨hx1, hx3⟩ ↦ by
       fin_cases t₂
       · obtain rfl : t₁ = 0 := Fin.le_zero_iff.mp h12; exact hx1
       · obtain rfl : t₃ = 1 := le_antisymm (Fin.le_last _) h23; exact hx3⟩
  have hB_nn : H.IsNowhereNullLineDecomposition (Fin 2) B :=
    (isNowhereNullLineDecomposition_iff).mpr
    ⟨hLD, fun t ↦ by fin_cases t <;> [exact ⟨0, by simp [B]⟩; exact ⟨1, by simp [B]⟩]⟩
  have hB_w : H.IsLineDecompositionOfWidthLe (Fin 2) B 1 := (isLineDecompositionOfWidthLe_iff).mpr
    ⟨hLD, fun t ↦ ⟨Set.toFinite _, by fin_cases t <;>
      [exact (Set.ncard_insert_le 0 {1}).trans (by simp); simp [B]]⟩⟩
  obtain ⟨I, P, _, hdist⟩ := hlit (V := Fin 1) (W := Fin 2) (T := Fin 2)
    (G := G) (H := H) (C := 2) (k := 1) (φ := φ) (B := B) connected_top (by omega) hφ hB_nn hB_w
  have h1 := hdist 1
  rw [show φ ⁻¹' B 1 = ∅ by ext x; simp [B, φ], vertexSetEdist_empty_right] at h1
  exact absurd h1 (by simp)

/-- Repaired finite-graph theorem (`as2.tex:896-910`): assuming `1 ≤ C` and
`Function.Surjective φ`, if `H` is finite, `G` is connected, and `φ` is a `(C - 1, C)`-
quasi-isometry from `G` to `H`, then `G` has a geodesic `P` within distance `C ^ 2` of every
preimage `φ ⁻¹' B t`. -/
theorem finiteend {V W T : Type*} [LinearOrder T] [Nonempty T] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} {C k : ℕ} {φ : V → W} {B : T → Set W}
    (hG : G.Connected) (hC : 1 ≤ C) (hφ : G.IsNatGraphQuasiIsometry H (C - 1) C φ)
    (hφ_surj : Function.Surjective φ)
    (hB_nn : H.IsNowhereNullLineDecomposition T B)
    (hB_w : H.IsLineDecompositionOfWidthLe T B k) :
    ∃ (I : Set ℤ) (P : IndexedPath G I),
      IsIndexedGeodesic P ∧
      ∀ t : T, G.vertexSetEdist (Set.range P.vert) (φ ⁻¹' B t) ≤ ((C ^ 2 : ℕ) : ℕ∞) := by
  classical
  have hLD : H.IsLineDecomposition T B := (isLineDecompositionOfWidthLe_iff.mp hB_w).1
  have hneB : ∀ t : T, (B t).Nonempty := (isNowhereNullLineDecomposition_iff.mp hB_nn).2
  obtain ⟨v₀⟩ := hG.nonempty; obtain ⟨t₀, _⟩ := hLD.exists_mem_of_vertex (φ v₀)
  have : Finite (Set.range B) := Set.toFinite (Set.range B)
  let rep : Set.range B → T := fun Y ↦ Y.2.choose
  have hTs_fin : (Set.range rep).Finite := Set.finite_range rep
  have hTs_ne : hTs_fin.toFinset.Nonempty :=
    ⟨rep ⟨B t₀, t₀, rfl⟩, hTs_fin.mem_toFinset.mpr ⟨_, rfl⟩⟩
  obtain ⟨a, ha⟩ := hneB (hTs_fin.toFinset.min' hTs_ne)
  obtain ⟨b, hb⟩ := hneB (hTs_fin.toFinset.max' hTs_ne)
  obtain ⟨u, rfl⟩ := hφ_surj a; obtain ⟨v, rfl⟩ := hφ_surj b
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_edist u v
  obtain ⟨I, P, hP, hsup⟩ := exists_indexedGeodesic_of_walk p hp
  refine ⟨I, P, hP, fun t ↦ ?_⟩
  let Y : Set.range B := ⟨B t, t, rfl⟩
  have hmem : rep Y ∈ hTs_fin.toFinset := hTs_fin.mem_toFinset.mpr ⟨Y, rfl⟩
  obtain ⟨x, hx_sup, hxd⟩ := shortjump_walk hLD hC hφ
    (Finset.min'_le _ _ hmem) (Finset.le_max' _ _ hmem) ha hb p
  rw [Y.2.choose_spec] at hxd
  have hpre : G.vertexSetEdist {x} (φ ⁻¹' B t) ≤ ((C ^ 2 : ℕ) : ℕ∞) :=
    (setEdist_preimage_le_of_setEdist_le hφ hφ_surj hxd).trans
      (Nat.cast_le.mpr (by nlinarith [Nat.sub_add_cancel hC] : (C - 1) * (C - 1) + C ≤ C ^ 2))
  obtain ⟨i, rfl⟩ := hsup x hx_sup
  refine le_trans ?_ hpre; rw [vertexSetEdist_singleton_left]
  exact le_iInf₂ fun y hy ↦ G.vertexSetEdist_le_edist ⟨i, rfl⟩ hy

/-! ### 4. Section 6 motivating example (`as2.tex:1034-1047`) -/

/-- Path vertices `q_j^i` (`j ≥ 1`, `|i| ≤ j`) in the Section 6 motivating example. -/
abbrev ExampleQ : Type := {p : ℕ × ℤ // 1 ≤ p.1 ∧ p.2.natAbs ≤ p.1}

/-- Vertex type of the Section 6 motivating example: center vertices `v_i` (`.inl i`) together
with disjoint path vertices `q_j^i` (`.inr q`). -/
abbrev ExampleVert : Type := ℤ ⊕ ExampleQ

/-- Projection map `φ : ExampleVert → ℤ` sending both `v_i` and `q_j^i` to `i`. -/
def examplePhi : ExampleVert → ℤ
  | .inl i => i
  | .inr q => q.1.2

lemma examplePhi_def :
    examplePhi = fun v : ExampleVert ↦ match v with | .inl i => i | .inr q => q.1.2 := by rfl

@[simp, grind =] lemma examplePhi_inl (i : ℤ) : examplePhi (.inl i) = i := by rfl
@[simp, grind =] lemma examplePhi_inr (q : ExampleQ) : examplePhi (.inr q) = q.1.2 := by rfl

/-- Literal graph from `as2.tex:1035-1040` where `v_i` is adjacent to `q_j^i` iff
`1 ≤ j ≤ |i|`. -/
def exampleGraphLiteral : SimpleGraph ExampleVert where
  Adj u v := match u, v with
    | .inl _, .inl _ => False
    | .inl i, .inr q | .inr q, .inl i => i = q.1.2 ∧ q.1.1 ≤ i.natAbs
    | .inr q₁, .inr q₂ => q₁.1.1 = q₂.1.1 ∧ (q₁.1.2 + 1 = q₂.1.2 ∨ q₂.1.2 + 1 = q₁.1.2)
  symm := ⟨fun u v huv ↦ by
    cases u <;> cases v <;> first | exact huv | exact ⟨huv.1.symm, Or.symm huv.2⟩⟩
  loopless := ⟨fun u hu ↦ by cases u with | inl => exact hu | inr => dsimp at hu; omega⟩

@[simp, grind =] lemma exampleGraphLiteral_adj_inl_inl (i₁ i₂ : ℤ) :
    exampleGraphLiteral.Adj (.inl i₁) (.inl i₂) ↔ False := Iff.rfl
@[simp, grind =] lemma exampleGraphLiteral_adj_inl_inr (i : ℤ) (q : ExampleQ) :
    exampleGraphLiteral.Adj (.inl i) (.inr q) ↔ i = q.1.2 ∧ q.1.1 ≤ i.natAbs := Iff.rfl
@[simp, grind =] lemma exampleGraphLiteral_adj_inr_inl (q : ExampleQ) (i : ℤ) :
    exampleGraphLiteral.Adj (.inr q) (.inl i) ↔ i = q.1.2 ∧ q.1.1 ≤ i.natAbs := Iff.rfl
@[simp, grind =] lemma exampleGraphLiteral_adj_inr_inr (q₁ q₂ : ExampleQ) :
    exampleGraphLiteral.Adj (.inr q₁) (.inr q₂) ↔
      q₁.1.1 = q₂.1.1 ∧ (q₁.1.2 + 1 = q₂.1.2 ∨ q₂.1.2 + 1 = q₁.1.2) := Iff.rfl

/-- In `exampleGraphLiteral`, vertex `v_0` has no neighbors because `1 ≤ j ≤ |0|` is empty. -/
theorem exampleGraphLiteral_isolated_zero (y : ExampleVert) :
    ¬ exampleGraphLiteral.Adj (.inl 0) y := by
  cases y with
  | inl => simp
  | inr q =>
    simp only [exampleGraphLiteral_adj_inl_inr, Int.natAbs_zero, Nat.le_zero]
    rintro ⟨_, hj⟩; have := q.2.1; omega

/-- Disproof of the literal Section 6 construction (`as2.tex:1039-1046`): `examplePhi` fails to
be an `(L, C)`-quasi-isometry from `exampleGraphLiteral` to `hasse ℤ` for all `L, C : ℕ`. -/
theorem not_exampleGraphLiteral_qi (L C : ℕ) :
    ¬ exampleGraphLiteral.IsNatGraphQuasiIsometry (hasse ℤ) L C examplePhi := by
  intro hqi
  have h1 : (hasse ℤ).edist (examplePhi (.inl 0)) (examplePhi (.inl 1)) = 1 :=
    edist_eq_one_iff_adj.mpr (hasse_int_adj_iff.mpr (Or.inl rfl))
  have hbound := (isNatGraphQuasiIsometry_iff.mp hqi).2.1 (.inl 0) (.inl 1)
    (by rw [h1]; exact ENat.one_lt_top)
  have htop : exampleGraphLiteral.edist (.inl 0) (.inl 1) = ⊤ :=
    edist_eq_top_of_not_reachable fun ⟨p⟩ ↦ by
      cases p with | cons hadj _ => exact exampleGraphLiteral_isolated_zero _ hadj
  rw [htop, h1, mul_one] at hbound
  exact absurd ((ENat.add_lt_top.mpr ⟨ENat.natCast_lt_top L, ENat.natCast_lt_top C⟩).trans_le'
    hbound) (lt_irrefl _)

/-- Repaired graph of the Section 6 motivating example where `v_i` is adjacent to `q_j^i` for
all `j ≥ max |i| 1`. -/
def exampleGraphRepaired : SimpleGraph ExampleVert where
  Adj u v := match u, v with
    | .inl _, .inl _ => False
    | .inl i, .inr q | .inr q, .inl i => i = q.1.2 ∧ max i.natAbs 1 ≤ q.1.1
    | .inr q₁, .inr q₂ => q₁.1.1 = q₂.1.1 ∧ (q₁.1.2 + 1 = q₂.1.2 ∨ q₂.1.2 + 1 = q₁.1.2)
  symm := ⟨fun u v huv ↦ by
    cases u <;> cases v <;> first | exact huv | exact ⟨huv.1.symm, Or.symm huv.2⟩⟩
  loopless := ⟨fun u hu ↦ by cases u with | inl => exact hu | inr => dsimp at hu; omega⟩

@[simp, grind =] lemma exampleGraphRepaired_adj_inl_inl (i₁ i₂ : ℤ) :
    exampleGraphRepaired.Adj (.inl i₁) (.inl i₂) ↔ False := Iff.rfl
@[simp, grind =] lemma exampleGraphRepaired_adj_inl_inr (i : ℤ) (q : ExampleQ) :
    exampleGraphRepaired.Adj (.inl i) (.inr q) ↔ i = q.1.2 ∧ max i.natAbs 1 ≤ q.1.1 := Iff.rfl
@[simp, grind =] lemma exampleGraphRepaired_adj_inr_inl (q : ExampleQ) (i : ℤ) :
    exampleGraphRepaired.Adj (.inr q) (.inl i) ↔ i = q.1.2 ∧ max i.natAbs 1 ≤ q.1.1 := Iff.rfl
@[simp, grind =] lemma exampleGraphRepaired_adj_inr_inr (q₁ q₂ : ExampleQ) :
    exampleGraphRepaired.Adj (.inr q₁) (.inr q₂) ↔
      q₁.1.1 = q₂.1.1 ∧ (q₁.1.2 + 1 = q₂.1.2 ∨ q₂.1.2 + 1 = q₁.1.2) := Iff.rfl

private lemma adj_inl_inr_mk {i : ℤ} {j : ℕ} (hj : 1 ≤ j) (hij : i.natAbs ≤ j) :
    exampleGraphRepaired.Adj (.inl i) (.inr ⟨(j, i), hj, hij⟩) := by simp [hj, hij]

private lemma walk_Q_up (j : ℕ) (hj : 1 ≤ j) :
    ∀ {a b : ℤ} (ha : a.natAbs ≤ j) (hb : b.natAbs ≤ j), a ≤ b →
      ∃ q : exampleGraphRepaired.Walk (.inr ⟨(j, a), hj, ha⟩) (.inr ⟨(j, b), hj, hb⟩),
        q.length = (b - a).toNat := by
  intro a b ha hb hab
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = b - a := ⟨(b - a).toNat, Int.toNat_of_nonneg (by omega)⟩
  induction k generalizing a with
  | zero =>
    obtain rfl : a = b := by omega
    exact ⟨.nil, by simp⟩
  | succ k ih =>
    have ha1 : (a + 1).natAbs ≤ j := by omega
    obtain ⟨q, hq⟩ := ih ha1 (by omega) (by omega)
    exact ⟨Walk.cons (by simp) q, by simp only [Walk.length_cons, hq]; omega⟩

private lemma walk_Q (j : ℕ) (hj : 1 ≤ j) {a b : ℤ} (ha : a.natAbs ≤ j) (hb : b.natAbs ≤ j) :
    ∃ q : exampleGraphRepaired.Walk (.inr ⟨(j, a), hj, ha⟩) (.inr ⟨(j, b), hj, hb⟩),
      q.length = (a - b).natAbs := by
  rcases le_total a b with hab | hba
  · obtain ⟨q, hq⟩ := walk_Q_up j hj ha hb hab; exact ⟨q, by rw [hq]; omega⟩
  · obtain ⟨q, hq⟩ := walk_Q_up j hj hb ha hba
    exact ⟨q.reverse, by rw [Walk.length_reverse, hq]; omega⟩

private lemma hasse_edist_examplePhi_le {x y : ExampleVert} :
    (hasse ℤ).edist (examplePhi x) (examplePhi y) ≤ exampleGraphRepaired.edist x y := by
  conv_rhs => rw [edist_eq_sInf]
  refine le_sInf ?_; rintro _ ⟨p, rfl⟩
  induction p with
  | nil => simp
  | @cons u v w huv tail ih =>
    have hstep : (hasse ℤ).edist (examplePhi u) (examplePhi v) ≤ 1 := by
      cases u <;> cases v
      · simp at huv
      · simp only [exampleGraphRepaired_adj_inl_inr] at huv; simp [huv.1]
      · simp only [exampleGraphRepaired_adj_inr_inl] at huv; simp [huv.1]
      · simp only [exampleGraphRepaired_adj_inr_inr] at huv
        exact le_of_eq (edist_eq_one_iff_adj.mpr (hasse_int_adj_iff.mpr huv.2))
    exact SimpleGraph.edist_triangle.trans ((add_le_add hstep ih).trans_eq (by simp [add_comm]))

private lemma walk_inl_inr_length {b : ℤ} {q : ExampleQ}
    (w : exampleGraphRepaired.Walk (.inl b) (.inr q)) : (b - q.1.2).natAbs + 1 ≤ w.length := by
  cases w with
  | @cons _ y _ hby tail =>
    cases y with
    | inl => simp at hby
    | inr q₂ =>
      simp only [exampleGraphRepaired_adj_inl_inr] at hby
      have h1 : ((b - q.1.2).natAbs : ℕ∞) ≤ (tail.length : ℕ∞) := by
        calc ((b - q.1.2).natAbs : ℕ∞)
            = (hasse ℤ).edist (examplePhi (.inr q₂)) (examplePhi (.inr q)) := by
              rw [← (isTree_hasse_int.connected _ _).coe_dist_eq_edist, dist_hasse_int]
              simp [hby.1]
          _ ≤ (tail.length : ℕ∞) := hasse_edist_examplePhi_le.trans (edist_le tail)
      have h1_nat : (b - q.1.2).natAbs ≤ tail.length := by exact_mod_cast h1
      simp only [Walk.length_cons]; omega

private lemma exampleGraphRepaired_edist_inl_inl {a b : ℤ} (hne : a ≠ b) :
    exampleGraphRepaired.edist (.inl a) (.inl b) = (((a - b).natAbs + 2 : ℕ) : ℕ∞) := by
  let j : ℕ := max a.natAbs b.natAbs
  have hj : 1 ≤ j := by dsimp only [j]; omega
  have ha : a.natAbs ≤ j := le_max_left _ _; have hb : b.natAbs ≤ j := le_max_right _ _
  obtain ⟨q, hq⟩ := walk_Q j hj ha hb
  let w : exampleGraphRepaired.Walk (.inl a) (.inl b) :=
    Walk.cons (adj_inl_inr_mk hj ha) (q.concat (adj_inl_inr_mk hj hb).symm)
  refine le_antisymm ((edist_le w).trans_eq (by simp [w, hq, add_assoc])) ?_
  rw [edist_eq_sInf]; refine le_sInf ?_; rintro _ ⟨p, rfl⟩
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ y _ hxy tail =>
    cases y with
    | inl => simp at hxy
    | inr =>
      simp only [exampleGraphRepaired_adj_inl_inr] at hxy
      have hlen := walk_inl_inr_length tail.reverse
      rw [Walk.length_reverse, ← hxy.1] at hlen
      simp only [Walk.length_cons]
      exact_mod_cast (by omega : (a - b).natAbs + 2 ≤ tail.length + 1)

private lemma exampleGraphRepaired_edist_inl_inr_le (a : ℤ) (qb : ExampleQ) :
    exampleGraphRepaired.edist (.inl a) (.inr qb) ≤ (((a - qb.1.2).natAbs + 3 : ℕ) : ℕ∞) := by
  rcases le_or_gt a.natAbs qb.1.1 with haj | hja
  · obtain ⟨q, hq⟩ := walk_Q qb.1.1 qb.2.1 haj qb.2.2
    refine (edist_le (Walk.cons (adj_inl_inr_mk qb.2.1 haj) q)).trans ?_
    simp only [Walk.length_cons, hq]; exact_mod_cast (by omega : _ ≤ (a - qb.1.2).natAbs + 3)
  · have hj1 : 1 ≤ a.natAbs := by have := qb.2.1; omega
    have hbj : qb.1.2.natAbs ≤ a.natAbs := by have := qb.2.2; omega
    obtain ⟨q, hq⟩ := walk_Q a.natAbs hj1 le_rfl hbj
    refine (edist_le (Walk.cons (adj_inl_inr_mk hj1 le_rfl)
      ((q.concat (adj_inl_inr_mk hj1 hbj).symm).concat (by simp [qb.2.1, qb.2.2])))).trans ?_
    simp only [Walk.length_cons, Walk.length_concat, hq]
    exact_mod_cast (by omega : (a - qb.1.2).natAbs + 1 + 1 + 1 ≤ (a - qb.1.2).natAbs + 3)

private lemma exampleGraphRepaired_edist_le (x y : ExampleVert) :
    exampleGraphRepaired.edist x y ≤ (((examplePhi x - examplePhi y).natAbs + 3 : ℕ) : ℕ∞) := by
  cases x <;> cases y
  · rename_i a b
    by_cases hab : a = b
    · subst hab; simp
    · exact (exampleGraphRepaired_edist_inl_inl hab).le.trans
        (by simp only [examplePhi_inl]; exact_mod_cast Nat.le_succ _)
  · exact exampleGraphRepaired_edist_inl_inr_le _ _
  · rename_i qa b
    rw [edist_comm, show (examplePhi (.inr qa) - examplePhi (.inl b)).natAbs =
      (b - qa.1.2).natAbs by simp; omega]
    exact exampleGraphRepaired_edist_inl_inr_le _ _
  · rename_i qa qb
    by_cases hjj : qa.1.1 = qb.1.1
    · have hqb_le : qb.1.2.natAbs ≤ qa.1.1 := hjj ▸ qb.2.2
      have hqb : (⟨(qa.1.1, qb.1.2), qa.2.1, hqb_le⟩ : ExampleQ) = qb := by ext <;> simp [hjj]
      obtain ⟨q, hq⟩ := walk_Q qa.1.1 qa.2.1 qa.2.2 hqb_le
      refine (edist_le (q.copy rfl (by rw [hqb]))).trans ?_
      simp only [Walk.length_copy, hq, examplePhi_inr]; exact_mod_cast Nat.le_add_right _ 3
    · wlog hab : qa.1.2.natAbs ≤ qb.1.2.natAbs generalizing qa qb with hsymm
      · rw [edist_comm, show (examplePhi (.inr qa) - examplePhi (.inr qb)).natAbs =
          (examplePhi (.inr qb) - examplePhi (.inr qa)).natAbs by simp; omega]
        exact hsymm qb qa (Ne.symm hjj) (le_of_not_ge hab)
      · have hle : qa.1.2.natAbs ≤ qb.1.1 := hab.trans qb.2.2
        obtain ⟨q, hq⟩ := walk_Q qb.1.1 qb.2.1 hle qb.2.2
        refine (edist_le (Walk.cons (by simp [qa.2.1, qa.2.2])
          (Walk.cons (adj_inl_inr_mk qb.2.1 hle) q))).trans ?_
        simp only [Walk.length_cons, hq, examplePhi_inr]; exact_mod_cast (by omega : _ ≤ _ + 3)

/-- `examplePhi` is surjective from `ExampleVert` to `ℤ`. -/
theorem exampleGraphRepaired_surjective : Function.Surjective examplePhi :=
  fun i ↦ ⟨.inl i, rfl⟩

/-- `examplePhi` is a surjective `(1, 3)`-quasi-isometry from `exampleGraphRepaired` to
`hasse ℤ`. -/
theorem exampleGraphRepaired_qi :
    exampleGraphRepaired.IsNatGraphQuasiIsometry (hasse ℤ) 1 3 examplePhi ∧
      Function.Surjective examplePhi := by
  refine ⟨isNatGraphQuasiIsometry_iff.mpr ⟨fun u v _ ↦ ?_, fun u v _ ↦ ?_, fun y ↦ ?_⟩,
    exampleGraphRepaired_surjective⟩
  · simp only [Nat.cast_one, one_mul]; exact hasse_edist_examplePhi_le.trans (le_add_right le_rfl)
  · simp only [Nat.cast_one, one_mul]
    rw [← (isTree_hasse_int.connected (examplePhi u) (examplePhi v)).coe_dist_eq_edist,
      dist_hasse_int]
    exact exampleGraphRepaired_edist_le u v
  · exact ⟨.inl y, by simp⟩

private def potentialTwo : ExampleVert → ℕ
  | .inl k => if k = 2 then 0 else (k - 2).natAbs + 2
  | .inr q => if q.1.1 = 1 then (5 - q.1.2).toNat else (q.1.2 - 2).natAbs + 1

private lemma potentialTwo_step {u v : ExampleVert} (h : exampleGraphRepaired.Adj u v) :
    ((potentialTwo u : ℤ) - (potentialTwo v : ℤ)).natAbs ≤ 1 := by
  have h12 : ∀ {i : ℤ} {q : ExampleQ}, exampleGraphRepaired.Adj (.inl i) (.inr q) →
      ((potentialTwo (.inl i) : ℤ) - (potentialTwo (.inr q) : ℤ)).natAbs ≤ 1 := by
    intro i q hq; simp only [exampleGraphRepaired_adj_inl_inr] at hq; dsimp only [potentialTwo]
    have := q.2.2; split_ifs <;> omega
  cases u <;> cases v
  · simp at h
  · exact h12 h
  · have := h12 h.symm; omega
  · rename_i q₁ q₂
    simp only [exampleGraphRepaired_adj_inr_inr] at h; dsimp only [potentialTwo]; rw [h.1]
    have := q₁.2.2; have := q₂.2.2; split_ifs <;> omega

private lemma potentialTwo_walk_le {u v : ExampleVert} (p : exampleGraphRepaired.Walk u v) :
    ((potentialTwo u : ℤ) - (potentialTwo v : ℤ)).natAbs ≤ p.length := by
  induction p with
  | nil => simp
  | @cons _ _ _ hab _ ih => have := potentialTwo_step hab; simp only [Walk.length_cons]; omega

/-- Sharpness of `C = 3`: `examplePhi` is not a `(1, 2)`-quasi-isometry from
`exampleGraphRepaired` to `hasse ℤ`, witnessed by `v_2` and `q_1^0`. -/
theorem not_exampleGraphRepaired_qi_one_two :
    ¬ exampleGraphRepaired.IsNatGraphQuasiIsometry (hasse ℤ) 1 2 examplePhi := by
  intro hqi
  let q10 : ExampleVert := .inr ⟨(1, 0), le_rfl, by decide⟩
  have hhasse : (hasse ℤ).edist (examplePhi (.inl 2)) (examplePhi q10) = 2 := by
    rw [← (isTree_hasse_int.connected _ _).coe_dist_eq_edist, dist_hasse_int]; simp [q10]
  have hbound := (isNatGraphQuasiIsometry_iff.mp hqi).2.1 (.inl 2) q10
    (by rw [hhasse]; exact ENat.natCast_lt_top 2)
  have h5 : (5 : ℕ∞) ≤ exampleGraphRepaired.edist (.inl 2) q10 := by
    rw [edist_eq_sInf]; refine le_sInf ?_; rintro _ ⟨p, rfl⟩
    have hpot := potentialTwo_walk_le p
    have hu : potentialTwo (.inl 2) = 0 := by simp [potentialTwo]
    have hv : potentialTwo q10 = 5 := by simp [potentialTwo, q10]
    rw [hu, hv] at hpot; exact Nat.cast_le.mpr (by simpa using hpot)
  simp only [hhasse, Nat.cast_one, one_mul] at hbound
  have hcontra := h5.trans hbound; norm_num at hcontra

/-- Sharpness refutation of `as2.tex:1046`: `examplePhi` is not a `(1, 1)`-quasi-isometry from
`exampleGraphRepaired` to `hasse ℤ` (`dist_G(v_0, v_1) = 3 > 1 * 1 + 1`). -/
theorem not_exampleGraphRepaired_qi_one_one :
    ¬ exampleGraphRepaired.IsNatGraphQuasiIsometry (hasse ℤ) 1 1 examplePhi := by
  intro hqi
  have hhasse : (hasse ℤ).edist (examplePhi (.inl 0)) (examplePhi (.inl 1)) = 1 :=
    edist_eq_one_iff_adj.mpr (hasse_int_adj_iff.mpr (Or.inl rfl))
  have hbound := (isNatGraphQuasiIsometry_iff.mp hqi).2.1 (.inl 0) (.inl 1)
    (by rw [hhasse]; exact ENat.one_lt_top)
  simp only [hhasse, Nat.cast_one, one_mul,
    exampleGraphRepaired_edist_inl_inl (by decide : (0 : ℤ) ≠ 1)] at hbound
  norm_num at hbound

private lemma inr_seg_const_j {I : Set ℤ} (P : IndexedPath exampleGraphRepaired I)
    (hI : IsIntInterval I) {a b : ℤ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b)
    (hseg : ∀ k : ℤ, a ≤ k → k ≤ b → ∀ hk : k ∈ I, ∃ q : ExampleQ, P.vert ⟨k, hk⟩ = .inr q)
    {qa qb : ExampleQ} (hpa : P.vert ⟨a, ha⟩ = .inr qa) (hpb : P.vert ⟨b, hb⟩ = .inr qb) :
    qa.1.1 = qb.1.1 := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = b - a := ⟨(b - a).toNat, Int.toNat_of_nonneg (by omega)⟩
  induction m generalizing a qa with
  | zero =>
    obtain rfl : a = b := by omega
    rw [show qa = qb by simpa using hpa.symm.trans hpb]
  | succ m ih =>
    have ha1 : a + 1 ∈ I := hI.mem_of_le ha hb (by omega) (by omega)
    obtain ⟨qm, hqm⟩ := hseg (a + 1) (by omega) (by omega) ha1
    have hadj := P.adj_succ ha ha1
    rw [hpa, hqm, exampleGraphRepaired_adj_inr_inr] at hadj
    exact hadj.1.trans (ih ha1 (by omega) (fun k hk1 hk2 ↦ hseg k (by omega) hk2) hqm (by omega))

private lemma finite_ncard_le_two_of_no_triple {S : Set ℤ}
    (hno : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → False) : S.Finite ∧ S.ncard ≤ 2 := by
  by_cases hne : S.Nonempty
  · obtain ⟨a, ha⟩ := hne
    by_cases hne2 : (S \ {a}).Nonempty
    · obtain ⟨b, hb, hba⟩ := hne2
      have hsub : S ⊆ {a, b} := fun c hc ↦ by
        by_contra hcab; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hcab
        wlog hab : a < b generalizing a b with hsymm
        · exact hsymm b hb a ha (Ne.symm hba) (by simp [hcab.1, hcab.2])
            (lt_of_le_of_ne (le_of_not_gt hab) hba)
        · rcases lt_or_gt_of_ne (Ne.symm hcab.2) with hbc | hcb
          · exact hno a ha b hb c hc hab hbc
          · rcases lt_or_gt_of_ne (Ne.symm hcab.1) with hac | hca
            · exact hno a ha c hc b hb hac hcb
            · exact hno c hc a ha b hb hca hab
      exact ⟨(Set.toFinite {a, b}).subset hsub, (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        ((Set.ncard_insert_le a {b}).trans (by simp))⟩
    · rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hne2
      exact ⟨(Set.finite_singleton a).subset hne2,
        (Set.ncard_le_ncard hne2 (Set.finite_singleton a)).trans (by simp)⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne; subst hne; simp

/-- Every geodesic in `exampleGraphRepaired` contains at most two vertices of `{v_i : i ∈ ℤ}`,
and consequently has finite vertex set and finite index interval `I`. -/
theorem exampleGraphRepaired_geodesic_at_most_two_centers {I : Set ℤ}
    {P : IndexedPath exampleGraphRepaired I} (hP : IsIndexedGeodesic P) :
    I.Finite ∧ {i : ℤ | (Sum.inl i : ExampleVert) ∈ Set.range P.vert}.Finite ∧
      {i : ℤ | (Sum.inl i : ExampleVert) ∈ Set.range P.vert}.ncard ≤ 2 := by
  let C : Set ℤ := {k : ℤ | ∃ (hk : k ∈ I) (a : ℤ), P.vert ⟨k, hk⟩ = .inl a}
  have hI : IsIntInterval I := (isIndexedGeodesic_iff.mp hP).1
  have hd : ∀ {x y : ℤ} (hx : x ∈ I) (hy : y ∈ I) {u v : ℤ}, x < y →
      P.vert ⟨x, hx⟩ = .inl u → P.vert ⟨y, hy⟩ = .inl v →
        (u - v).natAbs + 2 = (y - x).natAbs := by
    intro x y hx hy u v hxy hu hv
    have huv : u ≠ v := fun he ↦ by
      have heq : x = y := congrArg Subtype.val (P.injective (hu.trans (by rw [he, ← hv])))
      omega
    have he := (isIndexedGeodesic_iff.mp hP).2 ⟨x, hx⟩ ⟨y, hy⟩
    rw [hu, hv, exampleGraphRepaired_edist_inl_inl huv] at he; exact_mod_cast he
  have hno_triple : ∀ i₁ ∈ C, ∀ i₂ ∈ C, ∀ i₃ ∈ C, i₁ < i₂ → i₂ < i₃ → False := by
    rintro i₁ ⟨h1, a, ha⟩ i₂ ⟨h2, b, hb⟩ i₃ ⟨h3, c, hc⟩ h12 h23
    have := hd h1 h2 h12 ha hb; have := hd h2 h3 h23 hb hc
    have := hd h1 h3 (h12.trans h23) ha hc; omega
  obtain ⟨hC_fin, hC_card⟩ := finite_ncard_le_two_of_no_triple hno_triple
  have hseg_fin : ∀ {J : Set ℤ}, J ⊆ I → (∀ k ∈ J, k ∉ C) →
      (∀ k₁ ∈ J, ∀ k₂ ∈ J, ∀ k : ℤ, k₁ ≤ k → k ≤ k₂ → k ∈ J) → J.Finite := by
    intro J hJI hJC hJint
    by_cases hJne : J.Nonempty
    · have hq_of : ∀ m ∈ J, ∀ hmI : m ∈ I, ∃ q : ExampleQ, P.vert ⟨m, hmI⟩ = .inr q :=
        fun m hm hmI ↦ match hpv : P.vert ⟨m, hmI⟩ with
          | .inl a => absurd ⟨hmI, a, hpv⟩ (hJC m hm) | .inr q => ⟨q, rfl⟩
      obtain ⟨k₀, hk₀⟩ := hJne; obtain ⟨q₀, hq₀⟩ := hq_of k₀ hk₀ (hJI hk₀)
      let j₀ : ℕ := q₀.1.1
      have hj_eq : ∀ k (hk : k ∈ J), (hq_of k hk (hJI hk)).choose.1.1 = j₀ := fun k hk ↦ by
        let q := (hq_of k hk (hJI hk)).choose; have hq := (hq_of k hk (hJI hk)).choose_spec
        rcases le_total k k₀ with hle | hle
        · exact inr_seg_const_j P hI (hJI hk) (hJI hk₀) hle
            (fun m hm1 hm2 hmI ↦ hq_of m (hJint k hk k₀ hk₀ m hm1 hm2) hmI) hq hq₀
        · exact (inr_seg_const_j P hI (hJI hk₀) (hJI hk) hle
            (fun m hm1 hm2 hmI ↦ hq_of m (hJint k₀ hk₀ k hk m hm1 hm2) hmI) hq₀ hq).symm
      let f : J → Set.Icc (-(j₀ : ℤ)) j₀ := fun k ↦
        have hbd := (hq_of k.1 k.2 (hJI k.2)).choose.2.2; have hj := hj_eq k.1 k.2
        ⟨(hq_of k.1 k.2 (hJI k.2)).choose.1.2, by rw [hj] at hbd; omega,
          by rw [hj] at hbd; omega⟩
      refine @Set.toFinite _ J (Finite.of_injective f fun k₁ k₂ hfk ↦ Subtype.ext ?_)
      have hq_eq : (hq_of k₁.1 k₁.2 (hJI k₁.2)).choose = (hq_of k₂.1 k₂.2 (hJI k₂.2)).choose :=
        Subtype.ext (Prod.ext ((hj_eq k₁.1 k₁.2).trans (hj_eq k₂.1 k₂.2).symm)
          (congrArg Subtype.val hfk))
      have hv_eq : P.vert ⟨k₁.1, hJI k₁.2⟩ = P.vert ⟨k₂.1, hJI k₂.2⟩ := by
        rw [(hq_of k₁.1 k₁.2 (hJI k₁.2)).choose_spec, (hq_of k₂.1 k₂.2 (hJI k₂.2)).choose_spec,
          hq_eq]
      simpa using congrArg Subtype.val (P.injective hv_eq)
    · rw [Set.not_nonempty_iff_eq_empty] at hJne; subst hJne; exact Set.finite_empty
  have hI_fin : I.Finite := by
    by_cases hCne : C.Nonempty
    · let cmin : ℤ := hC_fin.toFinset.min' (by simpa [Set.Finite.mem_toFinset] using hCne)
      let cmax : ℤ := hC_fin.toFinset.max' (by simpa [Set.Finite.mem_toFinset] using hCne)
      have hsub1 : {k ∈ I | k < cmin}.Finite := hseg_fin (fun _ hk ↦ hk.1)
        (fun k hk hkC ↦ by
          have := hk.2; have := Finset.min'_le _ _ (hC_fin.mem_toFinset.mpr hkC); omega)
        (fun _ ⟨hk₁, h1⟩ _ ⟨hk₂, h2⟩ _ hlo hhi ↦ ⟨hI.mem_of_le hk₁ hk₂ hlo hhi, by omega⟩)
      have hsub2 : {k ∈ I | cmin ≤ k ∧ k ≤ cmax}.Finite :=
        (Set.finite_Icc cmin cmax).subset fun _ hk ↦ hk.2
      have hsub3 : {k ∈ I | cmax < k}.Finite := hseg_fin (fun _ hk ↦ hk.1)
        (fun k hk hkC ↦ by
          have := hk.2; have := Finset.le_max' _ _ (hC_fin.mem_toFinset.mpr hkC); omega)
        (fun _ ⟨hk₁, h1⟩ _ ⟨hk₂, h2⟩ _ hlo hhi ↦ ⟨hI.mem_of_le hk₁ hk₂ hlo hhi, by omega⟩)
      exact ((hsub1.union hsub2).union hsub3).subset fun k hk ↦ by
        rcases lt_or_ge k cmin with hlt | hge
        · exact Or.inl (Or.inl ⟨hk, hlt⟩)
        · rcases le_or_gt k cmax with hle | hgt
          · exact Or.inl (Or.inr ⟨hk, hge, hle⟩)
          · exact Or.inr ⟨hk, hgt⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hCne
      exact hseg_fin Set.Subset.rfl (fun k _ hkC ↦ by rw [hCne] at hkC; exact hkC)
        fun k₁ hk₁ k₂ hk₂ k h1 h2 ↦ hI.mem_of_le hk₁ hk₂ h1 h2
  let _ : DecidablePred (· ∈ I) := Classical.decPred _
  let g : ℤ → ℤ := fun k ↦ if hk : k ∈ I then
    match P.vert ⟨k, hk⟩ with | .inl a => a | .inr _ => 0 else 0
  have hsub_cen : {i : ℤ | (Sum.inl i : ExampleVert) ∈ Set.range P.vert} ⊆ g '' C := by
    rintro i ⟨⟨k, hk⟩, hki⟩; exact ⟨k, ⟨hk, i, hki⟩, by simp [g, hk, hki]⟩
  exact ⟨hI_fin, (hC_fin.image g).subset hsub_cen,
    ((Set.ncard_le_ncard hsub_cen (hC_fin.image g)).trans (Set.ncard_image_le hC_fin)).trans
      hC_card⟩

/-- For the standard width-1 line-decomposition `B t = {t, t + 1}` of `hasse ℤ`, no geodesic `P`
in `exampleGraphRepaired` stays within bounded distance `D` of every preimage `examplePhi ⁻¹' B t`
(`as2.tex:1047`). -/
theorem exampleGraphRepaired_no_spanning_geodesic (D : ℕ) :
    ¬ ∃ (I : Set ℤ) (P : IndexedPath exampleGraphRepaired I),
      IsIndexedGeodesic P ∧
      ∀ t : ℤ, exampleGraphRepaired.vertexSetEdist (Set.range P.vert)
        (examplePhi ⁻¹' ({t, t + 1} : Set ℤ)) ≤ (D : ℕ∞) := by
  rintro ⟨I, P, hP, hdist⟩
  by_cases hIne : I.Nonempty
  · have : Finite I := (exampleGraphRepaired_geodesic_at_most_two_centers hP).1
    have him_fin : (examplePhi '' Set.range P.vert).Finite := (Set.finite_range P.vert).image _
    obtain ⟨i₀, hi₀⟩ := hIne
    have him_ne : him_fin.toFinset.Nonempty :=
      ⟨_, him_fin.mem_toFinset.mpr ⟨P.vert ⟨i₀, hi₀⟩, ⟨⟨i₀, hi₀⟩, rfl⟩, rfl⟩⟩
    let M : ℤ := him_fin.toFinset.max' him_ne
    have ht := hdist (M + (D : ℤ) + 1); rw [vertexSetEdist_le_iff_exists] at ht
    obtain ⟨x, hx, y, hy, hxy⟩ := ht
    have hx_le : examplePhi x ≤ M := Finset.le_max' _ _ (him_fin.mem_toFinset.mpr ⟨x, hx, rfl⟩)
    have hy_ge : M + (D : ℤ) + 1 ≤ examplePhi y := by
      simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with hy | hy <;> omega
    have hhasse : ((examplePhi x - examplePhi y).natAbs : ℕ∞) ≤ (D : ℕ∞) :=
      (by rw [← (isTree_hasse_int.connected _ _).coe_dist_eq_edist, dist_hasse_int] :
        ((examplePhi x - examplePhi y).natAbs : ℕ∞) =
          (hasse ℤ).edist (examplePhi x) (examplePhi y)).trans_le
        (hasse_edist_examplePhi_le.trans hxy)
    have hnat : (examplePhi x - examplePhi y).natAbs ≤ D := by exact_mod_cast hhasse
    omega
  · have hempty : Set.range P.vert = ∅ := Set.range_eq_empty_iff.mpr
      ⟨fun ⟨k, hk⟩ ↦ hIne ⟨k, hk⟩⟩
    have h0 := hdist 0; rw [hempty, vertexSetEdist_empty_left] at h0; exact absurd h0 (by simp)

end Papers.arxiv_2509_09031
