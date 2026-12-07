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
public import Papers.arxiv_2509_09031.FiniteAndCounterexamples
public import Papers.arxiv_2509_09031.PervasiveSubsets

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Discrete
import Mathlib.Order.Zorn

/-!
# Spanning Near-Geodesics and Geodesic Augmentation (`tidyneargeo`, `addgeo`, `addgeo0`)

Formalizes Sections 5.2, 6.5, and 6.6 of Nguyen, Scott, and Seymour (*Asymptotic structure. II.
Path-width and additive quasi-isometry*, `arXiv:2509.09031v3`) under standard Lean axioms:
- `not_tidyneargeo_disconnected`: disproof of the literal statement of `6.5`
  when `H.Connected` is omitted.
- `tidyneargeo`: Theorem `6.5`, existence of a `2 * C ^ 2`-separated, `3 * C ^ 2`-spanning sequence
  whose distances match additive gaps `d_i > 0` up to `2 * C ^ 2`.
- `addgeo` / `addgeo0`: Theorems `6.6` and `5.2`, isometric extension `G'` of `G` in the same
  vertex universe `Type v` admitting a spanning geodesic `P` within distance `6 * C ^ 2` of every
  preimage `φ ⁻¹' B t`.
-/

public section

namespace Papers.arxiv_2509_09031

open SimpleGraph

universe u v

/-! ### 1. Disproof of `tidyneargeo` without connectedness -/

/-- Disproof of the literal statement of `6.5` (`tidyneargeo`, `as2.tex:1288-1300`) when the
standing connectedness hypothesis `H.Connected` from Section 5 is omitted, witnessed by
`G = H = (⊥ : SimpleGraph (Fin 2))`, `φ = id`, `T = Fin 2`, `B 0 = {0}`, `B 1 = {1}`, and
`C = 1`. -/
theorem not_tidyneargeo_disconnected :
    ¬ ∀ {V W T : Type} [LinearOrder T] [Nonempty T] {G : SimpleGraph V} {H : SimpleGraph W}
        {B : T → Set W} {C k : ℕ} {φ : V → W},
        H.IsNowhereNullLineDecomposition T B → H.IsLineDecompositionOfWidthLe T B k →
        1 ≤ C → G.IsNatGraphQuasiIsometry H (C - 1) C φ → Function.Surjective φ →
        ∃ (I : Set ℤ) (v : I → V) (d : ℤ → ℕ),
          IsIntInterval I ∧ I.Nonempty ∧ (∀ i : I, i.1 + 1 ∈ I → 0 < d i.1) ∧
          (let R : Set V :=
              {x : V | G.vertexSetEdist {x} (Set.range v) ≤ ((3 * C ^ 2 : ℕ) : ℕ∞)};
           ∀ t : T, ∃ t' t'' : T, t' ≤ t ∧ t ≤ t'' ∧
             (φ '' R ∩ B t').Nonempty ∧ (φ '' R ∩ B t'').Nonempty) ∧
          (∀ h j : I, h ≠ j → ((2 * C ^ 2 : ℕ) : ℕ∞) ≤ G.edist (v h) (v j)) ∧
          (∀ h j : I, h.1 < j.1 →
            G.edist (v h) (v j) < ⊤ ∧
            |(G.dist (v h) (v j) : ℤ) - ∑ i ∈ Finset.Ico h.1 j.1, (d i : ℤ)| ≤
              2 * (C ^ 2 : ℤ)) := by
  intro hlit
  let G : SimpleGraph (Fin 2) := ⊥
  let B : Fin 2 → Set (Fin 2) := fun t ↦ {t}
  have hLD : G.IsLineDecomposition (Fin 2) B := (isLineDecomposition_iff).mpr
    ⟨Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr ⟨x, rfl⟩,
     fun _ _ h ↦ absurd h (by simp [G]), fun _ _ _ h12 h23 x ⟨hx1, hx3⟩ ↦ by
       simp only [B, Set.mem_singleton_iff] at hx1 hx3 ⊢
       exact hx1.trans (le_antisymm h12 (h23.trans (hx1.symm.trans hx3).symm.le))⟩
  have htop_ne : ∀ x y : Fin 2, x ≠ y → G.edist x y = ⊤ := fun x y hxy ↦
    edist_eq_top_of_not_reachable fun ⟨p⟩ ↦ by
      cases p with | nil => exact hxy rfl | cons h _ => exact absurd h (by simp [G])
  have hbot : ∀ x y : Fin 2, G.edist x y < ⊤ → x = y := fun x y hlt ↦
    by_contra fun hne ↦ absurd hlt (by rw [htop_ne x y hne]; simp)
  have hφ : G.IsNatGraphQuasiIsometry G (1 - 1) 1 id := isNatGraphQuasiIsometry_iff.mpr
    ⟨fun u v h ↦ by obtain rfl := hbot u v h; simp,
     fun u v h ↦ by obtain rfl := hbot u v h; simp, fun y ↦ ⟨y, by simp⟩⟩
  have hB_nn : G.IsNowhereNullLineDecomposition (Fin 2) B :=
    (isNowhereNullLineDecomposition_iff).mpr ⟨hLD, fun t ↦ ⟨t, rfl⟩⟩
  have hB_w : G.IsLineDecompositionOfWidthLe (Fin 2) B 0 :=
    (isLineDecompositionOfWidthLe_iff).mpr ⟨hLD, fun t ↦ ⟨Set.finite_singleton t, by simp [B]⟩⟩
  obtain ⟨I, v, d, _, _, _, hspan, _, hdist⟩ :=
    hlit hB_nn hB_w le_rfl hφ Function.surjective_id
  dsimp only at hspan
  have hmem_range : ∀ x : Fin 2,
      G.vertexSetEdist {x} (Set.range v) ≤ ((3 * 1 ^ 2 : ℕ) : ℕ∞) → x ∈ Set.range v := by
    intro x hx; obtain ⟨a, ha, y, hy, hay⟩ := (vertexSetEdist_le_iff_exists _).mp hx
    rw [Set.mem_singleton_iff.mp ha] at hay
    by_contra hne; rw [htop_ne x y fun h ↦ hne (h ▸ hy)] at hay; exact absurd hay (by simp)
  obtain ⟨t', _, ht'0, _, ⟨x0, hx0R, hx0B⟩, _⟩ := hspan 0
  obtain ⟨_, t'', _, ht''1, _, ⟨x1, hx1R, hx1B⟩⟩ := hspan 1
  have hx0 : x0 = 0 := by simpa [B, Fin.le_zero_iff.mp ht'0] using hx0B
  have hx1 : x1 = 1 := by simpa [B, le_antisymm (Fin.le_last _) ht''1] using hx1B
  rw [Set.image_id] at hx0R hx1R
  obtain ⟨h, hh⟩ := hmem_range 0 (hx0 ▸ hx0R)
  obtain ⟨j, hj⟩ := hmem_range 1 (hx1 ▸ hx1R)
  have hne_v : v h ≠ v j := by rw [hh, hj]; decide
  have htop : G.edist (v h) (v j) = ⊤ := htop_ne (v h) (v j) hne_v
  rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr fun he ↦ hne_v (congrArg v he)) with hlt | hgt
  · exact absurd (hdist h j hlt).1 (by rw [htop]; simp)
  · rw [edist_comm] at htop; exact absurd (hdist j h hgt).1 (by rw [htop]; simp)

/-! ### 2. Tychonoff gap-matrix extraction and integer-interval ranking -/

private lemma extract_gap_matrix {V : Type*} {G : SimpleGraph V} (hG : G.Connected) {C : ℕ}
    (hC : 2 ≤ C) {S₂ : Type*} (pt : S₂ → V)
    (hgeo : ∀ X : Finset S₂, ∃ (I_X : Set ℤ) (P_X : IndexedPath G I_X),
      IsIndexedGeodesic P_X ∧
      ∀ s ∈ X, G.vertexSetEdist {pt s} (Set.range P_X.vert) ≤ ((C ^ 2 - 1 : ℕ) : ℕ∞)) :
    ∃ d : S₂ → S₂ → ℕ, ∀ X : Finset S₂,
      ∃ (I_X : Set ℤ) (P_X : IndexedPath G I_X) (idx : X → I_X),
        IsIndexedGeodesic P_X ∧
        (∀ s : X, G.edist (pt s.1) (P_X.vert (idx s)) ≤ ((C ^ 2 - 1 : ℕ) : ℕ∞)) ∧
        (∀ s t : X, d s.1 t.1 = Int.natAbs ((idx t).1 - (idx s).1)) := by
  classical
  let bound : S₂ × S₂ → ℕ := fun p ↦ G.dist (pt p.1) (pt p.2) + 2 * C ^ 2
  let Ω := ∀ p : S₂ × S₂, Fin (bound p)
  let GapMat (X : Finset S₂) (f : Ω) : Prop :=
    ∃ (I_X : Set ℤ) (P_X : IndexedPath G I_X) (idx : X → I_X),
      IsIndexedGeodesic P_X ∧
      (∀ s : X, G.edist (pt s.1) (P_X.vert (idx s)) ≤ ((C ^ 2 - 1 : ℕ) : ℕ∞)) ∧
      (∀ s t : X, (f (s.1, t.1) : ℕ) = Int.natAbs ((idx t).1 - (idx s).1))
  have hne : ∀ X : Finset S₂, ({f : Ω | GapMat X f}).Nonempty := fun X ↦ by
    obtain ⟨I_X, P_X, hP_X, hdist_X⟩ := hgeo X
    have hidx : ∀ s : X, ∃ i : I_X, G.edist (pt s.1) (P_X.vert i) ≤ ((C ^ 2 - 1 : ℕ) : ℕ∞) :=
      fun s ↦ by
        obtain ⟨a, ha, y, ⟨i, rfl⟩, hay⟩ := (vertexSetEdist_le_iff_exists _).mp (hdist_X s.1 s.2)
        exact ⟨i, (Set.mem_singleton_iff.mp ha) ▸ hay⟩
    let idx : X → I_X := fun s ↦ (hidx s).choose
    have hlt_b : ∀ s t : X, Int.natAbs ((idx t).1 - (idx s).1) < bound (s.1, t.1) := fun s t ↦ by
      have htri : G.edist (P_X.vert (idx s)) (P_X.vert (idx t)) ≤
          G.edist (pt s.1) (P_X.vert (idx s)) + ((G.dist (pt s.1) (pt t.1) : ℕ) : ℕ∞) +
            G.edist (pt t.1) (P_X.vert (idx t)) := by
        rw [(hG (pt s.1) (pt t.1)).coe_dist_eq_edist, edist_comm (u := pt s.1)]
        exact G.edist_triangle.trans (add_le_add G.edist_triangle le_rfl)
      have hle : ((Int.natAbs ((idx t).1 - (idx s).1) : ℕ) : ℕ∞) ≤
          (((C ^ 2 - 1) + G.dist (pt s.1) (pt t.1) + (C ^ 2 - 1) : ℕ) : ℕ∞) := by
        rw [← (isIndexedGeodesic_iff.mp hP_X).2 (idx s) (idx t)]
        exact htri.trans (by
          push_cast; exact add_le_add (add_le_add (hidx s).choose_spec le_rfl) (hidx t).choose_spec)
      have hnat : Int.natAbs ((idx t).1 - (idx s).1) ≤
          (C ^ 2 - 1) + G.dist (pt s.1) (pt t.1) + (C ^ 2 - 1) := by exact_mod_cast hle
      have hC2 : 1 ≤ C ^ 2 := by nlinarith
      dsimp only [bound]; omega
    exact ⟨fun p ↦ if hp : p.1 ∈ X ∧ p.2 ∈ X then
        ⟨Int.natAbs ((idx ⟨p.2, hp.2⟩).1 - (idx ⟨p.1, hp.1⟩).1),
          hlt_b ⟨p.1, hp.1⟩ ⟨p.2, hp.2⟩⟩
      else ⟨0, by dsimp only [bound]; nlinarith⟩,
      I_X, P_X, idx, hP_X, fun s ↦ (hidx s).choose_spec, fun s t ↦ by simp [s.2, t.2]⟩
  have hclosed : ∀ X : Finset S₂, IsClosed {f : Ω | GapMat X f} := fun X ↦ by
    let π : Ω → ∀ p : (X ×ˢ X : Finset (S₂ × S₂)), Fin (bound p.1) := fun f p ↦ f p.1
    let _ : DiscreteTopology (∀ p : (X ×ˢ X : Finset (S₂ × S₂)), Fin (bound p.1)) :=
      Pi.discreteTopology
    have heq : {f : Ω | GapMat X f} = π ⁻¹' (π '' {f : Ω | GapMat X f}) := by
      ext f; refine ⟨fun hf ↦ ⟨f, hf, rfl⟩, fun ⟨g, ⟨I_X, P_X, idx, hP, hd, hm⟩, hfg⟩ ↦
        ⟨I_X, P_X, idx, hP, hd, fun s t ↦ by
          have hpt : (g (s.1, t.1) : ℕ) = (f (s.1, t.1) : ℕ) :=
            congrArg Fin.val (congrFun hfg ⟨(s.1, t.1), Finset.mem_product.mpr ⟨s.2, t.2⟩⟩)
          exact hpt ▸ hm s t⟩⟩
    rw [heq]; exact (isClosed_discrete _).preimage (continuous_pi fun p ↦ continuous_apply p.1)
  have hinter_ne : (⋂ X : Finset S₂, {f : Ω | GapMat X f}).Nonempty := by
    by_contra hemp
    have hdisj : Disjoint (Set.univ : Set Ω) (⋂ X : Finset S₂, {f : Ω | GapMat X f}) := by
      rw [Set.not_nonempty_iff_eq_empty.mp hemp]; exact disjoint_bot_right
    obtain ⟨u, hu⟩ := isCompact_univ.elim_finite_subfamily_closed
      (fun X : Finset S₂ ↦ {f : Ω | GapMat X f}) hclosed hdisj
    obtain ⟨f₀, I_U, P_U, idx, hP_U, hd_U, hmat_U⟩ := hne (u.sup id)
    exact Set.disjoint_left.mp hu (Set.mem_univ f₀) (Set.mem_iInter₂.mpr fun X hXu ↦
      have hsub : X ⊆ u.sup id := Finset.le_sup (f := id) hXu
      ⟨I_U, P_U, fun s ↦ idx ⟨s.1, hsub s.2⟩, hP_U, fun s ↦ hd_U ⟨s.1, hsub s.2⟩,
        fun s t ↦ hmat_U ⟨s.1, hsub s.2⟩ ⟨t.1, hsub t.2⟩⟩)
  obtain ⟨f, hf⟩ := hinter_ne
  exact ⟨fun a b ↦ (f (a, b)).1, fun X ↦ Set.mem_iInter.mp hf X⟩

private noncomputable def intSetRank (C_set : Set ℤ) (z : ℤ) : ℤ :=
  let _ : DecidablePred (· ∈ C_set) := Classical.decPred _
  if 0 ≤ z then ((Finset.Ioc 0 z).filter (· ∈ C_set)).card
  else -(((Finset.Ico z 0).filter (· ∈ C_set)).card : ℤ)

private lemma intSetRank_props {C_set : Set ℤ} (h0 : (0 : ℤ) ∈ C_set) :
    StrictMonoOn (intSetRank C_set) C_set ∧ IsIntInterval (intSetRank C_set '' C_set) := by
  classical
  have hmono : StrictMonoOn (intSetRank C_set) C_set := fun x hx y hy hxy ↦ by
    dsimp only [intSetRank]; split_ifs with h0x h0y h0y
    · refine Nat.cast_lt.mpr (Finset.card_lt_card ⟨fun z hz ↦ by
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hz ⊢
        exact ⟨⟨hz.1.1, hz.1.2.trans hxy.le⟩, hz.2⟩, fun hle ↦ by
        have hm := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hle (Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩, hy⟩))).1).2
        omega⟩)
    · omega
    · have : 0 < ((Finset.Ico x 0).filter (· ∈ C_set)).card := Finset.card_pos.mpr
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, hx⟩⟩
      omega
    · have hlt : ((Finset.Ico y 0).filter (· ∈ C_set)).card <
          ((Finset.Ico x 0).filter (· ∈ C_set)).card := Finset.card_lt_card ⟨fun z hz ↦ by
        simp only [Finset.mem_filter, Finset.mem_Ico] at hz ⊢
        exact ⟨⟨hxy.le.trans hz.1.1, hz.1.2⟩, hz.2⟩, fun hle ↦ by
        have hm := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hle (Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, hx⟩))).1).1
        omega⟩
      omega
  have hconsec : ∀ y₁ ∈ C_set, ∀ y₂ ∈ C_set, y₁ < y₂ →
      (∀ w ∈ C_set, ¬ (y₁ < w ∧ w < y₂)) → intSetRank C_set y₂ = intSetRank C_set y₁ + 1 := by
    intro y₁ hy₁ y₂ hy₂ h12 hno; dsimp only [intSetRank]; split_ifs with h02 h01 h01
    · have hins : (Finset.Ioc 0 y₂).filter (· ∈ C_set) =
          insert y₂ ((Finset.Ioc 0 y₁).filter (· ∈ C_set)) := by
        ext w; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Ioc]
        refine ⟨fun ⟨⟨hw0, hwy₂⟩, hwC⟩ ↦ (eq_or_lt_of_le hwy₂).elim Or.inl fun hlt ↦
          Or.inr ⟨⟨hw0, not_lt.mp fun hgt ↦ hno w hwC ⟨hgt, hlt⟩⟩, hwC⟩, ?_⟩
        rintro (rfl | ⟨⟨hw0, hwy₁⟩, hwC⟩)
        · exact ⟨⟨by omega, le_rfl⟩, hy₂⟩
        · exact ⟨⟨hw0, hwy₁.trans h12.le⟩, hwC⟩
      have hnin : y₂ ∉ (Finset.Ioc 0 y₁).filter (· ∈ C_set) := fun hm ↦ by
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).2; omega
      rw [hins, Finset.card_insert_of_notMem hnin]; omega
    · obtain rfl : y₂ = 0 :=
        (eq_or_lt_of_le h02).elim Eq.symm fun h ↦ absurd ⟨not_le.mp h01, h⟩ (hno 0 h0)
      have hIco : (Finset.Ico y₁ 0).filter (· ∈ C_set) = {y₁} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
        exact ⟨fun ⟨⟨hw1, hw0⟩, hwC⟩ ↦ (eq_or_lt_of_le hw1).elim Eq.symm fun hlt ↦
          absurd ⟨hlt, hw0⟩ (hno w hwC), fun hw ↦ by subst hw; exact ⟨⟨le_rfl, by omega⟩, hy₁⟩⟩
      simp [hIco]
    · omega
    · have hins : (Finset.Ico y₁ 0).filter (· ∈ C_set) =
          insert y₁ ((Finset.Ico y₂ 0).filter (· ∈ C_set)) := by
        ext w; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Ico]
        refine ⟨fun ⟨⟨hw1, hw0⟩, hwC⟩ ↦ (eq_or_lt_of_le hw1).elim (fun h ↦ Or.inl h.symm)
          fun hlt ↦ Or.inr ⟨⟨not_lt.mp fun hlt2 ↦ hno w hwC ⟨hlt, hlt2⟩, hw0⟩, hwC⟩, ?_⟩
        rintro (rfl | ⟨⟨hw2, hw0⟩, hwC⟩)
        · exact ⟨⟨le_rfl, by omega⟩, hy₁⟩
        · exact ⟨⟨h12.le.trans hw2, hw0⟩, hwC⟩
      have hnin : y₁ ∉ (Finset.Ico y₂ 0).filter (· ∈ C_set) := fun hm ↦ by
        have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1; omega
      rw [hins, Finset.card_insert_of_notMem hnin]; omega
  refine ⟨hmono, (isIntInterval_iff _).mpr fun a b c ⟨x, hxC, hx_eq⟩ ⟨z, hzC, hz_eq⟩ hab hbc ↦ ?_⟩
  subst hx_eq; subst hz_eq
  have hxz : x < z := (lt_trichotomy x z).elim id fun h ↦
    h.elim (fun he ↦ by subst he; omega) fun hgt ↦ absurd (hmono hzC hxC hgt) (by omega)
  let Sxz := (Finset.Icc x z).filter (· ∈ C_set)
  let Slt := Sxz.filter (fun w ↦ intSetRank C_set w ≤ b)
  have hSlt_ne : Slt.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, hxz.le⟩, hxC⟩, hab.le⟩⟩
  let y := Slt.max' hSlt_ne
  have hy_mem := Finset.max'_mem Slt hSlt_ne
  have hyC : y ∈ C_set := (Finset.mem_filter.mp (Finset.mem_filter.mp hy_mem).1).2
  have hy_le : intSetRank C_set y ≤ b := (Finset.mem_filter.mp hy_mem).2
  have hxy_z := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy_mem).1).1
  have hyz : y < z := lt_of_le_of_ne hxy_z.2 fun h ↦ by rw [h] at hy_le; omega
  let Sgt := Sxz.filter (fun w ↦ y < w)
  have hSgt_ne : Sgt.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hxz.le, le_rfl⟩, hzC⟩, hyz⟩⟩
  let y' := Sgt.min' hSgt_ne
  have hy'_mem := Finset.min'_mem Sgt hSgt_ne
  have hy'C : y' ∈ C_set := (Finset.mem_filter.mp (Finset.mem_filter.mp hy'_mem).1).2
  have hy_y' : y < y' := (Finset.mem_filter.mp hy'_mem).2
  have hy'_z := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy'_mem).1).1).2
  have hy'_gt : b < intSetRank C_set y' := by_contra fun hle ↦
    absurd hy_y' (not_lt_of_ge (Finset.le_max' Slt y' (Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hy'_mem).1, not_lt.mp hle⟩)))
  have hstep : intSetRank C_set y' = intSetRank C_set y + 1 :=
    hconsec y hyC y' hy'C hy_y' fun w hwC ⟨hyw, hwy'⟩ ↦ absurd (Finset.min'_le Sgt w
      (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨hxy_z.1.trans hyw.le, hwy'.le.trans hy'_z⟩, hwC⟩, hyw⟩)) (not_le_of_gt hwy')
  exact ⟨y, hyC, by linarith⟩

private lemma coord_natAbs_4pt {zo za zx zy : ℤ} (hne : zo ≠ za) :
    ((if (zo - za).natAbs + (zx - zo).natAbs = (zx - za).natAbs then -((zx - zo).natAbs : ℤ)
        else ((zx - zo).natAbs : ℤ)) -
      (if (zo - za).natAbs + (zy - zo).natAbs = (zy - za).natAbs then -((zy - zo).natAbs : ℤ)
        else ((zy - zo).natAbs : ℤ))).natAbs = (zy - zx).natAbs := by
  rcases lt_or_gt_of_ne hne with hlt | hgt <;>
    rcases le_or_gt zx zo with htx | htx <;> rcases le_or_gt zy zo with hty | hty <;>
    split_ifs <;> omega

private lemma tidyneargeo_of_gap_matrix {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {C : ℕ} (hC : 2 ≤ C) {S₂ : Type*} [Nonempty S₂] (pt : S₂ → V)
    (hsep : ∀ a b : S₂, a ≠ b → ((2 * C ^ 2 : ℕ) : ℕ∞) ≤ G.edist (pt a) (pt b))
    (d : S₂ → S₂ → ℕ)
    (hd : ∀ X : Finset S₂, ∃ (I_X : Set ℤ) (P_X : IndexedPath G I_X) (idx : X → I_X),
      IsIndexedGeodesic P_X ∧
      (∀ s : X, G.edist (pt s.1) (P_X.vert (idx s)) ≤ ((C ^ 2 - 1 : ℕ) : ℕ∞)) ∧
      (∀ s t : X, d s.1 t.1 = Int.natAbs ((idx t).1 - (idx s).1))) :
    ∃ (I : Set ℤ) (v : I → V) (d_int : ℤ → ℕ),
      IsIntInterval I ∧ I.Nonempty ∧ Set.range v = Set.range pt ∧
      (∀ i : I, i.1 + 1 ∈ I → 0 < d_int i.1) ∧
      (∀ h j : I, h ≠ j → ((2 * C ^ 2 : ℕ) : ℕ∞) ≤ G.edist (v h) (v j)) ∧
      (∀ h j : I, h.1 < j.1 →
        G.edist (v h) (v j) < ⊤ ∧
        |(G.dist (v h) (v j) : ℤ) - ∑ i ∈ Finset.Ico h.1 j.1, (d_int i : ℤ)| ≤
          2 * (C ^ 2 : ℤ)) := by
  classical
  by_cases hsub : Subsingleton S₂
  · let o := Classical.arbitrary S₂
    refine ⟨{0}, fun _ ↦ pt o, fun _ ↦ 1,
      (isIntInterval_iff _).mpr fun _ _ _ hi hk hij hjk ↦ by simp_all; omega,
      ⟨0, rfl⟩, Set.ext fun x ↦ ⟨fun ⟨_, hx⟩ ↦ ⟨o, hx⟩, fun ⟨s, hs⟩ ↦
        ⟨⟨0, rfl⟩, by rw [← hs, Subsingleton.elim s o]⟩⟩,
      fun ⟨i, hi⟩ hi1 ↦ by simp_all, fun h j hne ↦ absurd (Subsingleton.elim h j) hne,
      fun h j hlt ↦ by obtain rfl : h = j := Subsingleton.elim h j; omega⟩
  rw [not_subsingleton_iff_nontrivial] at hsub
  obtain ⟨o, a₁, hoa₁⟩ := exists_pair_ne S₂
  have hd_diff : ∀ a b : S₂, |(G.dist (pt a) (pt b) : ℤ) - (d a b : ℤ)| ≤ 2 * (C ^ 2 : ℤ) := by
    intro a b
    obtain ⟨I_X, P_X, idx, hP_X, hd_X, hmat⟩ := hd {a, b}
    let sa : ({a, b} : Finset S₂) := ⟨a, by simp⟩
    let sb : ({a, b} : Finset S₂) := ⟨b, by simp⟩
    have hgeod := (isIndexedGeodesic_iff.mp hP_X).2 (idx sa) (idx sb)
    have h1 : G.edist (pt a) (pt b) ≤
        ((C ^ 2 - 1 : ℕ) : ℕ∞) + ((d a b : ℕ) : ℕ∞) + ((C ^ 2 - 1 : ℕ) : ℕ∞) :=
      (G.edist_triangle.trans (add_le_add G.edist_triangle le_rfl)).trans (by
        rw [hgeod, ← hmat sa sb, edist_comm (u := P_X.vert (idx sb))]
        exact add_le_add (add_le_add (hd_X sa) le_rfl) (hd_X sb))
    have h2 : ((d a b : ℕ) : ℕ∞) ≤
        ((C ^ 2 - 1 : ℕ) : ℕ∞) + G.edist (pt a) (pt b) + ((C ^ 2 - 1 : ℕ) : ℕ∞) := by
      have hm := hmat sa sb; dsimp only [sa, sb] at hm
      rw [hm, ← hgeod]
      exact ((G.edist_triangle (v := pt a)).trans
        (add_le_add le_rfl (G.edist_triangle (v := pt b)))).trans (by
          rw [← add_assoc, edist_comm (u := P_X.vert (idx sa))]
          exact add_le_add (add_le_add (hd_X sa) le_rfl) (hd_X sb))
    rw [← (hG (pt a) (pt b)).coe_dist_eq_edist] at h1 h2
    have h1n : G.dist (pt a) (pt b) ≤ (C ^ 2 - 1) + d a b + (C ^ 2 - 1) := by exact_mod_cast h1
    have h2n : d a b ≤ (C ^ 2 - 1) + G.dist (pt a) (pt b) + (C ^ 2 - 1) := by exact_mod_cast h2
    have hC2 : 1 ≤ C ^ 2 := by nlinarith
    zify [hC2] at h1n h2n; rw [abs_le]; constructor <;> omega
  have hd_pos : ∀ a b : S₂, a ≠ b → 1 ≤ d a b := fun a b hne ↦ by
    by_contra h0
    have hd0 : d a b = 0 := by omega
    have hsep_nat : 2 * C ^ 2 ≤ G.dist (pt a) (pt b) := by
      exact_mod_cast ((hsep a b hne).trans_eq (hG (pt a) (pt b)).coe_dist_eq_edist.symm)
    obtain ⟨I_X, P_X, idx, _, hd_X, hmat⟩ := hd {a, b}
    let sa : ({a, b} : Finset S₂) := ⟨a, by simp⟩
    let sb : ({a, b} : Finset S₂) := ⟨b, by simp⟩
    have hm := hmat sa sb; dsimp only [sa, sb] at hm; rw [hd0] at hm
    have heq : (idx sb).1 = (idx sa).1 := sub_eq_zero.mp (Int.natAbs_eq_zero.mp hm.symm)
    have htri : G.edist (pt a) (pt b) ≤ ((C ^ 2 - 1 : ℕ) : ℕ∞) + ((C ^ 2 - 1 : ℕ) : ℕ∞) := by
      calc G.edist (pt a) (pt b)
          ≤ G.edist (pt a) (P_X.vert (idx sa)) + G.edist (P_X.vert (idx sa)) (pt b) :=
            G.edist_triangle
        _ = G.edist (pt a) (P_X.vert (idx sa)) + G.edist (pt b) (P_X.vert (idx sb)) := by
            rw [congrArg P_X.vert (Subtype.ext heq.symm), edist_comm (u := P_X.vert (idx sb))]
        _ ≤ ((C ^ 2 - 1 : ℕ) : ℕ∞) + ((C ^ 2 - 1 : ℕ) : ℕ∞) := add_le_add (hd_X sa) (hd_X sb)
    rw [← (hG (pt a) (pt b)).coe_dist_eq_edist] at htri
    have hnat : G.dist (pt a) (pt b) ≤ (C ^ 2 - 1) + (C ^ 2 - 1) := by exact_mod_cast htri
    have hC2 : 1 ≤ C ^ 2 := by nlinarith
    omega
  let coord : S₂ → ℤ := fun x ↦
    if d a₁ o + d o x = d a₁ x then -(d o x : ℤ) else (d o x : ℤ)
  have hcoord_diff : ∀ x y : S₂, (coord x - coord y).natAbs = d x y := fun x y ↦ by
    obtain ⟨I_X, _, idx, _, _, hmat⟩ := hd {o, a₁, x, y}
    let zo := (idx ⟨o, by simp⟩).1; let za := (idx ⟨a₁, by simp⟩).1
    let zx := (idx ⟨x, by simp⟩).1; let zy := (idx ⟨y, by simp⟩).1
    have hda : 1 ≤ d a₁ o := hd_pos a₁ o hoa₁.symm
    have ha1 : d a₁ o = (zo - za).natAbs := hmat ⟨a₁, by simp⟩ ⟨o, by simp⟩
    have hx1 : d o x = (zx - zo).natAbs := hmat ⟨o, by simp⟩ ⟨x, by simp⟩
    have hx2 : d a₁ x = (zx - za).natAbs := hmat ⟨a₁, by simp⟩ ⟨x, by simp⟩
    have hy1 : d o y = (zy - zo).natAbs := hmat ⟨o, by simp⟩ ⟨y, by simp⟩
    have hy2 : d a₁ y = (zy - za).natAbs := hmat ⟨a₁, by simp⟩ ⟨y, by simp⟩
    have hxy : d x y = (zy - zx).natAbs := hmat ⟨x, by simp⟩ ⟨y, by simp⟩
    have hne_oz : zo ≠ za := fun h ↦ by rw [h, sub_self, Int.natAbs_zero] at ha1; omega
    dsimp only [coord]; rw [ha1, hx1, hx2, hy1, hy2, hxy]
    exact coord_natAbs_4pt hne_oz
  have hcoord_inj : Function.Injective coord := fun x y hxy ↦ by_contra fun hne ↦ by
    have h1 := hd_pos x y hne; have h2 := hcoord_diff x y
    rw [hxy, sub_self, Int.natAbs_zero] at h2; omega
  have hcoord_o : coord o = 0 := by
    obtain ⟨_, _, _, _, _, hmat⟩ := hd {o}
    have hoo : d o o = 0 := by simpa using hmat ⟨o, by simp⟩ ⟨o, by simp⟩
    simp [coord, hoo]
  let C_set : Set ℤ := Set.range coord
  have h0_mem : (0 : ℤ) ∈ C_set := ⟨o, hcoord_o⟩
  obtain ⟨hrank_mono, hI_int⟩ := intSetRank_props h0_mem
  let I : Set ℤ := intSetRank C_set '' C_set
  have hex_s : ∀ i : I, ∃ s : S₂, intSetRank C_set (coord s) = i.1 :=
    fun ⟨_, _, ⟨s, rfl⟩, rfl⟩ ↦ ⟨s, rfl⟩
  let sOf : I → S₂ := fun i ↦ (hex_s i).choose
  have hsOf_spec : ∀ i : I, intSetRank C_set (coord (sOf i)) = i.1 := fun i ↦ (hex_s i).choose_spec
  have hsOf_surj : Function.Surjective sOf := fun s ↦
    ⟨⟨intSetRank C_set (coord s), coord s, ⟨s, rfl⟩, rfl⟩,
      hcoord_inj (hrank_mono.injOn ⟨sOf _, rfl⟩ ⟨s, rfl⟩ (hsOf_spec _))⟩
  have hcoord_mono : StrictMono (fun i : I ↦ coord (sOf i)) := fun i₁ i₂ h12 ↦ by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hi : i₂.1 = i₁.1 := by rw [← hsOf_spec i₂, ← hsOf_spec i₁, heq]
      have hlt' : i₁.1 < i₂.1 := Subtype.coe_lt_coe.mpr h12
      omega
    · have hlt' := hrank_mono ⟨sOf i₂, rfl⟩ ⟨sOf i₁, rfl⟩ hlt
      rw [hsOf_spec i₂, hsOf_spec i₁] at hlt'
      exact absurd (Subtype.coe_lt_coe.mpr h12) (not_lt_of_gt hlt')
  have hsOf_inj : Function.Injective sOf := fun i₁ i₂ heq ↦
    Subtype.ext ((hsOf_spec i₁).symm.trans (by rw [heq, hsOf_spec i₂]))
  let v : I → V := fun i ↦ pt (sOf i)
  let d_int : ℤ → ℕ := fun i ↦
    if h : i ∈ I ∧ i + 1 ∈ I then d (sOf ⟨i, h.1⟩) (sOf ⟨i + 1, h.2⟩) else 1
  have hsum_eq : ∀ h j : I, h.1 < j.1 →
      ∑ i ∈ Finset.Ico h.1 j.1, (d_int i : ℤ) = coord (sOf j) - coord (sOf h) := by
    intro h j hlt
    have hgen : ∀ (n : ℕ) (a b : I), (n : ℤ) = b.1 - a.1 →
        ∑ i ∈ Finset.Ico a.1 b.1, (d_int i : ℤ) = coord (sOf b) - coord (sOf a) := by
      intro n; induction n with
      | zero => intro a b hab; obtain rfl : a = b := Subtype.ext (by omega); simp
      | succ n ih =>
        intro a b hab
        have ha1 : a.1 + 1 ∈ I := hI_int.mem_of_le a.2 b.2 (by omega) (by omega)
        let a1 : I := ⟨a.1 + 1, ha1⟩
        have hIco : Finset.Ico a.1 b.1 = insert a.1 (Finset.Ico (a.1 + 1) b.1) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), ih a1 b (by dsimp [a1]; omega)]
        have hcm : coord (sOf a) < coord (sOf a1) :=
          hcoord_mono (show a < a1 from Subtype.coe_lt_coe.mp (by dsimp [a1]; omega))
        have hdi : (d_int a.1 : ℤ) = (d (sOf a) (sOf a1) : ℤ) := by
          simp only [d_int, a.2, ha1, and_self, ↓reduceDIte]; rfl
        have hnat : (d (sOf a) (sOf a1) : ℤ) = coord (sOf a1) - coord (sOf a) := by
          rw [← hcoord_diff (sOf a) (sOf a1)]; omega
        rw [hdi, hnat]; ring
    exact hgen (j.1 - h.1).toNat h j (Int.toNat_of_nonneg (by omega))
  refine ⟨I, v, d_int, hI_int, ⟨intSetRank C_set 0, 0, h0_mem, rfl⟩,
    Set.ext fun x ↦ ⟨fun ⟨i, hi⟩ ↦ ⟨sOf i, hi⟩,
      fun ⟨s, hs⟩ ↦ let ⟨i, hi⟩ := hsOf_surj s; ⟨i, by simp [v, hi, hs]⟩⟩,
    fun i hi1 ↦ by
      simp only [d_int, i.2, hi1, and_self, ↓reduceDIte]
      exact hd_pos _ _ fun heq ↦ by
        have hval : (⟨i.1 + 1, hi1⟩ : I).1 = i.1 := (congrArg Subtype.val (hsOf_inj heq)).symm
        dsimp only at hval; omega,
    fun h j hne ↦ hsep (sOf h) (sOf j) fun heq ↦ hne (hsOf_inj heq),
    fun h j hlt ↦ ⟨by rw [← (hG (v h) (v j)).coe_dist_eq_edist]; exact ENat.natCast_lt_top _, by
      rw [hsum_eq h j hlt]
      have hcm : coord (sOf h) < coord (sOf j) := hcoord_mono (Subtype.coe_lt_coe.mp hlt)
      have hcd : (d (sOf h) (sOf j) : ℤ) = coord (sOf j) - coord (sOf h) := by
        rw [← hcoord_diff (sOf h) (sOf j)]; omega
      rw [← hcd]; exact hd_diff (sOf h) (sOf j)⟩⟩

/-! ### 3. Spanning near-geodesic (`tidyneargeo`, Theorem 6.5) -/

private lemma isNowhereNull_orderDual' {W T : Type*} [LinearOrder T] [Nonempty T]
    {H : SimpleGraph W} {B : T → Set W} (hB_nn : H.IsNowhereNullLineDecomposition T B) :
    H.IsNowhereNullLineDecomposition Tᵒᵈ (fun t : Tᵒᵈ ↦ B (OrderDual.ofDual t)) :=
  isNowhereNullLineDecomposition_iff.mpr
    ⟨(isNowhereNullLineDecomposition_iff.mp hB_nn).1.orderDual,
      fun t ↦ (isNowhereNullLineDecomposition_iff.mp hB_nn).2 (OrderDual.ofDual t)⟩

private lemma isUpperOpen_orderDual_iff' {W T : Type*} [LinearOrder T] {B : T → Set W} :
    IsUpperOpen (fun t : Tᵒᵈ ↦ B (OrderDual.ofDual t)) ↔ IsLowerOpen B := by
  rw [isUpperOpen_iff, isLowerOpen_iff]
  have hperv (x : W) :
      IsUpPervasive (fun t : Tᵒᵈ ↦ B (OrderDual.ofDual t)) {x} ↔ IsDownPervasive B {x} := by
    rw [isUpPervasive_iff, isDownPervasive_iff]
    refine ⟨fun ⟨h1, _⟩ ↦ ⟨fun t ↦ ?_, fun _ ↦ (Set.finite_singleton x).inter_of_left _⟩,
      fun ⟨h1, _⟩ ↦ ⟨fun t ↦ ?_, fun _ ↦ (Set.finite_singleton x).inter_of_left _⟩⟩
    · obtain ⟨t', ht', hne⟩ := h1 (OrderDual.toDual t)
      exact ⟨OrderDual.ofDual t', OrderDual.toDual_le_toDual.mp ht', hne⟩
    · obtain ⟨t', ht', hne⟩ := h1 (OrderDual.ofDual t)
      exact ⟨OrderDual.toDual t', OrderDual.ofDual_le_ofDual.mp ht', hne⟩
  simp only [hperv]

private lemma tidyneargeo_of_upperOpen {V W T : Type*} [LinearOrder T] [Nonempty T]
    {G : SimpleGraph V} {H : SimpleGraph W} {B : T → Set W} {C k : ℕ} {φ : V → W}
    (hH : H.Connected) (hB_nn : H.IsNowhereNullLineDecomposition T B)
    (hB_w : H.IsLineDecompositionOfWidthLe T B k) (hC : 2 ≤ C)
    (hφ : G.IsNatGraphQuasiIsometry H (C - 1) C φ) (hφ_surj : Function.Surjective φ)
    (hopen : IsUpperOpen B) :
    ∃ (I : Set ℤ) (v : I → V) (d : ℤ → ℕ),
      IsIntInterval I ∧ I.Nonempty ∧ (∀ i : I, i.1 + 1 ∈ I → 0 < d i.1) ∧
      (let R : Set V := {x : V | G.vertexSetEdist {x} (Set.range v) ≤ ((3 * C ^ 2 : ℕ) : ℕ∞)};
       ∀ t : T, ∃ t' t'' : T, t' ≤ t ∧ t ≤ t'' ∧
         (φ '' R ∩ B t').Nonempty ∧ (φ '' R ∩ B t'').Nonempty) ∧
      (∀ h j : I, h ≠ j → ((2 * C ^ 2 : ℕ) : ℕ∞) ≤ G.edist (v h) (v j)) ∧
      (∀ h j : I, h.1 < j.1 →
        G.edist (v h) (v j) < ⊤ ∧
        |(G.dist (v h) (v j) : ℤ) - ∑ i ∈ Finset.Ico h.1 j.1, (d i : ℤ)| ≤ 2 * (C ^ 2 : ℤ)) := by
  classical
  have hG : G.Connected := hφ.connected_iff.mpr hH
  obtain ⟨w₀⟩ := hH.nonempty
  obtain ⟨t₀, _⟩ := (isNowhereNullLineDecomposition_iff.mp hB_nn).1.exists_mem_of_vertex w₀
  obtain ⟨seqUp, _, hup_mono, _, _, _, _, hupfinal, _, _, _, _⟩ :=
    getupfinal hH hB_nn hB_w hopen t₀
  have hcore : ∃ (Idx : Type _) (_ : Nonempty Idx) (pt : Idx → V),
      (∀ t : T, ∃ a : Idx, ∃ t' ≤ t, φ (pt a) ∈ B t') ∧
      (∀ t : T, ∃ a : Idx, ∃ t'' ≥ t, φ (pt a) ∈ B t'') ∧
      (∀ X : Finset Idx, ∃ (I_X : Set ℤ) (P_X : IndexedPath G I_X),
        IsIndexedGeodesic P_X ∧
        ∀ s ∈ X, G.vertexSetEdist {pt s} (Set.range P_X.vert) ≤ ((C ^ 2 - 1 : ℕ) : ℕ∞)) := by
    by_cases hlow : IsLowerOpen B
    · obtain ⟨seqDown, _, _, _, _, _, _, hdownfinal, _, _, _, _⟩ :=
        getdownfinal hH hB_nn hB_w hlow t₀
      let S₁ : Set T := Set.range seqUp ∪ Set.range seqDown
      obtain ⟨v₁, hv₁_bag, hv₁_geo⟩ := getneargeo hH hB_nn hB_w hC hφ hφ_surj
        ((Set.countable_range seqUp).union (Set.countable_range seqDown))
        ((Set.infinite_range_of_injective hup_mono.injective).mono Set.subset_union_left)
      refine ⟨S₁, ⟨⟨seqUp 0, Or.inl ⟨0, rfl⟩⟩⟩, v₁, fun t ↦ ?_, fun t ↦ ?_, hv₁_geo⟩
      · obtain ⟨y, hy, hyt⟩ := (isDownfinal_iff _).mp hdownfinal |>.1 t
        exact ⟨⟨y, Or.inr hy⟩, y, hyt, hv₁_bag ⟨y, Or.inr hy⟩⟩
      · obtain ⟨y, hy, hty⟩ := (isUpfinal_iff _).mp hupfinal |>.1 t
        exact ⟨⟨y, Or.inl hy⟩, y, hty, hv₁_bag ⟨y, Or.inl hy⟩⟩
    · rw [isLowerOpen_iff] at hlow; push Not at hlow
      obtain ⟨w₁, hw₁⟩ := hlow; obtain ⟨z₀', hz₀'⟩ := hφ_surj w₁
      let S₁ : Set T := Set.range seqUp
      obtain ⟨z₀, hz₀_down, v₁, hv₁_bag, hv₁_geo⟩ :=
        getneargeo_with_singleton_down hH hB_nn hB_w hC hφ hφ_surj
          (Set.countable_range seqUp) (Set.infinite_range_of_injective hup_mono.injective)
          ⟨z₀', hz₀' ▸ hw₁⟩
      refine ⟨Option S₁, ⟨none⟩, fun x ↦ match x with | none => z₀ | some s => v₁ s,
        fun t ↦ ?_, fun t ↦ ?_, fun X ↦ ?_⟩
      · obtain ⟨t', ht't, _, h1, h2⟩ := (isDownPervasive_iff).mp hz₀_down |>.1 t
        exact ⟨none, t', ht't, (Set.mem_singleton_iff.mp h1) ▸ h2⟩
      · obtain ⟨y, hy, hty⟩ := (isUpfinal_iff _).mp hupfinal |>.1 t
        exact ⟨some ⟨y, hy⟩, y, hty, hv₁_bag ⟨y, hy⟩⟩
      · obtain ⟨I_X, P_X, hP_X, hz₀_mem, hdist⟩ :=
          hv₁_geo (X.preimage some fun _ _ _ _ h ↦ Option.some.inj h)
        refine ⟨I_X, P_X, hP_X, fun a haX ↦ ?_⟩
        cases a with
        | none => exact (G.vertexSetEdist_le_edist (Set.mem_singleton z₀) hz₀_mem).trans (by simp)
        | some s => exact hdist s (Finset.mem_preimage.mpr haX)
  obtain ⟨Idx, ⟨a_init⟩, pt, hdown_pt, hup_pt, hgeo_pt⟩ := hcore
  let Sep : Set (Set Idx) :=
    {S : Set Idx | ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ((2 * C ^ 2 : ℕ) : ℕ∞) ≤ G.edist (pt a) (pt b)}
  have hchain : ∀ c ⊆ Sep, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ Sep, ∀ s ∈ c, s ⊆ ub :=
    fun c hc hch _ ↦ ⟨⋃₀ c, fun a ⟨S₁, hS₁c, ha⟩ b ⟨S₂, hS₂c, hb⟩ hab ↦
      (hch.total hS₁c hS₂c).elim (fun h12 ↦ hc hS₂c a (h12 ha) b hb hab)
        (fun h21 ↦ hc hS₁c a ha b (h21 hb) hab), fun _ hs ↦ Set.subset_sUnion_of_mem hs⟩
  obtain ⟨S₂, hS₂_init, hS₂_max⟩ := zorn_subset_nonempty Sep hchain {a_init} fun a ha b hb hab ↦
    absurd ((Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm) hab
  let _ : Nonempty S₂ := ⟨⟨a_init, hS₂_init (Set.mem_singleton a_init)⟩⟩
  obtain ⟨d_mat, hd_mat⟩ := extract_gap_matrix hG hC (fun s : S₂ ↦ pt s.1) fun X ↦ by
    obtain ⟨I_X, P_X, hP_X, hdist⟩ := hgeo_pt (X.image Subtype.val)
    exact ⟨I_X, P_X, hP_X, fun s hs ↦ hdist s.1 (Finset.mem_image_of_mem _ hs)⟩
  obtain ⟨I, v, d_int, hI_int, hI_ne, hrange, hd_pos, hsep_v, hdist_v⟩ :=
    tidyneargeo_of_gap_matrix hG hC (fun s : S₂ ↦ pt s.1)
      (fun a b hab ↦ hS₂_max.prop a.1 a.2 b.1 b.2 (Subtype.coe_ne_coe.mpr hab)) d_mat hd_mat
  have hpt_in_R : ∀ a : Idx,
      G.vertexSetEdist {pt a} (Set.range v) ≤ ((3 * C ^ 2 : ℕ) : ℕ∞) := fun a ↦ by
    rw [hrange]
    by_cases haS₂ : a ∈ S₂
    · exact (G.vertexSetEdist_le_edist (Set.mem_singleton (pt a))
        (Set.mem_range_self (⟨a, haS₂⟩ : S₂))).trans (by simp)
    · have hnot : ¬ (insert a S₂ ∈ Sep) := fun hmem ↦
        haS₂ (hS₂_max.eq_of_le hmem (Set.subset_insert a S₂) ▸ Set.mem_insert a S₂)
      simp only [Sep, Set.mem_ofPred_eq, not_forall, not_le] at hnot
      obtain ⟨x, hx, y, hy, hxy_ne, hxy_lt⟩ := hnot
      rcases Set.mem_insert_iff.mp hx with rfl | hxS <;>
        rcases Set.mem_insert_iff.mp hy with rfl | hyS
      · exact absurd rfl hxy_ne
      · exact (G.vertexSetEdist_le_edist (Set.mem_singleton (pt x))
          (Set.mem_range_self (⟨y, hyS⟩ : S₂))).trans
          (hxy_lt.le.trans (Nat.cast_le.mpr (by nlinarith)))
      · refine (G.vertexSetEdist_le_edist (Set.mem_singleton (pt y))
          (Set.mem_range_self (⟨x, hxS⟩ : S₂))).trans ?_
        rw [edist_comm]; exact hxy_lt.le.trans (Nat.cast_le.mpr (by nlinarith))
      · exact absurd hxy_lt (not_lt_of_ge (hS₂_max.prop x hxS y hyS hxy_ne))
  refine ⟨I, v, d_int, hI_int, hI_ne, hd_pos, fun t ↦ ?_, hsep_v, hdist_v⟩
  obtain ⟨a₀, t', ht't, ha₀⟩ := hdown_pt t
  obtain ⟨a₁, t'', htt'', ha₁⟩ := hup_pt t
  exact ⟨t', t'', ht't, htt'',
    ⟨φ (pt a₀), ⟨pt a₀, hpt_in_R a₀, rfl⟩, ha₀⟩,
    ⟨φ (pt a₁), ⟨pt a₁, hpt_in_R a₁, rfl⟩, ha₁⟩⟩

/-- Theorem `6.5` (`\label{tidyneargeo}`, `as2.tex:1288-1389`), with the standing connectedness
hypothesis `H.Connected` from Section 5. -/
theorem tidyneargeo {V W T : Type*} [LinearOrder T] [Nonempty T] {G : SimpleGraph V}
    {H : SimpleGraph W} {B : T → Set W} {C k : ℕ} {φ : V → W} (hH : H.Connected)
    (hB_nn : H.IsNowhereNullLineDecomposition T B)
    (hB_w : H.IsLineDecompositionOfWidthLe T B k) (hC : 1 ≤ C)
    (hφ : G.IsNatGraphQuasiIsometry H (C - 1) C φ) (hφ_surj : Function.Surjective φ) :
    ∃ (I : Set ℤ) (v : I → V) (d : ℤ → ℕ),
      IsIntInterval I ∧ I.Nonempty ∧ (∀ i : I, i.1 + 1 ∈ I → 0 < d i.1) ∧
      (let R : Set V := {x : V | G.vertexSetEdist {x} (Set.range v) ≤ ((3 * C ^ 2 : ℕ) : ℕ∞)};
       ∀ t : T, ∃ t' t'' : T, t' ≤ t ∧ t ≤ t'' ∧
         (φ '' R ∩ B t').Nonempty ∧ (φ '' R ∩ B t'').Nonempty) ∧
      (∀ h j : I, h ≠ j → ((2 * C ^ 2 : ℕ) : ℕ∞) ≤ G.edist (v h) (v j)) ∧
      (∀ h j : I, h.1 < j.1 →
        G.edist (v h) (v j) < ⊤ ∧
        |(G.dist (v h) (v j) : ℤ) - ∑ i ∈ Finset.Ico h.1 j.1, (d i : ℤ)| ≤ 2 * (C ^ 2 : ℤ)) := by
  have hG : G.Connected := hφ.connected_iff.mpr hH
  rcases Nat.eq_or_lt_of_le hC with rfl | hC2
  · obtain ⟨v₀⟩ := hG.nonempty
    refine ⟨{0}, fun _ ↦ v₀, fun _ ↦ 1,
      (isIntInterval_iff _).mpr fun _ _ _ hi hk hij hjk ↦ by simp_all; omega,
      ⟨0, rfl⟩, fun ⟨i, hi⟩ hi1 ↦ by simp_all, fun t ↦ ?_,
      fun h j hne ↦ absurd (Subsingleton.elim h j) hne,
      fun h j hlt ↦ by obtain rfl : h = j := Subsingleton.elim h j; omega⟩
    obtain ⟨w, hw⟩ := (isNowhereNullLineDecomposition_iff.mp hB_nn).2 t
    obtain ⟨x, rfl⟩ := hφ_surj w
    have hdiam : G.edist x v₀ ≤ ((3 * 1 ^ 2 : ℕ) : ℕ∞) := by
      have hb := (isNatGraphQuasiIsometry_iff.mp hφ).2.1 x v₀
        (by rw [← (hH (φ x) (φ v₀)).coe_dist_eq_edist]; exact ENat.natCast_lt_top _)
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, zero_add, Nat.cast_one] at hb
      exact hb.trans (by norm_num)
    have hxR : x ∈ {y : V | G.vertexSetEdist {y} (Set.range (fun _ : ({0} : Set ℤ) ↦ v₀)) ≤
        ((3 * 1 ^ 2 : ℕ) : ℕ∞)} :=
      (G.vertexSetEdist_le_edist (Set.mem_singleton x)
        (Set.mem_range_self (⟨0, rfl⟩ : ({0} : Set ℤ)))).trans hdiam
    exact ⟨t, t, le_rfl, le_rfl, ⟨φ x, ⟨x, hxR, rfl⟩, hw⟩, ⟨φ x, ⟨x, hxR, rfl⟩, hw⟩⟩
  · by_cases hup : IsUpperOpen B
    · exact tidyneargeo_of_upperOpen hH hB_nn hB_w hC2 hφ hφ_surj hup
    · by_cases hlow : IsLowerOpen B
      · obtain ⟨I, v, d, h1, h2, h3, h4, h5, h6⟩ := tidyneargeo_of_upperOpen (T := Tᵒᵈ)
          hH (isNowhereNull_orderDual' hB_nn) hB_w.orderDual hC2 hφ hφ_surj
          (isUpperOpen_orderDual_iff'.mpr hlow)
        refine ⟨I, v, d, h1, h2, h3, fun t ↦ ?_, h5, h6⟩
        obtain ⟨t', t'', ht't, htt'', hne1, hne2⟩ := h4 (OrderDual.toDual t)
        exact ⟨OrderDual.ofDual t'', OrderDual.ofDual t',
          OrderDual.toDual_le_toDual.mp htt'', OrderDual.toDual_le_toDual.mp ht't, hne2, hne1⟩
      · rw [isUpperOpen_iff] at hup; rw [isLowerOpen_iff] at hlow; push Not at hup hlow
        obtain ⟨wy, hwy⟩ := hup; obtain ⟨wz, hwz⟩ := hlow
        obtain ⟨y₀, rfl⟩ := hφ_surj wy; obtain ⟨z₀, rfl⟩ := hφ_surj wz
        by_cases hdist : G.edist y₀ z₀ < ((2 * C ^ 2 : ℕ) : ℕ∞)
        · refine ⟨{0}, fun _ ↦ y₀, fun _ ↦ 1,
            (isIntInterval_iff _).mpr fun _ _ _ hi hk hij hjk ↦ by simp_all; omega,
            ⟨0, rfl⟩, fun ⟨i, hi⟩ hi1 ↦ by simp_all, fun t ↦ ?_,
            fun h j hne ↦ absurd (Subsingleton.elim h j) hne,
            fun h j hlt ↦ by obtain rfl : h = j := Subsingleton.elim h j; omega⟩
          obtain ⟨t', ht't, _, h1, h2⟩ := (isDownPervasive_iff).mp hwz |>.1 t
          obtain ⟨t'', htt'', _, h3, h4⟩ := (isUpPervasive_iff).mp hwy |>.1 t
          have hzR : z₀ ∈ {x : V | G.vertexSetEdist {x} (Set.range (fun _ : ({0} : Set ℤ) ↦ y₀)) ≤
              ((3 * C ^ 2 : ℕ) : ℕ∞)} :=
            (G.vertexSetEdist_le_edist (Set.mem_singleton z₀)
              (Set.mem_range_self (⟨0, rfl⟩ : ({0} : Set ℤ)))).trans
              (by rw [edist_comm]; exact hdist.le.trans (Nat.cast_le.mpr (by nlinarith)))
          have hyR : y₀ ∈ {x : V | G.vertexSetEdist {x} (Set.range (fun _ : ({0} : Set ℤ) ↦ y₀)) ≤
              ((3 * C ^ 2 : ℕ) : ℕ∞)} :=
            (G.vertexSetEdist_le_edist (Set.mem_singleton y₀)
              (Set.mem_range_self (⟨0, rfl⟩ : ({0} : Set ℤ)))).trans (by simp)
          exact ⟨t', t'', ht't, htt'', ⟨φ z₀, ⟨z₀, hzR, rfl⟩, (Set.mem_singleton_iff.mp h1) ▸ h2⟩,
            ⟨φ y₀, ⟨y₀, hyR, rfl⟩, (Set.mem_singleton_iff.mp h3) ▸ h4⟩⟩
        · push Not at hdist
          let v : ({0, 1} : Set ℤ) → V := fun i ↦ if i.1 = 0 then y₀ else z₀
          refine ⟨{0, 1}, v, fun _ ↦ G.dist y₀ z₀,
            (isIntInterval_iff _).mpr fun i j k hi hk hij hjk ↦ by
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hk; omega,
            ⟨0, Or.inl rfl⟩, fun i _ ↦ ?_, fun t ↦ ?_, fun h j hne ↦ ?_, fun h j hlt ↦ ?_⟩
          · have hnat : 2 * C ^ 2 ≤ G.dist y₀ z₀ := by
              exact_mod_cast (hdist.trans_eq (hG y₀ z₀).coe_dist_eq_edist.symm)
            nlinarith
          · obtain ⟨t', ht't, _, h1, h2⟩ := (isDownPervasive_iff).mp hwz |>.1 t
            obtain ⟨t'', htt'', _, h3, h4⟩ := (isUpPervasive_iff).mp hwy |>.1 t
            have hzR : z₀ ∈ {x : V | G.vertexSetEdist {x} (Set.range v) ≤ ((3 * C ^ 2 : ℕ) : ℕ∞)} :=
              (G.vertexSetEdist_le_edist (y := z₀) (Set.mem_singleton z₀)
                (Set.mem_range.mpr ⟨⟨1, Or.inr rfl⟩, by simp [v]⟩)).trans (by simp)
            have hyR : y₀ ∈ {x : V | G.vertexSetEdist {x} (Set.range v) ≤ ((3 * C ^ 2 : ℕ) : ℕ∞)} :=
              (G.vertexSetEdist_le_edist (y := y₀) (Set.mem_singleton y₀)
                (Set.mem_range.mpr ⟨⟨0, Or.inl rfl⟩, by simp [v]⟩)).trans (by simp)
            exact ⟨t', t'', ht't, htt'', ⟨φ z₀, ⟨z₀, hzR, rfl⟩, (Set.mem_singleton_iff.mp h1) ▸ h2⟩,
              ⟨φ y₀, ⟨y₀, hyR, rfl⟩, (Set.mem_singleton_iff.mp h3) ▸ h4⟩⟩
          · have hmem := h.2; have jmem := j.2
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem jmem
            rcases hmem with hh | hh <;> rcases jmem with hj | hj
            · exact absurd (Subtype.ext (hh.trans hj.symm)) hne
            · simpa [v, hh, hj] using hdist
            · rw [edist_comm]; simpa [v, hh, hj] using hdist
            · exact absurd (Subtype.ext (hh.trans hj.symm)) hne
          · have hmem := h.2; have jmem := j.2
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem jmem
            have hh0 : h.1 = 0 := by omega
            have hj1 : j.1 = 1 := by omega
            have hIco : Finset.Ico (0 : ℤ) 1 = {0} := by ext x; simp [Finset.mem_Ico]; omega
            refine ⟨by rw [← (hG (v h) (v j)).coe_dist_eq_edist]; exact ENat.natCast_lt_top _, ?_⟩
            simp [v, hh0, hj1, hIco]

/-! ### 4. Geodesic augmentation (`addgeo` and `addgeo0`, Theorems 6.6 and 5.2) -/

private lemma dist_tri {V : Type*} {G : SimpleGraph V} (hG : G.Connected) (a b c : V) :
    G.dist a c ≤ G.dist a b + G.dist b c := by
  have he := G.edist_triangle (u := a) (v := b) (w := c)
  rw [← (hG a c).coe_dist_eq_edist, ← (hG a b).coe_dist_eq_edist,
    ← (hG b c).coe_dist_eq_edist] at he
  exact_mod_cast he

private lemma walk_sub_le' {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    ∀ {a b : ℕ}, a ≤ b → b ≤ p.length →
      ∃ q : G.Walk (p.getVert a) (p.getVert b), q.length = b - a := by
  induction p with
  | nil =>
    intro a b hab hb; simp only [Walk.length_nil] at hb
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    exact ⟨.nil, rfl⟩
  | @cons x y z hxy tail ih =>
    intro a b hab hb; rcases a with _ | a <;> rcases b with _ | b
    · exact ⟨.nil, rfl⟩
    · obtain ⟨q, hq⟩ := ih (Nat.zero_le b) (Nat.le_of_succ_le_succ hb)
      let w : G.Walk x (tail.getVert b) := Walk.cons hxy (q.copy (Walk.getVert_zero tail) rfl)
      exact ⟨w, ((Walk.length_cons hxy _).trans
        (congrArg (· + 1) (Walk.length_copy q _ _))).trans (by omega)⟩
    · omega
    · obtain ⟨q, hq⟩ := ih (Nat.le_of_succ_le_succ hab) (Nat.le_of_succ_le_succ hb)
      exact ⟨q, by simpa [Nat.succ_sub_succ] using hq⟩

private lemma walk_geodesic_sub_dist {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {x y : V} (q : G.Walk x y) (hq : q.length = G.dist x y) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ q.length) : G.dist (q.getVert a) (q.getVert b) = b - a := by
  obtain ⟨w1, hw1⟩ := walk_sub_le' q (Nat.zero_le a) (hab.trans hb)
  obtain ⟨w2, hw2⟩ := walk_sub_le' q hab hb
  obtain ⟨w3, hw3⟩ := walk_sub_le' q hb le_rfl
  have h1 : G.dist x (q.getVert a) ≤ a := by
    have h1' := (G.dist_le w1).trans (by omega : w1.length ≤ a)
    rwa [Walk.getVert_zero q] at h1'
  have h2 := (G.dist_le w2).trans_eq hw2
  have h3 : G.dist (q.getVert b) y ≤ q.length - b := by
    have h3' := (G.dist_le w3).trans_eq hw3; rwa [Walk.getVert_length q] at h3'
  have htri : G.dist x y ≤ G.dist x (q.getVert a) + G.dist (q.getVert a) (q.getVert b) +
      G.dist (q.getVert b) y :=
    (dist_tri hG _ _ _).trans (add_le_add (dist_tri hG _ _ _) le_rfl)
  omega

private lemma walk_split_first' {V' : Type*} {G' : SimpleGraph V'} (P : V' → Prop)
    {x y : V'} (w : G'.Walk x y) (hx : ¬ P x) (hex : ∃ z ∈ w.support, P z) :
    ∃ (a z : V'), G'.Adj a z ∧ ∃ (w₁ : G'.Walk x a) (w₂ : G'.Walk z y),
      P z ∧ w₁.length + 1 + w₂.length = w.length ∧
      (∀ u ∈ w₁.support, ¬ P u) ∧ (∀ u ∈ w₂.support, u ∈ w.support) := by
  classical
  induction w with
  | nil =>
    obtain ⟨z, hz, hPz⟩ := hex
    simp only [Walk.support_nil, List.mem_singleton] at hz; exact absurd (hz ▸ hPz) hx
  | @cons x b y hxb tail ih =>
    by_cases hb : P b
    · exact ⟨x, b, hxb, .nil, tail, hb, by simp; omega, by simp [hx],
        fun u hu ↦ List.mem_cons_of_mem x hu⟩
    · obtain ⟨z, hz, hPz⟩ := hex
      have hzt : z ∈ tail.support :=
        (List.mem_cons.mp hz).elim (fun he ↦ absurd (he ▸ hPz) hx) id
      obtain ⟨a, z', hadj, w₁, w₂, hPz', hlen, hno, hsub⟩ := ih hb ⟨z, hzt, hPz⟩
      exact ⟨a, z', hadj, Walk.cons hxb w₁, w₂, hPz', by simp; omega,
        fun u hu ↦ (List.mem_cons.mp hu).elim (fun he ↦ he ▸ hx) (hno u),
        fun u hu ↦ List.mem_cons_of_mem x (hsub u hu)⟩

private lemma addgeo_build_alpha {V : Type*} {G : SimpleGraph V} (hG : G.Connected) {C : ℕ}
    (_hC : 2 ≤ C) {I : Set ℤ} (hI_int : IsIntInterval I) (hI_ne : I.Nonempty)
    (v : I → V) (d : ℤ → ℕ) (hd_pos : ∀ i : I, i.1 + 1 ∈ I → 0 < d i.1)
    (hdist_v : ∀ h j : I, h.1 < j.1 →
      G.edist (v h) (v j) < ⊤ ∧
      |(G.dist (v h) (v j) : ℤ) - ∑ i ∈ Finset.Ico h.1 j.1, (d i : ℤ)| ≤ 2 * (C ^ 2 : ℤ)) :
    ∃ (K : Set ℤ) (pos : I → K) (α : K → V)
      (Q : ∀ (i : I) (hi1 : i.1 + 1 ∈ I), G.Walk (v i) (v ⟨i.1 + 1, hi1⟩)),
      IsIntInterval K ∧ (∀ i : I, α (pos i) = v i) ∧
      (∀ m m' : K, |(G.dist (α m) (α m') : ℤ) - ((m'.1 - m.1).natAbs : ℤ)| ≤ 4 * (C ^ 2 : ℤ)) ∧
      (∀ (i : I) (hi1 : i.1 + 1 ∈ I) (z : V), z ∈ (Q i hi1).support →
        (∃ m : K, α m = z) ∨ G.edist z (v ⟨i.1 + 1, hi1⟩) ≤ ((2 * C ^ 2 : ℕ) : ℕ∞)) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hI_ne
  let pos0 : ℤ → ℤ := fun i ↦
    if i₀ ≤ i then ∑ j ∈ Finset.Ico i₀ i, (d j : ℤ) else -∑ j ∈ Finset.Ico i i₀, (d j : ℤ)
  have hIco_add (x y z : ℤ) (hxy : x ≤ y) (hyz : y ≤ z) :
      ∑ j ∈ Finset.Ico x y, (d j : ℤ) + ∑ j ∈ Finset.Ico y z, (d j : ℤ) =
        ∑ j ∈ Finset.Ico x z, (d j : ℤ) := by
    have hd : Disjoint (Finset.Ico x y) (Finset.Ico y z) :=
      Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by simp only [Finset.mem_Ico] at hw1 hw2; omega
    have hu : Finset.Ico x y ∪ Finset.Ico y z = Finset.Ico x z := by
      ext w; simp only [Finset.mem_union, Finset.mem_Ico]; omega
    rw [← Finset.sum_union hd, hu]
  have hpos0_sub : ∀ a b : ℤ, a ≤ b → pos0 b - pos0 a = ∑ j ∈ Finset.Ico a b, (d j : ℤ) := by
    intro a b hab; dsimp only [pos0]; split_ifs with hb ha ha
    · linarith [hIco_add i₀ a b ha hab]
    · linarith [hIco_add a i₀ b (by omega) hb]
    · omega
    · linarith [hIco_add a b i₀ hab (by omega)]
  have hpos0_succ : ∀ i : ℤ, pos0 (i + 1) - pos0 i = (d i : ℤ) := fun i ↦ by
    rw [hpos0_sub i (i + 1) (by omega)]
    have hIco1 : Finset.Ico i (i + 1) = {i} := by ext x; simp [Finset.mem_Ico]; omega
    simp [hIco1]
  have hpos0_strict : StrictMonoOn pos0 I := fun a ha b hb hab ↦ by
    have ha1 : a + 1 ∈ I := hI_int.mem_of_le ha hb (by omega) (by omega)
    have hIco : Finset.Ico a b = insert a (Finset.Ico (a + 1) b) := by
      ext x; simp [Finset.mem_Ico, Finset.mem_insert]; omega
    have hsub := hpos0_sub a b hab.le
    rw [hIco, Finset.sum_insert (by simp)] at hsub
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.Ico (a + 1) b, (d j : ℤ) :=
      Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
    have hda : 0 < d a := hd_pos ⟨a, ha⟩ ha1
    linarith
  have hpos0_dist : ∀ a b : I, a.1 ≤ b.1 →
      |(G.dist (v a) (v b) : ℤ) - (pos0 b.1 - pos0 a.1)| ≤ 2 * (C ^ 2 : ℤ) := fun a b hab ↦ by
    rcases eq_or_lt_of_le hab with heq | hlt
    · obtain rfl : a = b := Subtype.ext heq; simp
    · rw [hpos0_sub a.1 b.1 hab]; exact (hdist_v a b hlt).2
  let K : Set ℤ := {m : ℤ | ∃ i₁ i₂ : I, pos0 i₁.1 ≤ m ∧ m ≤ pos0 i₂.1}
  have hK_int : IsIntInterval K := (isIntInterval_iff K).mpr
    fun _ _ _ ⟨i₁, i₂, h1, h2⟩ ⟨j₁, j₂, h3, h4⟩ hij hjk ↦ ⟨i₁, j₂, h1.trans hij.le, hjk.le.trans h4⟩
  have hidx_ex : ∀ m : K, ∃ r : I, pos0 r.1 ≤ m.1 ∧
      (∀ hi1 : r.1 + 1 ∈ I, m.1 < pos0 (r.1 + 1)) ∧ (¬ r.1 + 1 ∈ I → m.1 = pos0 r.1) := by
    rintro ⟨m, i₁, i₂, h1, h2⟩
    let F := (Finset.Icc i₁.1 i₂.1).filter (fun i ↦ i ∈ I ∧ pos0 i ≤ m)
    have hi₁_mem : i₁.1 ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, (hpos0_strict.le_iff_le i₁.2 i₂.2).mp (h1.trans h2)⟩, i₁.2, h1⟩
    let r := F.max' ⟨i₁.1, hi₁_mem⟩
    have hr_mem : r ∈ Finset.Icc i₁.1 i₂.1 ∧ r ∈ I ∧ pos0 r ≤ m := by
      have hm := Finset.mem_filter.mp (F.max'_mem ⟨i₁.1, hi₁_mem⟩)
      exact ⟨hm.1, hm.2.1, hm.2.2⟩
    have hr_icc := Finset.mem_Icc.mp hr_mem.1
    refine ⟨⟨r, hr_mem.2.1⟩, hr_mem.2.2, fun hr1 ↦ by_contra fun hle ↦ ?_, fun hnot ↦ ?_⟩
    · have hm : pos0 (r + 1) ≤ m := not_lt.mp hle
      have hr1_le : r + 1 ≤ i₂.1 := (hpos0_strict.le_iff_le hr1 i₂.2).mp (hm.trans h2)
      have hmax := Finset.le_max' F (r + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hr1_le⟩, hr1, hm⟩)
      change r + 1 ≤ r at hmax; omega
    · refine le_antisymm ?_ hr_mem.2.2
      by_contra hlt; push Not at hlt
      have hlt_i : r < i₂.1 := (hpos0_strict.lt_iff_lt hr_mem.2.1 i₂.2).mp (hlt.trans_le h2)
      exact hnot (by dsimp; exact hI_int.mem_of_le hr_mem.2.1 i₂.2 (by omega) (by omega))
  let idxOf : K → I := fun m ↦ (hidx_ex m).choose
  have hidx_le : ∀ m : K, pos0 (idxOf m).1 ≤ m.1 := fun m ↦ (hidx_ex m).choose_spec.1
  have hidx_lt : ∀ (m : K) (h1 : (idxOf m).1 + 1 ∈ I), m.1 < pos0 ((idxOf m).1 + 1) :=
    fun m h1 ↦ (hidx_ex m).choose_spec.2.1 h1
  have hidx_eq : ∀ (m : K), ¬ (idxOf m).1 + 1 ∈ I → m.1 = pos0 (idxOf m).1 :=
    fun m hn ↦ (hidx_ex m).choose_spec.2.2 hn
  have hidx_of_pos : ∀ i : I, idxOf ⟨pos0 i.1, i, i, le_rfl, le_rfl⟩ = i := fun i ↦ by
    let m : K := ⟨pos0 i.1, i, i, le_rfl, le_rfl⟩
    let r := idxOf m
    have hri : r.1 ≤ i.1 := (hpos0_strict.le_iff_le r.2 i.2).mp (hidx_le m)
    by_contra hne
    have hlt : r.1 < i.1 := lt_of_le_of_ne hri (fun h ↦ hne (Subtype.ext h))
    have hr1 : r.1 + 1 ∈ I := hI_int.mem_of_le r.2 i.2 (by omega) hlt
    have hlt2 : pos0 i.1 < pos0 (r.1 + 1) := hidx_lt m hr1
    have hle2 : pos0 (r.1 + 1) ≤ pos0 i.1 := (hpos0_strict.le_iff_le hr1 i.2).mpr (by omega)
    omega
  let Q : ∀ (i : I) (hi1 : i.1 + 1 ∈ I), G.Walk (v i) (v ⟨i.1 + 1, hi1⟩) :=
    fun i hi1 ↦ (hG (v i) (v ⟨i.1 + 1, hi1⟩)).exists_walk_length_eq_dist.choose
  have hQ_len : ∀ (i : I) (hi1 : i.1 + 1 ∈ I),
      (Q i hi1).length = G.dist (v i) (v ⟨i.1 + 1, hi1⟩) :=
    fun i hi1 ↦ (hG (v i) (v ⟨i.1 + 1, hi1⟩)).exists_walk_length_eq_dist.choose_spec
  let α : K → V := fun m ↦
    if h1 : (idxOf m).1 + 1 ∈ I then (Q (idxOf m) h1).getVert (m.1 - pos0 (idxOf m).1).toNat
    else v (idxOf m)
  have hα_at (m : K) (r : I) (hr : idxOf m = r) (hr1 : r.1 + 1 ∈ I) :
      α m = (Q r hr1).getVert (m.1 - pos0 r.1).toNat := by
    cases hr; dsimp only [α]; simp only [hr1, ↓reduceDIte]
  have hα_pos : ∀ i : I, α ⟨pos0 i.1, i, i, le_rfl, le_rfl⟩ = v i := fun i ↦ by
    dsimp only [α]; rw [hidx_of_pos i]; split_ifs with h1 <;> simp [Walk.getVert_zero]
  have hQ_dist_bound : ∀ (i : I) (hi1 : i.1 + 1 ∈ I),
      |((Q i hi1).length : ℤ) - (d i.1 : ℤ)| ≤ 2 * (C ^ 2 : ℤ) := fun i hi1 ↦ by
    rw [hQ_len i hi1, ← hpos0_succ i.1]
    exact hpos0_dist i ⟨i.1 + 1, hi1⟩ (by dsimp; omega)
  have hdist_left : ∀ m : K, (G.dist (v (idxOf m)) (α m) : ℤ) ≤ m.1 - pos0 (idxOf m).1 := by
    intro m; have hm_le := hidx_le m
    dsimp only [α]; split_ifs with h1
    · let q := Q (idxOf m) h1; let a := (m.1 - pos0 (idxOf m).1).toNat
      have ha_z : (a : ℤ) = m.1 - pos0 (idxOf m).1 := Int.toNat_of_nonneg (by omega)
      have hk : G.dist (v (idxOf m)) (q.getVert a) ≤ a := by
        rcases le_total a q.length with ha | ha
        · obtain ⟨w, hw⟩ := walk_sub_le' q (Nat.zero_le a) ha
          have h1' := (G.dist_le w).trans (by omega : w.length ≤ a)
          rwa [Walk.getVert_zero q] at h1'
        · rw [Walk.getVert_of_length_le q ha]
          exact (hQ_len (idxOf m) h1).symm.le.trans ha
      change (G.dist _ (q.getVert a) : ℤ) ≤ _
      omega
    · simp only [G.dist_self, Nat.cast_zero]; omega
  have hdist_right : ∀ (m : K) (h1 : (idxOf m).1 + 1 ∈ I),
      (G.dist (α m) (v ⟨(idxOf m).1 + 1, h1⟩) : ℤ) ≤
        pos0 ((idxOf m).1 + 1) - m.1 + 2 * (C ^ 2 : ℤ) := by
    intro m h1; dsimp only [α]; simp only [h1, ↓reduceDIte]
    let q := Q (idxOf m) h1; let a := (m.1 - pos0 (idxOf m).1).toNat
    have hqb := hQ_dist_bound (idxOf m) h1; rw [abs_le] at hqb
    have hds := hpos0_succ (idxOf m).1
    have hm1 := hidx_le m; have hm2 := hidx_lt m h1
    have ha_z : (a : ℤ) = m.1 - pos0 (idxOf m).1 := Int.toNat_of_nonneg (by omega)
    rcases le_or_gt q.length a with hla | hal
    · rw [Walk.getVert_of_length_le q hla, G.dist_self]; omega
    · obtain ⟨w, hw⟩ := walk_sub_le' q hal.le le_rfl
      have hdw : G.dist (q.getVert a) (v ⟨(idxOf m).1 + 1, h1⟩) ≤ q.length - a := by
        have hdw' := (G.dist_le w).trans_eq hw; rwa [Walk.getVert_length q] at hdw'
      have hq_len : q.length = (Q (idxOf m) h1).length := rfl
      change (G.dist (q.getVert a) _ : ℤ) ≤ _
      omega
  have hclaim1 : ∀ m m' : K,
      |(G.dist (α m) (α m') : ℤ) - ((m'.1 - m.1).natAbs : ℤ)| ≤ 4 * (C ^ 2 : ℤ) := by
    suffices hle : ∀ m m' : K, m.1 ≤ m'.1 →
        |(G.dist (α m) (α m') : ℤ) - (m'.1 - m.1)| ≤ 4 * (C ^ 2 : ℤ) by
      intro m m'; rcases le_total m.1 m'.1 with hm | hm
      · rw [show ((m'.1 - m.1).natAbs : ℤ) = m'.1 - m.1 by omega]; exact hle m m' hm
      · rw [G.dist_comm, show ((m'.1 - m.1).natAbs : ℤ) = m.1 - m'.1 by omega]
        exact hle m' m hm
    intro m m' hmm'
    let r := idxOf m; let r' := idxOf m'
    have hrr' : r.1 ≤ r'.1 := by
      by_contra hlt; push Not at hlt
      by_cases h1 : r'.1 + 1 ∈ I
      · have h1m : m'.1 < pos0 (r'.1 + 1) := hidx_lt m' h1
        have h2m : pos0 (r'.1 + 1) ≤ pos0 r.1 := (hpos0_strict.le_iff_le h1 r.2).mpr (by omega)
        have h3m : pos0 r.1 ≤ m.1 := hidx_le m; omega
      · have h2m : pos0 r.1 ≤ pos0 r'.1 := (hidx_le m).trans (hmm'.trans (hidx_eq m' h1).le)
        have := (hpos0_strict.le_iff_le r.2 r'.2).mp h2m; omega
    rcases eq_or_lt_of_le hrr' with hreq | hrlt
    · rcases eq_or_lt_of_le hmm' with hmeq | hmlt
      · obtain rfl : m = m' := Subtype.ext hmeq; simp
      · have heq_r : r' = r := Subtype.ext hreq.symm
        have hr1 : r.1 + 1 ∈ I := by
          by_contra hn
          have hm1 : m.1 = pos0 r.1 := hidx_eq m hn
          have hn' : r'.1 + 1 ∉ I := by rw [heq_r]; exact hn
          have hm2 : m'.1 = pos0 r'.1 := hidx_eq m' hn'
          rw [heq_r] at hm2; omega
        let q := Q r hr1; let a := (m.1 - pos0 r.1).toNat; let b := (m'.1 - pos0 r.1).toNat
        have hm_le : pos0 r.1 ≤ m.1 := hidx_le m
        have hr'1 : (idxOf m').1 + 1 ∈ I := by change r'.1 + 1 ∈ I; rw [heq_r]; exact hr1
        have hm'_lt : m'.1 < pos0 (r.1 + 1) := by
          have := hidx_lt m' hr'1; change m'.1 < pos0 (r'.1 + 1) at this; rwa [heq_r] at this
        have hds := hpos0_succ r.1; have hqb := hQ_dist_bound r hr1; rw [abs_le] at hqb
        have ha_z : (a : ℤ) = m.1 - pos0 r.1 := Int.toNat_of_nonneg (by omega)
        have hb_z : (b : ℤ) = m'.1 - pos0 r.1 := Int.toNat_of_nonneg (by omega)
        have hαm : α m = q.getVert (min a q.length) := by
          rw [hα_at m r rfl hr1]
          rcases le_total a q.length with h | h
          · rw [min_eq_left h]
          · rw [min_eq_right h, Walk.getVert_length]
            exact Walk.getVert_of_length_le q h
        have hαm' : α m' = q.getVert (min b q.length) := by
          rw [hα_at m' r heq_r hr1]
          rcases le_total b q.length with h | h
          · rw [min_eq_left h]
          · rw [min_eq_right h, Walk.getVert_length]
            exact Walk.getVert_of_length_le q h
        have hdist_eq : G.dist (α m) (α m') = min b q.length - min a q.length := by
          rw [hαm, hαm']
          exact walk_geodesic_sub_dist hG q (hQ_len r hr1) (by omega) (min_le_right _ _)
        have hq_len : q.length = (Q r hr1).length := rfl
        rw [hdist_eq]
        rcases le_total a q.length with haq | haq <;> rcases le_total b q.length with hbq | hbq
        · rw [min_eq_left haq, min_eq_left hbq, abs_le]; omega
        · rw [min_eq_left haq, min_eq_right hbq, abs_le]; omega
        · omega
        · rw [min_eq_right haq, min_eq_right hbq, abs_le]; omega
    · have hr1 : r.1 + 1 ∈ I := hI_int.mem_of_le r.2 r'.2 (by omega) hrlt
      let s : I := ⟨r.1 + 1, hr1⟩
      have hsr' : s.1 ≤ r'.1 := by dsimp [s]; omega
      have hs_eq : pos0 s.1 = pos0 (r.1 + 1) := rfl
      have hm_le : pos0 r.1 ≤ m.1 := hidx_le m
      have hm_lt : m.1 < pos0 (r.1 + 1) := hidx_lt m hr1
      have hm'_le : pos0 r'.1 ≤ m'.1 := hidx_le m'
      have hl1 : (G.dist (v r) (α m) : ℤ) ≤ m.1 - pos0 r.1 := hdist_left m
      have hr_d : (G.dist (α m) (v s) : ℤ) ≤ pos0 (r.1 + 1) - m.1 + 2 * (C ^ 2 : ℤ) :=
        hdist_right m hr1
      have hsr'_d := hpos0_dist s r' hsr'; rw [hs_eq, abs_le] at hsr'_d
      have hup : (G.dist (α m) (α m') : ℤ) ≤ m'.1 - m.1 + 4 * (C ^ 2 : ℤ) := by
        have htri : G.dist (α m) (α m') ≤
            G.dist (α m) (v s) + G.dist (v s) (v r') + G.dist (v r') (α m') :=
          (dist_tri hG _ (v r') _).trans (add_le_add (dist_tri hG _ (v s) _) le_rfl)
        have hl2 : (G.dist (v r') (α m') : ℤ) ≤ m'.1 - pos0 r'.1 := hdist_left m'
        omega
      have hlow : m'.1 - m.1 - 4 * (C ^ 2 : ℤ) ≤ (G.dist (α m) (α m') : ℤ) := by
        by_cases hr'1 : r'.1 + 1 ∈ I
        · let s' : I := ⟨r'.1 + 1, hr'1⟩
          have hs'_eq : pos0 s'.1 = pos0 (r'.1 + 1) := rfl
          have hm'_lt : m'.1 < pos0 (r'.1 + 1) := hidx_lt m' hr'1
          have hrs'_d := hpos0_dist r s' (by dsimp [s']; omega); rw [hs'_eq, abs_le] at hrs'_d
          have hr2 : (G.dist (α m') (v s') : ℤ) ≤
              pos0 (r'.1 + 1) - m'.1 + 2 * (C ^ 2 : ℤ) := hdist_right m' hr'1
          have htri : G.dist (v r) (v s') ≤
              G.dist (v r) (α m) + G.dist (α m) (α m') + G.dist (α m') (v s') :=
            (dist_tri hG _ (α m') _).trans (add_le_add (dist_tri hG _ (α m) _) le_rfl)
          omega
        · have hm'_eq : m'.1 = pos0 r'.1 := hidx_eq m' hr'1
          have hαm' : α m' = v r' := by
            dsimp only [α, r']
            split_ifs with h
            · exact absurd h hr'1
            · rfl
          have hrr'_d := hpos0_dist r r' hrlt.le; rw [abs_le] at hrr'_d
          have htri : G.dist (v r) (α m') ≤ G.dist (v r) (α m) + G.dist (α m) (α m') :=
            dist_tri hG _ _ _
          rw [hαm'] at htri ⊢; omega
      rw [abs_le]; constructor <;> omega
  refine ⟨K, fun i ↦ ⟨pos0 i.1, i, i, le_rfl, le_rfl⟩, α, Q, hK_int, hα_pos, hclaim1, ?_⟩
  intro i hi1 z hz
  obtain ⟨k, hkz, hklen⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  by_cases hkd : k < d i.1
  · let m : ℤ := pos0 i.1 + k
    have hm1 : pos0 i.1 ≤ m := by omega
    have hm2 : m < pos0 (i.1 + 1) := by have := hpos0_succ i.1; omega
    have hmK : m ∈ K := ⟨i, ⟨i.1 + 1, hi1⟩, hm1, hm2.le⟩
    have hr_eq : idxOf ⟨m, hmK⟩ = i := by
      let r := idxOf ⟨m, hmK⟩
      have hri : r.1 ≤ i.1 := by
        by_contra hlt; push Not at hlt
        let i1 : I := ⟨i.1 + 1, hi1⟩
        have hle1 : pos0 i1.1 ≤ pos0 r.1 :=
          (hpos0_strict.le_iff_le i1.2 r.2).mpr (by dsimp [i1]; omega)
        have hle2 : pos0 r.1 ≤ m := hidx_le ⟨m, hmK⟩; dsimp [i1] at hle1; omega
      have hir : i.1 ≤ r.1 := by
        by_contra hlt; push Not at hlt
        have hr1 : r.1 + 1 ∈ I := hI_int.mem_of_le r.2 i.2 (by omega) hlt
        let r1 : I := ⟨r.1 + 1, hr1⟩
        have hle1 : pos0 r1.1 ≤ pos0 i.1 :=
          (hpos0_strict.le_iff_le r1.2 i.2).mpr (by dsimp [r1]; omega)
        have hlt2 : m < pos0 (r.1 + 1) := hidx_lt ⟨m, hmK⟩ hr1; dsimp [r1] at hle1; omega
      exact Subtype.ext (le_antisymm hri hir)
    refine Or.inl ⟨⟨m, hmK⟩, ?_⟩
    rw [hα_at ⟨m, hmK⟩ i hr_eq hi1]; simpa [m] using hkz
  · refine Or.inr ?_
    obtain ⟨w, hw⟩ := walk_sub_le' (Q i hi1) hklen le_rfl
    have hdw : G.dist z (v ⟨i.1 + 1, hi1⟩) ≤ (Q i hi1).length - k := by
      have h1 : G.dist ((Q i hi1).getVert k) ((Q i hi1).getVert (Q i hi1).length) ≤
          (Q i hi1).length - k := (G.dist_le w).trans_eq hw
      rwa [hkz, Walk.getVert_length] at h1
    have hqb := hQ_dist_bound i hi1; rw [abs_le] at hqb
    have hC2 : ((C ^ 2 : ℕ) : ℤ) = (C : ℤ) ^ 2 := by push_cast; rfl
    rw [← (hG z (v ⟨i.1 + 1, hi1⟩)).coe_dist_eq_edist]
    exact Nat.cast_le.mpr (by omega)

private abbrev AddGeoVert (V : Type v) (K : Set ℤ) (C : ℕ) : Type v :=
  V ⊕ ↥K ⊕ (↥K × Fin (2 * C ^ 2))

private def addGeoGraph {V : Type v} (G : SimpleGraph V) (K : Set ℤ) (C : ℕ)
    (_hC : 2 ≤ C) (α : K → V) : SimpleGraph (AddGeoVert V K C) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inr (Sum.inl p), Sum.inr (Sum.inl q) => (p.1 - q.1).natAbs = 1
    | Sum.inr (Sum.inl p), Sum.inr (Sum.inr (q, r)) => p = q ∧ r.1 = 0
    | Sum.inr (Sum.inr (q, r)), Sum.inr (Sum.inl p) => p = q ∧ r.1 = 0
    | Sum.inr (Sum.inr (p, r₁)), Sum.inr (Sum.inr (q, r₂)) =>
      p = q ∧ (r₁.1 + 1 = r₂.1 ∨ r₂.1 + 1 = r₁.1)
    | Sum.inr (Sum.inr (p, r)), Sum.inl v => v = α p ∧ r.1 + 1 = 2 * C ^ 2
    | Sum.inl v, Sum.inr (Sum.inr (p, r)) => v = α p ∧ r.1 + 1 = 2 * C ^ 2
    | _, _ => False
  symm := ⟨fun x y h ↦ by
    rcases x with u | p | ⟨p, r₁⟩ <;> rcases y with v | q | ⟨q, r₂⟩
    all_goals dsimp at h ⊢
    all_goals first | exact h.symm | exact h | omega | exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases x with u | p | ⟨p, r⟩ <;> dsimp at h
    · exact G.loopless.irrefl u h
    · omega
    · omega⟩

private def addGeoDepth {V : Type v} {K : Set ℤ} {C : ℕ} : AddGeoVert V K C → ℕ
  | Sum.inl _ => 2 * C ^ 2 + 1
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr (_, r)) => r.1 + 1

private def addGeoPsi {V : Type v} {K : Set ℤ} {C : ℕ} (α : K → V) : AddGeoVert V K C → V
  | Sum.inl v => v
  | Sum.inr (Sum.inl p) => α p
  | Sum.inr (Sum.inr (p, _)) => α p

private def addGeoIsP {V : Type v} {K : Set ℤ} {C : ℕ} : AddGeoVert V K C → Prop
  | Sum.inr (Sum.inl _) => True
  | _ => False

private def addGeoIsInl {V : Type v} {K : Set ℤ} {C : ℕ} : AddGeoVert V K C → Prop
  | Sum.inl _ => True
  | _ => False

private def addGeoPCoord {V : Type v} {K : Set ℤ} {C : ℕ} : AddGeoVert V K C → ℤ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl p) => p.1
  | Sum.inr (Sum.inr (p, _)) => p.1

private lemma addGeo_walk_noP_potential {V : Type v} {G : SimpleGraph V} (hG : G.Connected)
    {K : Set ℤ} {C : ℕ} (hC : 2 ≤ C) (α : K → V)
    {x y : AddGeoVert V K C} (w : (addGeoGraph G K C hC α).Walk x y)
    (hnoP : ∀ u ∈ w.support, ¬ addGeoIsP u) :
    G.dist (addGeoPsi α x) (addGeoPsi α y) + addGeoDepth x ≤ w.length + addGeoDepth y := by
  induction w with
  | nil => simp
  | @cons a b c hab tail ih =>
    have hna : ¬ addGeoIsP a := hnoP a List.mem_cons_self
    have hnb : ¬ addGeoIsP b := hnoP b (List.mem_cons_of_mem a (Walk.start_mem_support tail))
    have hstep : G.dist (addGeoPsi α a) (addGeoPsi α b) + addGeoDepth a ≤ 1 + addGeoDepth b := by
      rcases a with u | p | ⟨p, r₁⟩ <;> rcases b with v | q | ⟨q, r₂⟩
      · change G.Adj u v at hab
        have hd1 : G.dist u v ≤ 1 := G.dist_le (Walk.cons hab .nil)
        simp [addGeoPsi, addGeoDepth]; omega
      · exact absurd trivial hnb
      · rcases hab with ⟨rfl, _⟩; simp [addGeoPsi, addGeoDepth]; omega
      · exact absurd trivial hna
      · exact absurd trivial hna
      · exact absurd trivial hna
      · rcases hab with ⟨rfl, _⟩; simp [addGeoPsi, addGeoDepth]; omega
      · exact absurd trivial hnb
      · rcases hab with ⟨rfl, _⟩; simp [addGeoPsi, addGeoDepth]; omega
    have htail := ih fun u hu ↦ hnoP u (List.mem_cons_of_mem a hu)
    have htri := dist_tri hG (addGeoPsi α a) (addGeoPsi α b) (addGeoPsi α c)
    simp only [Walk.length_cons]; omega

private lemma addGeo_walk_noInl_pCoord {V : Type v} {G : SimpleGraph V}
    {K : Set ℤ} {C : ℕ} (hC : 2 ≤ C) (α : K → V)
    {x y : AddGeoVert V K C} (w : (addGeoGraph G K C hC α).Walk x y)
    (hnoInl : ∀ u ∈ w.support, ¬ addGeoIsInl u) :
    (addGeoPCoord y - addGeoPCoord x).natAbs ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c hab tail ih =>
    have hna : ¬ addGeoIsInl a := hnoInl a List.mem_cons_self
    have hnb : ¬ addGeoIsInl b := hnoInl b (List.mem_cons_of_mem a (Walk.start_mem_support tail))
    have hstep : (addGeoPCoord b - addGeoPCoord a).natAbs ≤ 1 := by
      rcases a with u | p | ⟨p, r₁⟩ <;> rcases b with v | q | ⟨q, r₂⟩
      · exact absurd trivial hna
      · exact absurd trivial hna
      · exact absurd trivial hna
      · exact absurd trivial hnb
      · dsimp [addGeoGraph] at hab; simp [addGeoPCoord]; omega
      · rcases hab with ⟨rfl, _⟩; simp [addGeoPCoord]
      · exact absurd trivial hnb
      · rcases hab with ⟨rfl, _⟩; simp [addGeoPCoord]
      · rcases hab with ⟨rfl, _⟩; simp [addGeoPCoord]
    have htail := ih fun u hu ↦ hnoInl u (List.mem_cons_of_mem a hu)
    have htri : (addGeoPCoord c - addGeoPCoord a).natAbs ≤
        (addGeoPCoord b - addGeoPCoord a).natAbs + (addGeoPCoord c - addGeoPCoord b).natAbs := by
      rw [show addGeoPCoord c - addGeoPCoord a =
        (addGeoPCoord b - addGeoPCoord a) + (addGeoPCoord c - addGeoPCoord b) by ring]
      exact Int.natAbs_add_le _ _
    simp only [Walk.length_cons]; omega

private lemma addGeo_walk_inl_to_R {V : Type v} {G : SimpleGraph V} {K : Set ℤ} {C : ℕ}
    (hC : 2 ≤ C) (α : K → V) (p : K) :
    ∀ (m k : ℕ) (hk : k < 2 * C ^ 2), k + m + 1 = 2 * C ^ 2 →
      ∃ w : (addGeoGraph G K C hC α).Walk (.inl (α p)) (.inr (.inr (p, ⟨k, hk⟩))),
        w.length = m + 1 := by
  intro m; induction m with
  | zero =>
    intro k hk hs
    exact ⟨Walk.cons (by dsimp [addGeoGraph]; exact ⟨rfl, hs⟩) .nil, rfl⟩
  | succ m ih =>
    intro k hk hs; obtain ⟨w, hw⟩ := ih (k + 1) (by omega) (by omega)
    have hadj : (addGeoGraph G K C hC α).Adj (.inr (.inr (p, ⟨k + 1, by omega⟩)))
        (.inr (.inr (p, ⟨k, hk⟩))) := by dsimp [addGeoGraph]; exact ⟨rfl, Or.inr rfl⟩
    exact ⟨w.append (Walk.cons hadj .nil),
      by rw [Walk.length_append, Walk.length_cons, Walk.length_nil, hw]⟩

private lemma addGeo_walk_to_P {V : Type v} {G : SimpleGraph V} {K : Set ℤ} {C : ℕ}
    (hC : 2 ≤ C) (α : K → V) (p : K) :
    ∃ w : (addGeoGraph G K C hC α).Walk (.inl (α p)) (.inr (.inl p)),
      w.length = 2 * C ^ 2 + 1 := by
  have hM : 1 ≤ 2 * C ^ 2 := by nlinarith
  obtain ⟨w1, hw1⟩ := addGeo_walk_inl_to_R hC α p (2 * C ^ 2 - 1) 0 hM (by omega)
  have hadj : (addGeoGraph G K C hC α).Adj (.inr (.inr (p, ⟨0, hM⟩))) (.inr (.inl p)) := by
    dsimp [addGeoGraph]; exact ⟨rfl, rfl⟩
  exact ⟨w1.append (Walk.cons hadj .nil),
    by rw [Walk.length_append, Walk.length_cons, Walk.length_nil, hw1]; omega⟩

private lemma addGeo_walk_to_R {V : Type v} {G : SimpleGraph V} {K : Set ℤ} {C : ℕ}
    (hC : 2 ≤ C) (α : K → V) (p : K) (r : Fin (2 * C ^ 2)) :
    ∃ w : (addGeoGraph G K C hC α).Walk (.inl (α p)) (.inr (.inr (p, r))),
      w.length ≤ 2 * C ^ 2 := by
  obtain ⟨w, hw⟩ := addGeo_walk_inl_to_R hC α p (2 * C ^ 2 - 1 - r.1) r.1 r.2 (by omega)
  exact ⟨w.copy rfl (by simp), by rw [Walk.length_copy, hw]; omega⟩

private lemma addGeo_walk_between_P {V : Type v} {G : SimpleGraph V} {K : Set ℤ}
    (hK : IsIntInterval K) {C : ℕ} (hC : 2 ≤ C) (α : K → V) (p q : K) :
    ∃ w : (addGeoGraph G K C hC α).Walk (.inr (.inl p)) (.inr (.inl q)),
      w.length = (q.1 - p.1).natAbs := by
  have hup : ∀ (n : ℕ) (a b : K), (n : ℤ) = b.1 - a.1 →
      ∃ w : (addGeoGraph G K C hC α).Walk (.inr (.inl a)) (.inr (.inl b)), w.length = n := by
    intro n; induction n with
    | zero => intro a b hab; obtain rfl : a = b := Subtype.ext (by omega); exact ⟨.nil, rfl⟩
    | succ n ih =>
      intro a b hab
      have ha1 : a.1 + 1 ∈ K := hK.mem_of_le a.2 b.2 (by omega) (by omega)
      obtain ⟨w, hw⟩ := ih ⟨a.1 + 1, ha1⟩ b (by simp; omega)
      have hadj : (addGeoGraph G K C hC α).Adj (.inr (.inl a)) (.inr (.inl ⟨a.1 + 1, ha1⟩)) := by
        dsimp [addGeoGraph]; omega
      exact ⟨Walk.cons hadj w, by rw [Walk.length_cons, hw]⟩
  rcases le_total p.1 q.1 with hpq | hqp
  · obtain ⟨w, hw⟩ := hup (q.1 - p.1).toNat p q (Int.toNat_of_nonneg (by omega))
    exact ⟨w, by omega⟩
  · obtain ⟨w, hw⟩ := hup (p.1 - q.1).toNat q p (Int.toNat_of_nonneg (by omega))
    exact ⟨w.reverse, by rw [Walk.length_reverse, hw]; omega⟩

private lemma addGeo_dist_inl_le {V : Type v} {G : SimpleGraph V} (hG : G.Connected)
    {K : Set ℤ} {C : ℕ} (hC : 2 ≤ C) (α : K → V)
    (hclaim1 : ∀ m m' : K,
      |(G.dist (α m) (α m') : ℤ) - ((m'.1 - m.1).natAbs : ℤ)| ≤ 4 * (C ^ 2 : ℤ)) :
    ∀ (n : ℕ) (u v : V) (w : (addGeoGraph G K C hC α).Walk (.inl u) (.inl v)),
      w.length ≤ n → G.dist u v ≤ w.length := by
  classical
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u v w hwn
    let G' := addGeoGraph G K C hC α
    by_cases hP : ∃ z ∈ w.support, addGeoIsP z
    · obtain ⟨a₁, z₁, hadj₁, w₁, wR, hz₁, hlen1, hnoP₁, _⟩ :=
        walk_split_first' addGeoIsP w (by simp [addGeoIsP]) hP
      have hz₁_in : z₁ ∈ wR.reverse.support := by simp [Walk.support_reverse]
      obtain ⟨a₂, z₂, hadj₂, w₃', wM', hz₂, hlen2, hnoP₃, _⟩ :=
        walk_split_first' addGeoIsP wR.reverse (by simp [addGeoIsP]) ⟨z₁, hz₁_in, hz₁⟩
      have hna₁ : ¬ addGeoIsP a₁ := hnoP₁ a₁ (Walk.end_mem_support w₁)
      have hna₂ : ¬ addGeoIsP a₂ := hnoP₃ a₂ (Walk.end_mem_support w₃')
      obtain ⟨p₁, rfl⟩ : ∃ p₁, z₁ = .inr (.inl p₁) := by
        rcases z₁ with _ | p₁ | ⟨_, _⟩
        · exact absurd hz₁ (by simp [addGeoIsP])
        · exact ⟨p₁, rfl⟩
        · exact absurd hz₁ (by simp [addGeoIsP])
      obtain ⟨p₂, rfl⟩ : ∃ p₂, z₂ = .inr (.inl p₂) := by
        rcases z₂ with _ | p₂ | ⟨_, _⟩
        · exact absurd hz₂ (by simp [addGeoIsP])
        · exact ⟨p₂, rfl⟩
        · exact absurd hz₂ (by simp [addGeoIsP])
      obtain ⟨r₁, rfl⟩ : ∃ r₁, a₁ = .inr (.inr (p₁, r₁)) := by
        rcases a₁ with _ | _ | ⟨p₁', r₁⟩
        · exact False.elim hadj₁
        · exact absurd trivial hna₁
        · rcases hadj₁ with ⟨rfl, _⟩; exact ⟨r₁, rfl⟩
      obtain ⟨r₂, rfl⟩ : ∃ r₂, a₂ = .inr (.inr (p₂, r₂)) := by
        rcases a₂ with _ | _ | ⟨p₂', r₂⟩
        · exact False.elim hadj₂
        · exact absurd trivial hna₂
        · rcases hadj₂ with ⟨rfl, _⟩; exact ⟨r₂, rfl⟩
      have hr₁ : r₁.1 = 0 := hadj₁.2
      have hr₂ : r₂.1 = 0 := hadj₂.2
      let wM : G'.Walk (.inr (.inl p₁)) (.inr (.inl p₂)) := wM'.reverse
      by_cases hInl : ∃ z ∈ wM.support, addGeoIsInl z
      · obtain ⟨z, hzM, hzInl⟩ := hInl
        obtain ⟨w₀, rfl⟩ : ∃ w₀, z = .inl w₀ := by
          rcases z with w₀ | _ | ⟨_, _⟩
          · exact ⟨w₀, rfl⟩
          · exact absurd hzInl (by simp [addGeoIsInl])
          · exact absurd hzInl (by simp [addGeoIsInl])
        let wL := w₁.append (Walk.cons (by simp [G', addGeoGraph, hr₁] :
          G'.Adj (.inr (.inr (p₁, r₁))) (.inr (.inl p₁))) (wM.takeUntil (.inl w₀) hzM))
        let wE := (wM.dropUntil (.inl w₀) hzM).append
          (Walk.cons (by simp [G', addGeoGraph, hr₂] :
            G'.Adj (.inr (.inl p₂)) (.inr (.inr (p₂, r₂)))) w₃'.reverse)
        have hMlen : (wM.takeUntil (.inl w₀) hzM).length +
            (wM.dropUntil (.inl w₀) hzM).length = wM'.length := by
          rw [← Walk.length_append, Walk.take_spec]; simp [wM]
        have hLlen : wL.length = w₁.length + 1 + (wM.takeUntil (.inl w₀) hzM).length := by
          dsimp [wL]; rw [Walk.length_append, Walk.length_cons]; omega
        have hElen : wE.length = (wM.dropUntil (.inl w₀) hzM).length + 1 + w₃'.length := by
          dsimp [wE]; rw [Walk.length_append, Walk.length_cons, Walk.length_reverse]; omega
        have hwR_rev : wR.reverse.length = wR.length := Walk.length_reverse wR
        have hwL_lt : wL.length < n := by omega
        have hwE_lt : wE.length < n := by omega
        have hd1 := ih wL.length hwL_lt u w₀ wL le_rfl
        have hd2 := ih wE.length hwE_lt w₀ v wE le_rfl
        have htri := dist_tri hG u w₀ v
        omega
      · push Not at hInl
        have hp1 := addGeo_walk_noP_potential hG hC α w₁ hnoP₁
        have hp3 := addGeo_walk_noP_potential hG hC α w₃' hnoP₃
        have hm := addGeo_walk_noInl_pCoord hC α wM hInl
        have hc1 := hclaim1 p₁ p₂; rw [abs_le] at hc1
        simp only [addGeoPsi, addGeoDepth, addGeoPCoord, hr₁, hr₂] at hp1 hp3 hm
        have htri : G.dist u v ≤ G.dist u (α p₁) + G.dist (α p₁) (α p₂) + G.dist (α p₂) v :=
          (dist_tri hG _ (α p₂) _).trans (add_le_add (dist_tri hG _ (α p₁) _) le_rfl)
        rw [G.dist_comm (u := v) (v := α p₂)] at hp3
        have hMw : wM.length = wM'.length := Walk.length_reverse _
        have hwR_rev : wR.reverse.length = wR.length := Walk.length_reverse wR
        have hC2 : ((C ^ 2 : ℕ) : ℤ) = (C : ℤ) ^ 2 := by push_cast; rfl
        omega
    · push Not at hP
      have hpot := addGeo_walk_noP_potential hG hC α w hP
      simpa [addGeoPsi, addGeoDepth] using hpot

private lemma addGeo_walk_P_to_inl {V : Type v} {G : SimpleGraph V} (hG : G.Connected)
    {K : Set ℤ} {C : ℕ} (hC : 2 ≤ C) (α : K → V) {p : K} {a : AddGeoVert V K C} {u : V}
    (w : (addGeoGraph G K C hC α).Walk (.inr (.inl p)) a)
    (hadj : (addGeoGraph G K C hC α).Adj a (.inl u))
    (hnoInl : ∀ z ∈ w.support, ¬ addGeoIsInl z) :
    ∃ k : K, G.dist u (α k) + 2 * C ^ 2 + (p.1 - k.1).natAbs ≤ w.length := by
  classical
  have hP_ex : ∃ z ∈ w.reverse.support, addGeoIsP z :=
    ⟨.inr (.inl p), by simp [Walk.support_reverse], trivial⟩
  have hna : ¬ addGeoIsP a := by
    have ha_inl := hnoInl a (Walk.end_mem_support w)
    rcases a with _ | _ | _
    · exact absurd trivial ha_inl
    · exact False.elim hadj
    · simp [addGeoIsP]
  obtain ⟨b, q', hbq, w_a, w_b, hq', hlen, hnoP, hsub⟩ :=
    walk_split_first' addGeoIsP w.reverse hna hP_ex
  obtain ⟨k, rfl⟩ : ∃ k, q' = .inr (.inl k) := by
    rcases q' with _ | k | ⟨_, _⟩
    · exact absurd hq' (by simp [addGeoIsP])
    · exact ⟨k, rfl⟩
    · exact absurd hq' (by simp [addGeoIsP])
  have hnb : ¬ addGeoIsP b := hnoP b (Walk.end_mem_support w_a)
  obtain ⟨r', rfl⟩ : ∃ r', b = .inr (.inr (k, r')) := by
    rcases b with _ | _ | ⟨k', r'⟩
    · simp [addGeoGraph] at hbq
    · exact absurd trivial hnb
    · rcases hbq with ⟨rfl, _⟩; exact ⟨r', rfl⟩
  have hr' : r'.1 = 0 := hbq.2
  have hnoP_left : ∀ z ∈ (Walk.cons hadj.symm w_a).support, ¬ addGeoIsP z := fun z hz ↦
    (List.mem_cons.mp hz).elim (fun h ↦ by subst h; simp [addGeoIsP]) (hnoP z)
  have hpot := addGeo_walk_noP_potential hG hC α (Walk.cons hadj.symm w_a) hnoP_left
  simp only [addGeoPsi, addGeoDepth, hr', Walk.length_cons] at hpot
  have hpc := addGeo_walk_noInl_pCoord hC α w_b fun z hz ↦
    hnoInl z (by simpa [Walk.support_reverse] using hsub z hz)
  simp only [addGeoPCoord] at hpc
  have hwr : w.reverse.length = w.length := Walk.length_reverse w
  exact ⟨k, by omega⟩

/-- Theorem `6.6` (`\label{addgeo}`, `as2.tex:1394-1494`). -/
theorem addgeo {V : Type v} {W : Type u} {T : Type*} [LinearOrder T] [Nonempty T]
    {G : SimpleGraph V} {H : SimpleGraph W} {B : T → Set W} {C k : ℕ} {φ : V → W}
    (hH : H.Connected) (hB_nn : H.IsNowhereNullLineDecomposition T B)
    (hB_w : H.IsLineDecompositionOfWidthLe T B k) (hC : 2 ≤ C)
    (hφ : G.IsNatGraphQuasiIsometry H (C - 1) C φ) (hφ_surj : Function.Surjective φ) :
    ∃ (V' : Type v) (G' : SimpleGraph V') (ι : V → V') (ψ : V' → V)
      (I : Set ℤ) (P : IndexedPath G' I),
      Function.Injective ι ∧ (∀ v : V, ψ (ι v) = v) ∧
      (∀ u v : V, G'.edist (ι u) (ι v) = G.edist u v) ∧
      IsIndexedGeodesic P ∧
      G.IsNatGraphQuasiIsometry G' 1 (2 * C ^ 2 + 1) ι ∧
      G'.IsNatGraphQuasiIsometry G 1 (4 * C ^ 2 + 2) ψ ∧
      (∀ t : T, G'.vertexSetEdist (Set.range P.vert) (ι '' (φ ⁻¹' B t)) ≤
        ((6 * C ^ 2 : ℕ) : ℕ∞)) := by
  classical
  have hG : G.Connected := hφ.connected_iff.mpr hH
  obtain ⟨I, v, d, hI_int, hI_ne, hd_pos, hspan_R, _, hdist_v⟩ :=
    tidyneargeo hH hB_nn hB_w (by omega) hφ hφ_surj
  obtain ⟨K, pos, α, Q, hK_int, hα_pos, hclaim1, hQ_sup⟩ :=
    addgeo_build_alpha hG hC hI_int hI_ne v d hd_pos hdist_v
  let V' : Type v := AddGeoVert V K C
  let G' : SimpleGraph V' := addGeoGraph G K C hC α
  let ι : V → V' := Sum.inl
  let ψ : V' → V := addGeoPsi α
  let P : IndexedPath G' K :=
    { vert := fun p ↦ .inr (.inl p)
      injective := fun p q h ↦ Sum.inl.inj (Sum.inr.inj h)
      adj_succ := fun i hi hi1 ↦ by dsimp [G', addGeoGraph]; omega }
  have hed_inl : ∀ u v : V, G'.edist (ι u) (ι v) = G.edist u v := fun u v ↦ by
    refine le_antisymm ?_ ?_
    · obtain ⟨w, hw⟩ := (hG u v).exists_walk_length_eq_dist
      refine (G'.edist_le (w.map ⟨ι, fun h ↦ h⟩)).trans ?_
      rw [Walk.length_map, hw, (hG u v).coe_dist_eq_edist]
    · rw [← (hG u v).coe_dist_eq_edist]
      exact le_iInf fun w ↦
        Nat.cast_le.mpr (addGeo_dist_inl_le hG hC α hclaim1 w.length u v w le_rfl)
  have hP_geo : IsIndexedGeodesic P := by
    refine isIndexedGeodesic_iff.mpr ⟨hK_int, fun p₁ p₂ ↦ le_antisymm ?_ ?_⟩
    · obtain ⟨w, hw⟩ := addGeo_walk_between_P hK_int hC α p₁ p₂
      exact (G'.edist_le w).trans_eq (by rw [hw])
    · refine le_iInf fun w ↦ Nat.cast_le.mpr ?_
      by_cases hInl : ∃ z ∈ w.support, addGeoIsInl z
      · obtain ⟨a₁, z₁, hadj₁, w₁, wR, hz₁, hlen1, hnoInl₁, _⟩ :=
          walk_split_first' addGeoIsInl w (by simp [addGeoIsInl]) hInl
        have hz₁_in : z₁ ∈ wR.reverse.support := by simp [Walk.support_reverse]
        obtain ⟨a₂, z₂, hadj₂, w₃', wM', hz₂, hlen2, hnoInl₃, _⟩ :=
          walk_split_first' addGeoIsInl wR.reverse (by simp [addGeoIsInl]) ⟨z₁, hz₁_in, hz₁⟩
        obtain ⟨u₁, rfl⟩ : ∃ u₁, z₁ = .inl u₁ := by
          rcases z₁ with u₁ | _ | ⟨_, _⟩
          · exact ⟨u₁, rfl⟩
          · exact absurd hz₁ (by simp [addGeoIsInl])
          · exact absurd hz₁ (by simp [addGeoIsInl])
        obtain ⟨u₂, rfl⟩ : ∃ u₂, z₂ = .inl u₂ := by
          rcases z₂ with u₂ | _ | ⟨_, _⟩
          · exact ⟨u₂, rfl⟩
          · exact absurd hz₂ (by simp [addGeoIsInl])
          · exact absurd hz₂ (by simp [addGeoIsInl])
        obtain ⟨k₁, hk₁⟩ := addGeo_walk_P_to_inl hG hC α w₁ hadj₁ hnoInl₁
        obtain ⟨k₂, hk₂⟩ := addGeo_walk_P_to_inl hG hC α w₃' hadj₂ hnoInl₃
        have hmid : G.dist u₁ u₂ ≤ wM'.length :=
          (addGeo_dist_inl_le hG hC α hclaim1 wM'.length u₁ u₂ wM'.reverse
            (by rw [Walk.length_reverse])).trans_eq (Walk.length_reverse wM')
        have htri : G.dist (α k₁) (α k₂) ≤
            G.dist (α k₁) u₁ + G.dist u₁ u₂ + G.dist u₂ (α k₂) :=
          (dist_tri hG _ u₂ _).trans (add_le_add (dist_tri hG _ u₁ _) le_rfl)
        rw [G.dist_comm (u := α k₁) (v := u₁)] at htri
        have hc1 := hclaim1 k₁ k₂; rw [abs_le] at hc1
        have hwR_rev : wR.reverse.length = wR.length := Walk.length_reverse wR
        have hC2 : ((C ^ 2 : ℕ) : ℤ) = (C : ℤ) ^ 2 := by push_cast; rfl
        omega
      · push Not at hInl
        simpa [addGeoPCoord] using addGeo_walk_noInl_pCoord hC α w hInl
  have hψ_close : ∀ y : V', G'.edist (ι (ψ y)) y ≤ ((2 * C ^ 2 + 1 : ℕ) : ℕ∞) := by
    rintro (v' | p | ⟨p, r⟩)
    · simp [ψ, ι, addGeoPsi]
    · obtain ⟨w, hw⟩ := addGeo_walk_to_P hC α p
      exact (G'.edist_le w).trans_eq (by rw [hw])
    · obtain ⟨w, hw⟩ := addGeo_walk_to_R hC α p r
      exact (G'.edist_le w).trans (Nat.cast_le.mpr (by omega))
  have hι_qi : G.IsNatGraphQuasiIsometry G' 1 (2 * C ^ 2 + 1) ι :=
    isNatGraphQuasiIsometry_iff.mpr
      ⟨fun u' v' _ ↦ by rw [hed_inl, Nat.cast_one, one_mul]; exact le_self_add,
       fun u' v' _ ↦ by rw [hed_inl, Nat.cast_one, one_mul]; exact le_self_add,
       fun y ↦ ⟨ψ y, hψ_close y⟩⟩
  have hψ_qi : G'.IsNatGraphQuasiIsometry G 1 (4 * C ^ 2 + 2) ψ :=
    isNatGraphQuasiIsometry_iff.mpr
      ⟨fun x y _ ↦ by
         rw [← hed_inl, Nat.cast_one, one_mul]
         have h1 : G'.edist (ι (ψ x)) (ι (ψ y)) ≤
             G'.edist (ι (ψ x)) x + G'.edist x y + G'.edist y (ι (ψ y)) :=
           G'.edist_triangle.trans (add_le_add G'.edist_triangle le_rfl)
         rw [G'.edist_comm (u := y) (v := ι (ψ y))] at h1
         refine h1.trans ((add_le_add (add_le_add (hψ_close x) le_rfl) (hψ_close y)).trans_eq ?_)
         rw [add_right_comm, ← Nat.cast_add, add_comm _ (G'.edist x y),
           show 2 * C ^ 2 + 1 + (2 * C ^ 2 + 1) = 4 * C ^ 2 + 2 by omega],
       fun x y _ ↦ by
         rw [Nat.cast_one, one_mul, ← hed_inl]
         have h1 : G'.edist x y ≤
             G'.edist x (ι (ψ x)) + G'.edist (ι (ψ x)) (ι (ψ y)) + G'.edist (ι (ψ y)) y :=
           G'.edist_triangle.trans (add_le_add G'.edist_triangle le_rfl)
         rw [G'.edist_comm (u := x) (v := ι (ψ x))] at h1
         refine h1.trans ((add_le_add (add_le_add (hψ_close x) le_rfl) (hψ_close y)).trans_eq ?_)
         rw [add_right_comm, ← Nat.cast_add, add_comm _ (G'.edist (ι (ψ x)) (ι (ψ y))),
           show 2 * C ^ 2 + 1 + (2 * C ^ 2 + 1) = 4 * C ^ 2 + 2 by omega],
       fun y ↦ ⟨ι y, by simp [ψ, ι, addGeoPsi]⟩⟩
  have hP_α : ∀ m : K, G'.edist (P.vert m) (ι (α m)) ≤ ((2 * C ^ 2 + 1 : ℕ) : ℕ∞) := fun m ↦ by
    rw [edist_comm]; obtain ⟨w, hw⟩ := addGeo_walk_to_P hC α m
    exact (G'.edist_le w).trans_eq (by rw [hw])
  have hP_near_v : ∀ (i : I) (z : V) (d₀ : ℕ), G.edist z (v i) ≤ (d₀ : ℕ∞) →
      G'.edist (P.vert (pos i)) (ι z) ≤ ((2 * C ^ 2 + 1 + d₀ : ℕ) : ℕ∞) := fun i z d₀ hz ↦ by
    refine (G'.edist_triangle (v := ι (v i))).trans ?_
    have hvi : G'.edist (P.vert (pos i)) (ι (v i)) ≤ ((2 * C ^ 2 + 1 : ℕ) : ℕ∞) := by
      rw [← hα_pos i]; exact hP_α (pos i)
    rw [hed_inl, G.edist_comm]
    exact (add_le_add hvi hz).trans_eq (by norm_cast)
  have hwalk_I : ∀ (a b : I), ∃ W : G.Walk (v a) (v b), ∀ z ∈ W.support,
      (∃ m : K, α m = z) ∨ ∃ i : I, G.edist z (v i) ≤ ((2 * C ^ 2 : ℕ) : ℕ∞) := by
    have hle_I : ∀ (n : ℕ) (a b : I), (n : ℤ) = b.1 - a.1 →
        ∃ W : G.Walk (v a) (v b), ∀ z ∈ W.support,
          (∃ m : K, α m = z) ∨ ∃ i : I, G.edist z (v i) ≤ ((2 * C ^ 2 : ℕ) : ℕ∞) := by
      intro n; induction n with
      | zero =>
        intro a b hab; obtain rfl : a = b := Subtype.ext (by omega)
        exact ⟨.nil, fun z hz ↦ Or.inl ⟨pos a, (hα_pos a).trans (List.mem_singleton.mp hz).symm⟩⟩
      | succ n ih =>
        intro a b hab
        have ha1 : a.1 + 1 ∈ I := hI_int.mem_of_le a.2 b.2 (by omega) (by omega)
        obtain ⟨W', hW'⟩ := ih ⟨a.1 + 1, ha1⟩ b (by simp; omega)
        refine ⟨(Q a ha1).append W', fun z hz ↦ ?_⟩
        rcases (Walk.mem_support_append_iff (Q a ha1) W').mp hz with hzQ | hzW'
        · exact (hQ_sup a ha1 z hzQ).elim Or.inl fun h ↦ Or.inr ⟨⟨a.1 + 1, ha1⟩, h⟩
        · exact hW' z hzW'
    intro a b; rcases le_total a.1 b.1 with hab | hba
    · exact hle_I (b.1 - a.1).toNat a b (Int.toNat_of_nonneg (by omega))
    · obtain ⟨W, hW⟩ := hle_I (a.1 - b.1).toNat b a (Int.toNat_of_nonneg (by omega))
      exact ⟨W.reverse, fun z hz ↦ hW z (by simpa [Walk.support_reverse] using hz)⟩
  refine ⟨V', G', ι, ψ, K, P, Sum.inl_injective, fun _ ↦ rfl, hed_inl, hP_geo, hι_qi, hψ_qi,
    fun t ↦ ?_⟩
  obtain ⟨t', t'', ht't, htt'', ⟨_, ⟨x', hx'R, rfl⟩, hx'B⟩, ⟨_, ⟨x'', hx''R, rfl⟩, hx''B⟩⟩ :=
    hspan_R t
  obtain ⟨_, hx'_eq, _, ⟨h, rfl⟩, hh_ed⟩ := (vertexSetEdist_le_iff_exists _).mp hx'R
  obtain ⟨_, hx''_eq, _, ⟨j, rfl⟩, hj_ed⟩ := (vertexSetEdist_le_iff_exists _).mp hx''R
  rw [Set.mem_singleton_iff.mp hx'_eq] at hh_ed
  rw [Set.mem_singleton_iff.mp hx''_eq] at hj_ed
  obtain ⟨Fh, hFh⟩ :=
    exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hh_ed)
  obtain ⟨Fj, hFj⟩ :=
    exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hj_ed)
  obtain ⟨W_mid, hW_mid⟩ := hwalk_I h j
  let W_tot : G.Walk x' x'' := Fh.append (W_mid.append Fj.reverse)
  obtain ⟨z, hz_sup, hz_H⟩ := shortjump_walk (isLineDecompositionOfWidthLe_iff.mp hB_w).1
    (by omega) hφ ht't htt'' hx'B hx''B W_tot
  have hz_pre : G.vertexSetEdist {z} (φ ⁻¹' B t) ≤ ((C ^ 2 - 1 : ℕ) : ℕ∞) :=
    (setEdist_preimage_le_of_setEdist_le hφ hφ_surj hz_H).trans (Nat.cast_le.mpr
      (by zify [show 1 ≤ C by omega, show 1 ≤ C ^ 2 by nlinarith]; nlinarith))
  obtain ⟨_, hza, y, hyB, hzy⟩ := (vertexSetEdist_le_iff_exists _).mp hz_pre
  rw [Set.mem_singleton_iff.mp hza] at hzy
  have hz_P : ∃ p : K, G'.edist (P.vert p) (ι z) ≤ ((5 * C ^ 2 + 1 : ℕ) : ℕ∞) := by
    rcases (Walk.mem_support_append_iff Fh (W_mid.append Fj.reverse)).mp hz_sup with hzFh | hz2
    · have hdl : (Fh.dropUntil z hzFh).length ≤ Fh.length := by
        have hs := congrArg Walk.length (Walk.take_spec Fh hzFh)
        rw [Walk.length_append] at hs; omega
      have hzv : G.edist z (v h) ≤ ((3 * C ^ 2 : ℕ) : ℕ∞) :=
        (G.edist_le _).trans ((Nat.cast_le.mpr hdl).trans (hFh.symm ▸ hh_ed))
      exact ⟨pos h, (hP_near_v h z (3 * C ^ 2) hzv).trans (Nat.cast_le.mpr (by omega))⟩
    · rcases (Walk.mem_support_append_iff W_mid Fj.reverse).mp hz2 with hzW | hzFj
      · rcases hW_mid z hzW with ⟨m, rfl⟩ | ⟨i, hi⟩
        · exact ⟨m, (hP_α m).trans (Nat.cast_le.mpr (by omega))⟩
        · exact ⟨pos i, (hP_near_v i z (2 * C ^ 2) hi).trans (Nat.cast_le.mpr (by omega))⟩
      · have hzFj' : z ∈ Fj.support := by simpa [Walk.support_reverse] using hzFj
        have hdl : (Fj.dropUntil z hzFj').length ≤ Fj.length := by
          have hs := congrArg Walk.length (Walk.take_spec Fj hzFj')
          rw [Walk.length_append] at hs; omega
        have hzv : G.edist z (v j) ≤ ((3 * C ^ 2 : ℕ) : ℕ∞) :=
          (G.edist_le _).trans ((Nat.cast_le.mpr hdl).trans (hFj.symm ▸ hj_ed))
        exact ⟨pos j, (hP_near_v j z (3 * C ^ 2) hzv).trans (Nat.cast_le.mpr (by omega))⟩
  obtain ⟨p, hpz⟩ := hz_P
  refine (G'.vertexSetEdist_le_edist (Set.mem_range_self p) (Set.mem_image_of_mem ι hyB)).trans ?_
  refine (G'.edist_triangle (v := ι z)).trans ?_
  rw [hed_inl]
  refine (add_le_add hpz hzy).trans (le_of_eq ?_)
  have hC2 : 1 ≤ C ^ 2 := by nlinarith
  norm_cast; omega

/-- Theorem `5.2` (`\label{addgeo0}`, `as2.tex:973-983`), proved by `addgeo`. -/
theorem addgeo0 {V : Type v} {W : Type u} {T : Type*} [LinearOrder T] [Nonempty T]
    {G : SimpleGraph V} {H : SimpleGraph W} {B : T → Set W} {C k : ℕ} {φ : V → W}
    (hH : H.Connected) (hB_nn : H.IsNowhereNullLineDecomposition T B)
    (hB_w : H.IsLineDecompositionOfWidthLe T B k) (hC : 2 ≤ C)
    (hφ : G.IsNatGraphQuasiIsometry H (C - 1) C φ) (hφ_surj : Function.Surjective φ) :
    ∃ (V' : Type v) (G' : SimpleGraph V') (ι : V → V') (ψ : V' → V)
      (I : Set ℤ) (P : IndexedPath G' I),
      Function.Injective ι ∧ (∀ v : V, ψ (ι v) = v) ∧
      (∀ u v : V, G'.edist (ι u) (ι v) = G.edist u v) ∧
      IsIndexedGeodesic P ∧
      G.IsNatGraphQuasiIsometry G' 1 (2 * C ^ 2 + 1) ι ∧
      G'.IsNatGraphQuasiIsometry G 1 (4 * C ^ 2 + 2) ψ ∧
      (∀ t : T, G'.vertexSetEdist (Set.range P.vert) (ι '' (φ ⁻¹' B t)) ≤ ((6 * C ^ 2 : ℕ) : ℕ∞)) :=
  addgeo hH hB_nn hB_w hC hφ hφ_surj

end Papers.arxiv_2509_09031

