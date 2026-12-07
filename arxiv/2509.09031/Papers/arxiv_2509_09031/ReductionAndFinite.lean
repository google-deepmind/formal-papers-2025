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
public import Papers.arxiv_2509_09031.LocalWeighting
public import Papers.arxiv_2509_09031.GlobalExtension
public import Papers.arxiv_2509_09031.FiniteAndCounterexamples

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Half-Induction Step, Reduction to Surjectivity, and Finite Case (`as2.tex` Sections 4–5)

This module formalizes:
* Section 4.1 (`\label{halfinduct}`, `as2.tex:813-871`): `halfinduct_of_class` and `halfinduct`.
* Section 5.3 (`\label{compose}`, `as2.tex:988-992`): `compose`.
* Section 5.1 (`\label{reducetosur}`, `as2.tex:924-966`): `not_reducetosur_literal` (refuting the
  literal statement at `L = 4, C = 2` via `pathGraph 6 → pathGraph 3`), `reducetosur_aux`, and
  the repaired `reducetosur`.
* Connected-component reduction (`component_reduce`), base case `weightedline_zero`, and the
  finite-graph specialization `weightedline_finite` (`as2.tex:913-914`).
-/

public section

namespace Papers.arxiv_2509_09031

open SimpleGraph

universe u v t

/-! ### 1. Half of the inductive step (`4.1`, `as2.tex:813-871`) -/

/-- Class-parameterized form of `4.1` (`halfinduct`), sharing a single proof across the general
(`Extra := fun _ ↦ True`) and finite (`Extra := fun {W} _ ↦ Finite W`) cases. -/
lemma halfinduct_of_class {k : ℕ} (hk : 1 ≤ k)
    (Extra : ∀ {W : Type u}, SimpleGraph W → Prop)
    (hExtra_ind : ∀ {W : Type u} (H : SimpleGraph W) (S : Set W),
      Extra H → Extra (H.induce S))
    (hih : ∀ C : ℕ, 1 ≤ C → ∃ C' : ℕ,
      ∀ {V : Type v} {W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} {φ : V → W},
        (H.HasLinewidthLe (k - 1) ∧ Extra H) → G.IsNatGraphQuasiIsometry H (C - 1) C φ →
        ∃ w : Sym2 W → ℕ, HasWeightSizeLe H w C' ∧ G.IsWeightedGraphQuasiIsometry H w 1 C' φ) :
    ∀ C D : ℕ, 1 ≤ C → 1 ≤ D → ∃ C' : ℕ,
      ∀ {V : Type v} {W : Type u} {T : Type t} [LinearOrder T] [Nonempty T]
        {G : SimpleGraph V} {H : SimpleGraph W} {φ : V → W} {B : T → Set W} {I : Set ℤ}
        (P : IndexedPath G I),
        Extra H →
        G.IsNatGraphQuasiIsometry H (C - 1) C φ →
        H.IsLineDecompositionOfWidthLe T B k →
        IsIndexedGeodesic P →
        (∀ t : T, G.vertexSetEdist (Set.range P.vert) (φ ⁻¹' B t) ≤ (D : ℕ∞)) →
        ∃ w : Sym2 W → ℕ, HasWeightSizeLe H w C' ∧ G.IsWeightedGraphQuasiIsometry H w 1 C' φ := by
  classical
  intro C D hC hD
  let C₂ : ℕ := max C 2
  have hC₂_2 : 2 ≤ C₂ := le_max_right C 2
  have hC_C₂ : C ≤ C₂ := le_max_left C 2
  let c : ℕ := max (32 * C₂ ^ 4) (C₂ * D + C₂)
  have h32_c : 32 * C₂ ^ 4 ≤ c := le_max_left _ _
  have hCD_c : C₂ * D + C₂ ≤ c := le_max_right _ _
  have hC₂_sq : C₂ ≤ C₂ ^ 2 := Nat.le_self_pow (by omega) _
  have hC₂_cu : C₂ ^ 2 ≤ C₂ ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hC₂_fo : C₂ ^ 3 ≤ C₂ ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have hc2 : 2 ≤ c := by omega
  have hC₂_c : C₂ ≤ c := by omega
  let C_class : ∀ {W : Type u}, SimpleGraph W → Prop := fun H ↦ H.HasLinewidthLe (k - 1) ∧ Extra H
  have hhered : IsHereditaryClass C_class :=
    (isHereditaryClass_iff _).mpr fun H S ⟨h1, h2⟩ ↦ ⟨h1.induce S, hExtra_ind H S h2⟩
  let κ : ℕ → ℕ := fun c₁ ↦ if hc₁ : 1 ≤ c₁ then (hih c₁ hc₁).choose else 0
  have hbound : IsAdditiveBounder.{u, v} C_class κ :=
    (isAdditiveBounder_iff _ _).mpr fun c₁ hc₁ V W G H φ hCH hφ ↦ by
      dsimp only [κ]
      split_ifs
      exact (hih c₁ hc₁).choose_spec hCH hφ
  obtain ⟨c₀, hc₀⟩ := usegeo_general hhered hbound c hc2
  refine ⟨c₀, fun {V W T _ _ G H φ B I} P hEx hφ hB_w hP hnear ↦ ?_⟩
  have hφ_C₂ : G.IsNatGraphQuasiIsometry H (C₂ - 1) C₂ φ := hφ.mono (by omega) hC_C₂
  obtain ⟨w₁, K, Q, J, hJI, k_idx, hw₁_size, _, hk_mono, hcov, hw₁_geo, hwt, hIJ, hPQ, hQK⟩ :=
    fixgeo hC₂_2 hφ_C₂ hP
  have hφ_c : G.IsNatGraphQuasiIsometry H (c - 1) c φ := hφ_C₂.mono (by omega) hC₂_c
  have h2C₂_c : 2 * C₂ ≤ c := by omega
  have hC₂2_c : C₂ ^ 2 ≤ c := by omega
  have hC₂3_c : C₂ ^ 3 ≤ c := by omega
  have hPQ_c : ∀ j : J, H.edist (φ (P.vert ⟨j.1, hJI j.2⟩)) (Q.vert (k_idx j)) ≤ c := fun j ↦
    (hPQ j).trans (Nat.cast_le.mpr h2C₂_c)
  have hIJ_c : ∀ i : I, ∃ j : J, (j.1 - i.1).natAbs ≤ c ∧
      H.edist (φ (P.vert i)) (Q.vert (k_idx j)) < c := fun i ↦ by
    obtain ⟨j, hj1, hj2⟩ := hIJ i
    exact ⟨j, hj1.trans hC₂2_c, hj2.trans_le (Nat.cast_le.mpr hC₂3_c)⟩
  have hQK_c : ∀ v : K, ∃ j : J, H.edist (Q.vert v) (φ (P.vert ⟨j.1, hJI j.2⟩)) ≤ c := fun v ↦
    let ⟨j, hj⟩ := hQK v; ⟨j, hj.trans (Nat.cast_le.mpr hC₂_c)⟩
  have hw₁_c : HasWeightSizeLe H w₁ c := hw₁_size.mono h32_c
  have hmiss : ∀ s : T, ∃ h ∈ B s,
      h ∉ {v : W | (c : ℕ∞) < H.vertexSetEdist {v} (Set.range (φ ∘ P.vert))} := by
    intro s
    obtain ⟨p, ⟨i, rfl⟩, u, huB, hpu⟩ := (vertexSetEdist_le_iff_exists D).mp (hnear s)
    refine ⟨φ u, huB, ?_⟩
    simp only [Set.mem_ofPred_eq, not_lt]
    have hlt : G.edist (P.vert i) u < ⊤ := hpu.trans_lt (ENat.natCast_lt_top D)
    have hed : H.edist (φ u) (φ (P.vert i)) ≤ ((C₂ * D + C₂ : ℕ) : ℕ∞) := by
      rw [H.edist_comm]
      have hbd := (isNatGraphQuasiIsometry_iff.mp hφ_C₂).1 (P.vert i) u hlt
      calc H.edist (φ (P.vert i)) (φ u)
          ≤ ((C₂ - 1 : ℕ) : ℕ∞) * G.edist (P.vert i) u + C₂ := hbd
        _ ≤ ((C₂ - 1 : ℕ) : ℕ∞) * (D : ℕ∞) + C₂ := by gcongr
        _ ≤ ((C₂ * D + C₂ : ℕ) : ℕ∞) := by
            norm_cast
            have : (C₂ - 1) * D ≤ C₂ * D := Nat.mul_le_mul_right D (Nat.sub_le C₂ 1)
            omega
    exact (H.vertexSetEdist_le_edist (Set.mem_singleton (φ u))
      (Set.mem_range_self (f := φ ∘ P.vert) i)).trans (hed.trans (Nat.cast_le.mpr hCD_c))
  exact hc₀ P Q hJI k_idx w₁ hφ_c hP hk_mono hcov hPQ_c hIJ_c hQK_c hw₁_c hw₁_geo hwt
    ⟨hB_w.hasLinewidthLe_induce_pred hmiss hk, hExtra_ind H _ hEx⟩

/-- Theorem `4.1` (`\label{halfinduct}`, `as2.tex:813-830`). -/
theorem halfinduct {k : ℕ} (hk : 1 ≤ k)
    (hih : ∀ C : ℕ, 1 ≤ C → ∃ C' : ℕ,
      ∀ {V : Type v} {W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} {φ : V → W},
        H.HasLinewidthLe (k - 1) → G.IsNatGraphQuasiIsometry H (C - 1) C φ →
        ∃ w : Sym2 W → ℕ, HasWeightSizeLe H w C' ∧ G.IsWeightedGraphQuasiIsometry H w 1 C' φ) :
    ∀ C D : ℕ, 1 ≤ C → 1 ≤ D → ∃ C' : ℕ,
      ∀ {V : Type v} {W : Type u} {T : Type t} [LinearOrder T] [Nonempty T]
        {G : SimpleGraph V} {H : SimpleGraph W} {φ : V → W} {B : T → Set W} {I : Set ℤ}
        (P : IndexedPath G I),
        G.IsNatGraphQuasiIsometry H (C - 1) C φ →
        H.IsLineDecompositionOfWidthLe T B k →
        IsIndexedGeodesic P →
        (∀ t : T, G.vertexSetEdist (Set.range P.vert) (φ ⁻¹' B t) ≤ (D : ℕ∞)) →
        ∃ w : Sym2 W → ℕ, HasWeightSizeLe H w C' ∧ G.IsWeightedGraphQuasiIsometry H w 1 C' φ := by
  intro C D hC hD
  obtain ⟨C', hC'⟩ := halfinduct_of_class hk (fun _ ↦ True) (fun _ _ _ ↦ trivial)
    (fun c₁ hc₁ ↦ let ⟨C'', h⟩ := hih c₁ hc₁; ⟨C'', fun hlw hφ ↦ h hlw.1 hφ⟩) C D hC hD
  exact ⟨C', fun P hφ hB hP hnear ↦ hC' P trivial hφ hB hP hnear⟩

/-! ### 2. Composition of quasi-isometries (`5.3`, `as2.tex:988-992`) -/

/-- Theorem `5.3` (`\label{compose}`, `as2.tex:988-992`): composition of quasi-isometries. -/
theorem compose {U V W : Type*} {F : SimpleGraph U} {G : SimpleGraph V} {H : SimpleGraph W}
    {L₁ C₁ L₂ C₂ C : ℕ} {φ : V → W} {ψ : U → V}
    (hφ : G.IsNatGraphQuasiIsometry H L₁ C₁ φ) (hψ : F.IsNatGraphQuasiIsometry G L₂ C₂ ψ)
    (hC : max (L₁ * C₂ + 2 * C₁) (L₂ * C₁ + C₂) ≤ C) :
    F.IsNatGraphQuasiIsometry H (L₁ * L₂) C (φ ∘ ψ) :=
  hφ.comp hψ hC

/-! ### 3. Disproof of literal `5.1` (`reducetosur`, `as2.tex:924-930`) -/

private lemma pathGraph_walk_diff_le {n : ℕ} :
    ∀ {a b : Fin n} (p : (pathGraph n).Walk a b), ((a.1 : ℤ) - (b.1 : ℤ)).natAbs ≤ p.length
  | _, _, .nil => by simp
  | _, _, .cons hadj q => by
      rw [pathGraph_adj] at hadj
      have := pathGraph_walk_diff_le q
      simp only [Walk.length_cons]
      omega

private lemma pathGraph_walk_of_le {n : ℕ} :
    ∀ {a b : Fin n}, a.1 ≤ b.1 → ∃ p : (pathGraph n).Walk a b, p.length = b.1 - a.1 := by
  suffices h : ∀ k : ℕ, ∀ a b : Fin n, b.1 - a.1 = k → a.1 ≤ b.1 →
      ∃ p : (pathGraph n).Walk a b, p.length = k from fun {a b} hab ↦ h (b.1 - a.1) a b rfl hab
  intro k; induction k with
  | zero =>
    intro a b hsub hab
    obtain rfl : a = b := Fin.ext (by omega)
    exact ⟨.nil, rfl⟩
  | succ k ih =>
    intro a b hsub hab
    let a1 : Fin n := ⟨a.1 + 1, by omega⟩
    obtain ⟨q, hq⟩ := ih a1 b (by dsimp [a1]; omega) (by dsimp [a1]; omega)
    have hadj : (pathGraph n).Adj a a1 := by rw [pathGraph_adj]; left; simp [a1]
    exact ⟨.cons hadj q, by simp [hq]⟩

private lemma pathGraph_edist_eq {n : ℕ} (a b : Fin n) :
    (pathGraph n).edist a b = (((a.1 : ℤ) - (b.1 : ℤ)).natAbs : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · rcases le_total a.1 b.1 with hab | hba
    · obtain ⟨p, hp⟩ := pathGraph_walk_of_le hab
      exact (edist_le p).trans_eq (by rw [hp, show ((a.1 : ℤ) - b.1).natAbs = b.1 - a.1 by omega])
    · obtain ⟨p, hp⟩ := pathGraph_walk_of_le hba
      rw [edist_comm]
      exact (edist_le p).trans_eq (by rw [hp, show ((a.1 : ℤ) - b.1).natAbs = a.1 - b.1 by omega])
  · rw [edist_eq_sInf]; refine le_sInf ?_; rintro _ ⟨p, rfl⟩
    exact Nat.cast_le.mpr (pathGraph_walk_diff_le p)

private lemma pathGraph3_walk_zero_two_mem_one :
    ∀ {x : Fin 3} (p : (pathGraph 3).Walk x 2), x.1 ≤ 1 → (1 : Fin 3) ∈ p.support
  | _, .nil, hx => by simp at hx
  | x, .cons (v := y) hadj q, hx => by
      fin_cases x
      · have hy : y = 1 := by
          fin_cases y <;> simp_all [pathGraph_adj]
        subst hy; exact List.mem_cons_of_mem 0 q.start_mem_support
      · exact List.mem_cons_self
      · simp at hx

private lemma pathGraph3_edistWeight_add (w : Sym2 (Fin 3) → ℕ) :
    (pathGraph 3).edistWeight w 0 1 + (pathGraph 3).edistWeight w 1 2 ≤
      (pathGraph 3).edistWeight w 0 2 := by
  rw [edistWeight_def (G := pathGraph 3) (u := 0) (v := 2)]
  refine le_iInf fun p ↦ ?_
  have h1 : (1 : Fin 3) ∈ p.support := pathGraph3_walk_zero_two_mem_one p (by decide)
  have hlen : (p.takeUntil 1 h1).natWeight w + (p.dropUntil 1 h1).natWeight w = p.natWeight w := by
    rw [← Walk.natWeight_append, p.take_spec h1]
  calc (pathGraph 3).edistWeight w 0 1 + (pathGraph 3).edistWeight w 1 2
      ≤ ((p.takeUntil 1 h1).natWeight w : ℕ∞) + ((p.dropUntil 1 h1).natWeight w : ℕ∞) :=
        add_le_add ((pathGraph 3).edistWeight_le_natWeight w _)
          ((pathGraph 3).edistWeight_le_natWeight w _)
    _ = (p.natWeight w : ℕ∞) := by exact_mod_cast hlen

private lemma zero_two_qi_admits_zero_weight {V W_g : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W_g} {φ : V → W_g} (hsurj : Function.Surjective φ)
    (hφ : G.IsNatGraphQuasiIsometry H 0 2 φ) :
    HasWeightSizeLe H (fun _ ↦ 0) 0 ∧ G.IsWeightedGraphQuasiIsometry H (fun _ ↦ 0) 1 2 φ := by
  refine ⟨(hasWeightSizeLe_iff).mpr fun _ _ ↦ le_rfl,
    isWeightedGraphQuasiIsometry_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · intro u v huv
    obtain ⟨p⟩ := hφ.reachable_iff.mp (reachable_of_edist_ne_top huv.ne)
    have hp0 : p.natWeight (fun _ ↦ 0) = 0 :=
      Nat.le_zero.mp ((p.natWeight_le_mul_length (M := 0) fun _ _ ↦ le_rfl).trans (by simp))
    exact (H.edistWeight_le_natWeight _ p).trans (by simp [hp0])
  · intro u v huv
    have hlt : H.edist (φ u) (φ v) < ⊤ :=
      (edist_ne_top_iff_reachable.mpr (edistWeight_lt_top_iff.mp huv)).lt_top
    have hbd := (isNatGraphQuasiIsometry_iff.mp hφ).2.1 u v hlt
    rw [Nat.cast_zero, zero_mul, zero_add] at hbd
    exact hbd.trans le_add_self
  · intro y; obtain ⟨v, rfl⟩ := hsurj y; exact ⟨v, by simp⟩

/-- Disproof of the literal statement of `5.1` (`reducetosur`, `as2.tex:924-930`): at
`L = 4, C = 2, k = 1, C' = 2, W = 0`, every surjective `(⌊4 / 5⌋, 2) = (0, 2)`-quasi-isometry
admits the zero weight function `w ≡ 0` giving a `(1, 2)`-quasi-isometry, yet
`φ = ![0, 0, 2, 1, 1, 1] : pathGraph 6 → pathGraph 3` is a `(4, 2)`-quasi-isometry with no
edge weighting `w` making `φ` a `(1, 2)`-quasi-isometry. -/
theorem not_reducetosur_literal :
    ¬ ∀ (L C k C' W : ℕ),
      (∀ {V W_g : Type} {G : SimpleGraph V} {H : SimpleGraph W_g} {φ : V → W_g},
        H.HasLinewidthLe k → Function.Surjective φ →
        G.IsNatGraphQuasiIsometry H (L / (2 * C + 1)) C φ →
        ∃ w : Sym2 W_g → ℕ, HasWeightSizeLe H w W ∧ G.IsWeightedGraphQuasiIsometry H w 1 C' φ) →
      ∀ {V W_g : Type} {G : SimpleGraph V} {H : SimpleGraph W_g} {φ : V → W_g},
        H.HasLinewidthLe k → G.IsNatGraphQuasiIsometry H L C φ →
        ∃ w : Sym2 W_g → ℕ, G.IsWeightedGraphQuasiIsometry H w 1 C' φ := by
  intro hlit
  let φ : Fin 6 → Fin 3 := ![0, 0, 2, 1, 1, 1]
  have hpw : (pathGraph 3).pathwidth = 1 := pathwidth_pathGraph_of_two_le (by decide)
  have hlw : (pathGraph 3).HasLinewidthLe 1 :=
    (hpw ▸ (pathGraph 3).hasPathwidthLe_pathwidth).hasLinewidthLe
  have hqi : (pathGraph 6).IsNatGraphQuasiIsometry (pathGraph 3) 4 2 φ := by
    rw [isNatGraphQuasiIsometry_iff]
    refine ⟨fun u v _ ↦ ?_, fun u v _ ↦ ?_, fun y ↦ ?_⟩
    · simp only [pathGraph_edist_eq]
      norm_cast
      fin_cases u <;> fin_cases v <;> decide
    · simp only [pathGraph_edist_eq]
      norm_cast
      fin_cases u <;> fin_cases v <;> decide
    · fin_cases y
      · exact ⟨0, by simp [φ]⟩
      · exact ⟨3, by simp [φ]⟩
      · exact ⟨2, by simp [φ]⟩
  obtain ⟨w, hw⟩ := hlit 4 2 1 2 0
    (fun _ hsurj h0 ↦ ⟨fun _ ↦ 0, zero_two_qi_admits_zero_weight hsurj (by simpa using h0)⟩)
    hlw hqi
  rw [isWeightedGraphQuasiIsometry_iff] at hw
  have h02 : (pathGraph 3).edistWeight w 0 2 ≤ 3 := by
    have hlt : (pathGraph 6).edist 1 2 < ⊤ := by simp [pathGraph_edist_eq]
    have hb := hw.1 1 2 hlt
    have h12_ed : (pathGraph 6).edist 1 2 = 1 := by
      rw [pathGraph_edist_eq]
      exact congrArg ((↑) : ℕ → ℕ∞) (by decide : (((1 : Fin 6).1 : ℤ) - (2 : Fin 6).1).natAbs = 1)
    exact hb.trans_eq (by change (1 : ℕ∞) * (pathGraph 6).edist 1 2 + 2 = 3; rw [h12_ed]; norm_num)
  have h01 : (3 : ℕ∞) ≤ (pathGraph 3).edistWeight w 0 1 := by
    have hlt : (pathGraph 3).edistWeight w 0 1 < ⊤ :=
      edistWeight_lt_top_iff.mpr (connected_pathGraph.mpr (by decide) 0 1)
    have hb := hw.2.1 0 5 hlt
    have h05_ed : (pathGraph 6).edist 0 5 = ((5 : ℕ) : ℕ∞) := by
      rw [pathGraph_edist_eq]
      exact congrArg ((↑) : ℕ → ℕ∞) (by decide : (((0 : Fin 6).1 : ℤ) - (5 : Fin 6).1).natAbs = 5)
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    have hdp : ((5 : ℕ) : ℕ∞) ≤ ((d + 2 : ℕ) : ℕ∞) := by
      calc ((5 : ℕ) : ℕ∞) = (pathGraph 6).edist 0 5 := h05_ed.symm
        _ ≤ (1 : ℕ∞) * (pathGraph 3).edistWeight w (φ 0) (φ 5) + 2 := hb
        _ = ((d + 2 : ℕ) : ℕ∞) := by
            change (1 : ℕ∞) * (pathGraph 3).edistWeight w 0 1 + 2 = _
            rw [← hd]; push_cast; ring
    have h3d : 3 ≤ d := by
      have := Nat.cast_le.mp hdp
      omega
    change ((3 : ℕ) : ℕ∞) ≤ (pathGraph 3).edistWeight w 0 1
    rw [← hd]; exact Nat.cast_le.mpr h3d
  have h12 : (1 : ℕ∞) ≤ (pathGraph 3).edistWeight w 1 2 := by
    have hlt : (pathGraph 3).edistWeight w 2 1 < ⊤ :=
      edistWeight_lt_top_iff.mpr (connected_pathGraph.mpr (by decide) 2 1)
    have hb := hw.2.1 2 5 hlt
    have h25_ed : (pathGraph 6).edist 2 5 = ((3 : ℕ) : ℕ∞) := by
      rw [pathGraph_edist_eq]
      exact congrArg ((↑) : ℕ → ℕ∞) (by decide : (((2 : Fin 6).1 : ℤ) - (5 : Fin 6).1).natAbs = 3)
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp ((pathGraph 3).edistWeight_lt_top_iff.mpr
      (connected_pathGraph.mpr (by decide) 1 2)).ne
    have hdp : ((3 : ℕ) : ℕ∞) ≤ ((d + 2 : ℕ) : ℕ∞) := by
      calc ((3 : ℕ) : ℕ∞) = (pathGraph 6).edist 2 5 := h25_ed.symm
        _ ≤ (1 : ℕ∞) * (pathGraph 3).edistWeight w (φ 2) (φ 5) + 2 := hb
        _ = ((d + 2 : ℕ) : ℕ∞) := by
            change (1 : ℕ∞) * (pathGraph 3).edistWeight w 2 1 + 2 = _
            rw [(pathGraph 3).edistWeight_comm w 2 1, ← hd]; push_cast; ring
    have h1d : 1 ≤ d := by
      have := Nat.cast_le.mp hdp
      omega
    change ((1 : ℕ) : ℕ∞) ≤ (pathGraph 3).edistWeight w 1 2
    rw [← hd]; exact Nat.cast_le.mpr h1d
  have hsum : (4 : ℕ∞) ≤ 3 :=
    (add_le_add h01 h12).trans ((pathGraph3_edistWeight_add w).trans h02)
  norm_num at hsum

/-! ### 4. Repaired `5.1` (`reducetosur`, `as2.tex:924-966`) -/

section ReduceToSur

private noncomputable def distToZ {W_g : Type*} {H : SimpleGraph W_g} {Z : Set W_g}
    (hex : ∀ x : W_g, ∃ d : ℕ, ∃ z ∈ Z, H.edist z x ≤ d) (x : W_g) : ℕ := by
  classical
  exact Nat.find (hex x)

private lemma distToZ_spec {W_g : Type*} {H : SimpleGraph W_g} {Z : Set W_g}
    (hex : ∀ x : W_g, ∃ d : ℕ, ∃ z ∈ Z, H.edist z x ≤ d) (x : W_g) :
    ∃ z ∈ Z, H.edist z x ≤ distToZ hex x := by
  classical
  exact Nat.find_spec (hex x)

private lemma distToZ_min' {W_g : Type*} {H : SimpleGraph W_g} {Z : Set W_g}
    (hex : ∀ x : W_g, ∃ d : ℕ, ∃ z ∈ Z, H.edist z x ≤ d) (x : W_g) (d : ℕ)
    (hd : ∃ z ∈ Z, H.edist z x ≤ d) : distToZ hex x ≤ d := by
  classical
  exact Nat.find_min' (hex x) hd

private lemma exists_neighbor_dist_lt {W_g : Type*} {H : SimpleGraph W_g} {Z : Set W_g}
    (hex : ∀ x : W_g, ∃ d : ℕ, ∃ z ∈ Z, H.edist z x ≤ d) {x : W_g} (hx : x ∉ Z) :
    ∃ y : W_g, H.Adj x y ∧ distToZ hex y < distToZ hex x := by
  set dx := distToZ hex x
  obtain ⟨z, hzZ, hzx⟩ := distToZ_spec hex x
  have hdx_pos : 0 < dx := by
    by_contra h0
    have h0' : dx = 0 := by omega
    change H.edist z x ≤ ((dx : ℕ) : ℕ∞) at hzx
    rw [h0', Nat.cast_zero] at hzx
    obtain rfl : z = x := SimpleGraph.edist_eq_zero_iff.mp (le_bot_iff.mp hzx)
    exact hx hzZ
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top dx) hzx)
  have hp_len : p.length ≤ dx := Nat.cast_le.mp (hp ▸ hzx)
  cases hp_rev : p.reverse with
  | nil => exact absurd hzZ hx
  | @cons _ y _ hxy q =>
    have hq_len : q.length + 1 = p.length := by
      simpa [Walk.length_reverse] using (congrArg Walk.length hp_rev).symm
    have hzy : H.edist z y ≤ ((dx - 1 : ℕ) : ℕ∞) := by
      rw [H.edist_comm]
      exact (H.edist_le q).trans (Nat.cast_le.mpr (by omega))
    exact ⟨y, hxy, Nat.lt_of_le_of_lt (distToZ_min' hex y (dx - 1) ⟨z, hzZ, hzy⟩)
      (Nat.sub_lt hdx_pos zero_lt_one)⟩

private noncomputable def bfsAux {W_g : Type*} {H : SimpleGraph W_g} {Z : Set W_g}
    [DecidablePred (· ∈ Z)]
    (hex : ∀ x : W_g, ∃ d : ℕ, ∃ z ∈ Z, H.edist z x ≤ d) : ℕ → W_g → ↥Z
  | 0, x =>
    if hx : x ∈ Z then ⟨x, hx⟩
    else ⟨(distToZ_spec hex x).choose, (distToZ_spec hex x).choose_spec.1⟩
  | n + 1, x =>
    if hx : x ∈ Z then ⟨x, hx⟩
    else bfsAux hex n (exists_neighbor_dist_lt hex hx).choose

private lemma bfsAux_eq_of_le {W_g : Type*} {H : SimpleGraph W_g} {Z : Set W_g}
    [DecidablePred (· ∈ Z)]
    (hex : ∀ x : W_g, ∃ d : ℕ, ∃ z ∈ Z, H.edist z x ≤ d) :
    ∀ (n m : ℕ) (x : W_g), distToZ hex x ≤ n → distToZ hex x ≤ m →
      bfsAux hex n x = bfsAux hex m x
  | 0, m, x, hxn, _ => by
    have hx0 : distToZ hex x = 0 := Nat.le_zero.mp hxn
    obtain ⟨z, hzZ, hdzx⟩ := distToZ_spec hex x
    change H.edist z x ≤ ((distToZ hex x : ℕ) : ℕ∞) at hdzx
    rw [hx0, Nat.cast_zero] at hdzx
    obtain rfl : z = x := SimpleGraph.edist_eq_zero_iff.mp (le_bot_iff.mp hdzx)
    cases m <;> simp [bfsAux, hzZ]
  | n + 1, 0, x, _, hxm => by
    have hx0 : distToZ hex x = 0 := Nat.le_zero.mp hxm
    obtain ⟨z, hzZ, hdzx⟩ := distToZ_spec hex x
    change H.edist z x ≤ ((distToZ hex x : ℕ) : ℕ∞) at hdzx
    rw [hx0, Nat.cast_zero] at hdzx
    obtain rfl : z = x := SimpleGraph.edist_eq_zero_iff.mp (le_bot_iff.mp hdzx)
    simp [bfsAux, hzZ]
  | n + 1, m + 1, x, hxn, hxm => by
    by_cases hx : x ∈ Z
    · simp [bfsAux, hx]
    · simp only [bfsAux, hx, ↓reduceDIte]
      have hlt := (exists_neighbor_dist_lt hex hx).choose_spec.2
      exact bfsAux_eq_of_le hex n m _ (by omega) (by omega)

private noncomputable def bfsRoot {W_g : Type*} {H : SimpleGraph W_g} {Z : Set W_g}
    [DecidablePred (· ∈ Z)]
    (hex : ∀ x : W_g, ∃ d : ℕ, ∃ z ∈ Z, H.edist z x ≤ d) (x : W_g) : ↥Z :=
  bfsAux hex (distToZ hex x) x

private lemma bfsRoot_of_mem {W_g : Type*} {H : SimpleGraph W_g} {Z : Set W_g}
    [DecidablePred (· ∈ Z)]
    (hex : ∀ x : W_g, ∃ d : ℕ, ∃ z ∈ Z, H.edist z x ≤ d) {x : W_g} (hx : x ∈ Z) :
    bfsRoot hex x = ⟨x, hx⟩ := by
  dsimp only [bfsRoot]
  cases distToZ hex x <;> simp [bfsAux, hx]

private lemma bfsRoot_step {W_g : Type*} {H : SimpleGraph W_g} {Z : Set W_g}
    [DecidablePred (· ∈ Z)]
    (hex : ∀ x : W_g, ∃ d : ℕ, ∃ z ∈ Z, H.edist z x ≤ d) {x : W_g} (hx : x ∉ Z) :
    bfsRoot hex x = bfsRoot hex (exists_neighbor_dist_lt hex hx).choose := by
  have hpos : 0 < distToZ hex x := by
    by_contra h0
    have h0' : distToZ hex x = 0 := by omega
    obtain ⟨z, hzZ, hzx⟩ := distToZ_spec hex x
    change H.edist z x ≤ ((distToZ hex x : ℕ) : ℕ∞) at hzx
    rw [h0', Nat.cast_zero] at hzx
    obtain rfl : z = x := SimpleGraph.edist_eq_zero_iff.mp (le_bot_iff.mp hzx)
    exact hx hzZ
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hlt := (exists_neighbor_dist_lt hex hx).choose_spec.2
  have h1 : bfsAux hex (distToZ hex x) x = bfsAux hex (m + 1) x :=
    congrArg (fun k ↦ bfsAux hex k x) hm
  calc bfsRoot hex x = bfsAux hex (m + 1) x := h1
    _ = bfsAux hex m (exists_neighbor_dist_lt hex hx).choose := by simp [bfsAux, hx]
    _ = bfsRoot hex (exists_neighbor_dist_lt hex hx).choose :=
        bfsAux_eq_of_le hex m _ _ (by omega) le_rfl

private lemma bfsRoot_walk {W_g : Type*} {H : SimpleGraph W_g} {Z : Set W_g}
    [DecidablePred (· ∈ Z)]
    (hex : ∀ x : W_g, ∃ d : ℕ, ∃ z ∈ Z, H.edist z x ≤ d) :
    ∀ (n : ℕ) (x : W_g), distToZ hex x ≤ n →
      ∃ p : H.Walk x (bfsRoot hex x).1,
        p.length ≤ distToZ hex x ∧ ∀ y ∈ p.support, bfsRoot hex y = bfsRoot hex x := by
  intro n; induction n with
  | zero =>
    intro x hx0
    have hzx : distToZ hex x = 0 := by omega
    obtain ⟨z, hzZ, hdzx⟩ := distToZ_spec hex x
    change H.edist z x ≤ ((distToZ hex x : ℕ) : ℕ∞) at hdzx
    rw [hzx, Nat.cast_zero] at hdzx
    obtain rfl : z = x := SimpleGraph.edist_eq_zero_iff.mp (le_bot_iff.mp hdzx)
    exact ⟨Walk.nil.copy rfl (congrArg Subtype.val (bfsRoot_of_mem hex hzZ).symm), by simp,
      fun y hy ↦ by
        simp only [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hy
        subst hy; rfl⟩
  | succ n ih =>
    intro x hxn
    by_cases hxZ : x ∈ Z
    · exact ⟨Walk.nil.copy rfl (congrArg Subtype.val (bfsRoot_of_mem hex hxZ).symm), by simp,
        fun y hy ↦ by
          simp only [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hy
          subst hy; rfl⟩
    · let y := (exists_neighbor_dist_lt hex hxZ).choose
      have hy := (exists_neighbor_dist_lt hex hxZ).choose_spec
      have hy1 : H.Adj x y := hy.1
      have hy2 : distToZ hex y < distToZ hex x := hy.2
      have hroot : bfsRoot hex x = bfsRoot hex y := bfsRoot_step hex hxZ
      obtain ⟨q, hq_len, hq_sup⟩ := ih y (by omega)
      refine ⟨(Walk.cons hy1 q).copy rfl (congrArg Subtype.val hroot.symm), ?_, fun z hz ↦ ?_⟩
      · simp only [Walk.length_copy, Walk.length_cons]; omega
      · rw [Walk.support_copy, Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hzy
        · rfl
        · exact (hq_sup z hzy).trans hroot.symm

private lemma walk_lift_root_edist_le {W_g : Type*} {H : SimpleGraph W_g} {Z : Set W_g}
    (root : W_g → ↥Z) (H₁ : SimpleGraph ↥Z)
    (hAdj : ∀ {a b : W_g}, H.Adj a b → root a ≠ root b → H₁.Adj (root a) (root b))
    {u v : W_g} (p : H.Walk u v) :
    H₁.edist (root u) (root v) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    by_cases hrt : root a = root b
    · rw [hrt]; exact ih.trans (by simp)
    · have h1 : H₁.edist (root a) (root b) ≤ 1 := (edist_eq_one_of_adj (hAdj hab hrt)).le
      exact H₁.edist_triangle.trans ((add_le_add h1 ih).trans_eq (by
        rw [Walk.length_cons, Nat.cast_add, Nat.cast_one, add_comm]))

private lemma walk_lift_root_natWeight_le {W_g : Type*} {H : SimpleGraph W_g} {Z : Set W_g}
    (root : W_g → ↥Z) (H₁ : SimpleGraph ↥Z) (w₁ : Sym2 ↥Z → ℕ)
    (hAdj : ∀ {a b : W_g}, H.Adj a b → root a ≠ root b → H₁.Adj (root a) (root b))
    (w : Sym2 W_g → ℕ)
    (hw_eq0 : ∀ {a b : W_g}, H.Adj a b → root a = root b → w s(a, b) = 0)
    (hw_eq1 : ∀ {a b : W_g}, H.Adj a b → root a ≠ root b → w s(a, b) = w₁ s(root a, root b))
    {u v : W_g} (p : H.Walk u v) :
    H₁.edistWeight w₁ (root u) (root v) ≤ p.natWeight w := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    rw [Walk.natWeight_cons]
    by_cases hrt : root a = root b
    · rw [hw_eq0 hab hrt, hrt, zero_add]; exact_mod_cast ih
    · rw [hw_eq1 hab hrt]
      have h1 : H₁.edistWeight w₁ (root a) (root b) ≤ w₁ s(root a, root b) :=
        H₁.edistWeight_adj_le w₁ (hAdj hab hrt)
      exact (H₁.edistWeight_triangle w₁ _ (root b) _).trans
        ((add_le_add h1 ih).trans_eq (by norm_cast))

private lemma lift_H₁_edist_le {W_g : Type*} {H : SimpleGraph W_g} {Z : Set W_g}
    (root : W_g → ↥Z) (C : ℕ) (hwalk : ∀ x : W_g, ∃ p : H.Walk x (root x).1, p.length ≤ C)
    (H₁ : SimpleGraph ↥Z)
    (hAdj_rev : ∀ {z₁ z₂ : ↥Z}, H₁.Adj z₁ z₂ →
      ∃ x₁ x₂ : W_g, root x₁ = z₁ ∧ root x₂ = z₂ ∧ H.Adj x₁ x₂)
    {u v : ↥Z} (p : H₁.Walk u v) :
    H.edist u.1 v.1 ≤ ((2 * C + 1) * p.length : ℕ) := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    obtain ⟨x₁, x₂, rfl, rfl, h12⟩ := hAdj_rev hab
    obtain ⟨p₁, hp₁⟩ := hwalk x₁
    obtain ⟨p₂, hp₂⟩ := hwalk x₂
    have hstep : H.edist (root x₁).1 (root x₂).1 ≤ ((2 * C + 1 : ℕ) : ℕ∞) := by
      calc H.edist (root x₁).1 (root x₂).1
          ≤ H.edist (root x₁).1 x₁ + H.edist x₁ x₂ + H.edist x₂ (root x₂).1 :=
            H.edist_triangle.trans (add_le_add H.edist_triangle le_rfl)
        _ ≤ (C : ℕ∞) + 1 + C := by
            rw [H.edist_comm (u := (root x₁).1) (v := x₁)]
            exact add_le_add (add_le_add ((H.edist_le p₁).trans (Nat.cast_le.mpr hp₁))
              ((H.edist_le h12.toWalk).trans_eq (by simp)))
              ((H.edist_le p₂).trans (Nat.cast_le.mpr hp₂))
        _ = ((2 * C + 1 : ℕ) : ℕ∞) := by push_cast; ring
    refine (H.edist_triangle.trans (add_le_add hstep ih)).trans ?_
    simp only [Walk.length_cons]; norm_cast; ring_nf; exact le_rfl

private lemma lift_H₁_edistWeight_le {W_g : Type*} {H : SimpleGraph W_g} {Z : Set W_g}
    (root : W_g → ↥Z)
    (hwalk : ∀ x : W_g, ∃ p : H.Walk x (root x).1, ∀ y ∈ p.support, root y = root x)
    (H₁ : SimpleGraph ↥Z)
    (hAdj_rev : ∀ {z₁ z₂ : ↥Z}, H₁.Adj z₁ z₂ →
      ∃ x₁ x₂ : W_g, root x₁ = z₁ ∧ root x₂ = z₂ ∧ H.Adj x₁ x₂)
    (w₁ : Sym2 ↥Z → ℕ) (w : Sym2 W_g → ℕ)
    (hw_eq0 : ∀ {a b : W_g}, H.Adj a b → root a = root b → w s(a, b) = 0)
    (hw_eq1 : ∀ {a b : W_g}, H.Adj a b → root a ≠ root b → w s(a, b) = w₁ s(root a, root b))
    {u v : ↥Z} (p : H₁.Walk u v) :
    H.edistWeight w u.1 v.1 ≤ p.natWeight w₁ := by
  have hzero : ∀ {a b : W_g} (q : H.Walk a b),
      (∀ y ∈ q.support, root y = root a) → q.natWeight w = 0 := by
    intro a b q hq
    induction q with
    | nil => simp
    | @cons x y z hxy tail ih =>
      have hy : root y = root x := hq y (by simp)
      have htail : ∀ w' ∈ tail.support, root w' = root y := fun w' hw' ↦
        (hq w' (by simp [hw'])).trans hy.symm
      rw [Walk.natWeight_cons, hw_eq0 hxy hy.symm, zero_add, ih htail]
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    obtain ⟨x₁, x₂, rfl, rfl, h12⟩ := hAdj_rev hab
    obtain ⟨p₁, hp₁⟩ := hwalk x₁
    obtain ⟨p₂, hp₂⟩ := hwalk x₂
    have hstep : H.edistWeight w (root x₁).1 (root x₂).1 ≤ w₁ s(root x₁, root x₂) := by
      have hp₁w : p₁.reverse.natWeight w = 0 := by rw [Walk.natWeight_reverse]; exact hzero p₁ hp₁
      have hp₂w : p₂.natWeight w = 0 := hzero p₂ hp₂
      have hne : root x₁ ≠ root x₂ := hab.ne
      have h12w : w s(x₁, x₂) = w₁ s(root x₁, root x₂) := hw_eq1 h12 hne
      refine (H.edistWeight_le_natWeight w (p₁.reverse.append (Walk.cons h12 p₂))).trans ?_
      rw [Walk.natWeight_append, Walk.natWeight_cons, hp₁w, hp₂w, h12w, zero_add, add_zero]
    exact (H.edistWeight_triangle w _ (root x₂).1 _).trans ((add_le_add hstep ih).trans_eq (by
      simp only [Walk.natWeight_cons]; norm_cast))

/-- Construction and pullback helper for `5.1` (`reducetosur`, `as2.tex:924-966`): builds a
quotient-like graph `H₁` on `Set.range φ` preserving line-width `≤ k`, shows `φ₁ : V → Set.range φ`
is a surjective `((2 * C + 1) * L, C)`-quasi-isometry, and pulls any weighted `(1, C')`-QI
for `(H₁, w₁)` back to `H`. -/
lemma reducetosur_aux {V : Type v} {W_g : Type u} {G : SimpleGraph V} {H : SimpleGraph W_g}
    {L C k : ℕ} {φ : V → W_g} (hH_lw : H.HasLinewidthLe k)
    (hφ : G.IsNatGraphQuasiIsometry H L C φ) :
    ∃ (H₁ : SimpleGraph ↥(Set.range φ)) (φ₁ : V → ↥(Set.range φ)),
      H₁.HasLinewidthLe k ∧
      Function.Surjective φ₁ ∧
      G.IsNatGraphQuasiIsometry H₁ ((2 * C + 1) * L) C φ₁ ∧
      (∀ (C' W : ℕ) (w₁ : Sym2 ↥(Set.range φ) → ℕ),
        HasWeightSizeLe H₁ w₁ W →
        G.IsWeightedGraphQuasiIsometry H₁ w₁ 1 C' φ₁ →
        ∃ w : Sym2 W_g → ℕ, HasWeightSizeLe H w W ∧ G.IsWeightedGraphQuasiIsometry H w 1 C' φ) := by
  classical
  let Z : Set W_g := Set.range φ
  have hex : ∀ x : W_g, ∃ d : ℕ, ∃ z ∈ Z, H.edist z x ≤ d := fun x ↦
    let ⟨v, hv⟩ := (isNatGraphQuasiIsometry_iff.mp hφ).2.2 x
    ⟨C, φ v, ⟨v, rfl⟩, hv⟩
  have hdist_le : ∀ x : W_g, distToZ hex x ≤ C := fun x ↦ by
    obtain ⟨v, hv⟩ := (isNatGraphQuasiIsometry_iff.mp hφ).2.2 x
    exact distToZ_min' hex x C ⟨φ v, ⟨v, rfl⟩, hv⟩
  let root : W_g → ↥Z := bfsRoot hex
  have hroot_mem : ∀ v : V, root (φ v) = ⟨φ v, v, rfl⟩ := fun v ↦ bfsRoot_of_mem hex ⟨v, rfl⟩
  have hwalk_root : ∀ x : W_g, ∃ p : H.Walk x (root x).1,
      p.length ≤ C ∧ ∀ y ∈ p.support, root y = root x := fun x ↦ by
    obtain ⟨p, hplen, hpsup⟩ := bfsRoot_walk hex (distToZ hex x) x le_rfl
    exact ⟨p, hplen.trans (hdist_le x), hpsup⟩
  let H₁ : SimpleGraph ↥Z :=
    { Adj := fun z₁ z₂ ↦ z₁ ≠ z₂ ∧ ∃ x₁ x₂ : W_g, root x₁ = z₁ ∧ root x₂ = z₂ ∧ H.Adj x₁ x₂
      symm := ⟨fun _ _ ⟨hne, x₁, x₂, h1, h2, ha⟩ ↦ ⟨hne.symm, x₂, x₁, h2, h1, ha.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have hAdj : ∀ {a b : W_g}, H.Adj a b → root a ≠ root b → H₁.Adj (root a) (root b) :=
    fun hab hne ↦ ⟨hne, _, _, rfl, rfl, hab⟩
  have hAdj_rev : ∀ {z₁ z₂ : ↥Z}, H₁.Adj z₁ z₂ →
      ∃ x₁ x₂ : W_g, root x₁ = z₁ ∧ root x₂ = z₂ ∧ H.Adj x₁ x₂ := fun h ↦ h.2
  have hH₁_lw : H₁.HasLinewidthLe k := by
    obtain ⟨T, _, _, B, hB⟩ := hasLinewidthLe_iff.mp hH_lw
    obtain ⟨hLD, hbags⟩ := isLineDecompositionOfWidthLe_iff.mp hB
    let B₁ : T → Set ↥Z := fun t ↦ root '' B t
    refine HasLinewidthLe.of_isLineDecompositionOfWidthLe (W := B₁)
      ((isLineDecompositionOfWidthLe_iff).mpr
        ⟨(isLineDecomposition_iff).mpr ⟨?_, ?_, ?_⟩, fun t ↦ ?_⟩)
    · ext z; simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true, B₁]
      obtain ⟨t, ht⟩ := hLD.exists_mem_of_vertex z.1
      exact ⟨t, z.1, ht, bfsRoot_of_mem hex z.2⟩
    · intro z₁ z₂ hz
      obtain ⟨_, x₁, x₂, rfl, rfl, hadj⟩ := hz
      obtain ⟨t, ht1, ht2⟩ := hLD.exists_bag_of_adj hadj
      exact ⟨t, ⟨x₁, ht1, rfl⟩, ⟨x₂, ht2, rfl⟩⟩
    · intro t₁ t₂ t₃ h12 h23 z ⟨⟨x₁, hx₁, hr₁⟩, ⟨x₃, hx₃, hr₃⟩⟩
      obtain ⟨p₁, _, hp₁⟩ := hwalk_root x₁
      obtain ⟨p₃, _, hp₃⟩ := hwalk_root x₃
      let p : H.Walk x₁ x₃ := p₁.append ((p₃.reverse).copy (by rw [hr₁, hr₃]) rfl)
      obtain ⟨y, hy_sup, hy_bag⟩ := hLD.exists_mem_support_mem_bag h12 h23 hx₁ hx₃ p
      refine ⟨y, hy_bag, ?_⟩
      rcases (Walk.mem_support_append_iff p₁ _).mp hy_sup with hy1 | hy3
      · exact (hp₁ y hy1).trans hr₁
      · rw [Walk.support_copy, Walk.support_reverse] at hy3
        exact (hp₃ y (by simpa using hy3)).trans hr₃
    · exact ⟨(hbags t).1.image root, (Set.ncard_image_le (hbags t).1).trans (hbags t).2⟩
  let φ₁ : V → ↥Z := fun v ↦ ⟨φ v, v, rfl⟩
  have hφ₁_surj : Function.Surjective φ₁ := fun ⟨y, v, hv⟩ ↦ ⟨v, Subtype.ext hv⟩
  have hφ₁_qi : G.IsNatGraphQuasiIsometry H₁ ((2 * C + 1) * L) C φ₁ := by
    rw [isNatGraphQuasiIsometry_iff]
    refine ⟨fun u v huv ↦ ?_, fun u v huv ↦ ?_, fun y ↦ ?_⟩
    · have hb := (isNatGraphQuasiIsometry_iff.mp hφ).1 u v huv
      have hH_lt : H.edist (φ u) (φ v) < ⊤ := by
        obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp huv.ne
        exact hb.trans_lt (by rw [← hn]; exact_mod_cast ENat.natCast_lt_top (L * n + C))
      obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hH_lt.ne
      have hH₁_le : H₁.edist (φ₁ u) (φ₁ v) ≤ H.edist (φ u) (φ v) := by
        rw [← hp, show φ₁ u = root (φ u) from (hroot_mem u).symm,
          show φ₁ v = root (φ v) from (hroot_mem v).symm]
        exact walk_lift_root_edist_le root H₁ hAdj p
      have hL_le : (L : ℕ∞) ≤ ((2 * C + 1) * L : ℕ) := by norm_cast; nlinarith
      exact hH₁_le.trans (hb.trans (by gcongr))
    · obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top huv.ne
      have hH_le : H.edist (φ u) (φ v) ≤ ((2 * C + 1 : ℕ) : ℕ∞) * H₁.edist (φ₁ u) (φ₁ v) := by
        have h1 := lift_H₁_edist_le root C (fun x ↦ let ⟨q, hq, _⟩ := hwalk_root x; ⟨q, hq⟩)
          H₁ hAdj_rev p
        change H.edist (φ u) (φ v) ≤ _
        exact h1.trans_eq (by rw [Nat.cast_mul, hp])
      have hH_lt : H.edist (φ u) (φ v) < ⊤ := by
        obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp huv.ne
        exact hH_le.trans_lt (by rw [← hn]; exact_mod_cast ENat.natCast_lt_top ((2 * C + 1) * n))
      have hb := (isNatGraphQuasiIsometry_iff.mp hφ).2.1 u v hH_lt
      refine hb.trans ?_
      calc (L : ℕ∞) * H.edist (φ u) (φ v) + C
          ≤ (L : ℕ∞) * (((2 * C + 1 : ℕ) : ℕ∞) * H₁.edist (φ₁ u) (φ₁ v)) + C := by gcongr
        _ = ((((2 * C + 1) * L : ℕ) : ℕ∞)) * H₁.edist (φ₁ u) (φ₁ v) + C := by
            push_cast; ring
    · obtain ⟨v, hv⟩ := hφ₁_surj y
      exact ⟨v, by simp [hv]⟩
  refine ⟨H₁, φ₁, hH₁_lw, hφ₁_surj, hφ₁_qi, fun C' W w₁ hw₁_size hφ₁_wqi ↦ ?_⟩
  let w : Sym2 W_g → ℕ := Sym2.lift
    ⟨fun a b ↦ if root a = root b then 0 else w₁ s(root a, root b),
     fun a b ↦ by dsimp; split_ifs with h1 h2 <;> simp_all [Sym2.eq_swap]⟩
  have hw_eq0 : ∀ {a b : W_g}, H.Adj a b → root a = root b → w s(a, b) = 0 := fun _ hrt ↦ by
    change (if root _ = root _ then 0 else _) = 0; simp [hrt]
  have hw_eq1 : ∀ {a b : W_g}, H.Adj a b → root a ≠ root b → w s(a, b) = w₁ s(root a, root b) :=
    fun _ hrt ↦ by change (if root _ = root _ then 0 else _) = _; simp [hrt]
  have hw_size : HasWeightSizeLe H w W := (hasWeightSizeLe_iff).mpr fun e he ↦ by
    induction e using Sym2.ind with
    | _ a b =>
      have hab : H.Adj a b := he
      by_cases hrt : root a = root b
      · rw [hw_eq0 hab hrt]; exact Nat.zero_le _
      · rw [hw_eq1 hab hrt]
        exact (hasWeightSizeLe_iff.mp hw₁_size) s(root a, root b) (hAdj hab hrt)
  have hed_eq : ∀ z₁ z₂ : ↥Z, H.edistWeight w z₁.1 z₂.1 = H₁.edistWeight w₁ z₁ z₂ := by
    intro z₁ z₂
    refine le_antisymm ?_ ?_
    · rw [H₁.edistWeight_def]; refine le_iInf fun p ↦ ?_
      exact lift_H₁_edistWeight_le root (fun x ↦ let ⟨q, _, hs⟩ := hwalk_root x; ⟨q, hs⟩)
        H₁ hAdj_rev w₁ w hw_eq0 hw_eq1 p
    · rw [H.edistWeight_def]; refine le_iInf fun p ↦ ?_
      have h1 : root z₁.1 = z₁ := bfsRoot_of_mem hex z₁.2
      have h2 : root z₂.1 = z₂ := bfsRoot_of_mem hex z₂.2
      simpa [h1, h2] using walk_lift_root_natWeight_le root H₁ w₁ hAdj w hw_eq0 hw_eq1 p
  refine ⟨w, hw_size, isWeightedGraphQuasiIsometry_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · intro u v huv
    rw [show φ u = (φ₁ u).1 from rfl, show φ v = (φ₁ v).1 from rfl, hed_eq]
    exact (isWeightedGraphQuasiIsometry_iff.mp hφ₁_wqi).1 u v huv
  · intro u v huv
    rw [show φ u = (φ₁ u).1 from rfl, show φ v = (φ₁ v).1 from rfl, hed_eq] at huv ⊢
    exact (isWeightedGraphQuasiIsometry_iff.mp hφ₁_wqi).2.1 u v huv
  · intro y
    obtain ⟨v, hv⟩ := hφ₁_surj (root y)
    have hvy : (root y).1 = φ v := congrArg Subtype.val hv.symm
    obtain ⟨p, _, hp_sup⟩ := hwalk_root y
    have hp0 : p.natWeight w = 0 := by
      have hzero : ∀ {a b : W_g} (q : H.Walk a b),
          (∀ z ∈ q.support, root z = root a) → q.natWeight w = 0 := by
        intro a b q hq; induction q with
        | nil => simp
        | @cons x z t hxz tail ih =>
          have hz : root z = root x := hq z (by simp)
          rw [Walk.natWeight_cons, hw_eq0 hxz hz.symm, zero_add]
          exact ih fun w' hw' ↦ (hq w' (by simp [hw'])).trans hz.symm
      exact hzero p hp_sup
    refine ⟨v, (H.edistWeight_comm w (φ v) y).trans_le ?_⟩
    exact (H.edistWeight_le_natWeight w (p.copy rfl hvy)).trans (by simp [hp0])

/-- Repaired Theorem `5.1` (`\label{reducetosur}`, `as2.tex:924-966`): to prove `weightedline` for
`(L, C)`-quasi-isometries into graphs of line-width at most `k`, it suffices to handle surjective
`((2 * C + 1) * L, C)`-quasi-isometries into graphs of line-width at most `k`. -/
theorem reducetosur {L C k C' W : ℕ}
    (hsurj : ∀ {V : Type v} {W_g : Type u} {G : SimpleGraph V} {H : SimpleGraph W_g}
      {φ : V → W_g},
      H.HasLinewidthLe k → Function.Surjective φ →
      G.IsNatGraphQuasiIsometry H ((2 * C + 1) * L) C φ →
      ∃ w : Sym2 W_g → ℕ, HasWeightSizeLe H w W ∧ G.IsWeightedGraphQuasiIsometry H w 1 C' φ)
    {V : Type v} {W_g : Type u} {G : SimpleGraph V} {H : SimpleGraph W_g} {φ : V → W_g}
    (hH_lw : H.HasLinewidthLe k) (hφ : G.IsNatGraphQuasiIsometry H L C φ) :
    ∃ w : Sym2 W_g → ℕ, HasWeightSizeLe H w W ∧ G.IsWeightedGraphQuasiIsometry H w 1 C' φ := by
  obtain ⟨H₁, φ₁, hH₁_lw, hφ₁_surj, hφ₁_qi, hback⟩ := reducetosur_aux hH_lw hφ
  obtain ⟨w₁, hw₁_size, hw₁_qi⟩ := hsurj hH₁_lw hφ₁_surj hφ₁_qi
  exact hback C' W w₁ hw₁_size hw₁_qi

end ReduceToSur

/-! ### 5. Connected-component reduction and finite case (`as2.tex:913-914`) -/

section ComponentsAndFinite

private lemma walk_length_induce {V : Type*} {G : SimpleGraph V} (S : Set V) {u v : V}
    (p : G.Walk u v) (hp : ∀ z ∈ p.support, z ∈ S) : (p.induce S hp).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ (ih _)

private lemma component_walk_supp_mem {W_g : Type*} {H : SimpleGraph W_g}
    (c : H.ConnectedComponent) {a b : W_g} (ha : a ∈ c) (p : H.Walk a b) :
    ∀ z ∈ p.support, z ∈ c := by
  induction p with
  | nil => intro z hz; simp only [Walk.support_nil, List.mem_singleton] at hz; subst hz; exact ha
  | @cons x y t hxy q ih =>
    intro z hz; rw [Walk.support_cons, List.mem_cons] at hz
    have hy : y ∈ c := (ConnectedComponent.eq.mpr hxy.reachable).symm.trans ha
    rcases hz with rfl | hz
    · exact ha
    · exact ih hy z hz

private lemma component_edist_eq {W_g : Type*} {H : SimpleGraph W_g}
    (c : H.ConnectedComponent) {x y : W_g} (hx : x ∈ c) (hy : y ∈ c) :
    (H.induce {z : W_g | z ∈ c}).edist ⟨x, hx⟩ ⟨y, hy⟩ = H.edist x y := by
  refine le_antisymm ?_ ?_
  · rw [H.edist_eq_sInf]; refine le_sInf ?_; rintro _ ⟨p, rfl⟩
    let p' : (H.induce {z : W_g | z ∈ c}).Walk ⟨x, hx⟩ ⟨y, hy⟩ :=
      p.induce {z : W_g | z ∈ c} (component_walk_supp_mem c hx p)
    exact (edist_le p').trans_eq (by rw [walk_length_induce])
  · rw [edist_eq_sInf]; refine le_sInf ?_; rintro _ ⟨p, rfl⟩
    exact (edist_le (p.map (Embedding.induce {z : W_g | z ∈ c}).toHom)).trans_eq
      (by rw [Walk.length_map])

private lemma component_preimage_edist_eq {V W_g : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W_g} {L C : ℕ} {φ : V → W_g} (hφ : G.IsNatGraphQuasiIsometry H L C φ)
    (c : H.ConnectedComponent) {u v : V} (hu : φ u ∈ c) (hv : φ v ∈ c) :
    (G.induce {x : V | φ x ∈ c}).edist ⟨u, hu⟩ ⟨v, hv⟩ = G.edist u v := by
  classical
  refine le_antisymm ?_ ?_
  · rw [G.edist_eq_sInf]; refine le_sInf ?_; rintro _ ⟨p, rfl⟩
    have hsupp : ∀ z ∈ p.support, φ z ∈ c := fun z hz ↦
      (ConnectedComponent.eq.mpr (hφ.reachable_iff.mp ⟨p.takeUntil z hz⟩)).symm.trans hu
    exact (edist_le (p.induce _ hsupp)).trans_eq (by rw [walk_length_induce])
  · rw [edist_eq_sInf]; refine le_sInf ?_; rintro _ ⟨p, rfl⟩
    exact (edist_le (p.map (Embedding.induce {x : V | φ x ∈ c}).toHom)).trans_eq
      (by rw [Walk.length_map])

/-- Componentwise reduction for surjective quasi-isometries: if a graph property `P` is hereditary
and `(C', W)` works for all connected `H` satisfying `P`, then the same `(C', W)` works for all
possibly disconnected `H` satisfying `P`. -/
lemma component_reduce {L C C' W : ℕ}
    (P : ∀ {W_g : Type u}, SimpleGraph W_g → Prop)
    (hP_ind : ∀ {W_g : Type u} (H : SimpleGraph W_g) (S : Set W_g), P H → P (H.induce S))
    (hconn : ∀ {V : Type v} {W_g : Type u} {G : SimpleGraph V} {H : SimpleGraph W_g}
      {φ : V → W_g},
      H.Connected → P H → Function.Surjective φ → G.IsNatGraphQuasiIsometry H L C φ →
      ∃ w : Sym2 W_g → ℕ, HasWeightSizeLe H w W ∧ G.IsWeightedGraphQuasiIsometry H w 1 C' φ)
    {V : Type v} {W_g : Type u} {G : SimpleGraph V} {H : SimpleGraph W_g} {φ : V → W_g}
    (hPH : P H) (hsurj : Function.Surjective φ) (hφ : G.IsNatGraphQuasiIsometry H L C φ) :
    ∃ w : Sym2 W_g → ℕ, HasWeightSizeLe H w W ∧ G.IsWeightedGraphQuasiIsometry H w 1 C' φ := by
  classical
  let Sc (c : H.ConnectedComponent) : Set W_g := {x : W_g | x ∈ c}
  let Tc (c : H.ConnectedComponent) : Set V := {x : V | φ x ∈ c}
  let Hc (c : H.ConnectedComponent) : SimpleGraph ↥(Sc c) := H.induce (Sc c)
  let Gc (c : H.ConnectedComponent) : SimpleGraph ↥(Tc c) := G.induce (Tc c)
  let φc (c : H.ConnectedComponent) : ↥(Tc c) → ↥(Sc c) := fun x ↦ ⟨φ x.1, x.2⟩
  have hcomp_ex : ∀ c : H.ConnectedComponent,
      ∃ wc : Sym2 ↥(Sc c) → ℕ,
        HasWeightSizeLe (Hc c) wc W ∧
          (Gc c).IsWeightedGraphQuasiIsometry (Hc c) wc 1 C' (φc c) := by
    intro c
    have hHc_conn : (Hc c).Connected := by
      obtain ⟨x₀, hx₀⟩ := Quot.exists_rep c
      rw [SimpleGraph.connected_iff]
      refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨x₀, hx₀⟩⟩⟩
      have hlt : (Hc c).edist ⟨x, hx⟩ ⟨y, hy⟩ < ⊤ := by
        rw [component_edist_eq c hx hy]
        have hreach : H.Reachable x y := ConnectedComponent.exact (hx.trans hy.symm)
        exact (edist_ne_top_iff_reachable.mpr hreach).lt_top
      exact reachable_of_edist_ne_top hlt.ne
    have hφc_surj : Function.Surjective (φc c) := fun ⟨y, hy⟩ ↦ by
      obtain ⟨x, rfl⟩ := hsurj y
      exact ⟨⟨x, hy⟩, rfl⟩
    have hφc_qi : (Gc c).IsNatGraphQuasiIsometry (Hc c) L C (φc c) := by
      rw [isNatGraphQuasiIsometry_iff]
      refine ⟨fun u v huv ↦ ?_, fun u v huv ↦ ?_, fun y ↦ ?_⟩
      · change (G.induce {x : V | φ x ∈ c}).edist ⟨u.1, u.2⟩ ⟨v.1, v.2⟩ < ⊤ at huv
        change (H.induce {z : W_g | z ∈ c}).edist ⟨φ u.1, u.2⟩ ⟨φ v.1, v.2⟩ ≤
          (L : ℕ∞) * (G.induce {x : V | φ x ∈ c}).edist ⟨u.1, u.2⟩ ⟨v.1, v.2⟩ + C
        rw [component_preimage_edist_eq hφ c u.2 v.2] at huv ⊢
        rw [component_edist_eq c u.2 v.2]
        exact (isNatGraphQuasiIsometry_iff.mp hφ).1 u.1 v.1 huv
      · change (H.induce {z : W_g | z ∈ c}).edist ⟨φ u.1, u.2⟩ ⟨φ v.1, v.2⟩ < ⊤ at huv
        change (G.induce {x : V | φ x ∈ c}).edist ⟨u.1, u.2⟩ ⟨v.1, v.2⟩ ≤
          (L : ℕ∞) * (H.induce {z : W_g | z ∈ c}).edist ⟨φ u.1, u.2⟩ ⟨φ v.1, v.2⟩ + C
        rw [component_edist_eq c u.2 v.2] at huv ⊢
        rw [component_preimage_edist_eq hφ c u.2 v.2]
        exact (isNatGraphQuasiIsometry_iff.mp hφ).2.1 u.1 v.1 huv
      · obtain ⟨x, hx⟩ := hφc_surj y
        exact ⟨x, by simp [hx]⟩
    exact hconn hHc_conn (hP_ind H _ hPH) hφc_surj hφc_qi
  let wc (c : H.ConnectedComponent) : Sym2 ↥(Sc c) → ℕ := (hcomp_ex c).choose
  have hwc_spec (c : H.ConnectedComponent) := (hcomp_ex c).choose_spec
  have hwc_congr : ∀ {c₁ c₂ : H.ConnectedComponent} (hc : c₁ = c₂)
      {a₁ a₂ : W_g} (ha₁ : a₁ ∈ Sc c₁) (ha₂ : a₂ ∈ Sc c₂)
      {b₁ b₂ : W_g} (hb₁ : b₁ ∈ Sc c₁) (hb₂ : b₂ ∈ Sc c₂),
      a₁ = a₂ → b₁ = b₂ →
      wc c₁ s(⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩) = wc c₂ s(⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩) := by
    rintro c _ rfl a _ ha₁ ha₂ b _ hb₁ hb₂ rfl rfl; rfl
  let w : Sym2 W_g → ℕ := Sym2.lift
    ⟨fun x y ↦ if h : H.connectedComponentMk x = H.connectedComponentMk y then
        wc (H.connectedComponentMk x) s(⟨x, rfl⟩, ⟨y, h.symm⟩)
      else 0,
     fun x y ↦ by
      dsimp only
      by_cases h1 : H.connectedComponentMk x = H.connectedComponentMk y
      · have h2 : H.connectedComponentMk y = H.connectedComponentMk x := h1.symm
        split_ifs
        exact (hwc_congr h1 rfl h2.symm h1.symm rfl rfl rfl).trans (by rw [Sym2.eq_swap])
      · have h2 : H.connectedComponentMk y ≠ H.connectedComponentMk x := fun h ↦ h1 h.symm
        split_ifs
        rfl⟩
  have hw_eq : ∀ {c : H.ConnectedComponent} {x y : W_g} (hx : x ∈ c) (hy : y ∈ c),
      w s(x, y) = wc c s(⟨x, hx⟩, ⟨y, hy⟩) := by
    intro c x y hx hy
    have hxy : H.connectedComponentMk x = H.connectedComponentMk y := hx.trans hy.symm
    change (if h : H.connectedComponentMk x = H.connectedComponentMk y then
      wc (H.connectedComponentMk x) s(⟨x, rfl⟩, ⟨y, h.symm⟩) else 0) = _
    split_ifs
    exact hwc_congr hx rfl hx _ hy rfl rfl
  have hwalk_wt : ∀ (c : H.ConnectedComponent) {x y : W_g} (hx : x ∈ c) (hy : y ∈ c),
      H.edistWeight w x y = (Hc c).edistWeight (wc c) ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro c x y hx hy
    have hwalk_map : ∀ {a b : ↥(Sc c)} (p : (Hc c).Walk a b),
        (p.map (Embedding.induce (Sc c)).toHom).natWeight w = p.natWeight (wc c) := by
      intro a b p; induction p with
      | nil => simp
      | @cons a b d hab q ih =>
        rw [Walk.map_cons, Walk.natWeight_cons, Walk.natWeight_cons, ih]
        congr 1
        exact hw_eq a.2 b.2
    have hwalk_ind : ∀ {a b : W_g} (p : H.Walk a b) (ha : a ∈ c),
        (p.induce (Sc c) (component_walk_supp_mem c ha p)).natWeight (wc c) = p.natWeight w := by
      intro a b p; induction p with
      | nil => intro ha; simp
      | @cons a b d hab q ih =>
        intro ha
        have hb : b ∈ c := (ConnectedComponent.eq.mpr hab.reachable).symm.trans ha
        rw [Walk.induce_cons, Walk.natWeight_cons, Walk.natWeight_cons, hw_eq ha hb, ih hb]
    refine le_antisymm ?_ ?_
    · rw [edistWeight_def (G := Hc c)]; refine le_iInf fun p ↦ ?_
      exact (H.edistWeight_le_natWeight w (p.map (Embedding.induce (Sc c)).toHom)).trans_eq
        (by rw [hwalk_map p])
    · rw [edistWeight_def (G := H)]; refine le_iInf fun p ↦ ?_
      exact ((Hc c).edistWeight_le_natWeight (wc c)
        (p.induce (Sc c) (component_walk_supp_mem c hx p))).trans_eq (by rw [hwalk_ind p hx])
  refine ⟨w, (hasWeightSizeLe_iff).mpr fun e he ↦ ?_,
      isWeightedGraphQuasiIsometry_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · induction e using Sym2.ind with
    | _ x y =>
      have hxy : H.Adj x y := he
      have hx : x ∈ H.connectedComponentMk x := rfl
      have hy : y ∈ H.connectedComponentMk x := (ConnectedComponent.eq.mpr hxy.reachable).symm
      rw [hw_eq hx hy]
      exact (hasWeightSizeLe_iff.mp (hwc_spec _).1) s(⟨x, hx⟩, ⟨y, hy⟩) hxy
  · intro u v huv
    let c := H.connectedComponentMk (φ u)
    have hru : H.Reachable (φ u) (φ v) :=
      hφ.reachable_iff.mp (edist_ne_top_iff_reachable.mp huv.ne)
    have hu : φ u ∈ c := rfl
    have hv : φ v ∈ c := (ConnectedComponent.eq.mpr hru).symm
    rw [hwalk_wt c hu hv, ← component_preimage_edist_eq hφ c hu hv]
    have hlt : (Gc c).edist ⟨u, hu⟩ ⟨v, hv⟩ < ⊤ := by
      rw [component_preimage_edist_eq hφ c hu hv]; exact huv
    exact (isWeightedGraphQuasiIsometry_iff.mp (hwc_spec c).2).1 ⟨u, hu⟩ ⟨v, hv⟩ hlt
  · intro u v huv
    let c := H.connectedComponentMk (φ u)
    have hru : H.Reachable (φ u) (φ v) := edistWeight_lt_top_iff.mp huv
    have hu : φ u ∈ c := rfl
    have hv : φ v ∈ c := (ConnectedComponent.eq.mpr hru).symm
    rw [hwalk_wt c hu hv] at huv ⊢
    rw [← component_preimage_edist_eq hφ c hu hv]
    exact (isWeightedGraphQuasiIsometry_iff.mp (hwc_spec c).2).2.1 ⟨u, hu⟩ ⟨v, hv⟩ huv
  · intro y; obtain ⟨v, rfl⟩ := hsurj y; exact ⟨v, by simp⟩

/-- Base case `k = 0` of `weightedline` (`as2.tex:250-254`), using `hasLinewidthLe_zero_iff`
(`H = ⊥`). -/
lemma weightedline_zero (L C : ℕ) {V : Type v} {W_g : Type u} {G : SimpleGraph V}
    {H : SimpleGraph W_g} {φ : V → W_g} (hH0 : H.HasLinewidthLe 0)
    (hφ : G.IsNatGraphQuasiIsometry H L C φ) :
    ∃ w : Sym2 W_g → ℕ, HasWeightSizeLe H w 0 ∧ G.IsWeightedGraphQuasiIsometry H w 1 C φ := by
  rw [hasLinewidthLe_zero_iff] at hH0; subst hH0
  have bot_reachable_eq : ∀ {a b : W_g}, (⊥ : SimpleGraph W_g).Reachable a b → a = b := by
    rintro a b ⟨p⟩; cases p with | nil => rfl | cons h _ => exact h.elim
  have hed : ∀ x y : W_g, (⊥ : SimpleGraph W_g).edistWeight (fun _ ↦ 0) x y =
      (⊥ : SimpleGraph W_g).edist x y := fun x y ↦ by
    rcases eq_or_ne x y with rfl | hne
    · simp
    · have hnr : ¬ (⊥ : SimpleGraph W_g).Reachable x y := fun h ↦ hne (bot_reachable_eq h)
      rw [edistWeight_eq_top_iff.mpr hnr, edist_eq_top_of_not_reachable hnr]
  refine ⟨fun _ ↦ 0, (hasWeightSizeLe_iff).mpr fun _ he ↦ absurd he (by simp),
      isWeightedGraphQuasiIsometry_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · intro u v huv
    rw [hed]
    have hφ_eq : φ u = φ v :=
      bot_reachable_eq (hφ.reachable_iff.mp (edist_ne_top_iff_reachable.mp huv.ne))
    rw [hφ_eq]; simp
  · intro u v huv
    rw [hed] at huv
    have hφ_eq : φ u = φ v := bot_reachable_eq (edist_ne_top_iff_reachable.mp huv.ne)
    have hb := (isNatGraphQuasiIsometry_iff.mp hφ).2.1 u v (by simp [hφ_eq])
    simpa [hed, hφ_eq] using hb
  · intro y; simpa [hed] using (isNatGraphQuasiIsometry_iff.mp hφ).2.2 y

/-- Finite-graph specialization of `weightedline` (`as2.tex:913-914`), proved directly from
`reducetosur`, `component_reduce`, `finiteend` (`4.3`), and `halfinduct_of_class` (`4.1`) without
using the infinite Section 6 spanning-geodesic construction (`addgeo0`). -/
theorem weightedline_finite (L C k : ℕ) :
    ∃ C' W : ℕ,
      ∀ {V : Type v} {W_g : Type u} [Finite W_g] {G : SimpleGraph V} {H : SimpleGraph W_g}
        {φ : V → W_g},
        H.HasLinewidthLe k → G.IsNatGraphQuasiIsometry H L C φ →
        ∃ w : Sym2 W_g → ℕ, HasWeightSizeLe H w W ∧ G.IsWeightedGraphQuasiIsometry H w 1 C' φ := by
  induction k generalizing L C with
  | zero =>
    exact ⟨C, 0, fun hH0 hφ ↦ weightedline_zero L C hH0 hφ⟩
  | succ k ih =>
    let C_eff : ℕ := max (max ((2 * C + 1) * L) C + 1) 2
    have hC_eff_1 : 1 ≤ C_eff := by omega
    have hD_pos : 1 ≤ C_eff ^ 2 := by nlinarith
    have hih' : ∀ c₁ : ℕ, 1 ≤ c₁ → ∃ C'' : ℕ,
        ∀ {V : Type v} {W_g : Type u} {G : SimpleGraph V} {H : SimpleGraph W_g} {φ : V → W_g},
          (H.HasLinewidthLe ((k + 1) - 1) ∧ Finite W_g) →
          G.IsNatGraphQuasiIsometry H (c₁ - 1) c₁ φ →
          ∃ w : Sym2 W_g → ℕ, HasWeightSizeLe H w C'' ∧
            G.IsWeightedGraphQuasiIsometry H w 1 C'' φ := by
      intro c₁ _
      obtain ⟨C'₁, W₁, hW₁⟩ := ih (c₁ - 1) c₁
      refine ⟨max C'₁ W₁, fun ⟨hlw, hfin⟩ hφ ↦ ?_⟩
      obtain ⟨w, hw1, hw2⟩ := hW₁ hlw hφ
      exact ⟨w, hw1.mono (le_max_right _ _), hw2.mono le_rfl (le_max_left _ _)⟩
    obtain ⟨C', hC'⟩ := halfinduct_of_class.{u, v, u} (show 1 ≤ k + 1 by omega)
      (fun {W_g} _ ↦ Finite W_g) (fun _ _ _ ↦ Subtype.finite) hih' C_eff (C_eff ^ 2)
      hC_eff_1 hD_pos
    refine ⟨C', C', fun {V W_g _ G H φ} hH_lw hφ ↦ ?_⟩
    obtain ⟨H₁, φ₁, hH₁_lw, hφ₁_surj, hφ₁_qi, hback⟩ := reducetosur_aux hH_lw hφ
    have hfin₁ : Finite ↥(Set.range φ) := Subtype.finite
    have hcomp := component_reduce (L := (2 * C + 1) * L) (C := C) (C' := C') (W := C')
      (fun {W'} H' ↦ H'.HasLinewidthLe (k + 1) ∧ Finite W')
      (fun H' S ⟨h1, h2⟩ ↦ ⟨h1.induce S, Subtype.finite⟩)
      (fun {V' W' G' H' φ'} hH'_conn ⟨hH'_lw, hfin'⟩ hsurj' hqi' ↦ by
        have hG'_conn : G'.Connected := hqi'.connected_iff.mpr hH'_conn
        let _ : Nonempty W' := hH'_conn.nonempty
        obtain ⟨T', _, _, B', hB'_nn, hB'_w⟩ := hH'_lw.exists_nowhereNull
        have hqi'_eff : G'.IsNatGraphQuasiIsometry H' (C_eff - 1) C_eff φ' :=
          hqi'.mono (by omega) (by omega)
        obtain ⟨I, P, hP, hnear⟩ := finiteend hG'_conn hC_eff_1 hqi'_eff hsurj' hB'_nn hB'_w
        exact hC' P hfin' hqi'_eff hB'_w hP hnear)
      ⟨hH₁_lw, hfin₁⟩ hφ₁_surj hφ₁_qi
    obtain ⟨w₁, hw₁_size, hw₁_qi⟩ := hcomp
    exact hback C' C' w₁ hw₁_size hw₁_qi

end ComponentsAndFinite

end Papers.arxiv_2509_09031
