module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demian Banakh, Lorenzo Ciardo, Marcin
   Kozik, Jan Tułowiecki, "Classical Simulation of Quantum CSP Strategies", arXiv:2503.23206
   (v1), https://arxiv.org/abs/2503.23206v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23206.KochenSpeckerGenDichotomy

/-!
# General-$n$ Exact-One Private-Ray Theorem ($\mathbf{K}_n^d$, $d, n \ge 3$)

This module completes the general-$n$ exact-one ray classification of `KochenSpeckerGenRays.lean`
and `KochenSpeckerGenDichotomy.lean`:

1. **Case 2b (`|U₀|, |U₁| ≥ 3`)**: rules out two `HasPrivateColumnExtra` rays when both
   unsatisfied-column sets have cardinality `≥ 3` (`not_two_priv_U_ge_three`).
2. **At Most One Private Ray on $\mathbf{K}_n^3$ ($n \ge 3$)**: combines Case 2a
   (`not_two_priv_of_U_eq_two`) and Case 2b to prove `not_two_priv_rays_of_kn_cube`.

## Main declarations

- `Papers.arxiv_2503_23206.not_two_priv_rays_of_kn_cube`
-/

public section

namespace Papers.arxiv_2503_23206

/-! ## Section 1: Case 2b (`|U₀|, |U₁| ≥ 3`) for Two Private Rays -/

private lemma not_two_priv_U_ge_three {n : ℕ} (hn : 3 ≤ n)
    (c : (Fin 3 → Fin n) → Fin (2 * n - 2))
    (hc_adj : ∀ u v : Fin 3 → Fin n, (∀ k : Fin 3, u k ≠ v k) → c u ≠ c v)
    (hc_const : ∀ a : Fin n, c (fun _ => a) = Fin.castLE (by omega) a)
    (P0 : PrivateRayDecomposition n (knRayTable c 0))
    (P1 : PrivateRayDecomposition n (knRayTable c 1))
    (hU0 : 3 ≤ P0.U.card) (hU1 : 3 ≤ P1.U.card) : False := by
  classical
  have hg0 := validRayPair_of_kn_cube hn c hc_adj hc_const 0
  have hg1 := validRayPair_of_kn_cube hn c hc_adj hc_const 1
  let g : Fin 2 → Fin n → Fin n → Fin (2 * n - 2) := fun i =>
    if i = 0 then knRayTable c 0 else knRayTable c 1
  let P_of : (i : Fin 2) → PrivateRayDecomposition n (g i) := fun i =>
    match i with
    | ⟨0, _⟩ => P0
    | ⟨1, _⟩ => P1
  have hg_valid : ∀ i : Fin 2, ValidRayPair hn (g i) := fun i => by
    fin_cases i
    · exact hg0
    · exact hg1
  have hU_ge3 : ∀ i : Fin 2, 3 ≤ (P_of i).U.card := fun i => by
    fin_cases i
    · exact hU0
    · exact hU1
  have hg_cross : ∀ {i : Fin 2} {a₀ b₀ a₁ b₁ : Fin n},
      a₀ ≠ b₁ → b₀ ≠ a₁ → b₀ ≠ b₁ → g i a₀ b₀ ≠ g (1 - i) a₁ b₁ := by
    intro i a₀ b₀ a₁ b₁ ha hb hbb
    fin_cases i
    · exact validRayPair_cross_of_kn_cube c hc_adj (by decide : (0 : Fin 3) ≠ 1) ha hb hbb
    · exact validRayPair_cross_of_kn_cube c hc_adj (by decide : (1 : Fin 3) ≠ 0) ha hb hbb
  let L : Fin 2 → Finset (Fin (2 * n - 2)) := fun i => (P_of i).E_priv ∪ (P_of i).LR
  have hE_disj_LR : ∀ i : Fin 2, Disjoint (P_of i).E_priv (P_of i).LR := fun i => by
    rw [Finset.disjoint_left]
    intro e heE heLR
    exact (Finset.mem_sdiff.mp ((P_of i).M_def ▸ (P_of i).LR_sub_M heLR)).2 heE
  let owner : (i : Fin 2) → Fin (2 * n - 2) → Fin n := fun i e =>
    if h : ∃ a ∈ PSet n (g i), (P_of i).φ a = e then Classical.choose h else (P_of i).ownerLR e
  have howner_φ : ∀ (i : Fin 2) {a : Fin n}, a ∈ PSet n (g i) →
      owner i ((P_of i).φ a) = a := fun i a haP => by
    have hex : ∃ a' ∈ PSet n (g i), (P_of i).φ a' = (P_of i).φ a := ⟨a, haP, rfl⟩
    simp only [owner, hex, ↓reduceDIte]
    have hsp := Classical.choose_spec hex
    exact (P_of i).φ_inj hsp.1 haP hsp.2
  have howner_LR : ∀ (i : Fin 2) {e : Fin (2 * n - 2)}, e ∈ (P_of i).LR →
      owner i e = (P_of i).ownerLR e := fun i e he => by
    have hno : ¬ ∃ a ∈ PSet n (g i), (P_of i).φ a = e := by
      rintro ⟨a, haP, haEq⟩
      have heE : e ∈ (P_of i).E_priv := haEq ▸ (P_of i).φ_in_E a haP
      exact (Finset.mem_sdiff.mp ((P_of i).M_def ▸ (P_of i).LR_sub_M he)).2 heE
    simp only [owner, hno, ↓reduceDIte]
  have hL_row_part : ∀ (i : Fin 2) (e : Fin (2 * n - 2)) (a b : Fin n),
      a ≠ b → g i a b = e → e ∈ L i → owner i e = a := fun i e a b hab hEq heL => by
    rcases (P_of i).row_owner_eq_of_mem hab hEq heL with ⟨haP, hφ | ⟨hMP, ho⟩⟩ | ⟨_, hMR, ho⟩
    · rw [hφ, howner_φ i haP]
    · have hL' := (Finset.mem_filter.mp ((P_of i).M_P_def ▸ hMP)).1
      rw [howner_LR i hL', ho]
    · have hL' := (Finset.mem_filter.mp ((P_of i).M_R_def ▸ hMR)).1
      rw [howner_LR i hL', ho]
  let L_of : Fin 2 → Fin n → Finset (Fin (2 * n - 2)) := fun i a =>
    (L i).filter fun e => owner i e = a
  let M_of : Fin 2 → Fin n → Finset (Fin (2 * n - 2)) := fun i a =>
    (P_of i).LR.filter fun e => owner i e = a
  let m : Fin 2 → Fin n → ℕ := fun i a => (M_of i a).card
  let B_cols : Fin 2 → Fin (2 * n - 2) → Finset (Fin n) := fun i e =>
    (P_of i).U.filter fun b => b ≠ owner i e ∧ g i (owner i e) b = e
  let deg : Fin 2 → Fin (2 * n - 2) → ℕ := fun i e => (B_cols i e).card
  have hL_of_P_split : ∀ (i : Fin 2) {a : Fin n}, a ∈ PSet n (g i) →
      (L_of i a).card = 1 + m i a := fun i a haP => by
    have hMP_eq : M_of i a = (P_of i).M_P.filter fun e => owner i e = a := by
      ext e
      simp only [M_of, (P_of i).M_P_def, Finset.mem_filter]
      constructor
      · rintro ⟨heLR, ho⟩
        exact ⟨⟨heLR, by rw [← howner_LR i heLR, ho]; exact haP⟩, ho⟩
      · rintro ⟨⟨heLR, _⟩, ho⟩
        exact ⟨heLR, ho⟩
    have hL_eq : L_of i a = insert ((P_of i).φ a) (M_of i a) := by
      ext e
      simp only [L_of, M_of, L, Finset.mem_filter, Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro ⟨heE | heLR, ho⟩
        · have heE' : e ∈ (PSet n (g i)).image (P_of i).φ := (P_of i).E_priv_eq ▸ heE
          rcases Finset.mem_image.mp heE' with ⟨a', ha'P, rfl⟩
          left
          have ha' : a' = a := by rw [← ho, howner_φ i ha'P]
          exact congrArg (P_of i).φ ha'
        · exact Or.inr ⟨heLR, ho⟩
      · rintro (rfl | ⟨heLR, ho⟩)
        · exact ⟨Or.inl ((P_of i).φ_in_E a haP), howner_φ i haP⟩
        · exact ⟨Or.inr heLR, ho⟩
    have hnot : (P_of i).φ a ∉ M_of i a := by
      intro hm
      exact Finset.disjoint_left.mp (hE_disj_LR i)
        ((P_of i).φ_in_E a haP) (Finset.mem_filter.mp hm).1
    rw [hL_eq, Finset.card_insert_of_notMem hnot, add_comm]
  have hL_of_R_eq : ∀ (i : Fin 2) {x : Fin n}, x ∈ RSet n (g i) →
      L_of i x = M_of i x := fun i x hxR => by
    ext e
    simp only [L_of, M_of, L, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨heE | heLR, ho⟩
      · have heE' : e ∈ (PSet n (g i)).image (P_of i).φ := (P_of i).E_priv_eq ▸ heE
        rcases Finset.mem_image.mp heE' with ⟨a', ha'P, rfl⟩
        have ha' : a' = x := by rw [← ho, howner_φ i ha'P]
        exact absurd (ha' ▸ hxR) (mem_PSet_iff a' |>.mp ha'P)
      · exact ⟨heLR, ho⟩
    · rintro ⟨heLR, ho⟩
      exact ⟨Or.inr heLR, ho⟩
  have hB_cols_sub : ∀ (i : Fin 2) (e : Fin (2 * n - 2)),
      B_cols i e ⊆ (P_of i).U.erase (owner i e) := fun i e b hb =>
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hb).2.1, (Finset.mem_filter.mp hb).1⟩
  have hB_cols_disj_row : ∀ (i : Fin 2) (a : Fin n) {e₁ e₂ : Fin (2 * n - 2)},
      e₁ ∈ L_of i a → e₂ ∈ L_of i a → e₁ ≠ e₂ →
      Disjoint (B_cols i e₁) (B_cols i e₂) := by
    intro i a e₁ e₂ he1 he2 hne
    have ho1 : owner i e₁ = a := (Finset.mem_filter.mp he1).2
    have ho2 : owner i e₂ = a := (Finset.mem_filter.mp he2).2
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    have h1 := (Finset.mem_filter.mp hb1).2.2
    have h2 := (Finset.mem_filter.mp hb2).2.2
    rw [ho1] at h1; rw [ho2] at h2
    exact hne (h1.symm.trans h2)
  have hP_row_maps : ∀ (i : Fin 2) {a : Fin n}, a ∈ PSet n (g i) →
      ∀ b ∈ (P_of i).U.erase a, g i a b ∈ L_of i a := by
    intro i a haP b hb
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    have hbU : b ∈ (P_of i).U := (Finset.mem_erase.mp hb).2
    have hbC : b ∉ CSet n (g i) := fun h =>
      (Finset.mem_sdiff.mp ((P_of i).U_def ▸ hbU)).2 (Finset.mem_union_left _ h)
    have hex : g i a b ∈ extraColors n := by
      rcases validRayPair_value_dichotomy (hg_valid i) hba.symm with ha_eq | hb_eq | hex
      · exact absurd ((mem_RSet_iff a).mpr ⟨b, hba, ha_eq⟩) (mem_PSet_iff a |>.mp haP)
      · exact absurd ((mem_CSet_iff b).mpr ⟨a, hba.symm, hb_eq⟩) hbC
      · exact hex
    have hEL := (P_of i).extra_not_CL_of_U hba.symm hbU hex
    exact Finset.mem_filter.mpr ⟨hEL, hL_row_part i _ a b hba.symm rfl hEL⟩
  have hP_row_sum : ∀ (i : Fin 2) {a : Fin n}, a ∈ PSet n (g i) →
      (∑ e ∈ L_of i a, deg i e) = ((P_of i).U.erase a).card := by
    intro i a haP
    have hbiUnion_eq : (L_of i a).biUnion (B_cols i) = (P_of i).U.erase a := by
      ext b
      rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨e, heL, hbB⟩
        rw [← (Finset.mem_filter.mp heL).2]
        exact hB_cols_sub i e hbB
      · intro hb
        refine ⟨g i a b, hP_row_maps i haP b hb, Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩⟩
        · exact (Finset.mem_erase.mp hb).2
        · rw [(Finset.mem_filter.mp (hP_row_maps i haP b hb)).2]
          exact (Finset.mem_erase.mp hb).1
        · rw [(Finset.mem_filter.mp (hP_row_maps i haP b hb)).2]
    rw [← hbiUnion_eq, Finset.card_biUnion]
    intro e₁ he1 e₂ he2 hne
    exact hB_cols_disj_row i a he1 he2 hne
  have hR_cap_row_maps : ∀ (i : Fin 2) {x : Fin n},
      x ∈ RSet n (g i) → x ∈ RSet n (g (1 - i)) →
      ∃ S : Finset (Fin n),
        ((P_of i).U.erase x).card ≤ S.card + 1 ∧
        (∀ b ∈ S, g i x b ∈ L_of i x) ∧
        S = ((P_of i).U.erase x).filter fun b => (g i x b).1 ≠ x.1 := by
    intro i x hxR hx_other
    let S := ((P_of i).U.erase x).filter fun b => (g i x b).1 ≠ x.1
    refine ⟨S, ?_, fun b hb => ?_, rfl⟩
    · let T := ((P_of i).U.erase x).filter fun b => (g i x b).1 = x.1
      have hT_le : T.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro b₁ hb1 b₂ hb2
        obtain ⟨y, hyx, hyEq⟩ := (mem_RSet_iff x).mp hx_other
        have hb1x : b₁ ≠ x := (Finset.mem_erase.mp (Finset.mem_filter.mp hb1).1).1
        have hb2x : b₂ ≠ x := (Finset.mem_erase.mp (Finset.mem_filter.mp hb2).1).1
        have g1 := (Finset.mem_filter.mp hb1).2
        have g2 := (Finset.mem_filter.mp hb2).2
        have hb1_eq : b₁ = y := by
          by_contra hne
          exact hg_cross hyx.symm hb1x hne (Fin.ext (g1.trans hyEq.symm))
        have hb2_eq : b₂ = y := by
          by_contra hne
          exact hg_cross hyx.symm hb2x hne (Fin.ext (g2.trans hyEq.symm))
        exact hb1_eq.trans hb2_eq.symm
      have hsp := Finset.card_filter_add_card_filter_not (s := (P_of i).U.erase x)
        (p := fun b => (g i x b).1 = x.1)
      have hS_eq : S = ((P_of i).U.erase x).filter (fun b => ¬ (g i x b).1 = x.1) := by
        ext b; simp [S]
      rw [← hS_eq] at hsp
      change T.card + S.card = ((P_of i).U.erase x).card at hsp
      omega
    · have hb1 := (Finset.mem_filter.mp hb).1
      have hbx : b ≠ x := (Finset.mem_erase.mp hb1).1
      have hbU : b ∈ (P_of i).U := (Finset.mem_erase.mp hb1).2
      have hne_x : (g i x b).1 ≠ x.1 := (Finset.mem_filter.mp hb).2
      have hbC : b ∉ CSet n (g i) := fun h =>
        (Finset.mem_sdiff.mp ((P_of i).U_def ▸ hbU)).2 (Finset.mem_union_left _ h)
      have hex : g i x b ∈ extraColors n := by
        rcases validRayPair_value_dichotomy (hg_valid i) hbx.symm with hx_eq | hb_eq | hex
        · exact absurd hx_eq hne_x
        · exact absurd ((mem_CSet_iff b).mpr ⟨x, hbx.symm, hb_eq⟩) hbC
        · exact hex
      have hEL := (P_of i).extra_not_CL_of_U hbx.symm hbU hex
      exact Finset.mem_filter.mpr ⟨hEL, hL_row_part i _ x b hbx.symm rfl hEL⟩
  have hR_cap_row_sum : ∀ (i : Fin 2) {x : Fin n},
      x ∈ RSet n (g i) → x ∈ RSet n (g (1 - i)) →
      ((P_of i).U.erase x).card - 1 ≤ ∑ e ∈ L_of i x, deg i e := by
    intro i x hxR hx_other
    obtain ⟨S, hS_ge, hS_maps, hS_eq⟩ := hR_cap_row_maps i hxR hx_other
    have hS_sub : S ⊆ (L_of i x).biUnion (B_cols i) := fun b hb => by
      have hbx : b ≠ x := by
        have := (Finset.mem_filter.mp (hS_eq ▸ hb)).1
        exact (Finset.mem_erase.mp this).1
      have hbU : b ∈ (P_of i).U := by
        have := (Finset.mem_filter.mp (hS_eq ▸ hb)).1
        exact (Finset.mem_erase.mp this).2
      have heL := hS_maps b hb
      refine Finset.mem_biUnion.mpr ⟨g i x b, heL, Finset.mem_filter.mpr ⟨hbU, ?_, ?_⟩⟩
      · rw [(Finset.mem_filter.mp heL).2]; exact hbx
      · rw [(Finset.mem_filter.mp heL).2]
    have hbi_eq : ((L_of i x).biUnion (B_cols i)).card = ∑ e ∈ L_of i x, deg i e :=
      Finset.card_biUnion fun e₁ he1 e₂ he2 hne => hB_cols_disj_row i x he1 he2 hne
    have hle := Finset.card_le_card hS_sub
    rw [hbi_eq] at hle
    omega
  have hR_cap_m_pos : ∀ (i : Fin 2) {x : Fin n},
      x ∈ RSet n (g i) → x ∈ RSet n (g (1 - i)) → 1 ≤ m i x := by
    intro i x hxR hx_other
    have hsum := hR_cap_row_sum i hxR hx_other
    have hU3 := hU_ge3 i
    have hUe : 2 ≤ ((P_of i).U.erase x).card := by
      by_cases hxU : x ∈ (P_of i).U
      · rw [Finset.card_erase_of_mem hxU]; omega
      · rw [Finset.erase_eq_of_notMem hxU]; omega
    by_contra hm0
    have hm_zero : m i x = 0 := by omega
    dsimp only [m] at hm_zero
    rw [Finset.card_eq_zero] at hm_zero
    have hL_empty : L_of i x = ∅ := by rw [hL_of_R_eq i hxR]; exact hm_zero
    rw [hL_empty, Finset.sum_empty] at hsum
    omega
  -- Cross-ray degree bound: if e ∈ L 0 ∩ L 1 then not (deg 0 e ≥ 3 ∧ deg 1 e ≥ 2).
  have hdeg_cross : ∀ {i : Fin 2} {e : Fin (2 * n - 2)},
      e ∈ L i → e ∈ L (1 - i) → ¬ (3 ≤ deg i e ∧ 2 ≤ deg (1 - i) e) := by
    intro i e he0 he1 ⟨hd0, hd1⟩
    let o0 := owner i e
    let o1 := owner (1 - i) e
    have ho_diff : ∀ b₀ ∈ B_cols i e, ∀ b₁ ∈ B_cols (1 - i) e,
        b₀ = o1 ∨ b₁ = o0 ∨ b₀ = b₁ := fun b₀ hb0 b₁ hb1 => by
      have hb0o := (Finset.mem_filter.mp hb0).2.1
      have hb1o := (Finset.mem_filter.mp hb1).2.1
      have hg0e := (Finset.mem_filter.mp hb0).2.2
      have hg1e := (Finset.mem_filter.mp hb1).2.2
      by_contra hno
      push Not at hno
      exact hg_cross hno.2.1.symm hno.1 hno.2.2 (hg0e.trans hg1e.symm)
    have hB0_er : 1 < ((B_cols i e).erase o1).card := by
      by_cases hmem : o1 ∈ B_cols i e
      · rw [Finset.card_erase_of_mem hmem]; change 1 < deg i e - 1; omega
      · rw [Finset.erase_eq_of_notMem hmem]; change 1 < deg i e; omega
    have hB1_er : 1 ≤ ((B_cols (1 - i) e).erase o0).card := by
      by_cases hmem : o0 ∈ B_cols (1 - i) e
      · rw [Finset.card_erase_of_mem hmem]; change 1 ≤ deg (1 - i) e - 1; omega
      · rw [Finset.erase_eq_of_notMem hmem]; change 1 ≤ deg (1 - i) e; omega
    rw [Finset.one_lt_card] at hB0_er
    obtain ⟨b₀, hb₀, b₀', hb₀', hb0_ne⟩ := hB0_er
    obtain ⟨b₁, hb₁⟩ := Finset.card_pos.mp hB1_er
    have hb₀_in : b₀ ∈ B_cols i e := Finset.mem_of_mem_erase hb₀
    have hb₀'_in : b₀' ∈ B_cols i e := Finset.mem_of_mem_erase hb₀'
    have hb₁_in : b₁ ∈ B_cols (1 - i) e := Finset.mem_of_mem_erase hb₁
    have h01 : b₀ = b₁ := by
      rcases ho_diff b₀ hb₀_in b₁ hb₁_in with h | h | h
      · exact absurd h (Finset.mem_erase.mp hb₀).1
      · exact absurd h (Finset.mem_erase.mp hb₁).1
      · exact h
    have h01' : b₀' = b₁ := by
      rcases ho_diff b₀' hb₀'_in b₁ hb₁_in with h | h | h
      · exact absurd h (Finset.mem_erase.mp hb₀').1
      · exact absurd h (Finset.mem_erase.mp hb₁).1
      · exact h
    exact hb0_ne (h01.trans h01'.symm)
  -- Partition `L i` and compare `|(L 0 ∩ L 1)|` against `B i` and `B1 i`.
  let R01 := RSet n (g 0) ∩ RSet n (g 1)
  let P01 := PSet n (g 0) ∩ PSet n (g 1)
  have hP01_disj_R01 : Disjoint P01 R01 := by
    rw [Finset.disjoint_left]
    intro x hxP hxR
    exact (mem_PSet_iff x |>.mp (Finset.mem_inter.mp hxP).1) (Finset.mem_inter.mp hxR).1
  have hR_sum_card : (RSet n (g 0)).card + (RSet n (g 1)).card = n + R01.card - P01.card := by
    have hPR0 : (PSet n (g 0)).card + (RSet n (g 0)).card = n := by
      rw [PSet_def, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin]
      have hle : (RSet n (g 0)).card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (RSet n (g 0))
      omega
    have hPR1 : (PSet n (g 1)).card + (RSet n (g 1)).card = n := by
      rw [PSet_def, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin]
      have hle : (RSet n (g 1)).card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (RSet n (g 1))
      omega
    have hRuR_eq : RSet n (g 0) ∪ RSet n (g 1) = Finset.univ \ P01 := by
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, P01,
        Finset.mem_inter, mem_PSet_iff]
      tauto
    have hP01_sub : P01 ⊆ Finset.univ := Finset.subset_univ _
    have hcard_un : (RSet n (g 0) ∪ RSet n (g 1)).card = n - P01.card := by
      rw [hRuR_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr hP01_sub,
        Finset.card_univ, Fintype.card_fin]
    have hi := Finset.card_union_add_card_inter (RSet n (g 0)) (RSet n (g 1))
    have hP01_le : P01.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ P01
    change (RSet n (g 0) ∪ RSet n (g 1)).card + R01.card = _ at hi
    omega
  have hE_add_M : ∀ i : Fin 2, (P_of i).E_priv.card + (P_of i).M.card = n - 2 := fun i => by
    rw [(P_of i).M_def, Finset.card_sdiff, Finset.inter_eq_left.mpr (P_of i).E_priv_sub,
      card_extraColors hn]
    have hle := Finset.card_le_card (P_of i).E_priv_sub
    rw [card_extraColors hn] at hle
    omega
  have hR_eq_M_add_2 : ∀ i : Fin 2, (RSet n (g i)).card = (P_of i).M.card + 2 := fun i => by
    have hPR : (PSet n (g i)).card + (RSet n (g i)).card = n := by
      rw [PSet_def, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin]
      have hle : (RSet n (g i)).card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (RSet n (g i))
      omega
    have := hE_add_M i
    rw [(P_of i).E_priv_card] at this
    omega
  have hM_split : ∀ i : Fin 2,
      (P_of i).M.card = (P_of i).M_P.card + (P_of i).M_R.card +
        (P_of i).Unused.card + (P_of i).CL.card := fun i => by
    have h1 := (P_of i).M_eq_union
    have hcard : (P_of i).M.card =
        (P_of i).LR.card + (P_of i).Unused.card + (P_of i).CL.card := by
      rw [h1, Finset.card_union_of_disjoint
        (Finset.disjoint_union_left.mpr ⟨(P_of i).LR_disj_CL, (P_of i).Unused_disj_CL⟩),
        Finset.card_union_of_disjoint (P_of i).LR_disj_Unused]
    have h2 := (P_of i).LR_card_split
    omega
  have hL_card : ∀ i : Fin 2,
      (L i).card = (PSet n (g i)).card + (P_of i).M_P.card + (P_of i).M_R.card := fun i => by
    dsimp [L]
    rw [Finset.card_union_of_disjoint (hE_disj_LR i), (P_of i).E_priv_card, (P_of i).LR_card_split]
    omega
  have h_MR_sum : ∀ i : Fin 2,
      (P_of i).M_R.card = ∑ x ∈ RSet n (g i), m i x := fun i => by
    have hbi : (P_of i).M_R = (RSet n (g i)).biUnion (M_of i) := by
      ext e
      rw [Finset.mem_biUnion]
      constructor
      · intro he
        have he' := Finset.mem_filter.mp ((P_of i).M_R_def ▸ he)
        refine ⟨(P_of i).ownerLR e, he'.2, Finset.mem_filter.mpr ⟨he'.1, howner_LR i he'.1⟩⟩
      · rintro ⟨x, hxR, heM⟩
        have heLR := (Finset.mem_filter.mp heM).1
        have ho := (Finset.mem_filter.mp heM).2
        rw [howner_LR i heLR] at ho
        rw [(P_of i).M_R_def, Finset.mem_filter]
        exact ⟨heLR, ho.symm ▸ hxR⟩
    rw [hbi, Finset.card_biUnion]
    intro x₁ _ x₂ _ hne
    change Disjoint (M_of i x₁) (M_of i x₂)
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hR01_le_MR : ∀ i : Fin 2, R01.card ≤ (P_of i).M_R.card := fun i => by
    have hsub : R01 ⊆ RSet n (g i) := by
      fin_cases i
      · exact Finset.inter_subset_left
      · exact Finset.inter_subset_right
    calc R01.card = ∑ _ ∈ R01, (1 : ℕ) := by simp
      _ ≤ ∑ x ∈ R01, m i x := Finset.sum_le_sum fun x hx => by
        have hx0 := (Finset.mem_inter.mp hx).1
        have hx1 := (Finset.mem_inter.mp hx).2
        fin_cases i
        · exact hR_cap_m_pos 0 hx0 (by simpa [g] using hx1)
        · exact hR_cap_m_pos 1 hx1 (by simpa [g] using hx0)
      _ ≤ ∑ x ∈ RSet n (g i), m i x := Finset.sum_le_sum_of_subset hsub
      _ = (P_of i).M_R.card := (h_MR_sum i).symm
  have hL_inter_ge :
      2 + P01.card + R01.card + (P_of 0).M_P.card + ((P_of 0).M_R.card - R01.card) +
        (P_of 1).M_P.card + ((P_of 1).M_R.card - R01.card) ≤ (L 0 ∩ L 1).card := by
    have hL_sub : ∀ i : Fin 2, L i ⊆ extraColors n := fun i e he => by
      rcases Finset.mem_union.mp he with hE | hLR
      · exact (P_of i).E_priv_sub hE
      · exact (Finset.mem_sdiff.mp ((P_of i).M_def ▸ (P_of i).LR_sub_M hLR)).1
    have hun_le : (L 0 ∪ L 1).card ≤ n - 2 :=
      (Finset.card_le_card (Finset.union_subset (hL_sub 0) (hL_sub 1))).trans
        (card_extraColors hn).le
    have hi := Finset.card_union_add_card_inter (L 0) (L 1)
    have hL0 := hL_card 0
    have hL1 := hL_card 1
    have hP0 := hR_eq_M_add_2 0
    have hP1 := hR_eq_M_add_2 1
    have hE0 := hE_add_M 0
    have hE1 := hE_add_M 1
    rw [(P_of 0).E_priv_card] at hE0
    rw [(P_of 1).E_priv_card] at hE1
    have hR0 := hR01_le_MR 0
    have hR1 := hR01_le_MR 1
    omega
  -- Define `B`, `B1`, `B2`, and `E22`.
  let B : Fin 2 → Finset (Fin (2 * n - 2)) := fun i => (L i).filter fun e => deg i e ≤ 2
  let B1 : Fin 2 → Finset (Fin (2 * n - 2)) := fun i => (L i).filter fun e => deg i e ≤ 1
  let B2 : Fin 2 → Finset (Fin (2 * n - 2)) := fun i => (L i).filter fun e => deg i e = 2
  let E22 : Finset (Fin (2 * n - 2)) := B2 0 ∩ B2 1
  have hB_split : ∀ i : Fin 2, B i = B1 i ∪ B2 i ∧ Disjoint (B1 i) (B2 i) := fun i => by
    refine ⟨?_, ?_⟩
    · ext e
      simp only [B, B1, B2, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨he, hle⟩
        rcases Nat.lt_or_eq_of_le hle with hlt | heq
        · exact Or.inl ⟨he, Nat.le_of_lt_succ hlt⟩
        · exact Or.inr ⟨he, heq⟩
      · rintro (⟨he, h⟩ | ⟨he, h⟩) <;> exact ⟨he, by omega⟩
    · rw [Finset.disjoint_left]
      intro e h1 h2
      have h1d := (Finset.mem_filter.mp h1).2
      have h2d := (Finset.mem_filter.mp h2).2
      omega
  have hL_inter_le_B : ∀ i : Fin 2,
      (L 0 ∩ L 1).card ≤ (B i).card + (B1 (1 - i)).card ∧
      (L 0 ∩ L 1).card ≤ (B1 i).card + E22.card + (B1 (1 - i)).card := by
    intro i
    have hsub1 : L 0 ∩ L 1 ⊆ B i ∪ B1 (1 - i) := by
      intro e he
      have he0 : e ∈ L i := by
        fin_cases i
        · exact (Finset.mem_inter.mp he).1
        · exact (Finset.mem_inter.mp he).2
      have he1 : e ∈ L (1 - i) := by
        fin_cases i
        · exact (Finset.mem_inter.mp he).2
        · exact (Finset.mem_inter.mp he).1
      rw [Finset.mem_union]
      by_cases hd0 : deg i e ≤ 2
      · exact Or.inl (Finset.mem_filter.mpr ⟨he0, hd0⟩)
      · right
        refine Finset.mem_filter.mpr ⟨he1, ?_⟩
        by_contra h2
        exact hdeg_cross he0 he1 ⟨by omega, by omega⟩
    have hsub2 : L 0 ∩ L 1 ⊆ (B1 i ∪ E22) ∪ B1 (1 - i) := by
      intro e he
      have he0 : e ∈ L i := by
        fin_cases i
        · exact (Finset.mem_inter.mp he).1
        · exact (Finset.mem_inter.mp he).2
      have he1 : e ∈ L (1 - i) := by
        fin_cases i
        · exact (Finset.mem_inter.mp he).2
        · exact (Finset.mem_inter.mp he).1
      simp only [Finset.mem_union, B1, B2, E22, Finset.mem_filter, Finset.mem_inter]
      by_cases hd0 : deg i e ≤ 1
      · exact Or.inl (Or.inl ⟨he0, hd0⟩)
      · by_cases hd1 : deg (1 - i) e ≤ 1
        · exact Or.inr ⟨he1, hd1⟩
        · have hnot0 : ¬ 3 ≤ deg i e := fun h3 => hdeg_cross he0 he1 ⟨h3, by omega⟩
          have hii : 1 - (1 - i) = i := by fin_cases i <;> rfl
          have he1' : e ∈ L (1 - (1 - i)) := hii.symm ▸ he0
          have hdeg_ge2 : 2 ≤ deg (1 - (1 - i)) e := by
            rw [hii]; omega
          have hnot1 : ¬ 3 ≤ deg (1 - i) e :=
            fun h3 => hdeg_cross he1 he1' ⟨h3, hdeg_ge2⟩
          have hd0_eq : deg i e = 2 := by omega
          have hd1_eq : deg (1 - i) e = 2 := by omega
          left; right
          fin_cases i
          · exact ⟨⟨he0, hd0_eq⟩, ⟨he1, hd1_eq⟩⟩
          · exact ⟨⟨he1, hd1_eq⟩, ⟨he0, hd0_eq⟩⟩
    exact ⟨(Finset.card_le_card hsub1).trans (Finset.card_union_le _ _),
      (Finset.card_le_card hsub2).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))⟩
  have hP_U_erase_ge : ∀ (i : Fin 2) {a : Fin n}, a ∈ PSet n (g i) →
      m i a + ((P_of i).M_P.card - m i a) + (P_of i).M_R.card + (P_of i).Unused.card +
        (if a ∈ (P_of i).U then (NSet n (g i)).card - 1 else (NSet n (g i)).card) + 2 ≤
          ((P_of i).U.erase a).card := by
    intro i a haP
    have hm_le : m i a ≤ (P_of i).M_P.card := by
      refine Finset.card_le_card fun e he => ?_
      have heLR := (Finset.mem_filter.mp he).1
      have ho := (Finset.mem_filter.mp he).2
      rw [(P_of i).M_P_def, Finset.mem_filter]
      exact ⟨heLR, by rw [← howner_LR i heLR, ho]; exact haP⟩
    have hge := (P_of i).U_card_ge
    by_cases haU : a ∈ (P_of i).U
    · have haN : a ∈ NSet n (g i) := by
        have haC : a ∉ CSet n (g i) := fun h =>
          (Finset.mem_sdiff.mp ((P_of i).U_def ▸ haU)).2 (Finset.mem_union_left _ h)
        exact Finset.mem_sdiff.mpr ⟨haP, haC⟩
      have hN_pos : 1 ≤ (NSet n (g i)).card := Finset.card_pos.mpr ⟨a, haN⟩
      rw [Finset.card_erase_of_mem haU]
      simp only [haU, ↓reduceIte]
      omega
    · rw [Finset.erase_eq_of_notMem haU]
      simp only [haU, ↓reduceIte]
      omega
  -- Step A: Bounds for every `a ∈ PSet n (g i)`.
  have hP_B1_le : ∀ (i : Fin 2) {a : Fin n}, a ∈ PSet n (g i) →
      (B1 i ∩ L_of i a).card ≤ m i a := by
    intro i a haP
    have hsub : B1 i ∩ L_of i a ⊆ L_of i a := Finset.inter_subset_right
    have hlt : (B1 i ∩ L_of i a).card < (L_of i a).card := by
      by_contra hge
      have heq_card : (B1 i ∩ L_of i a).card = (L_of i a).card :=
        le_antisymm (Finset.card_le_card hsub) (by omega)
      have heq : B1 i ∩ L_of i a = L_of i a :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have hsub_B1 : L_of i a ⊆ B1 i := by
        rw [← heq]; exact Finset.inter_subset_left
      have hsum_le : (∑ e ∈ L_of i a, deg i e) ≤ (L_of i a).card := by
        calc (∑ e ∈ L_of i a, deg i e) ≤ ∑ _ ∈ L_of i a, (1 : ℕ) :=
              Finset.sum_le_sum fun e he => (Finset.mem_filter.mp (hsub_B1 he)).2
          _ = (L_of i a).card := by simp
      have h1 := hP_row_sum i haP
      have h2 := hP_U_erase_ge i haP
      have h3 := hL_of_P_split i haP
      omega
    have h3 := hL_of_P_split i haP
    omega
  have hB1_add_B2_row : ∀ (i : Fin 2) (a : Fin n),
      (B i ∩ L_of i a).card = (B1 i ∩ L_of i a).card + (B2 i ∩ L_of i a).card := by
    intro i a
    have hdisj : Disjoint (B1 i ∩ L_of i a) (B2 i ∩ L_of i a) :=
      (hB_split i).2.mono Finset.inter_subset_left Finset.inter_subset_left
    have hun : B i ∩ L_of i a = (B1 i ∩ L_of i a) ∪ (B2 i ∩ L_of i a) := by
      ext e
      simp only [Finset.mem_inter, Finset.mem_union, (hB_split i).1]
      tauto
    rw [hun, Finset.card_union_of_disjoint hdisj]
  have hP_light_bound : ∀ (i : Fin 2) {a : Fin n}, a ∈ PSet n (g i) → L_of i a ⊆ B i →
      (B1 i ∩ L_of i a).card + (P_of i).M_P.card + (P_of i).M_R.card + (P_of i).Unused.card +
        (if a ∈ (P_of i).U then (NSet n (g i)).card - 1 else (NSet n (g i)).card) ≤ 2 * m i a := by
    intro i a haP hsubB
    have hsum_le : (∑ e ∈ L_of i a, deg i e) ≤
        (B1 i ∩ L_of i a).card + 2 * (B2 i ∩ L_of i a).card := by
      have hun : L_of i a = (B1 i ∩ L_of i a) ∪ (B2 i ∩ L_of i a) := by
        have hBs := (hB_split i).1
        ext e
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · intro he
          have heB := hsubB he
          rw [hBs, Finset.mem_union] at heB
          rcases heB with h1 | h2
          · exact Or.inl ⟨h1, he⟩
          · exact Or.inr ⟨h2, he⟩
        · rintro (⟨_, he⟩ | ⟨_, he⟩) <;> exact he
      have hdisj : Disjoint (B1 i ∩ L_of i a) (B2 i ∩ L_of i a) :=
        (hB_split i).2.mono Finset.inter_subset_left Finset.inter_subset_left
      have hsplit_sum : (∑ e ∈ L_of i a, deg i e) =
          (∑ e ∈ B1 i ∩ L_of i a, deg i e) + (∑ e ∈ B2 i ∩ L_of i a, deg i e) := by
        conv_lhs => rw [hun]
        exact Finset.sum_union hdisj
      have hs1 : (∑ e ∈ B1 i ∩ L_of i a, deg i e) ≤ (B1 i ∩ L_of i a).card := by
        calc (∑ e ∈ B1 i ∩ L_of i a, deg i e) ≤ ∑ _ ∈ B1 i ∩ L_of i a, (1 : ℕ) :=
              Finset.sum_le_sum fun e he => (Finset.mem_filter.mp (Finset.mem_inter.mp he).1).2
          _ = (B1 i ∩ L_of i a).card := by simp
      have hs2 : (∑ e ∈ B2 i ∩ L_of i a, deg i e) ≤ 2 * (B2 i ∩ L_of i a).card := by
        calc (∑ e ∈ B2 i ∩ L_of i a, deg i e) ≤ ∑ _ ∈ B2 i ∩ L_of i a, (2 : ℕ) :=
              Finset.sum_le_sum fun e he =>
                le_of_eq (Finset.mem_filter.mp (Finset.mem_inter.mp he).1).2
          _ = 2 * (B2 i ∩ L_of i a).card := by simp [mul_comm]
      omega
    have hB_eq : (B i ∩ L_of i a).card = (L_of i a).card := by
      rw [Finset.inter_eq_right.mpr hsubB]
    have hsplit1 := hB1_add_B2_row i a
    have hLsplit := hL_of_P_split i haP
    have hrow := hP_row_sum i haP
    have hU := hP_U_erase_ge i haP
    have hm_le : m i a ≤ (P_of i).M_P.card := by
      refine Finset.card_le_card fun e he => ?_
      have heLR := (Finset.mem_filter.mp he).1
      have ho := (Finset.mem_filter.mp he).2
      rw [(P_of i).M_P_def, Finset.mem_filter]
      exact ⟨heLR, by rw [← howner_LR i heLR, ho]; exact haP⟩
    omega
  -- Step B: Light rows and degree bounds.
  let LightP : Fin 2 → Finset (Fin n) := fun i => (PSet n (g i)).filter fun a => L_of i a ⊆ B i
  let R01_tight : Fin 2 → Finset (Fin n) := fun i =>
    R01.filter fun x => (B1 i ∩ L_of i x).card = m i x
  have hLightP_le_two : ∀ i : Fin 2, (LightP i).card ≤ 2 := by
    intro i
    by_cases hM0 : (P_of i).M_P.card + (P_of i).M_R.card = 0
    · have hm0 : ∀ a ∈ PSet n (g i), m i a = 0 := fun a _ => by
        have hle : m i a ≤ (P_of i).M_P.card := by
          refine Finset.card_le_card fun e he => ?_
          have heLR := (Finset.mem_filter.mp he).1
          have ho := (Finset.mem_filter.mp he).2
          rw [(P_of i).M_P_def, Finset.mem_filter]
          exact ⟨heLR, by rwa [← howner_LR i heLR, ho]⟩
        omega
      have hsub_N : LightP i ⊆ NSet n (g i) := by
        intro a ha
        have haP := (Finset.mem_filter.mp ha).1
        have hsub := (Finset.mem_filter.mp ha).2
        have hma : m i a = 0 := hm0 a haP
        by_cases haU : a ∈ (P_of i).U
        · have haC : a ∉ CSet n (g i) := fun h =>
            (Finset.mem_sdiff.mp ((P_of i).U_def ▸ haU)).2 (Finset.mem_union_left _ h)
          exact Finset.mem_sdiff.mpr ⟨haP, haC⟩
        · have hU3 := hU_ge3 i
          have hrow := hP_row_sum i haP
          have hL1 := hL_of_P_split i haP
          have h_le2 : (∑ e ∈ L_of i a, deg i e) ≤ 2 := by
            have he1 : (L_of i a).card = 1 := by omega
            obtain ⟨e0, he0⟩ := Finset.card_eq_one.mp he1
            rw [he0, Finset.sum_singleton]
            have he0B : e0 ∈ B i := hsub (by rw [he0]; simp)
            exact (Finset.mem_filter.mp he0B).2
          rw [hrow, Finset.erase_eq_of_notMem haU] at h_le2
          omega
      by_cases hE : (LightP i).Nonempty
      · obtain ⟨a, ha⟩ := hE
        have haP := (Finset.mem_filter.mp ha).1
        have hbd := hP_light_bound i haP (Finset.mem_filter.mp ha).2
        have hma : m i a = 0 := hm0 a haP
        have haU : a ∈ (P_of i).U := by
          by_contra hnotU
          have hrow := hP_row_sum i haP
          have hL1 := hL_of_P_split i haP
          have h_le2 : (∑ e ∈ L_of i a, deg i e) ≤ 2 := by
            have he1 : (L_of i a).card = 1 := by omega
            obtain ⟨e0, he0⟩ := Finset.card_eq_one.mp he1
            rw [he0, Finset.sum_singleton]
            exact (Finset.mem_filter.mp ((Finset.mem_filter.mp ha).2 (by rw [he0]; simp))).2
          have hU3 := hU_ge3 i
          rw [hrow, Finset.erase_eq_of_notMem hnotU] at h_le2
          omega
        simp only [haU, ↓reduceIte] at hbd
        exact (Finset.card_le_card hsub_N).trans (by omega)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hE]; simp
    · have hsum_light : (∑ a ∈ LightP i, ((P_of i).M_P.card + (P_of i).M_R.card)) ≤
          ∑ a ∈ LightP i, 2 * m i a :=
        Finset.sum_le_sum fun a ha => by
          have haP := (Finset.mem_filter.mp ha).1
          have hbd := hP_light_bound i haP (Finset.mem_filter.mp ha).2
          omega
      have hm_sum_le : (∑ a ∈ LightP i, m i a) ≤ (P_of i).M_P.card := by
        have hbi : (P_of i).M_P = (PSet n (g i)).biUnion (M_of i) := by
          ext e
          rw [Finset.mem_biUnion]
          constructor
          · intro he
            have he' := Finset.mem_filter.mp ((P_of i).M_P_def ▸ he)
            refine ⟨(P_of i).ownerLR e, he'.2, Finset.mem_filter.mpr ⟨he'.1, howner_LR i he'.1⟩⟩
          · rintro ⟨a, haP, heM⟩
            have heLR := (Finset.mem_filter.mp heM).1
            have ho := (Finset.mem_filter.mp heM).2
            rw [howner_LR i heLR] at ho
            rw [(P_of i).M_P_def, Finset.mem_filter]
            exact ⟨heLR, ho.symm ▸ haP⟩
        calc (∑ a ∈ LightP i, m i a) ≤ ∑ a ∈ PSet n (g i), m i a :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = ((PSet n (g i)).biUnion (M_of i)).card := by
            symm
            refine Finset.card_biUnion fun a₁ _ a₂ _ hne => ?_
            change Disjoint (M_of i a₁) (M_of i a₂)
            rw [Finset.disjoint_left]
            intro e h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          _ = (P_of i).M_P.card := by rw [← hbi]
      rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at hsum_light
      by_contra hgt
      have h3 : 3 ≤ (LightP i).card := by omega
      have hmul : 3 * ((P_of i).M_P.card + (P_of i).M_R.card) ≤
          (LightP i).card * ((P_of i).M_P.card + (P_of i).M_R.card) :=
        Nat.mul_le_mul_right _ h3
      omega
  -- Bound `|B i|` and `|B1 i|`.
  have hB_card_le : ∀ i : Fin 2,
      (B i).card ≤ (P_of i).M_P.card + (P_of i).M_R.card + (LightP i).card := by
    intro i
    have hpart : B i ⊆ (Finset.univ : Finset (Fin n)).biUnion (fun a => B i ∩ L_of i a) := by
      intro e he
      have heL := (Finset.mem_filter.mp he).1
      exact Finset.mem_biUnion.mpr ⟨owner i e, Finset.mem_univ _,
        Finset.mem_inter.mpr ⟨he, Finset.mem_filter.mpr ⟨heL, rfl⟩⟩⟩
    have hdisj : ∀ a₁ ∈ (Finset.univ : Finset (Fin n)), ∀ a₂ ∈ (Finset.univ : Finset (Fin n)),
        a₁ ≠ a₂ → Disjoint (B i ∩ L_of i a₁) (B i ∩ L_of i a₂) := by
      intro a₁ _ a₂ _ hne
      rw [Finset.disjoint_left]
      intro e h1 h2
      have ho1 := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
      have ho2 := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
      exact hne (ho1.symm.trans ho2)
    have hle_sum : (B i).card ≤ ∑ a : Fin n, (B i ∩ L_of i a).card :=
      (Finset.card_le_card hpart).trans (by rw [Finset.card_biUnion hdisj])
    have hrow_le : ∀ a : Fin n,
        (B i ∩ L_of i a).card ≤ m i a + (if a ∈ LightP i then 1 else 0) := by
      intro a
      by_cases haP : a ∈ PSet n (g i)
      · by_cases haL : L_of i a ⊆ B i
        · have hmem : a ∈ LightP i := Finset.mem_filter.mpr ⟨haP, haL⟩
          simp only [hmem, ↓reduceIte]
          rw [Finset.inter_eq_right.mpr haL, hL_of_P_split i haP]
          omega
        · have hnot : a ∉ LightP i := fun h => haL (Finset.mem_filter.mp h).2
          simp only [hnot, ↓reduceIte]
          have hlt : (B i ∩ L_of i a).card < (L_of i a).card := by
            refine Finset.card_lt_card ?_
            rw [Finset.ssubset_iff_of_subset Finset.inter_subset_right]
            have hex : ∃ e ∈ L_of i a, e ∉ B i := by
              by_contra hno; push Not at hno; exact haL hno
            rcases hex with ⟨e, heL, heB⟩
            exact ⟨e, heL, fun h => heB (Finset.mem_inter.mp h).1⟩
          rw [hL_of_P_split i haP] at hlt
          omega
      · have hnot : a ∉ LightP i := fun h => haP (Finset.mem_filter.mp h).1
        have haR : a ∈ RSet n (g i) := by
          by_contra hnotR; exact haP (mem_PSet_iff a |>.mpr hnotR)
        simp only [hnot, ↓reduceIte]
        calc (B i ∩ L_of i a).card ≤ (L_of i a).card :=
              Finset.card_le_card Finset.inter_subset_right
          _ = m i a := by rw [hL_of_R_eq i haR]
    have hsum_m : (∑ a : Fin n, m i a) = (P_of i).M_P.card + (P_of i).M_R.card := by
      rw [← (P_of i).LR_card_split]
      have hbi : (P_of i).LR = (Finset.univ : Finset (Fin n)).biUnion (M_of i) := by
        ext e
        rw [Finset.mem_biUnion]
        constructor
        · intro he; exact ⟨owner i e, Finset.mem_univ _, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
        · rintro ⟨a, _, heM⟩; exact (Finset.mem_filter.mp heM).1
      rw [hbi, Finset.card_biUnion]
      intro a₁ _ a₂ _ hne
      change Disjoint (M_of i a₁) (M_of i a₂)
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hsum_ind : (∑ a : Fin n, if a ∈ LightP i then (1 : ℕ) else 0) = (LightP i).card := by
      simp
    calc (B i).card ≤ ∑ a : Fin n, (B i ∩ L_of i a).card := hle_sum
      _ ≤ ∑ a : Fin n, (m i a + if a ∈ LightP i then 1 else 0) :=
        Finset.sum_le_sum fun a _ => hrow_le a
      _ = (∑ a : Fin n, m i a) + ∑ a : Fin n, (if a ∈ LightP i then 1 else 0) :=
        Finset.sum_add_distrib
      _ = (P_of i).M_P.card + (P_of i).M_R.card + (LightP i).card := by rw [hsum_m, hsum_ind]
  have hB1_card_le : ∀ i : Fin 2,
      (B1 i).card ≤ (P_of i).M_P.card + ((P_of i).M_R.card - R01.card) + (R01_tight i).card := by
    intro i
    have hpart : B1 i ⊆ (Finset.univ : Finset (Fin n)).biUnion (fun a => B1 i ∩ L_of i a) := by
      intro e he
      have heL := (Finset.mem_filter.mp he).1
      exact Finset.mem_biUnion.mpr ⟨owner i e, Finset.mem_univ _,
        Finset.mem_inter.mpr ⟨he, Finset.mem_filter.mpr ⟨heL, rfl⟩⟩⟩
    have hdisj : ∀ a₁ ∈ (Finset.univ : Finset (Fin n)), ∀ a₂ ∈ (Finset.univ : Finset (Fin n)),
        a₁ ≠ a₂ → Disjoint (B1 i ∩ L_of i a₁) (B1 i ∩ L_of i a₂) := by
      intro a₁ _ a₂ _ hne
      rw [Finset.disjoint_left]
      intro e h1 h2
      have ho1 := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
      have ho2 := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
      exact hne (ho1.symm.trans ho2)
    have hle_sum : (B1 i).card ≤ ∑ a : Fin n, (B1 i ∩ L_of i a).card :=
      (Finset.card_le_card hpart).trans (by rw [Finset.card_biUnion hdisj])
    have hrow_le : ∀ a : Fin n,
        (B1 i ∩ L_of i a).card + (if a ∈ R01 then 1 else 0) ≤
          m i a + (if a ∈ R01_tight i then 1 else 0) := by
      intro a
      by_cases haP : a ∈ PSet n (g i)
      · have hnot01 : a ∉ R01 := fun h => by
          have haR : a ∈ RSet n (g i) := by
            fin_cases i
            · exact (Finset.mem_inter.mp h).1
            · exact (Finset.mem_inter.mp h).2
          exact (mem_PSet_iff a |>.mp haP) haR
        have hnotT : a ∉ R01_tight i := fun h => hnot01 (Finset.mem_filter.mp h).1
        simp only [hnot01, hnotT, ↓reduceIte]
        exact hP_B1_le i haP
      · have haR : a ∈ RSet n (g i) := by
          by_contra hnotR; exact haP (mem_PSet_iff a |>.mpr hnotR)
        have hle_m : (B1 i ∩ L_of i a).card ≤ m i a := by
          calc (B1 i ∩ L_of i a).card ≤ (L_of i a).card :=
                Finset.card_le_card Finset.inter_subset_right
            _ = m i a := by rw [hL_of_R_eq i haR]
        by_cases ha01 : a ∈ R01
        · simp only [ha01, ↓reduceIte]
          by_cases haT : (B1 i ∩ L_of i a).card = m i a
          · have ha_memT : a ∈ R01_tight i := Finset.mem_filter.mpr ⟨ha01, haT⟩
            simp only [ha_memT, ↓reduceIte]; omega
          · have hnotT : a ∉ R01_tight i := fun h => haT (Finset.mem_filter.mp h).2
            simp only [hnotT, ↓reduceIte]; omega
        · have hnotT : a ∉ R01_tight i := fun h => ha01 (Finset.mem_filter.mp h).1
          simp only [ha01, hnotT, ↓reduceIte]; omega
    have hsum_m : (∑ a : Fin n, m i a) = (P_of i).M_P.card + (P_of i).M_R.card := by
      rw [← (P_of i).LR_card_split]
      have hbi : (P_of i).LR = (Finset.univ : Finset (Fin n)).biUnion (M_of i) := by
        ext e
        rw [Finset.mem_biUnion]
        constructor
        · intro he; exact ⟨owner i e, Finset.mem_univ _, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
        · rintro ⟨a, _, heM⟩; exact (Finset.mem_filter.mp heM).1
      rw [hbi, Finset.card_biUnion]
      intro a₁ _ a₂ _ hne
      change Disjoint (M_of i a₁) (M_of i a₂)
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hsum_row :
        (∑ a : Fin n, ((B1 i ∩ L_of i a).card + (if a ∈ R01 then 1 else 0))) ≤
          ∑ a : Fin n, (m i a + (if a ∈ R01_tight i then 1 else 0)) :=
      Finset.sum_le_sum fun a _ => hrow_le a
    simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] at hsum_row
    have hF1 : (Finset.univ.filter fun a => a ∈ R01) = R01 := by ext a; simp
    have hF2 : (Finset.univ.filter fun a => a ∈ R01_tight i) = R01_tight i := by ext a; simp
    rw [hF1, hF2, hsum_m] at hsum_row
    have hRle := hR01_le_MR i
    omega
  -- Step C: Structural consequence of `(R01_tight i).Nonempty`:
  have hL_owner_mem : ∀ (i : Fin 2) {e : Fin (2 * n - 2)}, e ∈ L i →
      (owner i e ∈ PSet n (g i) ∧
        (e = (P_of i).φ (owner i e) ∨ e ∈ (P_of i).M_P)) ∨
      (owner i e ∈ RSet n (g i) ∧ e ∈ (P_of i).M_R) := by
    intro i e heL
    rcases Finset.mem_union.mp heL with heE | heLR
    · have heE' : e ∈ (PSet n (g i)).image (P_of i).φ := (P_of i).E_priv_eq ▸ heE
      rcases Finset.mem_image.mp heE' with ⟨a, haP, rfl⟩
      exact Or.inl ⟨by rw [howner_φ i haP]; exact haP, Or.inl (by rw [howner_φ i haP])⟩
    · have hoLR := howner_LR i heLR
      by_cases hoP : owner i e ∈ PSet n (g i)
      · refine Or.inl ⟨hoP, Or.inr ?_⟩
        rw [(P_of i).M_P_def, Finset.mem_filter]
        exact ⟨heLR, hoLR ▸ hoP⟩
      · have hoR : owner i e ∈ RSet n (g i) := by
          by_contra hno; exact hoP ((mem_PSet_iff (owner i e)).mpr hno)
        refine Or.inr ⟨hoR, ?_⟩
        rw [(P_of i).M_R_def, Finset.mem_filter]
        exact ⟨heLR, hoLR ▸ hoR⟩
  have hR01_tight_props : ∀ i : Fin 2, (R01_tight i).Nonempty →
      R01.card = 1 ∧ (P_of i).M_P.card = 0 ∧ (B2 i).card = 0 := by
    intro i ⟨x, hx⟩
    have hx01 := (Finset.mem_filter.mp hx).1
    have hx_eq := (Finset.mem_filter.mp hx).2
    have hx0 : x ∈ RSet n (g 0) := (Finset.mem_inter.mp hx01).1
    have hx1 : x ∈ RSet n (g 1) := (Finset.mem_inter.mp hx01).2
    have hxR : x ∈ RSet n (g i) := by fin_cases i <;> assumption
    have hx_other : x ∈ RSet n (g (1 - i)) := by
      fin_cases i
      · exact hx1
      · exact hx0
    have hsub_B1 : L_of i x ⊆ B1 i := by
      have heq_card : (B1 i ∩ L_of i x).card = (L_of i x).card :=
        calc (B1 i ∩ L_of i x).card = m i x := hx_eq
          _ = (L_of i x).card := by rw [hL_of_R_eq i hxR]
      have heq : B1 i ∩ L_of i x = L_of i x :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right heq_card.ge
      rw [← heq]; exact Finset.inter_subset_left
    have hsum_le : (∑ e ∈ L_of i x, deg i e) ≤ m i x := by
      calc (∑ e ∈ L_of i x, deg i e) ≤ ∑ _ ∈ L_of i x, (1 : ℕ) :=
            Finset.sum_le_sum fun e he => (Finset.mem_filter.mp (hsub_B1 he)).2
        _ = (L_of i x).card := by simp
        _ = m i x := by rw [hL_of_R_eq i hxR]
    have hrow_ge := hR_cap_row_sum i hxR hx_other
    have hm_le_MR : m i x + (R01.card - 1) ≤ (P_of i).M_R.card := by
      have hRsub : insert x (R01.erase x) ⊆ RSet n (g i) := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact hxR
        · have hy01 := Finset.mem_of_mem_erase hy'
          fin_cases i
          · exact (Finset.mem_inter.mp hy01).1
          · exact (Finset.mem_inter.mp hy01).2
      have hsum_sub : (∑ y ∈ insert x (R01.erase x), m i y) ≤ (P_of i).M_R.card :=
        (Finset.sum_le_sum_of_subset hRsub).trans (h_MR_sum i).symm.le
      rw [Finset.sum_insert (Finset.notMem_erase x R01)] at hsum_sub
      have hother : R01.card - 1 ≤ ∑ y ∈ R01.erase x, m i y := by
        calc R01.card - 1 = (R01.erase x).card := (Finset.card_erase_of_mem hx01).symm
          _ = ∑ _ ∈ R01.erase x, (1 : ℕ) := by simp
          _ ≤ ∑ y ∈ R01.erase x, m i y := Finset.sum_le_sum fun y hy => by
            have hy01 := Finset.mem_of_mem_erase hy
            fin_cases i
            · exact hR_cap_m_pos 0 (Finset.mem_inter.mp hy01).1
                (by simpa [g] using (Finset.mem_inter.mp hy01).2)
            · exact hR_cap_m_pos 1 (Finset.mem_inter.mp hy01).2
                (by simpa [g] using (Finset.mem_inter.mp hy01).1)
      omega
    have hUge := (P_of i).U_card_ge
    have hUe_ge : (NSet n (g i)).card + (P_of i).M_P.card + m i x + (R01.card - 1) +
        (P_of i).Unused.card + (if x ∈ (P_of i).U then 1 else 2) ≤
          ((P_of i).U.erase x).card := by
      by_cases hxU : x ∈ (P_of i).U
      · rw [Finset.card_erase_of_mem hxU]; simp only [hxU, ↓reduceIte]; omega
      · rw [Finset.erase_eq_of_notMem hxU]; simp only [hxU, ↓reduceIte]; omega
    have hR01_pos : 1 ≤ R01.card := Finset.card_pos.mpr ⟨x, hx01⟩
    have hxU : x ∈ (P_of i).U := by
      by_contra hnotU; simp only [hnotU, ↓reduceIte] at hUe_ge; omega
    simp only [hxU, ↓reduceIte] at hUe_ge
    have hN0 : (NSet n (g i)).card = 0 := by omega
    have hMP0 : (P_of i).M_P.card = 0 := by omega
    have hR1 : R01.card = 1 := by omega
    have hMR_eq : (P_of i).M_R.card = m i x := by
      have hU_le : (P_of i).U.card ≤ m i x + 2 := by
        have := Finset.card_erase_of_mem hxU
        omega
      omega
    have hU_eq : (P_of i).U.card = m i x + 2 := by
      have := Finset.card_erase_of_mem hxU
      omega
    have hB2_emp : (B2 i).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      have heL := (Finset.mem_filter.mp he).1
      have hdeg2 := (Finset.mem_filter.mp he).2
      rcases hL_owner_mem i heL with ⟨hoP, heφ | heMP⟩ | ⟨hoR, heMR⟩
      · have hoN : owner i e ∉ NSet n (g i) := by
          have := Finset.card_eq_zero.mp hN0; simp [this]
        have hoU : owner i e ∉ (P_of i).U := fun hu =>
          hoN (Finset.mem_sdiff.mpr ⟨hoP, fun hc =>
            (Finset.mem_sdiff.mp ((P_of i).U_def ▸ hu)).2 (Finset.mem_union_left _ hc)⟩)
        have hm_row0 : m i (owner i e) = 0 := by
          have hle : m i (owner i e) ≤ (P_of i).M_P.card := by
            refine Finset.card_le_card fun e' he' => ?_
            have heLR' := (Finset.mem_filter.mp he').1
            have ho' := (Finset.mem_filter.mp he').2
            rw [(P_of i).M_P_def, Finset.mem_filter]
            exact ⟨heLR', by rw [← howner_LR i heLR', ho']; exact hoP⟩
          omega
        have hL1 : (L_of i (owner i e)).card = 1 := by
          rw [hL_of_P_split i hoP, hm_row0]
        have he_in_row : e ∈ L_of i (owner i e) := Finset.mem_filter.mpr ⟨heL, rfl⟩
        have hsing : L_of i (owner i e) = {e} := by
          obtain ⟨e', he'⟩ := Finset.card_eq_one.mp hL1
          rw [he'] at he_in_row
          have hee' := Finset.mem_singleton.mp he_in_row
          subst hee'
          exact he'
        have hsum := hP_row_sum i hoP
        rw [hsing, Finset.sum_singleton, Finset.erase_eq_of_notMem hoU, hdeg2] at hsum
        have hU3 := hU_ge3 i
        omega
      · rw [Finset.card_eq_zero.mp hMP0] at heMP
        simp at heMP
      · have ho_x : owner i e = x := by
          by_contra hne
          have hsub_pair : ({x, owner i e} : Finset (Fin n)) ⊆ RSet n (g i) := by
            intro y hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl <;> assumption
          have hne' : x ≠ owner i e := fun h => hne h.symm
          have hsum_pair : m i x + m i (owner i e) ≤ (P_of i).M_R.card := by
            calc m i x + m i (owner i e)
                = ∑ y ∈ ({x, owner i e} : Finset (Fin n)), m i y := by
                  rw [Finset.sum_pair hne']
              _ ≤ ∑ y ∈ RSet n (g i), m i y := Finset.sum_le_sum_of_subset hsub_pair
              _ = (P_of i).M_R.card := (h_MR_sum i).symm
          have hm_pos : 1 ≤ m i (owner i e) :=
            Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp ((P_of i).M_R_def ▸ heMR)).1, rfl⟩⟩
          omega
        have he_row : e ∈ L_of i x := Finset.mem_filter.mpr ⟨heL, ho_x⟩
        have he_B1 : e ∈ B1 i := hsub_B1 he_row
        have hdeg1 := (Finset.mem_filter.mp he_B1).2
        omega
    exact ⟨hR1, hMP0, hB2_emp⟩
  have h10 : (1 - (0 : Fin 2)) = 1 := rfl
  have h11 : (1 - (1 : Fin 2)) = 0 := rfl
  have hR01_tight_empty : ∀ i : Fin 2, R01_tight i = ∅ := by
    intro i
    by_contra hne
    have hne' : (R01_tight i).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨hR1, _, hB20⟩ := hR01_tight_props i hne'
    have hE22_0 : E22.card = 0 := by
      have hsub : E22 ⊆ B2 i := by
        fin_cases i
        · exact Finset.inter_subset_left
        · exact Finset.inter_subset_right
      have := Finset.card_le_card hsub
      omega
    have hT0_le : (R01_tight 0).card ≤ 1 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans hR1.le
    have hT1_le : (R01_tight 1).card ≤ 1 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans hR1.le
    have hlow := hL_inter_ge
    have hup := (hL_inter_le_B 0).2
    rw [h10] at hup
    have hb0 := hB1_card_le 0
    have hb1 := hB1_card_le 1
    have hR0 := hR01_le_MR 0
    have hR1' := hR01_le_MR 1
    omega
  have hP01_empty : P01 = ∅ := by
    have hlow := hL_inter_ge
    have hup := (hL_inter_le_B 0).1
    rw [h10] at hup
    have hb0 := hB_card_le 0
    have hb1 := hB1_card_le 1
    rw [hR01_tight_empty 1, Finset.card_empty] at hb1
    have hL0 := hLightP_le_two 0
    have hsub := hR01_le_MR 0
    have hsub1 := hR01_le_MR 1
    exact Finset.card_eq_zero.mp (by omega)
  have hLight_two : ∀ i : Fin 2, (LightP i).card = 2 := fun i => by
    have hlow := hL_inter_ge
    have hR0 := hR01_le_MR 0
    have hR1 := hR01_le_MR 1
    fin_cases i
    · dsimp
      have hup := (hL_inter_le_B 0).1
      rw [h10] at hup
      have hbi := hB_card_le 0
      have hb1 := hB1_card_le 1
      rw [hR01_tight_empty 1, Finset.card_empty] at hb1
      have hLi := hLightP_le_two 0
      omega
    · dsimp
      have hup := (hL_inter_le_B 1).1
      rw [h11] at hup
      have hbi := hB_card_le 1
      have hb1 := hB1_card_le 0
      rw [hR01_tight_empty 0, Finset.card_empty] at hb1
      have hLi := hLightP_le_two 1
      omega
  have hLight_props : ∀ i : Fin 2, (P_of i).M_R.card = 0 ∧ NSet n (g i) = ∅ := by
    intro i
    have hLi := hLight_two i
    have hM_pos : 1 ≤ (P_of i).M_P.card + (P_of i).M_R.card := by
      by_contra h0
      have h0' : (P_of i).M_P.card + (P_of i).M_R.card = 0 := by omega
      have hm0 : ∀ a ∈ PSet n (g i), m i a = 0 := fun a _ => by
        have hle : m i a ≤ (P_of i).M_P.card := by
          refine Finset.card_le_card fun e he => ?_
          have heLR := (Finset.mem_filter.mp he).1
          have ho := (Finset.mem_filter.mp he).2
          rw [(P_of i).M_P_def, Finset.mem_filter]
          exact ⟨heLR, by rwa [← howner_LR i heLR, ho]⟩
        omega
      have hsub_N : LightP i ⊆ NSet n (g i) := fun a ha => by
        have haP := (Finset.mem_filter.mp ha).1
        have haL := (Finset.mem_filter.mp ha).2
        have haU : a ∈ (P_of i).U := by
          by_contra hnotU
          have hrow := hP_row_sum i haP
          have hL1 := hL_of_P_split i haP
          have hm_zero : m i a = 0 := hm0 a haP
          have he1 : (L_of i a).card = 1 := by omega
          obtain ⟨e0, he0⟩ := Finset.card_eq_one.mp he1
          have h_le2 : (∑ e ∈ L_of i a, deg i e) ≤ 2 := by
            rw [he0, Finset.sum_singleton]
            exact (Finset.mem_filter.mp (haL (by rw [he0]; simp))).2
          have hU3 := hU_ge3 i
          rw [hrow, Finset.erase_eq_of_notMem hnotU] at h_le2
          omega
        exact Finset.mem_sdiff.mpr ⟨haP, fun h =>
          (Finset.mem_sdiff.mp ((P_of i).U_def ▸ haU)).2 (Finset.mem_union_left _ h)⟩
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (LightP i).card)
      have haP := (Finset.mem_filter.mp ha).1
      have hbd := hP_light_bound i haP (Finset.mem_filter.mp ha).2
      have hma : m i a = 0 := hm0 a haP
      have haU : a ∈ (P_of i).U := by
        by_contra hnotU
        have hrow := hP_row_sum i haP
        have hL1 := hL_of_P_split i haP
        have he1 : (L_of i a).card = 1 := by omega
        obtain ⟨e0, he0⟩ := Finset.card_eq_one.mp he1
        have h_le2 : (∑ e ∈ L_of i a, deg i e) ≤ 2 := by
          rw [he0, Finset.sum_singleton]
          exact (Finset.mem_filter.mp ((Finset.mem_filter.mp ha).2 (by rw [he0]; simp))).2
        have hU3 := hU_ge3 i
        rw [hrow, Finset.erase_eq_of_notMem hnotU] at h_le2
        omega
      simp only [haU, ↓reduceIte] at hbd
      have hc := Finset.card_le_card hsub_N
      omega
    have hm_sum_le : (∑ a ∈ LightP i, m i a) ≤ (P_of i).M_P.card := by
      have hbi : (P_of i).M_P = (PSet n (g i)).biUnion (M_of i) := by
        ext e
        rw [Finset.mem_biUnion]
        constructor
        · intro he
          have he' := Finset.mem_filter.mp ((P_of i).M_P_def ▸ he)
          refine ⟨(P_of i).ownerLR e, he'.2, Finset.mem_filter.mpr ⟨he'.1, howner_LR i he'.1⟩⟩
        · rintro ⟨a, haP, heM⟩
          have heLR := (Finset.mem_filter.mp heM).1
          have ho := (Finset.mem_filter.mp heM).2
          rw [howner_LR i heLR] at ho
          rw [(P_of i).M_P_def, Finset.mem_filter]
          exact ⟨heLR, ho.symm ▸ haP⟩
      calc (∑ a ∈ LightP i, m i a) ≤ ∑ a ∈ PSet n (g i), m i a :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = ((PSet n (g i)).biUnion (M_of i)).card := by
          symm
          refine Finset.card_biUnion fun a₁ _ a₂ _ hne => ?_
          change Disjoint (M_of i a₁) (M_of i a₂)
          rw [Finset.disjoint_left]
          intro e h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        _ = (P_of i).M_P.card := by rw [← hbi]
    have hsum_full := Finset.sum_le_sum fun a (ha : a ∈ LightP i) =>
      hP_light_bound i (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hLi, ← Finset.mul_sum]
      at hsum_full
    have hMR0 : (P_of i).M_R.card = 0 := by omega
    have hN_sum0 : (∑ a ∈ LightP i,
        if a ∈ (P_of i).U then (NSet n (g i)).card - 1 else (NSet n (g i)).card) = 0 := by
      omega
    have hN0 : NSet n (g i) = ∅ := by
      rw [Finset.sum_eq_zero_iff] at hN_sum0
      by_contra hN_ne
      have hN_pos : 1 ≤ (NSet n (g i)).card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hN_ne)
      obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp hLi
      have haL : a ∈ LightP i := by rw [hpair]; simp
      have hbL : b ∈ LightP i := by rw [hpair]; simp
      have ha_zero := hN_sum0 a haL
      have hb_zero := hN_sum0 b hbL
      have hN_eq1 : (NSet n (g i)).card = 1 := by
        by_cases haU : a ∈ (P_of i).U
        · simp only [haU, ↓reduceIte] at ha_zero; omega
        · simp only [haU, ↓reduceIte] at ha_zero; omega
      have haU : a ∈ (P_of i).U := by
        by_contra hna; simp only [hna, ↓reduceIte] at ha_zero; omega
      have hbU : b ∈ (P_of i).U := by
        by_contra hnb; simp only [hnb, ↓reduceIte] at hb_zero; omega
      have haN : a ∈ NSet n (g i) := Finset.mem_sdiff.mpr
        ⟨(Finset.mem_filter.mp haL).1, fun h =>
          (Finset.mem_sdiff.mp ((P_of i).U_def ▸ haU)).2 (Finset.mem_union_left _ h)⟩
      have hbN : b ∈ NSet n (g i) := Finset.mem_sdiff.mpr
        ⟨(Finset.mem_filter.mp hbL).1, fun h =>
          (Finset.mem_sdiff.mp ((P_of i).U_def ▸ hbU)).2 (Finset.mem_union_left _ h)⟩
      have h2 : 2 ≤ (NSet n (g i)).card := by
        have hsub : ({a, b} : Finset (Fin n)) ⊆ NSet n (g i) := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hab] at hc
        exact hc
      omega
    exact ⟨hMR0, hN0⟩
  have hMR0_0 : (P_of 0).M_R.card = 0 := (hLight_props 0).1
  have hMR0_1 : (P_of 1).M_R.card = 0 := (hLight_props 1).1
  have hN0_0 : NSet n (g 0) = ∅ := (hLight_props 0).2
  have hN0_1 : NSet n (g 1) = ∅ := (hLight_props 1).2
  have hR01_0 : R01.card = 0 := by have := hR01_le_MR 0; omega
  have hE22_pos : 1 ≤ E22.card := by
    have hlow := hL_inter_ge
    have hup := (hL_inter_le_B 0).2
    rw [h10] at hup
    have hb0 := hB1_card_le 0
    have hb1 := hB1_card_le 1
    rw [hR01_tight_empty 0, Finset.card_empty] at hb0
    rw [hR01_tight_empty 1, Finset.card_empty] at hb1
    have hP01_0 : P01.card = 0 := by rw [hP01_empty, Finset.card_empty]
    have hR0 := hR01_le_MR 0
    have hR1 := hR01_le_MR 1
    omega
  obtain ⟨e, heE22⟩ := Finset.card_pos.mp hE22_pos
  have heB2_0 : e ∈ B2 0 := (Finset.mem_inter.mp heE22).1
  have heB2_1 : e ∈ B2 1 := (Finset.mem_inter.mp heE22).2
  have hdeg0 : deg 0 e = 2 := (Finset.mem_filter.mp heB2_0).2
  have hdeg1 : deg 1 e = 2 := (Finset.mem_filter.mp heB2_1).2
  have hU_disj : Disjoint (P_of 0).U (P_of 1).U := by
    rw [Finset.disjoint_left]
    intro z hz0 hz1
    have hzP0 : z ∉ PSet n (g 0) := fun hp => by
      have hzC : z ∉ CSet n (g 0) := fun h =>
        (Finset.mem_sdiff.mp ((P_of 0).U_def ▸ hz0)).2 (Finset.mem_union_left _ h)
      have hzN : z ∈ NSet n (g 0) := Finset.mem_sdiff.mpr ⟨hp, hzC⟩
      simp [hN0_0] at hzN
    have hzP1 : z ∉ PSet n (g 1) := fun hp => by
      have hzC : z ∉ CSet n (g 1) := fun h =>
        (Finset.mem_sdiff.mp ((P_of 1).U_def ▸ hz1)).2 (Finset.mem_union_left _ h)
      have hzN : z ∈ NSet n (g 1) := Finset.mem_sdiff.mpr ⟨hp, hzC⟩
      simp [hN0_1] at hzN
    have hzR0 : z ∈ RSet n (g 0) := by by_contra h; exact hzP0 (mem_PSet_iff z |>.mpr h)
    have hzR1 : z ∈ RSet n (g 1) := by by_contra h; exact hzP1 (mem_PSet_iff z |>.mpr h)
    have hz01 : z ∈ R01 := Finset.mem_inter.mpr ⟨hzR0, hzR1⟩
    have := Finset.card_eq_zero.mp hR01_0
    simp [this] at hz01
  obtain ⟨x₁, x₂, hx12, hxB⟩ := Finset.card_eq_two.mp hdeg0
  obtain ⟨y₁, y₂, hy12, hyB⟩ := Finset.card_eq_two.mp hdeg1
  have hB0_er : ∃ x ∈ B_cols 0 e, x ≠ owner 1 e := by
    have hx1B : x₁ ∈ B_cols 0 e := by rw [hxB]; simp
    have hx2B : x₂ ∈ B_cols 0 e := by rw [hxB]; simp
    by_cases h1 : x₁ = owner 1 e
    · exact ⟨x₂, hx2B, fun h2 => hx12 (h1.trans h2.symm)⟩
    · exact ⟨x₁, hx1B, h1⟩
  have hB1_er : ∃ y ∈ B_cols 1 e, y ≠ owner 0 e := by
    have hy1B : y₁ ∈ B_cols 1 e := by rw [hyB]; simp
    have hy2B : y₂ ∈ B_cols 1 e := by rw [hyB]; simp
    by_cases h1 : y₁ = owner 0 e
    · exact ⟨y₂, hy2B, fun h2 => hy12 (h1.trans h2.symm)⟩
    · exact ⟨y₁, hy1B, h1⟩
  obtain ⟨x, hx_col, hx_ne⟩ := hB0_er
  obtain ⟨y, hy_col, hy_ne⟩ := hB1_er
  have hxU : x ∈ (P_of 0).U := (Finset.mem_filter.mp hx_col).1
  have hyU : y ∈ (P_of 1).U := (Finset.mem_filter.mp hy_col).1
  have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hU_disj hxU (h ▸ hyU)
  have hgx : g 0 (owner 0 e) x = e := (Finset.mem_filter.mp hx_col).2.2
  have hgy : g 1 (owner 1 e) y = e := (Finset.mem_filter.mp hy_col).2.2
  exact hg_cross hy_ne.symm hx_ne hxy (hgx.trans hgy.symm)

/-- **At Most One Private Ray on $\mathbf{K}_n^3$ ($n \ge 3$)**: no two distinct coordinate rays
of a normalized proper `(2 * n - 2)`-coloring of $\mathbf{K}_n^3$ can both satisfy
`HasPrivateColumnExtra`. -/
lemma not_two_priv_rays_of_kn_cube {n : ℕ} (hn : 3 ≤ n)
    (c : (Fin 3 → Fin n) → Fin (2 * n - 2))
    (hc_adj : ∀ u v : Fin 3 → Fin n, (∀ k : Fin 3, u k ≠ v k) → c u ≠ c v)
    (hc_const : ∀ a : Fin n, c (fun _ => a) = Fin.castLE (by omega) a)
    {r₀ r₁ : Fin 3} (hrr : r₀ ≠ r₁) :
    ¬ (HasPrivateColumnExtra n (knRayTable c r₀) ∧
       HasPrivateColumnExtra n (knRayTable c r₁)) := by
  rintro ⟨hpriv0, hpriv1⟩
  obtain ⟨P0⟩ :=
    build_privateRayDecomposition hn (validRayPair_of_kn_cube hn c hc_adj hc_const r₀) hpriv0
  obtain ⟨P1⟩ :=
    build_privateRayDecomposition hn (validRayPair_of_kn_cube hn c hc_adj hc_const r₁) hpriv1
  by_cases hU2 : P0.U.card = 2 ∨ P1.U.card = 2
  · exact not_two_priv_of_U_eq_two hn c hc_adj hc_const hrr P0 P1 hU2
  · have hge0 := P0.U_card_ge
    have hge1 := P1.U_card_ge
    have hU0_3 : 3 ≤ P0.U.card := by omega
    have hU1_3 : 3 ≤ P1.U.card := by omega
    let r₂ : Fin 3 :=
      if r₀ ≠ 0 ∧ r₁ ≠ 0 then 0 else if r₀ ≠ 1 ∧ r₁ ≠ 1 then 1 else 2
    have hr2_0 : r₂ ≠ r₀ := by
      dsimp [r₂]; fin_cases r₀ <;> fin_cases r₁ <;> first | exact absurd rfl hrr | decide
    have hr2_1 : r₂ ≠ r₁ := by
      dsimp [r₂]; fin_cases r₀ <;> fin_cases r₁ <;> first | exact absurd rfl hrr | decide
    let perm : Fin 3 → Fin 3 := fun k => if k = 0 then r₀ else if k = 1 then r₁ else r₂
    have hperm_0 : perm 0 = r₀ := rfl
    have hperm_1 : perm 1 = r₁ := rfl
    have hperm_inj : Function.Injective perm := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exact absurd hab hrr
      · exact absurd hab hr2_0.symm
      · exact absurd hab hrr.symm
      · rfl
      · exact absurd hab hr2_1.symm
      · exact absurd hab hr2_0
      · exact absurd hab hr2_1
      · rfl
    have hperm_bij : Function.Bijective perm :=
      (Fintype.bijective_iff_injective_and_card perm).mpr ⟨hperm_inj, rfl⟩
    let e : Fin 3 ≃ Fin 3 := Equiv.ofBijective perm hperm_bij
    let c' : (Fin 3 → Fin n) → Fin (2 * n - 2) := fun u => c (u ∘ e.symm)
    have hc'_adj : ∀ u v : Fin 3 → Fin n, (∀ k : Fin 3, u k ≠ v k) → c' u ≠ c' v :=
      fun u v huv => hc_adj _ _ fun j => huv (e.symm j)
    have hc'_const : ∀ a : Fin n, c' (fun _ => a) = Fin.castLE (by omega) a := hc_const
    have htab0 : knRayTable c' 0 = knRayTable c r₀ := by
      funext a b
      rw [knRayTable_apply, knRayTable_apply]
      dsimp [c']
      congr 1
      funext j
      simp only [Function.comp_apply, knRayTupleGen_apply]
      have hij : e.symm j = 0 ↔ j = r₀ := by
        rw [Equiv.symm_apply_eq]
        exact ⟨fun h => h.trans hperm_0, fun h => h.trans hperm_0.symm⟩
      by_cases hj : j = r₀
      · have hj' : e.symm j = 0 := hij.mpr hj
        simp only [hj', ↓reduceIte]
        simp only [hj, ↓reduceIte]
      · simp only [mt hij.mp hj, hj, ↓reduceIte]
    have htab1 : knRayTable c' 1 = knRayTable c r₁ := by
      funext a b
      rw [knRayTable_apply, knRayTable_apply]
      dsimp [c']
      congr 1
      funext j
      simp only [Function.comp_apply, knRayTupleGen_apply]
      have hij : e.symm j = 1 ↔ j = r₁ := by
        rw [Equiv.symm_apply_eq]
        exact ⟨fun h => h.trans hperm_1, fun h => h.trans hperm_1.symm⟩
      by_cases hj : j = r₁
      · have hj' : e.symm j = 1 := hij.mpr hj
        simp only [hj', ↓reduceIte]
        simp only [hj, ↓reduceIte]
      · simp only [mt hij.mp hj, hj, ↓reduceIte]
    let P0' : PrivateRayDecomposition n (knRayTable c' 0) := htab0.symm ▸ P0
    let P1' : PrivateRayDecomposition n (knRayTable c' 1) := htab1.symm ▸ P1
    have hU_congr : ∀ {g₁ g₂ : Fin n → Fin n → Fin (2 * n - 2)} (h : g₁ = g₂)
        (P : PrivateRayDecomposition n g₁),
        (h ▸ P : PrivateRayDecomposition n g₂).U = P.U := fun h P => by
      subst h; rfl
    have h0_3 : 3 ≤ P0'.U.card := by rw [hU_congr htab0.symm P0]; exact hU0_3
    have h1_3 : 3 ≤ P1'.U.card := by rw [hU_congr htab1.symm P1]; exact hU1_3
    exact not_two_priv_U_ge_three hn c' hc'_adj hc'_const P0' P1' h0_3 h1_3

end Papers.arxiv_2503_23206
