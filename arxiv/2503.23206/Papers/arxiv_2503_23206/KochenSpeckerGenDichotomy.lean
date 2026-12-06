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

public import Papers.arxiv_2503_23206.KochenSpeckerGenRays

/-!
# General-$n$ Exact-One Ray Dichotomy (`|U| = 2` Cases)

This module defines the single-ray private-color decomposition `PrivateRayDecomposition` for
`HasPrivateColumnExtra` ray tables and rules out `P0.U.card = 2 ∨ P1.U.card = 2` for two coordinate
rays of a normalized proper `(2 * n - 2)`-coloring of $\mathbf{K}_n^3$ (`not_two_priv_of_U_eq_two`).

## Main declarations

- `Papers.arxiv_2503_23206.PrivateRayDecomposition`
- `Papers.arxiv_2503_23206.build_privateRayDecomposition`
- `Papers.arxiv_2503_23206.not_two_priv_of_U_eq_two`
-/

public section

namespace Papers.arxiv_2503_23206

/-! ## Section 1: Single-Ray Package (`PrivateRayDecomposition`) -/

/-- Structural decomposition of a single valid binary-outcome ray table `g` satisfying
`HasPrivateColumnExtra`. -/
structure PrivateRayDecomposition (n : ℕ) (g : Fin n → Fin n → Fin (2 * n - 2)) where
  /-- Private extra-color choice on each row of `PSet n g`. -/
  φ : Fin n → Fin (2 * n - 2)
  /-- Set of chosen private extra colors for `PSet n g`. -/
  E_priv : Finset (Fin (2 * n - 2))
  /-- Remaining extra colors `extraColors n \ E_priv`. -/
  M : Finset (Fin (2 * n - 2))
  /-- Used colors in `M` that are locked to a single row. -/
  LR : Finset (Fin (2 * n - 2))
  /-- Colors in `M` never occurring off-diagonal in `g`. -/
  Unused : Finset (Fin (2 * n - 2))
  /-- Used colors in `M` that are strictly column-locked (occurring in `≥ 2` rows). -/
  CL : Finset (Fin (2 * n - 2))
  /-- Unique row index owning a row-locked color in `LR`. -/
  ownerLR : Fin (2 * n - 2) → Fin n
  /-- Unique column index owning a column-locked color in `CL`. -/
  colCL : Fin (2 * n - 2) → Fin n
  /-- Set of columns owned by column-locked colors in `CL`. -/
  D : Finset (Fin n)
  /-- Row-locked extra colors in `LR` whose owner lies in `PSet n g`. -/
  M_P : Finset (Fin (2 * n - 2))
  /-- Row-locked extra colors in `LR` whose owner lies in `RSet n g`. -/
  M_R : Finset (Fin (2 * n - 2))
  /-- Remaining columns outside `CSet n g ∪ D`. -/
  U : Finset (Fin n)
  E_priv_sub : E_priv ⊆ extraColors n
  E_priv_eq : E_priv = (PSet n g).image φ
  E_priv_card : E_priv.card = (PSet n g).card
  φ_in_E : ∀ a ∈ PSet n g, φ a ∈ E_priv
  φ_in_row : ∀ a ∈ PSet n g, ∃ b : Fin n, b ≠ a ∧ g a b = φ a
  φ_private : ∀ a ∈ PSet n g, ∀ x x' : Fin n, x ≠ a → x' ≠ x → g x x' ≠ φ a
  φ_inj : Set.InjOn φ (PSet n g)
  M_def : M = extraColors n \ E_priv
  LR_sub_M : LR ⊆ M
  Unused_sub_M : Unused ⊆ M
  CL_sub_M : CL ⊆ M
  LR_disj_Unused : Disjoint LR Unused
  LR_disj_CL : Disjoint LR CL
  Unused_disj_CL : Disjoint Unused CL
  M_eq_union : M = LR ∪ Unused ∪ CL
  Unused_spec : ∀ e ∈ Unused, ∀ a b : Fin n, a ≠ b → g a b ≠ e
  ownerLR_spec : ∀ e ∈ LR, (∃ a b : Fin n, a ≠ b ∧ g a b = e) ∧
    (∀ a b : Fin n, a ≠ b → g a b = e → a = ownerLR e)
  colCL_spec : ∀ e ∈ CL, (∀ a b : Fin n, a ≠ b → g a b = e → b = colCL e) ∧
    (∃ a₁ a₂ : Fin n, a₁ ≠ colCL e ∧ a₂ ≠ colCL e ∧ a₁ ≠ a₂ ∧ g a₁ (colCL e) = e ∧
      g a₂ (colCL e) = e)
  D_eq_image : D = CL.image colCL
  D_card_le : D.card ≤ CL.card
  M_P_def : M_P = LR.filter fun e => ownerLR e ∈ PSet n g
  M_R_def : M_R = LR.filter fun e => ownerLR e ∈ RSet n g
  LR_card_split : LR.card = M_P.card + M_R.card
  U_def : U = Finset.univ \ (CSet n g ∪ D)
  U_card_exact : U.card = (NSet n g).card + LR.card + Unused.card + (CL.card - D.card) +
    (CSet n g ∩ D).card + 2
  U_card_ge : (NSet n g).card + M_P.card + M_R.card + Unused.card + 2 ≤ U.card
  extra_not_CL_of_U : ∀ {a b : Fin n}, a ≠ b → b ∈ U → g a b ∈ extraColors n →
    g a b ∈ E_priv ∪ LR
  row_owner_eq_of_mem : ∀ {e : Fin (2 * n - 2)} {a b : Fin n}, a ≠ b → g a b = e →
    e ∈ E_priv ∪ LR →
      (a ∈ PSet n g ∧ (e = φ a ∨ (e ∈ M_P ∧ ownerLR e = a))) ∨
      (a ∈ RSet n g ∧ e ∈ M_R ∧ ownerLR e = a)

lemma build_privateRayDecomposition {n : ℕ} (hn : 3 ≤ n)
    {g : Fin n → Fin n → Fin (2 * n - 2)} (hg : ValidRayPair hn g)
    (hpriv : HasPrivateColumnExtra n g) :
    Nonempty (PrivateRayDecomposition n g) := by
  classical
  have hP := hasPrivateColumnExtra_PSet_private_extra hn hg hpriv
  choose φ hφ_mem hφ_in hφ_out _ using hP
  let φ0 : Fin n → Fin (2 * n - 2) := fun a =>
    if ha : a ∈ PSet n g then φ a ha else ⟨n, by omega⟩
  have hφ0_mem : ∀ a ∈ PSet n g, φ0 a ∈ extraColors n := fun a ha => by
    simp only [φ0, ha, ↓reduceDIte]; exact hφ_mem a ha
  have hφ0_in : ∀ a ∈ PSet n g, ∃ b : Fin n, b ≠ a ∧ g a b = φ0 a := fun a ha => by
    simp only [φ0, ha, ↓reduceDIte]; exact hφ_in a ha
  have hφ0_out : ∀ a ∈ PSet n g, ∀ x x' : Fin n, x ≠ a → x' ≠ x → g x x' ≠ φ0 a :=
    fun a ha => by simp only [φ0, ha, ↓reduceDIte]; exact hφ_out a ha
  have hφ0_inj : Set.InjOn φ0 (PSet n g) := by
    intro a₁ ha₁ a₂ ha₂ hEq
    by_contra hne
    obtain ⟨b, hba, hgb⟩ := hφ0_in a₁ ha₁
    exact hφ0_out a₂ ha₂ a₁ b hne hba (hgb.trans hEq)
  let E_priv : Finset (Fin (2 * n - 2)) := (PSet n g).image φ0
  have hE_priv_sub : E_priv ⊆ extraColors n := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨a, ha, rfl⟩
    exact hφ0_mem a ha
  have hE_priv_card : E_priv.card = (PSet n g).card :=
    Finset.card_image_of_injOn hφ0_inj
  let M : Finset (Fin (2 * n - 2)) := extraColors n \ E_priv
  have hPle := (hasPrivateColumnExtra_card_PSet_le hn hg hpriv).1
  have hM_card : (PSet n g).card + M.card = n - 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hE_priv_sub, card_extraColors hn, hE_priv_card]
    omega
  let Unused : Finset (Fin (2 * n - 2)) :=
    M.filter fun e => ∀ a b : Fin n, a ≠ b → g a b ≠ e
  let M_used : Finset (Fin (2 * n - 2)) := M \ Unused
  let LR : Finset (Fin (2 * n - 2)) :=
    M_used.filter fun e => ∃ r : Fin n, ∀ a b : Fin n, a ≠ b → g a b = e → a = r
  let CL : Finset (Fin (2 * n - 2)) := M_used \ LR
  have hLR_sub_M : LR ⊆ M := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hUnused_sub_M : Unused ⊆ M := Finset.filter_subset _ _
  have hCL_sub_M : CL ⊆ M := Finset.sdiff_subset.trans Finset.sdiff_subset
  have hLR_disj_Unused : Disjoint LR Unused := by
    rw [Finset.disjoint_left]
    intro e heL heU
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp heL).1).2 heU
  have hLR_disj_CL : Disjoint LR CL := disjoint_sdiff_self_right
  have hUnused_disj_CL : Disjoint Unused CL := by
    rw [Finset.disjoint_left]
    intro e heU heC
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp heC).1).2 heU
  have hM_eq_union : M = LR ∪ Unused ∪ CL := by
    ext e
    simp only [Finset.mem_union, LR, CL, M_used, Finset.mem_filter, Finset.mem_sdiff]
    by_cases heM : e ∈ M
    · by_cases heU : e ∈ Unused
      · simp [heM, heU]
      · by_cases heR : ∃ r : Fin n, ∀ a b : Fin n, a ≠ b → g a b = e → a = r
        · simp [heM, heU, heR]
        · simp [heM, heU, heR]
    · have hnotU : e ∉ Unused := fun h => heM (hUnused_sub_M h)
      simp [heM, hnotU]
  have hUnused_spec : ∀ e ∈ Unused, ∀ a b : Fin n, a ≠ b → g a b ≠ e := fun e he =>
    (Finset.mem_filter.mp he).2
  have hLR_spec_ex : ∀ e : Fin (2 * n - 2),
      ∃ r : Fin n, e ∈ LR →
        (∃ a b : Fin n, a ≠ b ∧ g a b = e) ∧
        (∀ a b : Fin n, a ≠ b → g a b = e → a = r) := by
    intro e
    by_cases he : e ∈ LR
    · have hmu := (Finset.mem_filter.mp he).1
      have heM := (Finset.mem_sdiff.mp hmu).1
      have hnotU := (Finset.mem_sdiff.mp hmu).2
      have hex_used : ∃ a b : Fin n, a ≠ b ∧ g a b = e := by
        by_contra hno
        push Not at hno
        exact hnotU (Finset.mem_filter.mpr ⟨heM, hno⟩)
      obtain ⟨r, hr⟩ := (Finset.mem_filter.mp he).2
      exact ⟨r, fun _ => ⟨hex_used, hr⟩⟩
    · exact ⟨⟨0, by omega⟩, fun h => absurd h he⟩
  choose ownerLR hownerLR using hLR_spec_ex
  have hCL_spec_ex : ∀ e : Fin (2 * n - 2),
      ∃ col : Fin n, e ∈ CL →
        (∀ a b : Fin n, a ≠ b → g a b = e → b = col) ∧
        (∃ a₁ a₂ : Fin n, a₁ ≠ col ∧ a₂ ≠ col ∧ a₁ ≠ a₂ ∧ g a₁ col = e ∧ g a₂ col = e) := by
    intro e
    by_cases he : e ∈ CL
    · have hmu := (Finset.mem_sdiff.mp he).1
      have hnotLR := (Finset.mem_sdiff.mp he).2
      have hnotrow : ¬ ∃ r : Fin n, ∀ a b : Fin n, a ≠ b → g a b = e → a = r := fun hr =>
        hnotLR (Finset.mem_filter.mpr ⟨hmu, hr⟩)
      obtain ⟨col, hcol⟩ := (validRayPair_row_locked_or_col_locked hn hg e).resolve_left hnotrow
      exact ⟨col, fun _ => hcol⟩
    · exact ⟨⟨0, by omega⟩, fun h => absurd h he⟩
  choose colCL hcolCL using hCL_spec_ex
  let D : Finset (Fin n) := CL.image colCL
  let M_P : Finset (Fin (2 * n - 2)) := LR.filter fun e => ownerLR e ∈ PSet n g
  let M_R : Finset (Fin (2 * n - 2)) := LR.filter fun e => ownerLR e ∈ RSet n g
  have hLR_split : LR.card = M_P.card + M_R.card := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := LR)
      (p := fun e => ownerLR e ∈ RSet n g)
    have hMP_eq : M_P = LR.filter (fun e => ¬ ownerLR e ∈ RSet n g) := by
      ext e
      simp [M_P, mem_PSet_iff]
    rw [← hMP_eq] at hsplit
    exact hsplit.symm.trans (add_comm _ _)
  let U : Finset (Fin n) := Finset.univ \ (CSet n g ∪ D)
  have hR_card : (RSet n g).card = M.card + 2 := by
    have hPR : (PSet n g).card + (RSet n g).card = n := by
      rw [PSet_def, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin]
      have hle : (RSet n g).card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (RSet n g)
      omega
    omega
  have hM_card_eq : M.card = LR.card + Unused.card + CL.card := by
    rw [hM_eq_union, Finset.card_union_of_disjoint
      (Finset.disjoint_union_left.mpr ⟨hLR_disj_CL, hUnused_disj_CL⟩),
      Finset.card_union_of_disjoint hLR_disj_Unused]
  have hCD_le : (CSet n g ∪ D).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (CSet n g ∪ D)
  have hC_sub_P : CSet n g ⊆ PSet n g := by
    intro x hxC
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
      Finset.disjoint_right.mp (validRayPair_RSet_disjoint_CSet hg) hxC⟩
  have hN_card : (NSet n g).card + (CSet n g).card = (PSet n g).card := by
    rw [NSet_def, Finset.card_sdiff, Finset.inter_eq_left.mpr hC_sub_P]
    have hcle := Finset.card_le_card hC_sub_P
    omega
  have hU_exact : U.card = (NSet n g).card + LR.card + Unused.card + (CL.card - D.card) +
      (CSet n g ∩ D).card + 2 := by
    have h1 : U.card = n - (CSet n g ∪ D).card := by
      dsimp [U]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin]
    have h2 := Finset.card_union_add_card_inter (CSet n g) D
    have hPR : (PSet n g).card + (RSet n g).card = n := by
      rw [PSet_def, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin]
      have hle : (RSet n g).card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (RSet n g)
      omega
    have hD_le : D.card ≤ CL.card := Finset.card_image_le
    omega
  have hU_ge : (NSet n g).card + M_P.card + M_R.card + Unused.card + 2 ≤ U.card := by
    omega
  have hextra_not_CL : ∀ {a b : Fin n}, a ≠ b → b ∈ U → g a b ∈ extraColors n →
      g a b ∈ E_priv ∪ LR := by
    intro a b hab hbU hex
    have hbD : b ∉ D := fun h => (Finset.mem_sdiff.mp hbU).2 (Finset.mem_union_right _ h)
    rw [Finset.mem_union]
    by_cases hE : g a b ∈ E_priv
    · exact Or.inl hE
    · right
      have hM : g a b ∈ M := Finset.mem_sdiff.mpr ⟨hex, hE⟩
      rw [hM_eq_union] at hM
      rcases Finset.mem_union.mp hM with hLU | hCL
      · rcases Finset.mem_union.mp hLU with hLR | hU
        · exact hLR
        · exact absurd rfl (hUnused_spec _ hU a b hab)
      · obtain ⟨hcol, _⟩ := hcolCL (g a b) hCL
        have hEq : b = colCL (g a b) := hcol a b hab rfl
        exact absurd (hEq ▸ Finset.mem_image_of_mem colCL hCL) hbD
  have hrow_owner : ∀ {e : Fin (2 * n - 2)} {a b : Fin n}, a ≠ b → g a b = e →
      e ∈ E_priv ∪ LR →
        (a ∈ PSet n g ∧ (e = φ0 a ∨ (e ∈ M_P ∧ ownerLR e = a))) ∨
        (a ∈ RSet n g ∧ e ∈ M_R ∧ ownerLR e = a) := by
    intro e a b hab hEq heEL
    rcases Finset.mem_union.mp heEL with heE | heL
    · rcases Finset.mem_image.mp heE with ⟨a', ha'P, ha'Eq⟩
      have haa' : a = a' := by
        by_contra hne
        exact hφ0_out a' ha'P a b hne hab.symm (hEq.trans ha'Eq.symm)
      subst haa'
      exact Or.inl ⟨ha'P, Or.inl ha'Eq.symm⟩
    · have hown : a = ownerLR e := (hownerLR e heL).2 a b hab hEq
      by_cases haP : a ∈ PSet n g
      · exact Or.inl ⟨haP, Or.inr ⟨Finset.mem_filter.mpr ⟨heL, hown ▸ haP⟩, hown.symm⟩⟩
      · have haR : a ∈ RSet n g := by
          by_contra hnotR
          exact haP (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, hnotR⟩)
        exact Or.inr ⟨haR, Finset.mem_filter.mpr ⟨heL, hown ▸ haR⟩, hown.symm⟩
  exact ⟨⟨φ0, E_priv, M, LR, Unused, CL, ownerLR, colCL, D, M_P, M_R, U,
    hE_priv_sub, rfl, hE_priv_card, fun a ha => Finset.mem_image_of_mem _ ha,
    hφ0_in, hφ0_out, hφ0_inj, rfl, hLR_sub_M, hUnused_sub_M, hCL_sub_M,
    hLR_disj_Unused, hLR_disj_CL, hUnused_disj_CL, hM_eq_union, hUnused_spec,
    fun e he => hownerLR e he, fun e he => hcolCL e he, rfl, Finset.card_image_le,
    rfl, rfl, hLR_split, rfl, hU_exact, hU_ge, hextra_not_CL, hrow_owner⟩⟩

/-! ## Section 2: `|U| = 2` vs. `|U| = 2` and `|U| = 2` vs. `|U| ≥ 3` -/

private lemma privRay_U_eq_two_props {n : ℕ} (hn : 3 ≤ n)
    {g : Fin n → Fin n → Fin (2 * n - 2)} (hg : ValidRayPair hn g)
    (P : PrivateRayDecomposition n g) (hU2 : P.U.card = 2) :
    NSet n g = ∅ ∧ P.LR = ∅ ∧ P.Unused = ∅ ∧
    P.D.card = P.CL.card ∧ Disjoint (CSet n g) P.D ∧
    (∀ a ∈ PSet n g, a ∈ CSet n g) ∧
    (∀ a ∈ PSet n g, ∀ b ∈ P.U, g a b = P.φ a) ∧
    (∀ x ∈ RSet n g, ∀ b ∈ P.U, b ≠ x → (g x b).1 = x.1) ∧
    P.M = P.CL ∧
    extraColors n = P.E_priv ∪ P.CL ∧
    Finset.univ \ P.U = CSet n g ∪ P.D := by
  have hN0 : (NSet n g).card = 0 := by have := P.U_card_exact; omega
  have hLR0 : P.LR.card = 0 := by have := P.U_card_exact; omega
  have hUn0 : P.Unused.card = 0 := by have := P.U_card_exact; omega
  have hDcl : P.D.card = P.CL.card := by have := P.U_card_exact; have := P.D_card_le; omega
  have hCD0 : (CSet n g ∩ P.D).card = 0 := by have := P.U_card_exact; omega
  have hN_emp : NSet n g = ∅ := Finset.card_eq_zero.mp hN0
  have hLR_emp : P.LR = ∅ := Finset.card_eq_zero.mp hLR0
  have hUn_emp : P.Unused = ∅ := Finset.card_eq_zero.mp hUn0
  have hCD_disj : Disjoint (CSet n g) P.D := Finset.disjoint_iff_inter_eq_empty.mpr
    (Finset.card_eq_zero.mp hCD0)
  have hP_sub_C : ∀ a ∈ PSet n g, a ∈ CSet n g := fun a ha => by
    by_contra haC
    have haN : a ∈ NSet n g := Finset.mem_sdiff.mpr ⟨ha, haC⟩
    simp [hN_emp] at haN
  have hM_CL : P.M = P.CL := by rw [P.M_eq_union, hLR_emp, hUn_emp]; simp
  have hex_eq : extraColors n = P.E_priv ∪ P.CL := by
    rw [← hM_CL, P.M_def, Finset.union_sdiff_of_subset P.E_priv_sub]
  have hfin_U : Finset.univ \ P.U = CSet n g ∪ P.D := by
    rw [P.U_def]
    ext x
    simp
  have hgP : ∀ a ∈ PSet n g, ∀ b ∈ P.U, g a b = P.φ a := by
    intro a haP b hbU
    have hbU' : b ∈ Finset.univ \ (CSet n g ∪ P.D) := P.U_def ▸ hbU
    have hbCD : b ∉ CSet n g ∪ P.D := (Finset.mem_sdiff.mp hbU').2
    have hba : b ≠ a := fun h => hbCD (Finset.mem_union_left _ (h ▸ hP_sub_C a haP))
    have hbC : b ∉ CSet n g := fun h => hbCD (Finset.mem_union_left _ h)
    have hex : g a b ∈ extraColors n := by
      rcases validRayPair_value_dichotomy hg hba.symm with ha_eq | hb_eq | hex
      · exact absurd ((mem_RSet_iff a).mpr ⟨b, hba, ha_eq⟩) (Finset.mem_sdiff.mp haP).2
      · exact absurd ((mem_CSet_iff b).mpr ⟨a, hba.symm, hb_eq⟩) hbC
      · exact hex
    have hEL := P.extra_not_CL_of_U hba.symm hbU hex
    rcases P.row_owner_eq_of_mem hba.symm rfl hEL with ⟨_, hφ | ⟨hMP, _⟩⟩ | ⟨haR, _⟩
    · exact hφ
    · have hMP' : g a b ∈ P.LR.filter (fun e => P.ownerLR e ∈ PSet n g) := P.M_P_def ▸ hMP
      have : g a b ∈ P.LR := (Finset.mem_filter.mp hMP').1
      simp [hLR_emp] at this
    · exact absurd haR (Finset.mem_sdiff.mp haP).2
  have hgR : ∀ x ∈ RSet n g, ∀ b ∈ P.U, b ≠ x → (g x b).1 = x.1 := by
    intro x hxR b hbU hbx
    have hbU' : b ∈ Finset.univ \ (CSet n g ∪ P.D) := P.U_def ▸ hbU
    have hbC : b ∉ CSet n g := fun h => (Finset.mem_sdiff.mp hbU').2 (Finset.mem_union_left _ h)
    rcases validRayPair_value_dichotomy hg hbx.symm with hx_eq | hb_eq | hex
    · exact hx_eq
    · exact absurd ((mem_CSet_iff b).mpr ⟨x, hbx.symm, hb_eq⟩) hbC
    · exfalso
      have hEL := P.extra_not_CL_of_U hbx.symm hbU hex
      rcases P.row_owner_eq_of_mem hbx.symm rfl hEL with ⟨hxP, _⟩ | ⟨_, hMR, _⟩
      · exact (Finset.mem_sdiff.mp hxP).2 hxR
      · have hMR' : g x b ∈ P.LR.filter (fun e => P.ownerLR e ∈ RSet n g) := P.M_R_def ▸ hMR
        have : g x b ∈ P.LR := (Finset.mem_filter.mp hMR').1
        simp [hLR_emp] at this
  exact ⟨hN_emp, hLR_emp, hUn_emp, hDcl, hCD_disj, hP_sub_C, hgP, hgR, hM_CL, hex_eq, hfin_U⟩

private lemma not_two_priv_U_eq_two_same {n : ℕ} (hn : 3 ≤ n)
    (c : (Fin 3 → Fin n) → Fin (2 * n - 2))
    (hc_adj : ∀ u v : Fin 3 → Fin n, (∀ k : Fin 3, u k ≠ v k) → c u ≠ c v)
    (hc_const : ∀ a : Fin n, c (fun _ => a) = Fin.castLE (by omega) a)
    (P0 : PrivateRayDecomposition n (knRayTable c 0))
    (P1 : PrivateRayDecomposition n (knRayTable c 1))
    (hU0 : P0.U.card = 2) (hU1 : P1.U.card = 2)
    (hU_eq : P0.U = P1.U) : False := by
  have hg0 := validRayPair_of_kn_cube hn c hc_adj hc_const 0
  have hg1 := validRayPair_of_kn_cube hn c hc_adj hc_const 1
  obtain ⟨_, _, _, hD0_eq_CL0, hCD0, hPC0, hg0P, hg0R, _, hex0, hfin0⟩ :=
    privRay_U_eq_two_props hn hg0 P0 hU0
  obtain ⟨_, _, _, hD1_eq_CL1, hCD1, hPC1, hg1P, hg1R, _, hex1, hfin1⟩ :=
    privRay_U_eq_two_props hn hg1 P1 hU1
  obtain ⟨x, y, hxy, hU0_pair⟩ := Finset.card_eq_two.mp hU0
  have hxU0 : x ∈ P0.U := by rw [hU0_pair]; simp
  have hyU0 : y ∈ P0.U := by rw [hU0_pair]; simp
  have hxU1 : x ∈ P1.U := hU_eq ▸ hxU0
  have hyU1 : y ∈ P1.U := hU_eq ▸ hyU0
  have hdisjE : Disjoint P0.E_priv P1.E_priv := by
    rw [Finset.disjoint_left]
    intro e he0 he1
    have he0' : e ∈ (PSet n (knRayTable c 0)).image P0.φ := P0.E_priv_eq ▸ he0
    have he1' : e ∈ (PSet n (knRayTable c 1)).image P1.φ := P1.E_priv_eq ▸ he1
    rcases Finset.mem_image.mp he0' with ⟨a₀, ha₀P, ha₀Eq⟩
    rcases Finset.mem_image.mp he1' with ⟨a₁, ha₁P, ha₁Eq⟩
    have hxU0' : x ∉ CSet n (knRayTable c 0) ∪ P0.D :=
      (Finset.mem_sdiff.mp (P0.U_def ▸ hxU0)).2
    have hyU0' : y ∉ CSet n (knRayTable c 0) ∪ P0.D :=
      (Finset.mem_sdiff.mp (P0.U_def ▸ hyU0)).2
    have hxU1' : x ∉ CSet n (knRayTable c 1) ∪ P1.D :=
      (Finset.mem_sdiff.mp (P1.U_def ▸ hxU1)).2
    have hyU1' : y ∉ CSet n (knRayTable c 1) ∪ P1.D :=
      (Finset.mem_sdiff.mp (P1.U_def ▸ hyU1)).2
    have ha₀x : a₀ ≠ x := fun h => hxU0' (Finset.mem_union_left _ (h ▸ hPC0 a₀ ha₀P))
    have ha₀y : a₀ ≠ y := fun h => hyU0' (Finset.mem_union_left _ (h ▸ hPC0 a₀ ha₀P))
    have ha₁x : a₁ ≠ x := fun h => hxU1' (Finset.mem_union_left _ (h ▸ hPC1 a₁ ha₁P))
    have ha₁y : a₁ ≠ y := fun h => hyU1' (Finset.mem_union_left _ (h ▸ hPC1 a₁ ha₁P))
    have hg0_val : knRayTable c 0 a₀ x = e := (hg0P a₀ ha₀P x hxU0).trans ha₀Eq
    have hg1_val : knRayTable c 1 a₁ y = e := (hg1P a₁ ha₁P y hyU1).trans ha₁Eq
    exact validRayPair_cross_of_kn_cube c hc_adj (by decide : (0 : Fin 3) ≠ 1)
      ha₀y ha₁x.symm hxy (hg0_val.trans hg1_val.symm)
  have hsubE0 : P0.E_priv ⊆ P1.CL := by
    intro e he
    have hex := P0.E_priv_sub he
    rw [hex1] at hex
    rcases Finset.mem_union.mp hex with hE1 | hCL1
    · exact absurd hE1 (Finset.disjoint_left.mp hdisjE he)
    · exact hCL1
  have hsubE1 : P1.E_priv ⊆ P0.CL := by
    intro e he
    have hex := P1.E_priv_sub he
    rw [hex0] at hex
    rcases Finset.mem_union.mp hex with hE0 | hCL0
    · exact absurd hE0 (Finset.disjoint_right.mp hdisjE he)
    · exact hCL0
  have hC0_sub_D1 : CSet n (knRayTable c 0) ⊆ P1.D := by
    intro c₀ hc₀
    have hc₀P : c₀ ∈ PSet n (knRayTable c 0) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      Finset.disjoint_right.mp (validRayPair_RSet_disjoint_CSet hg0) hc₀⟩
    have hc₀U : c₀ ∉ P0.U := fun h =>
      (Finset.mem_sdiff.mp (P0.U_def ▸ h)).2 (Finset.mem_union_left _ hc₀)
    have hcx : c₀ ≠ x := fun h => hc₀U (h ▸ hxU0)
    have hcy : c₀ ≠ y := fun h => hc₀U (h ▸ hyU0)
    have he_mem : P0.φ c₀ ∈ P0.E_priv := P0.φ_in_E c₀ hc₀P
    have he_CL1 : P0.φ c₀ ∈ P1.CL := hsubE0 he_mem
    obtain ⟨_, a₁, a₂, _, ha₂d, ha₁₂, h1, h2⟩ := P1.colCL_spec _ he_CL1
    have hgx : knRayTable c 0 c₀ x = P0.φ c₀ := hg0P c₀ hc₀P x hxU0
    have hgy : knRayTable c 0 c₀ y = P0.φ c₀ := hg0P c₀ hc₀P y hyU0
    have hd_ne_x : P1.colCL (P0.φ c₀) ≠ x := by
      intro hEq
      have ha_pick : ∃ a ∈ ({a₁, a₂} : Finset (Fin n)), a ≠ y := by
        by_cases h1y : a₁ = y
        · exact ⟨a₂, by simp, fun h2y => ha₁₂ (h1y.trans h2y.symm)⟩
        · exact ⟨a₁, by simp, h1y⟩
      obtain ⟨a, ha_mem, hay⟩ := ha_pick
      have hga : knRayTable c 1 a x = P0.φ c₀ := by
        rw [← hEq]
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
        rcases ha_mem with rfl | rfl <;> assumption
      exact validRayPair_cross_of_kn_cube c hc_adj (by decide : (0 : Fin 3) ≠ 1)
        hcx hay.symm hxy.symm (hgy.trans hga.symm)
    have hcd_eq : c₀ = P1.colCL (P0.φ c₀) := by
      by_contra hne
      have ha_pick : ∃ a ∈ ({a₁, a₂} : Finset (Fin n)), a ≠ x := by
        by_cases h1x : a₁ = x
        · exact ⟨a₂, by simp, fun h2x => ha₁₂ (h1x.trans h2x.symm)⟩
        · exact ⟨a₁, by simp, h1x⟩
      obtain ⟨a, ha_mem, hax⟩ := ha_pick
      have hga : knRayTable c 1 a (P1.colCL (P0.φ c₀)) = P0.φ c₀ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
        rcases ha_mem with rfl | rfl <;> assumption
      exact validRayPair_cross_of_kn_cube c hc_adj (by decide : (0 : Fin 3) ≠ 1)
        hne hax.symm hd_ne_x.symm (hgx.trans hga.symm)
    rw [hcd_eq, P1.D_eq_image]
    exact Finset.mem_image_of_mem _ he_CL1
  have hC1_sub_D0 : CSet n (knRayTable c 1) ⊆ P0.D := by
    intro c₁ hc₁
    have hc₁P : c₁ ∈ PSet n (knRayTable c 1) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      Finset.disjoint_right.mp (validRayPair_RSet_disjoint_CSet hg1) hc₁⟩
    have hc₁U : c₁ ∉ P1.U := fun h =>
      (Finset.mem_sdiff.mp (P1.U_def ▸ h)).2 (Finset.mem_union_left _ hc₁)
    have hcx : c₁ ≠ x := fun h => hc₁U (h ▸ hxU1)
    have hcy : c₁ ≠ y := fun h => hc₁U (h ▸ hyU1)
    have he_mem : P1.φ c₁ ∈ P1.E_priv := P1.φ_in_E c₁ hc₁P
    have he_CL0 : P1.φ c₁ ∈ P0.CL := hsubE1 he_mem
    obtain ⟨_, a₁, a₂, _, _, ha₁₂, h1, h2⟩ := P0.colCL_spec _ he_CL0
    have hgx : knRayTable c 1 c₁ x = P1.φ c₁ := hg1P c₁ hc₁P x hxU1
    have hgy : knRayTable c 1 c₁ y = P1.φ c₁ := hg1P c₁ hc₁P y hyU1
    have hd_ne_x : P0.colCL (P1.φ c₁) ≠ x := by
      intro hEq
      have ha_pick : ∃ a ∈ ({a₁, a₂} : Finset (Fin n)), a ≠ y := by
        by_cases h1y : a₁ = y
        · exact ⟨a₂, by simp, fun h2y => ha₁₂ (h1y.trans h2y.symm)⟩
        · exact ⟨a₁, by simp, h1y⟩
      obtain ⟨a, ha_mem, hay⟩ := ha_pick
      have hga : knRayTable c 0 a x = P1.φ c₁ := by
        rw [← hEq]
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
        rcases ha_mem with rfl | rfl <;> assumption
      exact validRayPair_cross_of_kn_cube c hc_adj (by decide : (1 : Fin 3) ≠ 0)
        hcx hay.symm hxy.symm (hgy.trans hga.symm)
    have hcd_eq : c₁ = P0.colCL (P1.φ c₁) := by
      by_contra hne
      have ha_pick : ∃ a ∈ ({a₁, a₂} : Finset (Fin n)), a ≠ x := by
        by_cases h1x : a₁ = x
        · exact ⟨a₂, by simp, fun h2x => ha₁₂ (h1x.trans h2x.symm)⟩
        · exact ⟨a₁, by simp, h1x⟩
      obtain ⟨a, ha_mem, hax⟩ := ha_pick
      have hga : knRayTable c 0 a (P0.colCL (P1.φ c₁)) = P1.φ c₁ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
        rcases ha_mem with rfl | rfl <;> assumption
      exact validRayPair_cross_of_kn_cube c hc_adj (by decide : (1 : Fin 3) ≠ 0)
        hne hax.symm hd_ne_x.symm (hgx.trans hga.symm)
    rw [hcd_eq, P0.D_eq_image]
    exact Finset.mem_image_of_mem _ he_CL0
  have hD_sub_R1 : ∀ d ∈ P1.D, d ∈ RSet n (knRayTable c 1) := by
    intro d hd
    have hd_notC1 : d ∉ CSet n (knRayTable c 1) := Finset.disjoint_right.mp hCD1 hd
    by_contra hd_notR
    have hdP : d ∈ PSet n (knRayTable c 1) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hd_notR⟩
    exact hd_notC1 (hPC1 d hdP)
  have hD_sub_R0 : ∀ d ∈ P0.D, d ∈ RSet n (knRayTable c 0) := by
    intro d hd
    have hd_notC0 : d ∉ CSet n (knRayTable c 0) := Finset.disjoint_right.mp hCD0 hd
    by_contra hd_notR
    have hdP : d ∈ PSet n (knRayTable c 0) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hd_notR⟩
    exact hd_notC0 (hPC0 d hdP)
  have hex_z : ∃ z : Fin n, z ∉ P0.U := by
    by_contra hno
    push Not at hno
    have hsub : Finset.univ ⊆ P0.U := fun z _ => hno z
    have hc := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin, hU0] at hc
    omega
  obtain ⟨z, hzU⟩ := hex_z
  have hzx : z ≠ x := fun h => hzU (h ▸ hxU0)
  have hzy : z ≠ y := fun h => hzU (h ▸ hyU0)
  have hsub_C0 : PSet n (knRayTable c 0) = CSet n (knRayTable c 0) :=
    Finset.Subset.antisymm hPC0 fun w hw =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        Finset.disjoint_right.mp (validRayPair_RSet_disjoint_CSet hg0) hw⟩
  have hsub_C1 : PSet n (knRayTable c 1) = CSet n (knRayTable c 1) :=
    Finset.Subset.antisymm hPC1 fun w hw =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        Finset.disjoint_right.mp (validRayPair_RSet_disjoint_CSet hg1) hw⟩
  have hE0_card : P0.E_priv.card = (CSet n (knRayTable c 0)).card := by
    rw [P0.E_priv_card, hsub_C0]
  have hE1_card : P1.E_priv.card = (CSet n (knRayTable c 1)).card := by
    rw [P1.E_priv_card, hsub_C1]
  have hdisjD : Disjoint P0.D P1.D := by
    rw [Finset.disjoint_left]
    intro d hd0 hd1
    have hdU0 : d ∉ P0.U := fun h =>
      (Finset.mem_sdiff.mp (P0.U_def ▸ h)).2 (Finset.mem_union_right _ hd0)
    have hdx : d ≠ x := fun h => hdU0 (h ▸ hxU0)
    have hdy : d ≠ y := fun h => hdU0 (h ▸ hyU0)
    have hg0_val := hg0R d (hD_sub_R0 d hd0) y hyU0 hdy.symm
    have hg1_val := hg1R d (hD_sub_R1 d hd1) x hxU1 hdx.symm
    exact validRayPair_cross_of_kn_cube c hc_adj (by decide : (0 : Fin 3) ≠ 1)
      hdx hdy.symm hxy.symm (Fin.ext (hg0_val.trans hg1_val.symm))
  have hD1_sub_C0 : P1.D ⊆ CSet n (knRayTable c 0) := by
    intro d hd1
    have hd_notU1 : d ∉ P1.U := fun h =>
      (Finset.mem_sdiff.mp (P1.U_def ▸ h)).2 (Finset.mem_union_right _ hd1)
    have hd_mem : d ∈ CSet n (knRayTable c 0) ∪ P0.D := by
      rw [← hfin0, Finset.mem_sdiff]
      exact ⟨Finset.mem_univ _, fun h => hd_notU1 (hU_eq ▸ h)⟩
    rcases Finset.mem_union.mp hd_mem with hdC0 | hdD0
    · exact hdC0
    · exact absurd hd1 (Finset.disjoint_left.mp hdisjD hdD0)
  have hC0_eq_D1 : CSet n (knRayTable c 0) = P1.D :=
    Finset.Subset.antisymm hC0_sub_D1 hD1_sub_C0
  have hC0_ge_C1 : (CSet n (knRayTable c 0)).card + (CSet n (knRayTable c 1)).card = n - 2 ∧
      (CSet n (knRayTable c 0)).card = P1.D.card := by
    have hCD1_size : (CSet n (knRayTable c 1)).card + P1.D.card = n - 2 := by
      have h1 : (Finset.univ \ P1.U : Finset (Fin n)).card = n - 2 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin, hU1]
      rw [hfin1, Finset.card_union_of_disjoint hCD1] at h1
      exact h1
    have heq : (CSet n (knRayTable c 0)).card = P1.D.card := congrArg Finset.card hC0_eq_D1
    omega
  have hc_xyz : ∀ u v : Fin n, u ∈ P0.U → v ∈ P0.U → u ≠ v →
      c ![u, v, z] = Fin.castLE (by omega) z := by
    intro u v hu hv huv
    have huz : z ≠ u := fun h => hzU (h ▸ hu)
    have hvz : z ≠ v := fun h => hzU (h ▸ hv)
    have hu1 : u ∈ P1.U := hU_eq ▸ hu
    have hv1 : v ∈ P1.U := hU_eq ▸ hv
    have huR1 : u ∈ RSet n (knRayTable c 1) := by
      by_contra hu_notR
      have huP : u ∈ PSet n (knRayTable c 1) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu_notR⟩
      exact (Finset.mem_sdiff.mp (P1.U_def ▸ hu1)).2 (Finset.mem_union_left _ (hPC1 u huP))
    have hvR0 : v ∈ RSet n (knRayTable c 0) := by
      by_contra hv_notR
      have hvP : v ∈ PSet n (knRayTable c 0) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv_notR⟩
      exact (Finset.mem_sdiff.mp (P0.U_def ▸ hv)).2 (Finset.mem_union_left _ (hPC0 v hvP))
    have hkill_u : c ![u, v, z] ≠ Fin.castLE (by omega) u := by
      have hg1u : (knRayTable c 1 u v).1 = u.1 := hg1R u huR1 v hv1 huv.symm
      have hne : c ![u, v, z] ≠ knRayTable c 1 u v := by
        refine hc_adj ![u, v, z] (knRayTupleGen 1 u v) fun k => ?_
        fin_cases k
        · exact huv
        · exact huv.symm
        · exact hvz
      exact fun heq => hne (heq.trans (Fin.ext hg1u.symm))
    have hkill_v : c ![u, v, z] ≠ Fin.castLE (by omega) v := by
      have hg0v : (knRayTable c 0 v u).1 = v.1 := hg0R v hvR0 u hu huv
      have hne : c ![u, v, z] ≠ knRayTable c 0 v u := by
        refine hc_adj ![u, v, z] (knRayTupleGen 0 v u) fun k => ?_
        fin_cases k
        · exact huv
        · exact huv.symm
        · exact huz
      exact fun heq => hne (heq.trans (Fin.ext hg0v.symm))
    have hkill_other : ∀ a : Fin n, a ≠ u → a ≠ v → a ≠ z →
        c ![u, v, z] ≠ Fin.castLE (by omega) a := by
      intro a hau hav haz
      rw [← hc_const a]
      refine hc_adj ![u, v, z] (fun _ => a) fun k => ?_
      fin_cases k
      · exact hau.symm
      · exact hav.symm
      · exact haz.symm
    have hkill_E0 : ∀ e ∈ P0.E_priv, c ![u, v, z] ≠ e := by
      intro e he
      have he' : e ∈ (PSet n (knRayTable c 0)).image P0.φ := P0.E_priv_eq ▸ he
      rcases Finset.mem_image.mp he' with ⟨a₀, ha₀P, rfl⟩
      have ha₀u : a₀ ≠ u := fun h =>
        (Finset.mem_sdiff.mp (P0.U_def ▸ hu)).2 (Finset.mem_union_left _ (h ▸ hPC0 a₀ ha₀P))
      have hgu : knRayTable c 0 a₀ u = P0.φ a₀ := hg0P a₀ ha₀P u hu
      rw [← hgu]
      refine hc_adj ![u, v, z] (knRayTupleGen 0 a₀ u) fun k => ?_
      fin_cases k
      · exact ha₀u.symm
      · exact huv.symm
      · exact huz
    have hkill_E1 : ∀ e ∈ P1.E_priv, c ![u, v, z] ≠ e := by
      intro e he
      have he' : e ∈ (PSet n (knRayTable c 1)).image P1.φ := P1.E_priv_eq ▸ he
      rcases Finset.mem_image.mp he' with ⟨a₁, ha₁P, rfl⟩
      have ha₁v : a₁ ≠ v := fun h =>
        (Finset.mem_sdiff.mp (P1.U_def ▸ hv1)).2 (Finset.mem_union_left _ (h ▸ hPC1 a₁ ha₁P))
      have hgv : knRayTable c 1 a₁ v = P1.φ a₁ := hg1P a₁ ha₁P v hv1
      rw [← hgv]
      refine hc_adj ![u, v, z] (knRayTupleGen 1 a₁ v) fun k => ?_
      fin_cases k
      · exact huv
      · exact ha₁v.symm
      · exact hvz
    have h_not_extra : c ![u, v, z] ∉ extraColors n := by
      intro hex
      have hcard_union : (P0.E_priv ∪ P1.E_priv).card = n - 2 := by
        rw [Finset.card_union_of_disjoint hdisjE]
        omega
      have hex_union : P0.E_priv ∪ P1.E_priv = extraColors n :=
        Finset.eq_of_subset_of_card_le (Finset.union_subset P0.E_priv_sub P1.E_priv_sub)
          (by rw [card_extraColors hn, hcard_union])
      rw [← hex_union] at hex
      rcases Finset.mem_union.mp hex with h0 | h1
      · exact hkill_E0 _ h0 rfl
      · exact hkill_E1 _ h1 rfl
    rw [mem_extraColors_iff] at h_not_extra
    have hlt : (c ![u, v, z]).1 < n := by omega
    let a : Fin n := ⟨(c ![u, v, z]).1, hlt⟩
    have ha_eq : c ![u, v, z] = Fin.castLE (by omega) a := Fin.ext rfl
    by_cases hau : a = u
    · exact absurd (ha_eq.trans (congrArg (Fin.castLE (by omega)) hau)) hkill_u
    · by_cases hav : a = v
      · exact absurd (ha_eq.trans (congrArg (Fin.castLE (by omega)) hav)) hkill_v
      · by_cases haz : a = z
        · exact ha_eq.trans (congrArg (Fin.castLE (by omega)) haz)
        · exact absurd ha_eq (hkill_other a hau hav haz)
  have hz_mem_C0D0 : z ∈ CSet n (knRayTable c 0) ∪ P0.D := by
    rw [← hfin0]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzU⟩
  have hc_yx : c ![y, x, z] = Fin.castLE (by omega) z := hc_xyz y x hyU0 hxU0 hxy.symm
  rcases Finset.mem_union.mp hz_mem_C0D0 with hzC0 | hzD0
  · have hzD1 : z ∈ P1.D := hC0_eq_D1 ▸ hzC0
    have hzR1 : z ∈ RSet n (knRayTable c 1) := hD_sub_R1 z hzD1
    have hgx : (knRayTable c 1 z x).1 = z.1 := hg1R z hzR1 x hxU1 hzx.symm
    have hne : knRayTable c 1 z x ≠ c ![y, x, z] := by
      refine hc_adj (knRayTupleGen 1 z x) ![y, x, z] fun k => ?_
      fin_cases k
      · exact hxy
      · exact hzx
      · exact hzx.symm
    exact hne ((Fin.ext hgx).trans hc_yx.symm)
  · have hzR0 : z ∈ RSet n (knRayTable c 0) := hD_sub_R0 z hzD0
    have hgy : (knRayTable c 0 z y).1 = z.1 := hg0R z hzR0 y hyU0 hzy.symm
    have hne : knRayTable c 0 z y ≠ c ![y, x, z] := by
      refine hc_adj (knRayTupleGen 0 z y) ![y, x, z] fun k => ?_
      fin_cases k
      · exact hzy
      · exact hxy.symm
      · exact hzy.symm
    exact hne ((Fin.ext hgy).trans hc_yx.symm)

private lemma not_two_priv_U_eq_two_both {n : ℕ} (hn : 3 ≤ n)
    (c : (Fin 3 → Fin n) → Fin (2 * n - 2))
    (hc_adj : ∀ u v : Fin 3 → Fin n, (∀ k : Fin 3, u k ≠ v k) → c u ≠ c v)
    (hc_const : ∀ a : Fin n, c (fun _ => a) = Fin.castLE (by omega) a)
    (P0 : PrivateRayDecomposition n (knRayTable c 0))
    (P1 : PrivateRayDecomposition n (knRayTable c 1))
    (hU0 : P0.U.card = 2) (hU1 : P1.U.card = 2) : False := by
  have hg0 := validRayPair_of_kn_cube hn c hc_adj hc_const 0
  have hg1 := validRayPair_of_kn_cube hn c hc_adj hc_const 1
  obtain ⟨_, hLR0, _, hD0_eq_CL0, hCD0, hPC0, hg0P, hg0R, _, hex0, hfin0⟩ :=
    privRay_U_eq_two_props hn hg0 P0 hU0
  obtain ⟨_, _, _, hD1_eq_CL1, hCD1, hPC1, hg1P, hg1R, _, hex1, hfin1⟩ :=
    privRay_U_eq_two_props hn hg1 P1 hU1
  by_cases hU_inter : (P0.U ∩ P1.U).Nonempty
  · obtain ⟨x, hx⟩ := hU_inter
    have hx0 : x ∈ P0.U := (Finset.mem_inter.mp hx).1
    have hx1 : x ∈ P1.U := (Finset.mem_inter.mp hx).2
    have hR0 : x ∈ RSet n (knRayTable c 0) := by
      by_contra hnotR
      have hxP : x ∈ PSet n (knRayTable c 0) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotR⟩
      exact (Finset.mem_sdiff.mp (P0.U_def ▸ hx0)).2 (Finset.mem_union_left _ (hPC0 x hxP))
    have hR1 : x ∈ RSet n (knRayTable c 1) := by
      by_contra hnotR
      have hxP : x ∈ PSet n (knRayTable c 1) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotR⟩
      exact (Finset.mem_sdiff.mp (P1.U_def ▸ hx1)).2 (Finset.mem_union_left _ (hPC1 x hxP))
    have hU_sub : P0.U ⊆ P1.U := by
      intro b hb
      by_cases hbx : b = x
      · exact hbx ▸ hx1
      · have h0b : (knRayTable c 0 x b).1 = x.1 := hg0R x hR0 b hb hbx
        have hex_y : ∃ y ∈ P1.U, y ≠ x := by
          have hlt : (P1.U.erase x).card = 1 := by
            rw [Finset.card_erase_of_mem hx1, hU1]
          obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (P1.U.erase x).card)
          exact ⟨y, (Finset.mem_erase.mp hy).2, (Finset.mem_erase.mp hy).1⟩
        obtain ⟨y, hy1, hyx⟩ := hex_y
        have h1y : (knRayTable c 1 x y).1 = x.1 := hg1R x hR1 y hy1 hyx
        have hby : b = y := by
          by_contra hne
          exact validRayPair_cross_of_kn_cube c hc_adj (by decide : (0 : Fin 3) ≠ 1)
            hyx.symm hbx hne (Fin.ext (h0b.trans h1y.symm))
        exact hby ▸ hy1
    have hU_eq : P0.U = P1.U := Finset.eq_of_subset_of_card_le hU_sub (by omega)
    exact not_two_priv_U_eq_two_same hn c hc_adj hc_const P0 P1 hU0 hU1 hU_eq
  · rw [Finset.not_nonempty_iff_eq_empty] at hU_inter
    have hdisjU : Disjoint P0.U P1.U := Finset.disjoint_iff_inter_eq_empty.mpr hU_inter
    have hdisjE : Disjoint P0.E_priv P1.E_priv := by
      rw [Finset.disjoint_left]
      intro e he0 he1
      have he0' : e ∈ (PSet n (knRayTable c 0)).image P0.φ := P0.E_priv_eq ▸ he0
      have he1' : e ∈ (PSet n (knRayTable c 1)).image P1.φ := P1.E_priv_eq ▸ he1
      rcases Finset.mem_image.mp he0' with ⟨a₀, ha₀P, ha₀Eq⟩
      rcases Finset.mem_image.mp he1' with ⟨a₁, ha₁P, ha₁Eq⟩
      have hex0_u : ∃ u ∈ P0.U, u ≠ a₁ := by
        have h1 : 1 ≤ (P0.U.erase a₁).card := by
          by_cases ha₁0 : a₁ ∈ P0.U
          · rw [Finset.card_erase_of_mem ha₁0, hU0]
          · rw [Finset.erase_eq_of_notMem ha₁0, hU0]; omega
        obtain ⟨u, hu⟩ := Finset.card_pos.mp h1
        exact ⟨u, (Finset.mem_erase.mp hu).2, (Finset.mem_erase.mp hu).1⟩
      have hex1_v : ∃ v ∈ P1.U, v ≠ a₀ := by
        have h1 : 1 ≤ (P1.U.erase a₀).card := by
          by_cases ha₀1 : a₀ ∈ P1.U
          · rw [Finset.card_erase_of_mem ha₀1, hU1]
          · rw [Finset.erase_eq_of_notMem ha₀1, hU1]; omega
        obtain ⟨v, hv⟩ := Finset.card_pos.mp h1
        exact ⟨v, (Finset.mem_erase.mp hv).2, (Finset.mem_erase.mp hv).1⟩
      obtain ⟨u, huU, hua₁⟩ := hex0_u
      obtain ⟨v, hvU, hva₀⟩ := hex1_v
      have huv : u ≠ v := fun h => Finset.disjoint_left.mp hdisjU huU (h ▸ hvU)
      have h0u : knRayTable c 0 a₀ u = e := (hg0P a₀ ha₀P u huU).trans ha₀Eq
      have h1v : knRayTable c 1 a₁ v = e := (hg1P a₁ ha₁P v hvU).trans ha₁Eq
      exact validRayPair_cross_of_kn_cube c hc_adj (by decide : (0 : Fin 3) ≠ 1)
        hva₀.symm hua₁ huv (h0u.trans h1v.symm)
    have hsubE0 : P0.E_priv ⊆ P1.CL := by
      intro e he
      have hex := P0.E_priv_sub he
      rw [hex1] at hex
      rcases Finset.mem_union.mp hex with hE1 | hCL1
      · exact absurd hE1 (Finset.disjoint_left.mp hdisjE he)
      · exact hCL1
    have hsubE1 : P1.E_priv ⊆ P0.CL := by
      intro e he
      have hex := P1.E_priv_sub he
      rw [hex0] at hex
      rcases Finset.mem_union.mp hex with hE0 | hCL0
      · exact absurd hE0 (Finset.disjoint_right.mp hdisjE he)
      · exact hCL0
    have hC0_sub_D1 : CSet n (knRayTable c 0) ⊆ P1.D := by
      intro c₀ hc₀
      have hc₀P : c₀ ∈ PSet n (knRayTable c 0) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        Finset.disjoint_right.mp (validRayPair_RSet_disjoint_CSet hg0) hc₀⟩
      have he_CL1 : P0.φ c₀ ∈ P1.CL := hsubE0 (P0.φ_in_E c₀ hc₀P)
      obtain ⟨_, a₁, a₂, _, _, ha₁₂, h1, h2⟩ := P1.colCL_spec _ he_CL1
      obtain ⟨u₁, u₂, hu12, hU0_pair⟩ := Finset.card_eq_two.mp hU0
      let d := P1.colCL (P0.φ c₀)
      have hcd : c₀ = d := by
        by_contra hne
        have hd_eq : ∀ u ∈ P0.U, u = d := fun u hu => by
          by_contra hud
          have ha_pick : ∃ a ∈ ({a₁, a₂} : Finset (Fin n)), a ≠ u := by
            by_cases h1u : a₁ = u
            · exact ⟨a₂, by simp, fun h2u => ha₁₂ (h1u.trans h2u.symm)⟩
            · exact ⟨a₁, by simp, h1u⟩
          obtain ⟨a, ha_mem, hau⟩ := ha_pick
          have hga : knRayTable c 1 a d = P0.φ c₀ := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
            rcases ha_mem with rfl | rfl <;> assumption
          exact validRayPair_cross_of_kn_cube c hc_adj (by decide : (0 : Fin 3) ≠ 1)
            hne hau.symm hud ((hg0P c₀ hc₀P u hu).trans hga.symm)
        have hu₁U : u₁ ∈ P0.U := by rw [hU0_pair]; simp
        have hu₂U : u₂ ∈ P0.U := by rw [hU0_pair]; simp
        exact hu12 ((hd_eq u₁ hu₁U).trans (hd_eq u₂ hu₂U).symm)
      rw [hcd, P1.D_eq_image]
      exact Finset.mem_image_of_mem _ he_CL1
    obtain ⟨u₁, u₂, hu12, hU0_pair⟩ := Finset.card_eq_two.mp hU0
    obtain ⟨v₁, v₂, hv12, hU1_pair⟩ := Finset.card_eq_two.mp hU1
    have hv₁U1 : v₁ ∈ P1.U := by rw [hU1_pair]; simp
    have hv₂U1 : v₂ ∈ P1.U := by rw [hU1_pair]; simp
    have hv₁R1 : v₁ ∈ RSet n (knRayTable c 1) := by
      by_contra hnotR
      have hvP : v₁ ∈ PSet n (knRayTable c 1) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotR⟩
      exact (Finset.mem_sdiff.mp (P1.U_def ▸ hv₁U1)).2 (Finset.mem_union_left _ (hPC1 v₁ hvP))
    have hu₁U0 : u₁ ∈ P0.U := by rw [hU0_pair]; simp
    have hu₁C0 : u₁ ∉ CSet n (knRayTable c 0) := fun h =>
      (Finset.mem_sdiff.mp (P0.U_def ▸ hu₁U0)).2 (Finset.mem_union_left _ h)
    have hv1u1 : v₁ ≠ u₁ := fun h => Finset.disjoint_left.mp hdisjU hu₁U0 (h ▸ hv₁U1)
    have hv2u1 : v₂ ≠ u₁ := fun h => Finset.disjoint_left.mp hdisjU hu₁U0 (h ▸ hv₂U1)
    have h1_val : (knRayTable c 1 v₁ v₂).1 = v₁.1 := hg1R v₁ hv₁R1 v₂ hv₂U1 hv12.symm
    have h0_ne : (knRayTable c 0 v₁ u₁).1 ≠ v₁.1 := fun hEq =>
      validRayPair_cross_of_kn_cube c hc_adj (by decide : (0 : Fin 3) ≠ 1)
        hv12 hv1u1.symm hv2u1.symm (Fin.ext (hEq.trans h1_val.symm))
    have h0_ex : knRayTable c 0 v₁ u₁ ∈ extraColors n := by
      rcases validRayPair_value_dichotomy hg0 hv1u1 with hv_eq | hu_eq | hex
      · exact absurd hv_eq h0_ne
      · exact absurd ((mem_CSet_iff u₁).mpr ⟨v₁, hv1u1, hu_eq⟩) hu₁C0
      · exact hex
    have h0_EL := P0.extra_not_CL_of_U hv1u1 hu₁U0 h0_ex
    have hv₁C0 : v₁ ∈ CSet n (knRayTable c 0) := by
      rcases P0.row_owner_eq_of_mem hv1u1 rfl h0_EL with ⟨hvP0, _⟩ | ⟨_, hMR0, _⟩
      · exact hPC0 v₁ hvP0
      · have hL : knRayTable c 0 v₁ u₁ ∈ P0.LR :=
          (Finset.mem_filter.mp (P0.M_R_def ▸ hMR0)).1
        exact absurd hL (by simp [hLR0])
    exact (Finset.mem_sdiff.mp (P1.U_def ▸ hv₁U1)).2
      (Finset.mem_union_right _ (hC0_sub_D1 hv₁C0))

private lemma not_two_priv_U_eq_two_one {n : ℕ} (hn : 3 ≤ n)
    (c : (Fin 3 → Fin n) → Fin (2 * n - 2))
    (hc_adj : ∀ u v : Fin 3 → Fin n, (∀ k : Fin 3, u k ≠ v k) → c u ≠ c v)
    (hc_const : ∀ a : Fin n, c (fun _ => a) = Fin.castLE (by omega) a)
    (P0 : PrivateRayDecomposition n (knRayTable c 0))
    (P1 : PrivateRayDecomposition n (knRayTable c 1))
    (hU0 : P0.U.card = 2) (hU1 : 3 ≤ P1.U.card) : False := by
  have hg0 := validRayPair_of_kn_cube hn c hc_adj hc_const 0
  have hg1 := validRayPair_of_kn_cube hn c hc_adj hc_const 1
  obtain ⟨_, _, _, _, _, hPC0, hg0P, hg0R, _, hex0, _⟩ :=
    privRay_U_eq_two_props hn hg0 P0 hU0
  obtain ⟨u, v, huv, hU0_pair⟩ := Finset.card_eq_two.mp hU0
  have hU0_R : P0.U ⊆ RSet n (knRayTable c 0) := fun w hw => by
    by_contra hnotR
    have hwP : w ∈ PSet n (knRayTable c 0) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotR⟩
    exact (Finset.mem_sdiff.mp (P0.U_def ▸ hw)).2 (Finset.mem_union_left _ (hPC0 w hwP))
  let U1' := P1.U \ P0.U
  have h_g1_extra : ∀ w ∈ P0.U, ∀ b ∈ U1',
      knRayTable c 1 w b ∈ P1.E_priv ∪ P1.LR := by
    intro w hw b hb
    have hb1 : b ∈ P1.U := (Finset.mem_sdiff.mp hb).1
    have hb0 : b ∉ P0.U := (Finset.mem_sdiff.mp hb).2
    have hbw : b ≠ w := fun h => hb0 (h ▸ hw)
    let w' := if w = u then v else u
    have hw'0 : w' ∈ P0.U := by
      dsimp [w']; split_ifs <;> rw [hU0_pair] <;> simp
    have hww' : w' ≠ w := by
      dsimp [w']
      split_ifs with hwu
      · exact hwu ▸ huv.symm
      · have hwv : w = v := by
          rw [hU0_pair, Finset.mem_insert, Finset.mem_singleton] at hw
          exact hw.resolve_left hwu
        exact hwv ▸ huv
    have hw'b : w' ≠ b := fun h => hb0 (h ▸ hw'0)
    have h0w : (knRayTable c 0 w w').1 = w.1 := hg0R w (hU0_R hw) w' hw'0 hww'
    have hne_w : (knRayTable c 1 w b).1 ≠ w.1 := fun hEq =>
      validRayPair_cross_of_kn_cube c hc_adj (by decide : (0 : Fin 3) ≠ 1)
        hbw.symm hww' hw'b (Fin.ext (h0w.trans hEq.symm))
    have hbC1 : b ∉ CSet n (knRayTable c 1) := fun h =>
      (Finset.mem_sdiff.mp (P1.U_def ▸ hb1)).2 (Finset.mem_union_left _ h)
    have hex : knRayTable c 1 w b ∈ extraColors n := by
      rcases validRayPair_value_dichotomy hg1 hbw.symm with hw_eq | hb_eq | hex
      · exact absurd hw_eq hne_w
      · exact absurd ((mem_CSet_iff b).mpr ⟨w, hbw.symm, hb_eq⟩) hbC1
      · exact hex
    exact P1.extra_not_CL_of_U hbw.symm hb1 hex
  let Q1P := P0.U ∩ PSet n (knRayTable c 1)
  let Q1R := P0.U ∩ RSet n (knRayTable c 1)
  have hQ1_split : Q1P.card + Q1R.card = 2 := by
    have h1 : Q1P = P0.U.filter (fun w => ¬ w ∈ RSet n (knRayTable c 1)) := by
      ext w; simp [Q1P, mem_PSet_iff]
    have h2 : Q1R = P0.U.filter (fun w => w ∈ RSet n (knRayTable c 1)) := by
      ext w; simp [Q1R]
    rw [h1, h2]
    have hsp := Finset.card_filter_add_card_filter_not (s := P0.U)
      (p := fun w => w ∈ RSet n (knRayTable c 1))
    omega
  have hU1'_ge : Q1P.card + P1.M_P.card + P1.M_R.card ≤ U1'.card := by
    have hU1_cap_le : (P1.U ∩ P0.U).card ≤ (NSet n (knRayTable c 1)).card + Q1R.card := by
      have hsub : P1.U ∩ P0.U ⊆ NSet n (knRayTable c 1) ∪ Q1R := by
        intro w hw
        have hwU1 := (Finset.mem_inter.mp hw).1
        have hwU0 := (Finset.mem_inter.mp hw).2
        rw [Finset.mem_union]
        by_cases hwR : w ∈ RSet n (knRayTable c 1)
        · right; exact Finset.mem_inter.mpr ⟨hwU0, hwR⟩
        · left
          have hwC : w ∉ CSet n (knRayTable c 1) := fun h =>
            (Finset.mem_sdiff.mp (P1.U_def ▸ hwU1)).2 (Finset.mem_union_left _ h)
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwR⟩, hwC⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hU1'_eq : U1'.card = P1.U.card - (P1.U ∩ P0.U).card := by
      dsimp [U1']
      rw [Finset.card_sdiff, Finset.inter_comm]
    have hge := P1.U_card_ge
    omega
  have hU1'_pos : 0 < U1'.card := by
    have h1 : (P1.U ∩ P0.U).card ≤ P0.U.card := Finset.card_le_card Finset.inter_subset_right
    have h2 : U1'.card = P1.U.card - (P1.U ∩ P0.U).card := by
      rw [Finset.card_sdiff, Finset.inter_comm]
    omega
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp hU1'_pos
  have h_Q1R_le_MR : Q1R.card ≤ P1.M_R.card := by
    let fR : Fin n → Fin (2 * n - 2) := fun w => knRayTable c 1 w b₀
    have hfR_maps : ∀ w ∈ Q1R, fR w ∈ P1.M_R := fun w hw => by
      have hw0 := (Finset.mem_inter.mp hw).1
      have hwR1 := (Finset.mem_inter.mp hw).2
      have hbw : b₀ ≠ w := fun h => (Finset.mem_sdiff.mp hb₀).2 (h ▸ hw0)
      have hEL := h_g1_extra w hw0 b₀ hb₀
      rcases P1.row_owner_eq_of_mem hbw.symm rfl hEL with ⟨hwP1, _⟩ | ⟨_, hMR, _⟩
      · exact absurd hwR1 (Finset.mem_sdiff.mp hwP1).2
      · exact hMR
    have hfR_inj : Set.InjOn fR Q1R := fun w₁ hw₁ w₂ hw₂ hEq => by
      have hw10 := (Finset.mem_inter.mp hw₁).1
      have hw20 := (Finset.mem_inter.mp hw₂).1
      have hbw1 : b₀ ≠ w₁ := fun h => (Finset.mem_sdiff.mp hb₀).2 (h ▸ hw10)
      have hbw2 : b₀ ≠ w₂ := fun h => (Finset.mem_sdiff.mp hb₀).2 (h ▸ hw20)
      have hEL1 := h_g1_extra w₁ hw10 b₀ hb₀
      have hEL2 : knRayTable c 1 w₁ b₀ ∈ P1.E_priv ∪ P1.LR := by
        rw [show knRayTable c 1 w₁ b₀ = knRayTable c 1 w₂ b₀ from hEq]
        exact h_g1_extra w₂ hw20 b₀ hb₀
      rcases P1.row_owner_eq_of_mem hbw1.symm rfl hEL1 with ⟨hwP1, _⟩ | ⟨_, _, hown1⟩
      · exact absurd (Finset.mem_inter.mp hw₁).2 (Finset.mem_sdiff.mp hwP1).2
      · rcases P1.row_owner_eq_of_mem hbw2.symm hEq.symm hEL2 with ⟨hwP2, _⟩ | ⟨_, _, hown2⟩
        · exact absurd (Finset.mem_inter.mp hw₂).2 (Finset.mem_sdiff.mp hwP2).2
        · exact hown1.symm.trans hown2
    calc Q1R.card = (Q1R.image fR).card := (Finset.card_image_of_injOn hfR_inj).symm
      _ ≤ P1.M_R.card := Finset.card_le_card (Finset.image_subset_iff.mpr hfR_maps)
  let S_target : Finset (Fin (2 * n - 2)) := Q1P.image P1.φ ∪ P1.M_P ∪ P1.M_R
  have hS_card : S_target.card ≤ Q1P.card + P1.M_P.card + P1.M_R.card := by
    have h1 := Finset.card_union_le (Q1P.image P1.φ ∪ P1.M_P) P1.M_R
    have h2 := Finset.card_union_le (Q1P.image P1.φ) P1.M_P
    have h3 : (Q1P.image P1.φ).card ≤ Q1P.card := Finset.card_image_le
    dsimp [S_target]
    omega
  let cells : Finset (Fin n × Fin n) := P0.U ×ˢ U1'
  have hcells_card : cells.card = 2 * U1'.card := by rw [Finset.card_product, hU0]
  have hcells_maps : ∀ p ∈ cells, knRayTable c 1 p.1 p.2 ∈ S_target := fun ⟨w, b⟩ hp => by
    have hw : w ∈ P0.U := (Finset.mem_product.mp hp).1
    have hb : b ∈ U1' := (Finset.mem_product.mp hp).2
    have hbw : b ≠ w := fun h => (Finset.mem_sdiff.mp hb).2 (h ▸ hw)
    have hEL := h_g1_extra w hw b hb
    rcases P1.row_owner_eq_of_mem hbw.symm rfl hEL with ⟨hwP1, hφw | ⟨hMP, _⟩⟩ | ⟨_, hMR, _⟩
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      rw [hφw]
      exact Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨hw, hwP1⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hMP)
    · exact Finset.mem_union_right _ hMR
  have hcells_inj : Set.InjOn (fun p : Fin n × Fin n => knRayTable c 1 p.1 p.2) cells := by
    rintro ⟨w₁, b₁⟩ hp1 ⟨w₂, b₂⟩ hp2 hEq
    have hw1 : w₁ ∈ P0.U := (Finset.mem_product.mp hp1).1
    have hb1 : b₁ ∈ U1' := (Finset.mem_product.mp hp1).2
    have hw2 : w₂ ∈ P0.U := (Finset.mem_product.mp hp2).1
    have hb2 : b₂ ∈ U1' := (Finset.mem_product.mp hp2).2
    have hbw1 : b₁ ≠ w₁ := fun h => (Finset.mem_sdiff.mp hb1).2 (h ▸ hw1)
    have hbw2 : b₂ ≠ w₂ := fun h => (Finset.mem_sdiff.mp hb2).2 (h ▸ hw2)
    have hEq' : knRayTable c 1 w₁ b₁ = knRayTable c 1 w₂ b₂ := hEq
    have hw12 : w₁ = w₂ := by
      have hEL1 := h_g1_extra w₁ hw1 b₁ hb1
      have hEL2 : knRayTable c 1 w₁ b₁ ∈ P1.E_priv ∪ P1.LR := by
        rw [hEq']; exact h_g1_extra w₂ hw2 b₂ hb2
      rcases P1.row_owner_eq_of_mem hbw1.symm rfl hEL1 with
          ⟨hw1P, hφ1 | ⟨hMP1, ho1⟩⟩ | ⟨_, hMR1, ho1⟩ <;>
        rcases P1.row_owner_eq_of_mem hbw2.symm hEq'.symm hEL2 with
          ⟨hw2P, hφ2 | ⟨hMP2, ho2⟩⟩ | ⟨_, hMR2, ho2⟩
      · exact P1.φ_inj hw1P hw2P (hφ1.symm.trans hφ2)
      · have hL := (Finset.mem_filter.mp (P1.M_P_def ▸ hMP2)).1
        have hmem : P1.φ w₁ ∈ P1.E_priv := P1.φ_in_E w₁ hw1P
        rw [← hφ1] at hmem
        exact absurd hmem (Finset.mem_sdiff.mp (P1.M_def ▸ P1.LR_sub_M hL)).2
      · have hL := (Finset.mem_filter.mp (P1.M_R_def ▸ hMR2)).1
        have hmem : P1.φ w₁ ∈ P1.E_priv := P1.φ_in_E w₁ hw1P
        rw [← hφ1] at hmem
        exact absurd hmem (Finset.mem_sdiff.mp (P1.M_def ▸ P1.LR_sub_M hL)).2
      · have hL := (Finset.mem_filter.mp (P1.M_P_def ▸ hMP1)).1
        have hmem : P1.φ w₂ ∈ P1.E_priv := P1.φ_in_E w₂ hw2P
        rw [← hφ2] at hmem
        exact absurd hmem (Finset.mem_sdiff.mp (P1.M_def ▸ P1.LR_sub_M hL)).2
      · exact ho1.symm.trans ho2
      · exact ho1.symm.trans ho2
      · have hL := (Finset.mem_filter.mp (P1.M_R_def ▸ hMR1)).1
        have hmem : P1.φ w₂ ∈ P1.E_priv := P1.φ_in_E w₂ hw2P
        rw [← hφ2] at hmem
        exact absurd hmem (Finset.mem_sdiff.mp (P1.M_def ▸ P1.LR_sub_M hL)).2
      · exact ho1.symm.trans ho2
      · exact ho1.symm.trans ho2
    subst hw12
    suffices hb12 : b₁ = b₂ from Prod.ext rfl hb12
    by_contra hbne
    let e := knRayTable c 1 w₁ b₁
    have he_ex : e ∈ extraColors n := by
      rcases P1.row_owner_eq_of_mem hbw1.symm rfl (h_g1_extra w₁ hw1 b₁ hb1) with
          ⟨hwP, hφw | ⟨hMP, _⟩⟩ | ⟨_, hMR, _⟩
      · have hmem : P1.φ w₁ ∈ P1.E_priv := P1.φ_in_E w₁ hwP
        exact P1.E_priv_sub (by rw [← hφw] at hmem; exact hmem)
      · have hL := (Finset.mem_filter.mp (P1.M_P_def ▸ hMP)).1
        exact (Finset.mem_sdiff.mp (P1.M_def ▸ P1.LR_sub_M hL)).1
      · have hL := (Finset.mem_filter.mp (P1.M_R_def ▸ hMR)).1
        exact (Finset.mem_sdiff.mp (P1.M_def ▸ P1.LR_sub_M hL)).1
    let w' := if w₁ = u then v else u
    have hw'0 : w' ∈ P0.U := by dsimp [w']; split_ifs <;> rw [hU0_pair] <;> simp
    have hww' : w' ≠ w₁ := by
      dsimp [w']
      split_ifs with hwu
      · exact hwu ▸ huv.symm
      · have hwv : w₁ = v := by
          rw [hU0_pair, Finset.mem_insert, Finset.mem_singleton] at hw1
          exact hw1.resolve_left hwu
        exact hwv ▸ huv
    have hw'b1 : w' ≠ b₁ := fun h => (Finset.mem_sdiff.mp hb1).2 (h ▸ hw'0)
    have hw'b2 : w' ≠ b₂ := fun h => (Finset.mem_sdiff.mp hb2).2 (h ▸ hw'0)
    rw [hex0] at he_ex
    rcases Finset.mem_union.mp he_ex with heE0 | heCL0
    · have heE0' : e ∈ (PSet n (knRayTable c 0)).image P0.φ := P0.E_priv_eq ▸ heE0
      rcases Finset.mem_image.mp heE0' with ⟨c₀, hc₀P, hc₀Eq⟩
      have h0w' : knRayTable c 0 c₀ w' = e := (hg0P c₀ hc₀P w' hw'0).trans hc₀Eq
      have hc₀b1 : c₀ = b₁ := by
        by_contra hne
        exact validRayPair_cross_of_kn_cube c hc_adj (by decide : (0 : Fin 3) ≠ 1)
          hne hww' hw'b1 (h0w'.trans rfl)
      have hc₀b2 : c₀ = b₂ := by
        by_contra hne
        exact validRayPair_cross_of_kn_cube c hc_adj (by decide : (0 : Fin 3) ≠ 1)
          hne hww' hw'b2 (h0w'.trans hEq')
      exact hbne (hc₀b1.symm.trans hc₀b2)
    · obtain ⟨_, a₁, a₂, _, _, ha₁₂, h1, h2⟩ := P0.colCL_spec e heCL0
      let d := P0.colCL e
      have hdw1 : d ≠ w₁ := fun h =>
        (Finset.mem_sdiff.mp (P0.U_def ▸ hw1)).2
          (Finset.mem_union_right _ (h ▸ P0.D_eq_image ▸ Finset.mem_image_of_mem _ heCL0))
      have hdb1 : d = b₁ := by
        by_contra hne
        have ha_pick : ∃ a ∈ ({a₁, a₂} : Finset (Fin n)), a ≠ b₁ := by
          by_cases h11 : a₁ = b₁
          · exact ⟨a₂, by simp, fun h21 => ha₁₂ (h11.trans h21.symm)⟩
          · exact ⟨a₁, by simp, h11⟩
        obtain ⟨a, ha_mem, hab1⟩ := ha_pick
        have hga : knRayTable c 0 a d = e := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
          rcases ha_mem with rfl | rfl <;> assumption
        exact validRayPair_cross_of_kn_cube c hc_adj (by decide : (0 : Fin 3) ≠ 1)
          hab1 hdw1 hne hga
      have hdb2 : d = b₂ := by
        by_contra hne
        have ha_pick : ∃ a ∈ ({a₁, a₂} : Finset (Fin n)), a ≠ b₂ := by
          by_cases h12 : a₁ = b₂
          · exact ⟨a₂, by simp, fun h22 => ha₁₂ (h12.trans h22.symm)⟩
          · exact ⟨a₁, by simp, h12⟩
        obtain ⟨a, ha_mem, hab2⟩ := ha_pick
        have hga : knRayTable c 0 a d = e := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
          rcases ha_mem with rfl | rfl <;> assumption
        exact validRayPair_cross_of_kn_cube c hc_adj (by decide : (0 : Fin 3) ≠ 1)
          hab2 hdw1 hne (hga.trans hEq')
      exact hbne (hdb1.symm.trans hdb2)
  have hle_cells : cells.card ≤ S_target.card := by
    have h1 := Finset.card_le_card (Finset.image_subset_iff.mpr hcells_maps)
    rwa [Finset.card_image_of_injOn hcells_inj] at h1
  omega

/-- Two distinct coordinate rays of a normalized proper `(2 * n - 2)`-coloring of `K_n^3` cannot
both satisfy `HasPrivateColumnExtra` when either has `|U| = 2`. -/
lemma not_two_priv_of_U_eq_two {n : ℕ} (hn : 3 ≤ n)
    (c : (Fin 3 → Fin n) → Fin (2 * n - 2))
    (hc_adj : ∀ u v : Fin 3 → Fin n, (∀ k : Fin 3, u k ≠ v k) → c u ≠ c v)
    (hc_const : ∀ a : Fin n, c (fun _ => a) = Fin.castLE (by omega) a)
    {r₀ r₁ : Fin 3} (hrr : r₀ ≠ r₁)
    (P0 : PrivateRayDecomposition n (knRayTable c r₀))
    (P1 : PrivateRayDecomposition n (knRayTable c r₁))
    (hU2 : P0.U.card = 2 ∨ P1.U.card = 2) : False := by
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
      (P : PrivateRayDecomposition n g₁), (h ▸ P : PrivateRayDecomposition n g₂).U = P.U :=
    fun h P => by
      subst h; rfl
  have hU2_c' : P0'.U.card = 2 ∨ P1'.U.card = 2 := by
    rcases hU2 with h0 | h1
    · left; rw [hU_congr htab0.symm P0]; exact h0
    · right; rw [hU_congr htab1.symm P1]; exact h1
  have hU_ge_P0 := P0'.U_card_ge
  have hU_ge_P1 := P1'.U_card_ge
  rcases hU2_c' with h0 | h1
  · by_cases h1_2 : P1'.U.card = 2
    · exact not_two_priv_U_eq_two_both hn c' hc'_adj hc'_const P0' P1' h0 h1_2
    · exact not_two_priv_U_eq_two_one hn c' hc'_adj hc'_const P0' P1' h0 (by omega)
  · by_cases h0_2 : P0'.U.card = 2
    · exact not_two_priv_U_eq_two_both hn c' hc'_adj hc'_const P0' P1' h0_2 h1
    · let c'' : (Fin 3 → Fin n) → Fin (2 * n - 2) := fun u => c' (u ∘ Equiv.swap 0 1)
      have hc''_adj : ∀ u v : Fin 3 → Fin n, (∀ k : Fin 3, u k ≠ v k) → c'' u ≠ c'' v :=
        fun u v huv => hc'_adj _ _ fun j => huv (Equiv.swap 0 1 j)
      have hc''_const : ∀ a : Fin n, c'' (fun _ => a) = Fin.castLE (by omega) a := hc'_const
      have hsw0 : knRayTable c'' 0 = knRayTable c' 1 := by
        funext a b
        rw [knRayTable_apply, knRayTable_apply]
        dsimp [c'']
        congr 1
        funext j
        simp only [Function.comp_apply, knRayTupleGen_apply]
        have hij : Equiv.swap (0 : Fin 3) 1 j = 0 ↔ j = 1 :=
          Equiv.swap_apply_eq_iff.trans (by rw [Equiv.swap_apply_left])
        by_cases hj : j = 1
        · have hj' : Equiv.swap (0 : Fin 3) 1 j = 0 := hij.mpr hj
          simp only [hj', ↓reduceIte]
          simp only [hj, ↓reduceIte]
        · simp only [mt hij.mp hj, hj, ↓reduceIte]
      have hsw1 : knRayTable c'' 1 = knRayTable c' 0 := by
        funext a b
        rw [knRayTable_apply, knRayTable_apply]
        dsimp [c'']
        congr 1
        funext j
        simp only [Function.comp_apply, knRayTupleGen_apply]
        have hij : Equiv.swap (0 : Fin 3) 1 j = 1 ↔ j = 0 :=
          Equiv.swap_apply_eq_iff.trans (by rw [Equiv.swap_apply_right])
        by_cases hj : j = 0
        · have hj' : Equiv.swap (0 : Fin 3) 1 j = 1 := hij.mpr hj
          simp only [hj', ↓reduceIte]
          simp only [hj, ↓reduceIte]
        · simp only [mt hij.mp hj, hj, ↓reduceIte]
      let P0'' : PrivateRayDecomposition n (knRayTable c'' 0) := hsw0.symm ▸ P1'
      let P1'' : PrivateRayDecomposition n (knRayTable c'' 1) := hsw1.symm ▸ P0'
      have h0'' : P0''.U.card = 2 := by rw [hU_congr hsw0.symm P1']; exact h1
      have h1'' : 3 ≤ P1''.U.card := by rw [hU_congr hsw1.symm P0']; omega
      exact not_two_priv_U_eq_two_one hn c'' hc''_adj hc''_const P0'' P1'' h0'' h1''

end Papers.arxiv_2503_23206
