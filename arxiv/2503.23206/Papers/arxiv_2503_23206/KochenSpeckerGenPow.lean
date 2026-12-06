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

public import Papers.arxiv_2503_23206.KochenSpeckerGenExactOne

/-!
# Transpose Incompatibility and Arbitrary-Dimension Exact-One Theorem ($\mathbf{K}_n^d$)

This module completes the general-$n$ exact-one private-ray theorem needed for the general $n \ge 3$
quantum vs. classical chromatic gap of Section 4.3 (`arXiv:2503.23206v1`, p. 22, citing Ciardo,
LICS 2024):

1. **Transpose incompatibility (`hasPrivateColumnExtra_not_transpose`)**: a valid binary-outcome
   ray table `g : Fin n → Fin n → Fin (2 * n - 2)` and its transpose `fun a b => g b a` cannot
   both satisfy `HasPrivateColumnExtra`.
2. **Cube exact-one theorem (`exact_one_priv_ray_of_kn_cube_coloring`)**: combining
   `not_zero_priv_rays_of_kn_cube` and `not_two_priv_rays_of_kn_cube` gives a unique
   `HasPrivateColumnExtra` coordinate ray in $\mathbf{K}_n^3$.
3. **Arbitrary-dimension exact-one theorem (`exact_one_priv_ray_of_kn_pow_coloring`)**: induction
   on $d \ge 3$ collapsing two coordinates into a single block coordinate (with the complement
   block governed by the transpose ray table) proves that every normalized proper
   $(2n - 2)$-coloring of $\mathbf{K}_n^d$ has **exactly one** coordinate ray satisfying
   `HasPrivateColumnExtra`.

## Main declarations

- `Papers.arxiv_2503_23206.hasPrivateColumnExtra_not_transpose`
- `Papers.arxiv_2503_23206.exact_one_priv_ray_of_kn_cube_coloring`
- `Papers.arxiv_2503_23206.exact_one_priv_ray_of_kn_pow_coloring`
-/

public section

namespace Papers.arxiv_2503_23206

/-! ## Section 1: Transpose Incompatibility (`hasPrivateColumnExtra_not_transpose`) -/

private lemma validRayPair_transpose {n : ℕ} {hn : 3 ≤ n}
    {g : Fin n → Fin n → Fin (2 * n - 2)} (hg : ValidRayPair hn g) :
    ValidRayPair hn (fun a b => g b a) := by
  rcases hg with ⟨hg1, hg2⟩
  exact ⟨fun a b hab x hxa hxb => hg1 b a hab.symm x hxb hxa,
    fun a₁ b₁ a₂ b₂ h1 h2 ha hb => hg2 b₁ a₁ b₂ a₂ h1.symm h2.symm hb ha⟩

private lemma cset_transpose_eq_rset {n : ℕ} (g : Fin n → Fin n → Fin (2 * n - 2)) :
    CSet n (fun a b => g b a) = RSet n g := by
  ext x
  simp [mem_CSet_iff, mem_RSet_iff]

private lemma rset_transpose_eq_cset {n : ℕ} (g : Fin n → Fin n → Fin (2 * n - 2)) :
    RSet n (fun a b => g b a) = CSet n g := by
  ext x
  simp [mem_RSet_iff, mem_CSet_iff]

private lemma pset_transpose_eq {n : ℕ} (g : Fin n → Fin n → Fin (2 * n - 2)) :
    PSet n (fun a b => g b a) = Finset.univ \ CSet n g := by
  rw [PSet_def, rset_transpose_eq_cset]

/-- **Transpose Incompatibility**: a valid binary-outcome ray table `g` and its transpose
`fun a b => g b a` cannot both satisfy `HasPrivateColumnExtra`. -/
lemma hasPrivateColumnExtra_not_transpose {n : ℕ} (hn : 3 ≤ n)
    {g : Fin n → Fin n → Fin (2 * n - 2)} (hg : ValidRayPair hn g) :
    ¬ (HasPrivateColumnExtra n g ∧ HasPrivateColumnExtra n (fun a b => g b a)) := by
  classical
  rintro ⟨hpriv_row, hpriv_col⟩
  let gT : Fin n → Fin n → Fin (2 * n - 2) := fun a b => g b a
  have hgT : ValidRayPair hn gT := validRayPair_transpose hg
  obtain ⟨P_row⟩ := build_privateRayDecomposition hn hg hpriv_row
  obtain ⟨P_col⟩ := build_privateRayDecomposition hn hgT hpriv_col
  let C : Finset (Fin n) := CSet n g
  let R : Finset (Fin n) := RSet n g
  have hC_sub_Prow : C ⊆ PSet n g := by
    intro c hc
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ c,
      Finset.disjoint_right.mp (validRayPair_RSet_disjoint_CSet hg) hc⟩
  have hR_sub_Pcol : R ⊆ PSet n gT := by
    intro r hr
    rw [pset_transpose_eq]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ r,
      Finset.disjoint_left.mp (validRayPair_RSet_disjoint_CSet hg) hr⟩
  have hCR_disj : Disjoint C R := (validRayPair_RSet_disjoint_CSet hg).symm
  -- Partition `C` into `C₁` (where `P_row.φ c ∈ P_col.E_priv`) and `C₀ := C \ C₁`.
  let C1 : Finset (Fin n) := C.filter fun c => P_row.φ c ∈ P_col.E_priv
  let C0 : Finset (Fin n) := C \ C1
  let R1 : Finset (Fin n) := R.filter fun r => P_col.φ r ∈ P_row.E_priv
  let R0 : Finset (Fin n) := R \ R1
  let M_mid : Finset (Fin (2 * n - 2)) := P_row.M ∩ P_col.M
  have hC_split : C1.card + C0.card = C.card := by
    have hsp := Finset.card_filter_add_card_filter_not (s := C)
      (p := fun c => P_row.φ c ∈ P_col.E_priv)
    have hC0_eq : C0 = C.filter (fun c => ¬ P_row.φ c ∈ P_col.E_priv) := by
      ext c
      simp only [C0, C1, Finset.mem_sdiff, Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 ⟨h1, h⟩⟩, fun ⟨h1, h2⟩ => ⟨h1, fun ⟨_, h⟩ => h2 h⟩⟩
    change C1.card + _ = C.card at hsp
    rwa [← hC0_eq] at hsp
  have hR_split : R1.card + R0.card = R.card := by
    have hsp := Finset.card_filter_add_card_filter_not (s := R)
      (p := fun r => P_col.φ r ∈ P_row.E_priv)
    have hR0_eq : R0 = R.filter (fun r => ¬ P_col.φ r ∈ P_row.E_priv) := by
      ext r
      simp only [R0, R1, Finset.mem_sdiff, Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 ⟨h1, h⟩⟩, fun ⟨h1, h2⟩ => ⟨h1, fun ⟨_, h⟩ => h2 h⟩⟩
    change R1.card + _ = R.card at hsp
    rwa [← hR0_eq] at hsp
  have hEcol_card : P_col.E_priv.card = n - C.card := by
    rw [P_col.E_priv_card, pset_transpose_eq, Finset.card_sdiff,
      Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hC_le_extra : C.card ≤ n - 2 := by
    have h1 : C.card ≤ (PSet n g).card := Finset.card_le_card hC_sub_Prow
    have h2 := (hasPrivateColumnExtra_card_PSet_le hn hg hpriv_row).1
    omega
  have hMcol_card : P_col.M.card = C.card - 2 := by
    rw [P_col.M_def, Finset.card_sdiff, Finset.inter_eq_left.mpr P_col.E_priv_sub,
      card_extraColors hn, hEcol_card]
    omega
  have hErow_card : P_row.E_priv.card = n - R.card := by
    rw [P_row.E_priv_card, PSet_def, Finset.card_sdiff,
      Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hR_le_extra : R.card ≤ n - 2 := by
    have h1 : R.card ≤ (PSet n gT).card := Finset.card_le_card hR_sub_Pcol
    have h2 := (hasPrivateColumnExtra_card_PSet_le hn hgT hpriv_col).1
    omega
  have hMrow_card : P_row.M.card = R.card - 2 := by
    rw [P_row.M_def, Finset.card_sdiff, Finset.inter_eq_left.mpr P_row.E_priv_sub,
      card_extraColors hn, hErow_card]
    omega
  have hC_ge2 : 2 ≤ C.card := by
    have h2 := (hasPrivateColumnExtra_card_PSet_le hn hgT hpriv_col).2
    rw [rset_transpose_eq_cset] at h2
    exact h2
  have hR_ge2 : 2 ≤ R.card := (hasPrivateColumnExtra_card_PSet_le hn hg hpriv_row).2
  have hC0_into_Mcol : C0.image P_row.φ ⊆ P_col.M := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨c, hc0, rfl⟩
    have hcC : c ∈ C := (Finset.mem_sdiff.mp hc0).1
    have hcnot1 : ¬ P_row.φ c ∈ P_col.E_priv := fun h =>
      (Finset.mem_sdiff.mp hc0).2 (Finset.mem_filter.mpr ⟨hcC, h⟩)
    rw [P_col.M_def]
    exact Finset.mem_sdiff.mpr ⟨P_row.E_priv_sub (P_row.φ_in_E c (hC_sub_Prow hcC)), hcnot1⟩
  have hC0_sub_Erow : C0.image P_row.φ ⊆ P_row.E_priv := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨c, hc0, rfl⟩
    exact P_row.φ_in_E c (hC_sub_Prow (Finset.mem_sdiff.mp hc0).1)
  have hC0_inj : Set.InjOn P_row.φ C0 :=
    P_row.φ_inj.mono (Finset.sdiff_subset.trans hC_sub_Prow)
  have hC0_le_Mcol : C0.card ≤ P_col.M.card := by
    rw [← Finset.card_image_of_injOn hC0_inj]
    exact Finset.card_le_card hC0_into_Mcol
  have hC1_ge2 : 2 ≤ C1.card := by
    omega
  have hR0_into_Mrow : R0.image P_col.φ ⊆ P_row.M := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨r, hr0, rfl⟩
    have hrR : r ∈ R := (Finset.mem_sdiff.mp hr0).1
    have hrnot1 : ¬ P_col.φ r ∈ P_row.E_priv := fun h =>
      (Finset.mem_sdiff.mp hr0).2 (Finset.mem_filter.mpr ⟨hrR, h⟩)
    rw [P_row.M_def]
    exact Finset.mem_sdiff.mpr ⟨P_col.E_priv_sub (P_col.φ_in_E r (hR_sub_Pcol hrR)), hrnot1⟩
  have hR0_sub_Ecol : R0.image P_col.φ ⊆ P_col.E_priv := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨r, hr0, rfl⟩
    exact P_col.φ_in_E r (hR_sub_Pcol (Finset.mem_sdiff.mp hr0).1)
  have hR0_inj : Set.InjOn P_col.φ R0 :=
    P_col.φ_inj.mono (Finset.sdiff_subset.trans hR_sub_Pcol)
  have hR0_le_Mrow : R0.card ≤ P_row.M.card := by
    rw [← Finset.card_image_of_injOn hR0_inj]
    exact Finset.card_le_card hR0_into_Mrow
  have hR1_ge2 : 2 ≤ R1.card := by
    omega
  -- Bound `M_mid := P_row.M ∩ P_col.M` using `C0.image P_row.φ` and `R0.image P_col.φ`.
  have hMmid_sub_col : M_mid ⊆ P_col.M \ C0.image P_row.φ := by
    intro e he
    have heR : e ∈ P_row.M := (Finset.mem_inter.mp he).1
    have heC : e ∈ P_col.M := (Finset.mem_inter.mp he).2
    refine Finset.mem_sdiff.mpr ⟨heC, fun h => ?_⟩
    exact (Finset.mem_sdiff.mp (P_row.M_def ▸ heR)).2 (hC0_sub_Erow h)
  have hMmid_sub_row : M_mid ⊆ P_row.M \ R0.image P_col.φ := by
    intro e he
    have heR : e ∈ P_row.M := (Finset.mem_inter.mp he).1
    have heC : e ∈ P_col.M := (Finset.mem_inter.mp he).2
    refine Finset.mem_sdiff.mpr ⟨heR, fun h => ?_⟩
    exact (Finset.mem_sdiff.mp (P_col.M_def ▸ heC)).2 (hR0_sub_Ecol h)
  have hMmid_le_C1 : M_mid.card + 2 ≤ C1.card := by
    have h1 := Finset.card_le_card hMmid_sub_col
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hC0_into_Mcol,
      Finset.card_image_of_injOn hC0_inj] at h1
    omega
  have hMmid_le_R1 : M_mid.card + 2 ≤ R1.card := by
    have h1 := Finset.card_le_card hMmid_sub_row
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hR0_into_Mrow,
      Finset.card_image_of_injOn hR0_inj] at h1
    omega
  -- For every `e ∈ M_mid`, either `e` is row-locked (contributing `BadC` in `C1`)
  -- or column-locked (contributing `BadR` in `R1`).
  have hlock : ∀ e ∈ M_mid,
      (∃ c : Fin n, ∀ a b : Fin n, a ≠ b → g a b = e → a = c) ∨
      (∃ r : Fin n, ∀ a b : Fin n, a ≠ b → g a b = e → b = r) := by
    intro e _
    rcases validRayPair_row_locked_or_col_locked hn hg e with hrow | ⟨col, hcol, _⟩
    · exact Or.inl hrow
    · exact Or.inr ⟨col, hcol⟩
  let M_mid_row : Finset (Fin (2 * n - 2)) :=
    M_mid.filter fun e => ∃ c : Fin n, ∀ a b : Fin n, a ≠ b → g a b = e → a = c
  let M_mid_col : Finset (Fin (2 * n - 2)) := M_mid \ M_mid_row
  have hMmid_split : M_mid_row.card + M_mid_col.card = M_mid.card := by
    have hsp := Finset.card_filter_add_card_filter_not (s := M_mid)
      (p := fun e => ∃ c : Fin n, ∀ a b : Fin n, a ≠ b → g a b = e → a = c)
    have hcol_eq : M_mid_col =
        M_mid.filter (fun e => ¬ ∃ c : Fin n, ∀ a b : Fin n, a ≠ b → g a b = e → a = c) := by
      ext e
      simp only [M_mid_col, M_mid_row, Finset.mem_sdiff, Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 ⟨h1, h⟩⟩, fun ⟨h1, h2⟩ => ⟨h1, fun ⟨_, h⟩ => h2 h⟩⟩
    change M_mid_row.card + _ = M_mid.card at hsp
    rwa [← hcol_eq] at hsp
  have hrow_ex : ∀ e ∈ M_mid_row, ∃ c : Fin n, ∀ a b : Fin n, a ≠ b → g a b = e → a = c :=
    fun _ he => (Finset.mem_filter.mp he).2
  have hcol_ex : ∀ e ∈ M_mid_col, ∃ r : Fin n, ∀ a b : Fin n, a ≠ b → g a b = e → b = r := by
    intro e he
    have heM : e ∈ M_mid := (Finset.mem_sdiff.mp he).1
    have hno : ¬ ∃ c : Fin n, ∀ a b : Fin n, a ≠ b → g a b = e → a = c := fun h =>
      (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨heM, h⟩)
    exact (hlock e heM).resolve_left hno
  let rowOwner : Fin (2 * n - 2) → Fin n := fun e =>
    if h : e ∈ M_mid_row then Classical.choose (hrow_ex e h) else ⟨0, by omega⟩
  let colOwner : Fin (2 * n - 2) → Fin n := fun e =>
    if h : e ∈ M_mid_col then Classical.choose (hcol_ex e h) else ⟨0, by omega⟩
  let BadC : Finset (Fin n) := M_mid_row.image rowOwner
  let BadR : Finset (Fin n) := M_mid_col.image colOwner
  have hBadC_le : BadC.card ≤ M_mid_row.card := Finset.card_image_le
  have hBadR_le : BadR.card ≤ M_mid_col.card := Finset.card_image_le
  have hC1_rem_ge2 : 2 ≤ (C1 \ BadC).card := by
    have h1 := Finset.card_sdiff_add_card_inter C1 BadC
    have h2 : (C1 ∩ BadC).card ≤ BadC.card := Finset.card_le_card Finset.inter_subset_right
    omega
  have hR1_rem_ge2 : 1 < (R1 \ BadR).card := by
    have h1 := Finset.card_sdiff_add_card_inter R1 BadR
    have h2 : (R1 ∩ BadR).card ≤ BadR.card := Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨c, hc_rem⟩ := Finset.card_pos.mp (by omega : 0 < (C1 \ BadC).card)
  rw [Finset.one_lt_card] at hR1_rem_ge2
  obtain ⟨r₁, hr₁_rem, r₂, hr₂_rem, hr12⟩ := hR1_rem_ge2
  have hc_mem_C1 : c ∈ C1 := (Finset.mem_sdiff.mp hc_rem).1
  have hc_not_Bad : c ∉ BadC := (Finset.mem_sdiff.mp hc_rem).2
  have hc_C : c ∈ C := (Finset.mem_filter.mp hc_mem_C1).1
  have hc_Prow : c ∈ PSet n g := hC_sub_Prow hc_C
  have hφc_Ecol : P_row.φ c ∈ P_col.E_priv := (Finset.mem_filter.mp hc_mem_C1).2
  have h_pair_eq : ∀ {r : Fin n}, r ∈ R1 \ BadR → P_col.φ r = P_row.φ c := by
    intro r hr_rem
    have hr_mem_R1 : r ∈ R1 := (Finset.mem_sdiff.mp hr_rem).1
    have hr_not_Bad : r ∉ BadR := (Finset.mem_sdiff.mp hr_rem).2
    have hr_R : r ∈ R := (Finset.mem_filter.mp hr_mem_R1).1
    have hr_Pcol : r ∈ PSet n gT := hR_sub_Pcol hr_R
    have hφr_Erow : P_col.φ r ∈ P_row.E_priv := (Finset.mem_filter.mp hr_mem_R1).2
    have hcr_ne : c ≠ r := fun h => Finset.disjoint_left.mp hCR_disj hc_C (h ▸ hr_R)
    have h_extra : g c r ∈ extraColors n := by
      rcases validRayPair_value_dichotomy hg hcr_ne with hc_eq | hr_eq | hex
      · exact absurd ((mem_RSet_iff c).mpr ⟨r, hcr_ne.symm, hc_eq⟩)
          ((mem_PSet_iff c).mp hc_Prow)
      · exact absurd ((mem_CSet_iff r).mpr ⟨c, hcr_ne, hr_eq⟩)
          (Finset.disjoint_right.mp hCR_disj hr_R)
      · exact hex
    have h_not_Mmid : g c r ∉ M_mid := by
      intro hg_mid
      by_cases hrow : g c r ∈ M_mid_row
      · have hspec := Classical.choose_spec (hrow_ex (g c r) hrow)
        have hown : rowOwner (g c r) = Classical.choose (hrow_ex (g c r) hrow) := by
          simp only [rowOwner, hrow, ↓reduceDIte]
        have hce : c = rowOwner (g c r) := by
          rw [hown]
          exact hspec c r hcr_ne rfl
        exact hc_not_Bad (hce ▸ Finset.mem_image_of_mem rowOwner hrow)
      · have hcol : g c r ∈ M_mid_col := Finset.mem_sdiff.mpr ⟨hg_mid, hrow⟩
        have hspec := Classical.choose_spec (hcol_ex (g c r) hcol)
        have hown : colOwner (g c r) = Classical.choose (hcol_ex (g c r) hcol) := by
          simp only [colOwner, hcol, ↓reduceDIte]
        have hre : r = colOwner (g c r) := by
          rw [hown]
          exact hspec c r hcr_ne rfl
        exact hr_not_Bad (hre ▸ Finset.mem_image_of_mem colOwner hcol)
    have h_in_union : g c r ∈ P_row.E_priv ∪ P_col.E_priv := by
      by_contra hnot
      rw [Finset.mem_union, not_or] at hnot
      exact h_not_Mmid (Finset.mem_inter.mpr
        ⟨P_row.M_def ▸ Finset.mem_sdiff.mpr ⟨h_extra, hnot.1⟩,
         P_col.M_def ▸ Finset.mem_sdiff.mpr ⟨h_extra, hnot.2⟩⟩)
    rcases Finset.mem_union.mp h_in_union with hErow | hEcol
    · have hErow' : g c r ∈ (PSet n g).image P_row.φ := P_row.E_priv_eq ▸ hErow
      rcases Finset.mem_image.mp hErow' with ⟨a, haP, haEq⟩
      have ha_eq : c = a := by
        by_contra hne
        exact P_row.φ_private a haP c r hne hcr_ne.symm haEq.symm
      subst ha_eq
      have hφc' : P_row.φ c ∈ (PSet n gT).image P_col.φ := P_col.E_priv_eq ▸ hφc_Ecol
      rcases Finset.mem_image.mp hφc' with ⟨r', hr'P, hr'Eq⟩
      have hr'_eq : r = r' := by
        by_contra hne
        exact P_col.φ_private r' hr'P r c hne hcr_ne (haEq.symm.trans hr'Eq.symm)
      exact hr'_eq ▸ hr'Eq
    · have hEcol' : g c r ∈ (PSet n gT).image P_col.φ := P_col.E_priv_eq ▸ hEcol
      rcases Finset.mem_image.mp hEcol' with ⟨r', hr'P, hr'Eq⟩
      have hr'_eq : r = r' := by
        by_contra hne
        exact P_col.φ_private r' hr'P r c hne hcr_ne hr'Eq.symm
      have h_eq1 : P_col.φ r = g c r := hr'_eq ▸ hr'Eq
      have hφr' : P_col.φ r ∈ (PSet n g).image P_row.φ := P_row.E_priv_eq ▸ hφr_Erow
      rcases Finset.mem_image.mp hφr' with ⟨a, haP, haEq⟩
      have ha_eq : c = a := by
        by_contra hne
        exact P_row.φ_private a haP c r hne hcr_ne.symm (h_eq1.symm.trans haEq.symm)
      exact haEq.symm.trans (congrArg P_row.φ ha_eq.symm)
  have hEq1 : P_col.φ r₁ = P_row.φ c := h_pair_eq hr₁_rem
  have hEq2 : P_col.φ r₂ = P_row.φ c := h_pair_eq hr₂_rem
  have hr₁_Pcol : r₁ ∈ PSet n gT :=
    hR_sub_Pcol (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr₁_rem).1).1
  have hr₂_Pcol : r₂ ∈ PSet n gT :=
    hR_sub_Pcol (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr₂_rem).1).1
  exact hr12 (P_col.φ_inj hr₁_Pcol hr₂_Pcol (hEq1.trans hEq2.symm))

/-! ## Section 2: Cube and Arbitrary-Dimension Exact-One Theorems ($\mathbf{K}_n^d$) -/

/-- **Cube Exact-One Theorem ($\mathbf{K}_n^3$, $n \ge 3$)**: every normalized proper
`(2 * n - 2)`-coloring `c` of $\mathbf{K}_n^3$ has **exactly one** coordinate ray
$r \in \mathrm{Fin}\,3$ satisfying `HasPrivateColumnExtra`. -/
theorem exact_one_priv_ray_of_kn_cube_coloring {n : ℕ} (hn : 3 ≤ n)
    (c : (Fin 3 → Fin n) → Fin (2 * n - 2))
    (hc_adj : ∀ u v : Fin 3 → Fin n, (∀ k : Fin 3, u k ≠ v k) → c u ≠ c v)
    (hc_const : ∀ a : Fin n, c (fun _ => a) = Fin.castLE (by omega) a) :
    ∃! r : Fin 3, HasPrivateColumnExtra n (knRayTable c r) := by
  have hex : ∃ r : Fin 3, HasPrivateColumnExtra n (knRayTable c r) := by
    by_contra hno
    push Not at hno
    exact not_zero_priv_rays_of_kn_cube hn c hc_adj hc_const ⟨hno 0, hno 1, hno 2⟩
  rcases hex with ⟨r₀, hr₀⟩
  refine ⟨r₀, hr₀, fun r hr => ?_⟩
  by_contra hne
  exact not_two_priv_rays_of_kn_cube hn c hc_adj hc_const hne ⟨hr, hr₀⟩

private lemma exists_unique_priv_of_kn_cube_finset {n : ℕ} (hn : 3 ≤ n)
    (c : (Fin 3 → Fin n) → Fin (2 * n - 2))
    (hc_adj : ∀ u v : Fin 3 → Fin n, (∀ k : Fin 3, u k ≠ v k) → c u ≠ c v)
    (hc_const : ∀ a : Fin n, c (fun _ => a) = Fin.castLE (by omega) a) :
    ∃ r₀ : Fin 3, HasPrivateColumnExtra n (knRayTable c r₀) ∧
      ∀ r : Fin 3, r ≠ r₀ → ¬ HasPrivateColumnExtra n (knRayTable c r) := by
  obtain ⟨r₀, hr₀, huniq⟩ := exact_one_priv_ray_of_kn_cube_coloring hn c hc_adj hc_const
  exact ⟨r₀, hr₀, fun r hne hr' => hne (huniq r hr')⟩

private lemma hasPrivateColumnExtra_at_most_one_pow {d n : ℕ} (hn : 3 ≤ n)
    (c : (Fin d → Fin n) → Fin (2 * n - 2))
    (hc_adj : ∀ u v : Fin d → Fin n, (∀ k : Fin d, u k ≠ v k) → c u ≠ c v)
    (hc_const : ∀ a : Fin n, c (fun _ => a) = Fin.castLE (by omega) a)
    {r₁ r₂ : Fin d} (hrr : r₁ ≠ r₂) :
    ¬ (HasPrivateColumnExtra n (knRayTable c r₁) ∧
       HasPrivateColumnExtra n (knRayTable c r₂)) := by
  rintro ⟨h1, h2⟩
  let f3 : (Fin 3 → Fin n) → (Fin d → Fin n) :=
    fun t k => if k = r₁ then t 1 else if k = r₂ then t 2 else t 0
  let c3 : (Fin 3 → Fin n) → Fin (2 * n - 2) := fun t => c (f3 t)
  have hc3_adj : ∀ u v : Fin 3 → Fin n, (∀ i : Fin 3, u i ≠ v i) → c3 u ≠ c3 v := by
    intro u v huv
    refine hc_adj (f3 u) (f3 v) fun k => ?_
    dsimp [f3]
    split_ifs <;> exact huv _
  have hc3_const : ∀ a : Fin n, c3 (fun _ => a) = Fin.castLE (by omega) a := by
    intro a
    have hf3a : f3 (fun _ => a) = fun _ => a := by
      funext k
      dsimp [f3]
      split_ifs <;> rfl
    change c (f3 (fun _ => a)) = Fin.castLE (by omega) a
    rw [hf3a]
    exact hc_const a
  have ht1 : knRayTable c3 1 = knRayTable c r₁ := by
    funext a b
    rw [knRayTable_apply, knRayTable_apply]
    dsimp [c3]
    congr 1
    funext k
    dsimp [f3]
    by_cases hk1 : k = r₁
    · subst hk1; simp
    · by_cases hk2 : k = r₂
      · subst hk2; simp [hk1]
      · simp [hk1, hk2]
  have ht2 : knRayTable c3 2 = knRayTable c r₂ := by
    funext a b
    rw [knRayTable_apply, knRayTable_apply]
    dsimp [c3]
    congr 1
    funext k
    dsimp [f3]
    by_cases hk1 : k = r₁
    · subst hk1; simp [hrr]
    · by_cases hk2 : k = r₂
      · subst hk2; simp [hk1]
      · simp [hk1, hk2]
  rw [← ht1] at h1
  rw [← ht2] at h2
  exact not_two_priv_rays_of_kn_cube hn c3 hc3_adj hc3_const (by decide : (1 : Fin 3) ≠ 2) ⟨h1, h2⟩

private lemma priv_at_least_one_of_pow {n : ℕ} (hn : 3 ≤ n) :
    ∀ (d : ℕ), 3 ≤ d →
      ∀ (c : (Fin d → Fin n) → Fin (2 * n - 2)),
        (∀ u v : Fin d → Fin n, (∀ k : Fin d, u k ≠ v k) → c u ≠ c v) →
        (∀ a : Fin n, c (fun _ => a) = Fin.castLE (by omega) a) →
        ∃ r : Fin d, HasPrivateColumnExtra n (knRayTable c r) := by
  intro d hd
  induction hd with
  | refl =>
    intro c hc_adj hc_const
    obtain ⟨r₀, hr₀, _⟩ := exact_one_priv_ray_of_kn_cube_coloring hn c hc_adj hc_const
    exact ⟨r₀, hr₀⟩
  | @step m hm ih =>
    have hm3 : 3 ≤ m := hm
    intro c hc_adj hc_const
    by_contra hno
    push Not at hno
    let rA : Fin (m + 1) := ⟨m - 1, by omega⟩
    let rB : Fin (m + 1) := ⟨m, by omega⟩
    have hrAB : rA ≠ rB := by
      intro hEq
      have hval := congrArg Fin.val hEq
      change m - 1 = m at hval
      omega
    let collapse : (Fin m → Fin n) → (Fin (m + 1) → Fin n) :=
      fun t k => if hk : k.1 < m - 1 then t ⟨k.1, by omega⟩ else t ⟨m - 1, by omega⟩
    let c' : (Fin m → Fin n) → Fin (2 * n - 2) := fun t => c (collapse t)
    have hc'_adj : ∀ u v : Fin m → Fin n, (∀ k : Fin m, u k ≠ v k) → c' u ≠ c' v := by
      intro u v huv
      refine hc_adj (collapse u) (collapse v) fun k => ?_
      dsimp [collapse]
      split_ifs <;> exact huv _
    have hc'_const : ∀ a : Fin n, c' (fun _ => a) = Fin.castLE (by omega) a := by
      intro a
      have hca : collapse (fun _ => a) = fun _ => a := by
        funext k
        dsimp [collapse]
        split_ifs <;> rfl
      change c (collapse (fun _ => a)) = Fin.castLE (by omega) a
      rw [hca]
      exact hc_const a
    obtain ⟨r₀, hr₀⟩ := ih c' hc'_adj hc'_const
    have hr₀_eq : r₀.1 = m - 1 := by
      by_contra hne
      have hr₀_lt : r₀.1 < m - 1 := by have := r₀.2; omega
      let r₀' : Fin (m + 1) := ⟨r₀.1, by omega⟩
      have hmatch : knRayTable c' r₀ = knRayTable c r₀' := by
        funext a b
        rw [knRayTable_apply, knRayTable_apply]
        dsimp [c']
        congr 1
        funext k
        dsimp [collapse]
        by_cases hk1 : k.1 < m - 1
        · simp only [hk1, ↓reduceDIte]
          have heq : ((⟨k.1, by omega⟩ : Fin m) = r₀) ↔ k = r₀' := by
            simp [Fin.ext_iff, r₀']
          rw [if_congr heq rfl rfl]
        · simp only [hk1, ↓reduceDIte]
          have h1 : (⟨m - 1, by omega⟩ : Fin m) ≠ r₀ := fun h => by
            have := congrArg Fin.val h; change m - 1 = r₀.1 at this; omega
          have h2 : k ≠ r₀' := fun h => by
            have := congrArg Fin.val h; change k.1 = r₀.1 at this; omega
          simp [h1, h2]
      rw [hmatch] at hr₀
      exact hno r₀' hr₀
    let P_block : Fin (m + 1) → Bool := fun k => decide (k = rA ∨ k = rB)
    let g_block : Fin n → Fin n → Fin (2 * n - 2) :=
      fun a b => c (fun k => if P_block k then a else b)
    have hg_block_eq : g_block = knRayTable c' r₀ := by
      funext a b
      rw [knRayTable_apply]
      dsimp [g_block, c']
      congr 1
      funext k
      dsimp [collapse, P_block]
      by_cases hk_lt : k.1 < m - 1
      · have hk_ne_A : k ≠ rA := fun h => by
          have := congrArg Fin.val h; change k.1 = m - 1 at this; omega
        have hk_ne_B : k ≠ rB := fun h => by
          have := congrArg Fin.val h; change k.1 = m at this; omega
        have hk_ne_r0 : (⟨k.1, by omega⟩ : Fin m) ≠ r₀ := fun h => by
          have := congrArg Fin.val h; change k.1 = r₀.1 at this; omega
        simp [hk_lt, hk_ne_A, hk_ne_B, hk_ne_r0]
      · have hk_AB : k = rA ∨ k = rB := by
          have hk_lt_m1 : k.1 < m + 1 := k.2
          rcases (show k.1 = m - 1 ∨ k.1 = m by omega) with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        have hlast_eq : (⟨m - 1, by omega⟩ : Fin m) = r₀ := Fin.ext hr₀_eq.symm
        simp [hk_lt, hk_AB, hlast_eq]
    have hg_block_priv : HasPrivateColumnExtra n g_block := by
      rw [hg_block_eq]
      exact hr₀
    have hg_block_valid : ValidRayPair hn g_block :=
      validRayPair_of_partition hn c hc_adj hc_const P_block
    let f_split : (Fin 3 → Fin n) → (Fin (m + 1) → Fin n) :=
      fun t k => if k = rA then t 1 else if k = rB then t 2 else t 0
    let c3 : (Fin 3 → Fin n) → Fin (2 * n - 2) := fun t => c (f_split t)
    have hc3_adj : ∀ u v : Fin 3 → Fin n, (∀ i : Fin 3, u i ≠ v i) → c3 u ≠ c3 v := by
      intro u v huv
      refine hc_adj (f_split u) (f_split v) fun k => ?_
      dsimp [f_split]
      split_ifs <;> exact huv _
    have hc3_const : ∀ a : Fin n, c3 (fun _ => a) = Fin.castLE (by omega) a := by
      intro a
      have ha : f_split (fun _ => a) = fun _ => a := by
        funext k
        dsimp [f_split]
        split_ifs <;> rfl
      change c (f_split (fun _ => a)) = Fin.castLE (by omega) a
      rw [ha]
      exact hc_const a
    obtain ⟨r₃, hr₃, _⟩ := exists_unique_priv_of_kn_cube_finset hn c3 hc3_adj hc3_const
    have hg3_0 : knRayTable c3 0 = fun a b => g_block b a := by
      funext a b
      rw [knRayTable_apply]
      dsimp [c3, g_block]
      congr 1
      funext k
      dsimp [f_split, P_block]
      by_cases hA : k = rA
      · subst hA; simp
      · by_cases hB : k = rB
        · subst hB; simp [hA]
        · simp [hA, hB]
    have hg3_1 : knRayTable c3 1 = knRayTable c rA := by
      funext a b
      rw [knRayTable_apply, knRayTable_apply]
      dsimp [c3]
      congr 1
      funext k
      dsimp [f_split]
      by_cases hA : k = rA
      · subst hA; simp
      · by_cases hB : k = rB
        · subst hB; simp [hA]
        · simp [hA, hB]
    have hg3_2 : knRayTable c3 2 = knRayTable c rB := by
      funext a b
      rw [knRayTable_apply, knRayTable_apply]
      dsimp [c3]
      congr 1
      funext k
      dsimp [f_split]
      by_cases hA : k = rA
      · subst hA; simp [hrAB]
      · by_cases hB : k = rB
        · subst hB; simp [hA]
        · simp [hA, hB]
    fin_cases r₃
    · dsimp at hr₃
      rw [hg3_0] at hr₃
      exact hasPrivateColumnExtra_not_transpose hn hg_block_valid ⟨hg_block_priv, hr₃⟩
    · dsimp at hr₃
      rw [hg3_1] at hr₃
      exact hno rA hr₃
    · dsimp at hr₃
      rw [hg3_2] at hr₃
      exact hno rB hr₃

/-- **Arbitrary-Dimension Exact-One Theorem ($\mathbf{K}_n^d$, $d, n \ge 3$)**: for every $d \ge 3$,
$n \ge 3$, and every normalized proper $(2n - 2)$-coloring
$c : (\mathrm{Fin}\,d \to \mathrm{Fin}\,n) \to \mathrm{Fin}(2n - 2)$ assigning colors
`0, ..., n - 1` to the $n$ constant tuples, **exactly one** coordinate ray $r \in \mathrm{Fin}\,d$
satisfies `HasPrivateColumnExtra n (knRayTable c r)`. -/
theorem exact_one_priv_ray_of_kn_pow_coloring {d n : ℕ} (hd : 3 ≤ d) (hn : 3 ≤ n)
    (c : (Fin d → Fin n) → Fin (2 * n - 2))
    (hc_adj : ∀ u v : Fin d → Fin n, (∀ k : Fin d, u k ≠ v k) → c u ≠ c v)
    (hc_const : ∀ a : Fin n, c (fun _ => a) = Fin.castLE (by omega) a) :
    ∃! r : Fin d, HasPrivateColumnExtra n (knRayTable c r) := by
  obtain ⟨r₀, hr₀⟩ := priv_at_least_one_of_pow hn d hd c hc_adj hc_const
  refine ⟨r₀, hr₀, fun r hr => ?_⟩
  by_contra hne
  exact hasPrivateColumnExtra_at_most_one_pow hn c hc_adj hc_const hne ⟨hr, hr₀⟩

end Papers.arxiv_2503_23206
