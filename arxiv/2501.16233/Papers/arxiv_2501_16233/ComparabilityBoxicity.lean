module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Sunil Chandran, Jinia Ghosh,
   "Boxicity and Cubicity of Divisor Graphs and Power Graphs", arXiv:2501.16233 (v2),
   https://arxiv.org/abs/2501.16233. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.PartialOrder.SeriesParallel.Basic
public import Papers.arxiv_2501_16233.Boxicity
public import Papers.arxiv_2501_16233.PosetDimension

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith

/-!
# Adiga–Bhowmick–Chandran Poset-Dimension and Boxicity Bounds

Formalization of Lemma 2 from Section 1.2 of
L. Sunil Chandran and Jinia Ghosh, *"Boxicity and Cubicity of Divisor Graphs and Power Graphs"*
([arXiv:2501.16233v2](https://arxiv.org/abs/2501.16233)), originally due to Adiga, Bhowmick, and
Chandran (2011):

1. Upper bound $\mathrm{dim}(P) \le 2 \cdot \mathrm{box}(\Gamma_P)$ for every finite non-chain
   poset `P` (`comparabilityGraph P ≠ ⊤`), constructing two opposing linear extensions from each
   interval-supergraph factor of $\Gamma_P$ (`posetDimension_le_two_mul_boxicity`);
2. Lower bound $\mathrm{box}(\Gamma_P) / (\chi(\Gamma_P) - 1) \le \mathrm{dim}(P)$ (and its
   cleared-denominator clique-number form
   $\mathrm{box}(\Gamma_P) \le (\omega(\Gamma_P) - 1) \cdot \mathrm{dim}(P)$) for every finite
   non-antichain poset `P` (`2 ≤ (comparabilityGraph P).chromaticNumber`), constructing
   $(\omega(\Gamma_P) - 1) \cdot \mathrm{dim}(P)$ interval supergraphs separating all incomparable
   pairs (`boxicity_comparabilityGraph_le_cliqueNum_sub_one_mul_posetDimension`,
   `boxicity_div_chromaticNumber_sub_one_le_posetDimension`, and
   `adiga_bhowmick_chandran_bounds`);
3. Sharp boundary counterexamples showing that both non-degeneracy hypotheses are necessary:
   the 2-element chain `Fin 2` refutes $\mathrm{dim}(P) \le 2 \cdot \mathrm{box}(\Gamma_P)$
   (`not_posetDimension_fin_two_le_two_mul_boxicity`), and the 2-element antichain
   `Order.AntichainPoset (Fin 2)` refutes $\mathrm{box}(\Gamma_P) \le (\chi(\Gamma_P) - 1) \cdot
   \mathrm{dim}(P)$ (`not_boxicity_le_chromaticNumber_sub_one_mul_posetDimension_antichain`).

## Main declarations

- **Adiga–Bhowmick–Chandran bounds**:
  `Papers.arxiv_2501_16233.posetDimension_le_two_mul_boxicity`,
  `Papers.arxiv_2501_16233.boxicity_comparabilityGraph_le_cliqueNum_sub_one_mul_posetDimension`,
  `Papers.arxiv_2501_16233.boxicity_div_chromaticNumber_sub_one_le_posetDimension`,
  `Papers.arxiv_2501_16233.adiga_bhowmick_chandran_bounds`.
- **Chain and antichain boundary counterexamples**:
  `Papers.arxiv_2501_16233.not_posetDimension_fin_two_le_two_mul_boxicity`,
  `Papers.arxiv_2501_16233.antichainComparabilityIsoBot`,
  `Papers.arxiv_2501_16233.not_boxicity_le_chromaticNumber_sub_one_mul_posetDimension_antichain`.

## Source correspondence

Anchored to `main.tex`:
- `\label{poset dim and boxicity}` (lines 246–248): `posetDimension_le_two_mul_boxicity`,
  `boxicity_comparabilityGraph_le_cliqueNum_sub_one_mul_posetDimension`,
  `boxicity_div_chromaticNumber_sub_one_le_posetDimension`, `adiga_bhowmick_chandran_bounds`.

## Formalization Notes

- **Chain and antichain boundary hypotheses in `\label{poset dim and boxicity}`
  (`main.tex:246-248`)**:
  Under the paper's definitions ($\mathrm{box}(K_q) = 0$ on line 198 and $\mathrm{dim}(P) \ge 1$ on
  lines 234–235), the upper bound $\mathrm{dim}(P) \le 2 \cdot \mathrm{box}(\Gamma_P)$ requires $P$
  not to be a chain ($\Gamma_P \neq \top$), refuted on `Fin 2` by
  `not_posetDimension_fin_two_le_two_mul_boxicity`; and the lower bound
  $\mathrm{box}(\Gamma_P) / (\chi(\Gamma_P) - 1) \le \mathrm{dim}(P)$ requires
  $2 \le \chi(\Gamma_P)$ ($P$ not an antichain, as explicitly assumed in Adiga, Bhowmick, and
  Chandran 2011, Theorem 1.2), refuted on the 2-element antichain `Order.AntichainPoset (Fin 2)` by
  `not_boxicity_le_chromaticNumber_sub_one_mul_posetDimension_antichain`.
-/

@[expose] public section

namespace Papers.arxiv_2501_16233

/-! ### Upper bound: $\mathrm{dim}(P) \le 2 \cdot \mathrm{box}(\Gamma_P)$ -/

private lemma exists_posetLinearExtension_of_intervalEnds {P : Type*} [PartialOrder P]
    {lo hi : P → ℝ} (hcross : ∀ ⦃x y : P⦄, x ≤ y → lo x ≤ hi y) :
    ∃ L : PosetLinearExtension P, ∀ ⦃x y : P⦄, hi x < lo y → L.lt x y := by
  let R : P → P → Prop := fun a b ↦ a ≤ b ∨ ∃ u v : P, a ≤ u ∧ hi u < lo v ∧ v ≤ b
  have hR_po : IsPartialOrder P R :=
    { refl := fun a ↦ Or.inl le_rfl
      trans := fun a b c hab hbc ↦ by
        rcases hab with h₁ | ⟨u₁, v₁, hau₁, huv₁, hv₁b⟩ <;>
          rcases hbc with h₂ | ⟨u₂, v₂, hbu₂, huv₂, hv₂c⟩
        · exact Or.inl (h₁.trans h₂)
        · exact Or.inr ⟨u₂, v₂, h₁.trans hbu₂, huv₂, hv₂c⟩
        · exact Or.inr ⟨u₁, v₁, hau₁, huv₁, hv₁b.trans h₂⟩
        · have hmid : lo v₁ ≤ hi u₂ := hcross (hv₁b.trans hbu₂)
          exact Or.inr ⟨u₁, v₂, hau₁, by linarith, hv₂c⟩
      antisymm := fun a b hab hba ↦ by
        rcases hab with h₁ | ⟨u₁, v₁, hau₁, huv₁, hv₁b⟩ <;>
          rcases hba with h₂ | ⟨u₂, v₂, hbu₂, huv₂, hv₂a⟩
        · exact le_antisymm h₁ h₂
        · have := hcross (hv₂a.trans (h₁.trans hbu₂)); linarith
        · have := hcross (hv₁b.trans (h₂.trans hau₁)); linarith
        · have := hcross (hv₁b.trans hbu₂)
          have := hcross (hv₂a.trans hau₁)
          linarith }
  obtain ⟨L, hL⟩ := exists_posetLinearExtension_extending R (fun _ _ h ↦ Or.inl h)
  refine ⟨L, fun x y hlt ↦ ⟨hL (Or.inr ⟨x, y, le_rfl, hlt, le_rfl⟩), fun hxy ↦ ?_⟩⟩
  subst hxy
  linarith [hcross (le_rfl : x ≤ x)]

private lemma exists_pair_posetLinearExtension_of_intervalSupergraph {P : Type*} [PartialOrder P]
    {H : SimpleGraph P} (hH : IsIntervalGraph H) (hle : comparabilityGraph P ≤ H) :
    ∃ L₁ L₂ : PosetLinearExtension P,
      ∀ ⦃x y : P⦄, x ≠ y → ¬ H.Adj x y →
        (L₁.lt x y ∧ L₂.lt y x) ∨ (L₁.lt y x ∧ L₂.lt x y) := by
  obtain ⟨f, hfc, hfa⟩ := isIntervalGraph_iff.mp hH
  choose lo hi hlo_hi hfeq using fun x ↦ isClosedInterval_iff.mp (hfc x)
  have hboth : ∀ ⦃x y : P⦄, x ≤ y → lo x ≤ hi y ∧ lo y ≤ hi x := fun x y hxy ↦ by
    by_cases hne : x = y
    · subst hne; exact ⟨hlo_hi x, hlo_hi x⟩
    · have hadj : H.Adj x y := hle (comparabilityGraph_adj.mpr ⟨hne, Or.inl hxy⟩)
      obtain ⟨z, hzx, hzy⟩ := (hfa hne).mp hadj
      rw [hfeq x] at hzx; rw [hfeq y] at hzy
      exact ⟨hzx.1.trans hzy.2, hzy.1.trans hzx.2⟩
  have hcross₁ : ∀ ⦃x y : P⦄, x ≤ y → lo x ≤ hi y := fun x y hxy ↦ (hboth hxy).1
  have hcross₂ : ∀ ⦃x y : P⦄, x ≤ y → -hi x ≤ -lo y := fun x y hxy ↦ by
    have := (hboth hxy).2; linarith
  obtain ⟨L₁, hL₁⟩ := exists_posetLinearExtension_of_intervalEnds hcross₁
  obtain ⟨L₂, hL₂⟩ := exists_posetLinearExtension_of_intervalEnds (lo := fun x ↦ -hi x)
    (hi := fun x ↦ -lo x) hcross₂
  refine ⟨L₁, L₂, fun x y hne hnot ↦ ?_⟩
  have hdisj : ¬ (Set.Icc (lo x) (hi x) ∩ Set.Icc (lo y) (hi y)).Nonempty := by
    rw [← hfeq x, ← hfeq y]
    exact mt (hfa hne).mpr hnot
  have hsep : hi x < lo y ∨ hi y < lo x := by
    by_contra h
    push Not at h
    exact hdisj ⟨max (lo x) (lo y), ⟨le_max_left _ _, max_le (hlo_hi x) h.1⟩,
      ⟨le_max_right _ _, max_le h.2 (hlo_hi y)⟩⟩
  rcases hsep with hxy | hyx
  · exact Or.inl ⟨hL₁ hxy, hL₂ (by linarith)⟩
  · exact Or.inr ⟨hL₁ hyx, hL₂ (by linarith)⟩

/-- Upper bound of Adiga, Bhowmick, and Chandran (2011, Theorem 1.1): for every finite poset `P`
that is not a chain (`comparabilityGraph P ≠ ⊤`),
$$\mathrm{dim}(P) \le 2 \cdot \mathrm{box}(\Gamma_P).$$ -/
theorem posetDimension_le_two_mul_boxicity {P : Type*} [PartialOrder P] [Finite P]
    (hG : comparabilityGraph P ≠ ⊤) :
    posetDimension P ≤ 2 * boxicity (comparabilityGraph P) := by
  let b := boxicity (comparabilityGraph P)
  have hb_pos : 0 < b := boxicity_pos_iff.mpr hG
  obtain ⟨I, hI, hinf⟩ :=
    hasBoxRep_iff_exists_iInf_intervalGraph.mp (hasBoxRep_boxicity (comparabilityGraph P))
  have hsup : ∀ r : Fin b, comparabilityGraph P ≤ I r := fun r x y hadj ↦
    (SimpleGraph.iInf_adj.mp (hinf.symm ▸ hadj)).1 r
  choose L₁ L₂ hpair using fun r : Fin b ↦
    exists_pair_posetLinearExtension_of_intervalSupergraph (hI r) (hsup r)
  let fam : Fin (2 * b) → PosetLinearExtension P := fun k ↦
    let p := finProdFinEquiv.symm k
    if p.1 = 0 then L₁ p.2 else L₂ p.2
  have hfam₀ : ∀ r : Fin b, fam (finProdFinEquiv (0, r)) = L₁ r := fun r ↦ by
    dsimp [fam]; rw [finProdFinEquiv.symm_apply_apply]; rfl
  have hfam₁ : ∀ r : Fin b, fam (finProdFinEquiv (1, r)) = L₂ r := fun r ↦ by
    dsimp [fam]; rw [finProdFinEquiv.symm_apply_apply]; rfl
  refine posetDimension_le_of_hasIndexedRealizer ⟨by omega, fam, fun x y hne ↦ ?_⟩
  refine ⟨fun hlt k ↦ (fam k).lt_of_lt hlt, fun hall ↦ ?_⟩
  by_contra hnot_lt
  by_cases hyx : y < x
  · let k₀ : Fin (2 * b) := ⟨0, by omega⟩
    exact (fam k₀).lt_asymm (hall k₀) ((fam k₀).lt_of_lt hyx)
  · have hnot_adj : ¬ (comparabilityGraph P).Adj x y := by
      rw [comparabilityGraph_adj_iff_lt]; push Not; exact ⟨hnot_lt, hyx⟩
    have hnot_inf : ¬ (⨅ r, I r).Adj x y := by rwa [hinf]
    rw [SimpleGraph.iInf_adj, not_and_or] at hnot_inf
    rcases hnot_inf with hnot_all | hne'
    · push Not at hnot_all
      obtain ⟨r, hr⟩ := hnot_all
      have h1 : (L₁ r).lt x y := hfam₀ r ▸ hall (finProdFinEquiv (0, r))
      have h2 : (L₂ r).lt x y := hfam₁ r ▸ hall (finProdFinEquiv (1, r))
      rcases hpair r hne hr with ⟨_, hyx₂⟩ | ⟨hyx₁, _⟩
      · exact (L₂ r).lt_asymm h2 hyx₂
      · exact (L₁ r).lt_asymm h1 hyx₁
    · exact (hne' hne).elim

/-! ### Lower bound: $\mathrm{box}(\Gamma_P) \le (\chi(\Gamma_P) - 1) \cdot \mathrm{dim}(P)$ -/

/-- Lower bound of Adiga, Bhowmick, and Chandran (2011, Theorem 1.2) in cleared-denominator
clique-number form: for every finite poset `P` with `2 ≤ (comparabilityGraph P).cliqueNum`,
$$\mathrm{box}(\Gamma_P) \le (\omega(\Gamma_P) - 1) \cdot \mathrm{dim}(P).$$ -/
theorem boxicity_comparabilityGraph_le_cliqueNum_sub_one_mul_posetDimension
    {P : Type*} [PartialOrder P] [Finite P]
    (hm : 2 ≤ (comparabilityGraph P).cliqueNum) :
    boxicity (comparabilityGraph P) ≤
      ((comparabilityGraph P).cliqueNum - 1) * posetDimension P := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let m := (comparabilityGraph P).cliqueNum
  let d := posetDimension P
  by_cases hd1 : d ≤ 1
  · have hd_eq : d = 1 := le_antisymm hd1 (posetDimension_pos P)
    have htop : comparabilityGraph P = ⊤ :=
      comparabilityGraph_eq_top_iff_isChain.mpr (posetDimension_eq_one_iff_isChain.mp hd_eq)
    rw [htop, boxicity_top]
    exact Nat.zero_le _
  · have hd2 : 2 ≤ d := by omega
    obtain ⟨_, L, hL⟩ := hasIndexedRealizer_posetDimension P
    obtain ⟨hbounds, hstrict⟩ := posetChainHeight_spec (P := P)
    let lvl : P → ℕ := fun x ↦ posetChainHeight x - 1
    have hlvl_lt : ∀ x : P, lvl x < m := fun x ↦ by have := hbounds x; dsimp [lvl, m]; omega
    have hlvl_strict : ∀ ⦃x y : P⦄, x < y → lvl x < lvl y := fun x y hxy ↦ by
      have hx := (hbounds x).1; have hy := (hbounds y).1; have h := hstrict hxy
      dsimp [lvl]; omega
    let sL : Fin d → P → Finset P := fun r x ↦ Finset.univ.filter fun z ↦ (L r).le z x
    let rk : Fin d → P → ℝ := fun r x ↦ ((sL r x).card : ℝ)
    let M : ℝ := (Fintype.card P : ℝ)
    have hrk_bounds : ∀ (r : Fin d) (x : P), 0 ≤ rk r x ∧ rk r x ≤ M := fun r x ↦
      ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (Finset.card_le_univ (sL r x))⟩
    have hrk_strict : ∀ (r : Fin d) ⦃x y : P⦄, (L r).lt x y → rk r x < rk r y := by
      intro r x y hlt
      have hssub : sL r x ⊂ sL r y := Finset.ssubset_iff_subset_ne.mpr
        ⟨fun z hz ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ z, (L r).trans (Finset.mem_filter.mp hz).2 hlt.1⟩,
         fun heq ↦ by
          have hyY : y ∈ sL r y := Finset.mem_filter.mpr ⟨Finset.mem_univ y, (L r).refl y⟩
          have hyX_mem : y ∈ sL r x := heq ▸ hyY
          have hyX : (L r).le y x := (Finset.mem_filter.mp hyX_mem).2
          exact (L r).lt_asymm hlt ⟨hyX, hlt.2.symm⟩⟩
      exact Nat.cast_lt.mpr (Finset.card_lt_card hssub)
    let ivl : Fin d → ℕ → P → Set ℝ := fun r j x ↦
      if lvl x < j then Set.Icc (rk r x) M
      else if lvl x = j then Set.Icc (rk r x) (rk r x)
      else Set.Icc 0 (rk r x)
    have hivl_lt : ∀ {r j x}, lvl x < j → ivl r j x = Set.Icc (rk r x) M := fun h ↦ by
      dsimp [ivl]; simp only [h, ↓reduceIte]
    have hivl_eq : ∀ {r j x}, lvl x = j → ivl r j x = Set.Icc (rk r x) (rk r x) :=
      fun {_ j x} h ↦ by
        have h1 : ¬ j < j := lt_irrefl j
        dsimp [ivl]; simp only [h, h1, ↓reduceIte]
    have hivl_gt : ∀ {r j x}, j < lvl x → ivl r j x = Set.Icc 0 (rk r x) :=
      fun {_ j x} h ↦ by
        have h1 : ¬ lvl x < j := by omega
        have h2 : ¬ lvl x = j := by omega
        dsimp [ivl]; simp only [h1, h2, ↓reduceIte]
    let gr : Fin d → ℕ → SimpleGraph P := fun r j ↦
      { Adj := fun x y ↦ x ≠ y ∧ (ivl r j x ∩ ivl r j y).Nonempty
        symm := ⟨fun _ _ ⟨hne, hint⟩ ↦ ⟨hne.symm, by rwa [Set.inter_comm]⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
    have hgr_int : ∀ r j, IsIntervalGraph (gr r j) := fun r j ↦
      ⟨ivl r j, fun x ↦ by
        have hb := hrk_bounds r x
        rcases lt_trichotomy (lvl x) j with h | h | h
        · rw [hivl_lt h]; exact ⟨rk r x, M, hb.2, rfl⟩
        · rw [hivl_eq h]; exact ⟨rk r x, rk r x, le_rfl, rfl⟩
        · rw [hivl_gt h]; exact ⟨0, rk r x, hb.1, rfl⟩,
       fun {x y} hne ↦ by simp [gr, hne]⟩
    have hgr_sup : ∀ r j, comparabilityGraph P ≤ gr r j := by
      intro r j x y hadj
      have hinter : ∀ ⦃u v : P⦄, u < v → (ivl r j u ∩ ivl r j v).Nonempty := fun u v huv ↦ by
        have hlu := hrk_bounds r u
        have hlv := hrk_bounds r v
        have hrk_uv : rk r u < rk r v := hrk_strict r ((L r).lt_of_lt huv)
        have hlvl_uv : lvl u < lvl v := hlvl_strict huv
        rcases lt_trichotomy (lvl u) j with hu | hu | hu
        · rw [hivl_lt hu]
          rcases lt_trichotomy (lvl v) j with hv | hv | hv
          · rw [hivl_lt hv]; exact ⟨M, ⟨hlu.2, le_rfl⟩, ⟨hlv.2, le_rfl⟩⟩
          · rw [hivl_eq hv]; exact ⟨rk r v, ⟨hrk_uv.le, hlv.2⟩, ⟨le_rfl, le_rfl⟩⟩
          · rw [hivl_gt hv]; exact ⟨rk r u, ⟨le_rfl, hlu.2⟩, ⟨hlu.1, hrk_uv.le⟩⟩
        · rw [hivl_eq hu, hivl_gt (by omega)]
          exact ⟨rk r u, ⟨le_rfl, le_rfl⟩, ⟨hlu.1, hrk_uv.le⟩⟩
        · rw [hivl_gt hu, hivl_gt (by omega)]
          exact ⟨0, ⟨le_rfl, hlu.1⟩, ⟨le_rfl, hlv.1⟩⟩
      refine ⟨(comparabilityGraph P).ne_of_adj hadj, ?_⟩
      rcases comparabilityGraph_adj_iff_lt.mp hadj with hlt | hlt
      · exact hinter hlt
      · rw [Set.inter_comm]; exact hinter hlt
    let idxLvl : Fin (m - 1) × Fin d → ℕ := fun p ↦ if p.2.1 = 0 then p.1.1 else p.1.1 + 1
    let famG : Fin ((m - 1) * d) → SimpleGraph P := fun k ↦
      let p := finProdFinEquiv.symm k
      gr p.2 (idxLvl p)
    have hfamG : ∀ p : Fin (m - 1) × Fin d, famG (finProdFinEquiv p) = gr p.2 (idxLvl p) :=
      fun p ↦ by dsimp [famG]; rw [finProdFinEquiv.symm_apply_apply]
    refine boxicity_le_of_supergraph_sep famG
      (fun k ↦ hgr_int _ _) (fun k ↦ hgr_sup _ _) (fun {x y} hne hnot ↦ ?_)
    have hsep_same : ∀ (r : Fin d) (j : ℕ), lvl x = j → lvl y = j → ¬ (gr r j).Adj x y := by
      intro r j hx hy ⟨_, z, hzx, hzy⟩
      rw [hivl_eq hx, Set.mem_Icc] at hzx
      rw [hivl_eq hy, Set.mem_Icc] at hzy
      rcases (L r).total x y with hxy | hyx
      · have hlt := hrk_strict r ⟨hxy, hne⟩; linarith [hzx.1, hzx.2, hzy.1, hzy.2]
      · have hlt := hrk_strict r ⟨hyx, hne.symm⟩; linarith [hzx.1, hzx.2, hzy.1, hzy.2]
    have hsep_diff : ∀ {u v : P}, u ≠ v → ¬ u < v → lvl u < lvl v →
        ∃ p : Fin (m - 1) × Fin d, ¬ (gr p.2 (idxLvl p)).Adj u v := by
      intro u v huv hnot_uv hlvl_uv
      have hnot_all : ¬ ∀ r : Fin d, (L r).lt u v := mt (hL huv).mpr hnot_uv
      push Not at hnot_all
      obtain ⟨r, hr_not⟩ := hnot_all
      have hrk_vu : rk r v < rk r u := hrk_strict r ((L r).lt_of_not_lt huv hr_not)
      have hlv_lt_m : lvl v < m := hlvl_lt v
      by_cases hr0 : r.1 = 0
      · let t : Fin (m - 1) := ⟨lvl u, by omega⟩
        refine ⟨(t, r), fun ⟨_, z, hzu, hzv⟩ ↦ ?_⟩
        have hj : idxLvl (t, r) = lvl u := by dsimp [idxLvl, t]; simp only [hr0, ↓reduceIte]
        rw [hj, hivl_eq rfl, Set.mem_Icc] at hzu
        rw [hj, hivl_gt hlvl_uv, Set.mem_Icc] at hzv
        linarith [hzu.1, hzv.2]
      · let t : Fin (m - 1) := ⟨lvl v - 1, by omega⟩
        refine ⟨(t, r), fun ⟨_, z, hzu, hzv⟩ ↦ ?_⟩
        have hj : idxLvl (t, r) = lvl v := by
          dsimp [idxLvl, t]; simp only [hr0, ↓reduceIte]; omega
        rw [hj, hivl_lt hlvl_uv, Set.mem_Icc] at hzu
        rw [hj, hivl_eq rfl, Set.mem_Icc] at hzv
        linarith [hzu.1, hzv.2]
    have hnot_xy : ¬ x < y ∧ ¬ y < x := by
      rw [comparabilityGraph_adj_iff_lt, not_or] at hnot; exact hnot
    rcases lt_trichotomy (lvl x) (lvl y) with hlt | heq | hgt
    · obtain ⟨p, hp⟩ := hsep_diff hne hnot_xy.1 hlt
      exact ⟨finProdFinEquiv p, by rwa [hfamG p]⟩
    · have hx_m : lvl x < m := hlvl_lt x
      by_cases hx_top : lvl x < m - 1
      · let p : Fin (m - 1) × Fin d := (⟨lvl x, hx_top⟩, ⟨0, by omega⟩)
        refine ⟨finProdFinEquiv p, ?_⟩
        have hj : idxLvl p = lvl x := rfl
        rw [hfamG p, hj]
        exact hsep_same p.2 (lvl x) rfl heq.symm
      · let p : Fin (m - 1) × Fin d := (⟨m - 2, by omega⟩, ⟨1, by omega⟩)
        refine ⟨finProdFinEquiv p, ?_⟩
        have hj : idxLvl p = m - 1 := by dsimp [idxLvl, p]; omega
        have hxm : lvl x = m - 1 := by omega
        rw [hfamG p, hj]
        exact hsep_same p.2 (m - 1) hxm (heq.symm.trans hxm)
    · obtain ⟨p, hp⟩ := hsep_diff hne.symm hnot_xy.2 hgt
      exact ⟨finProdFinEquiv p, fun hadj ↦ hp (by rw [← hfamG p]; exact hadj.symm)⟩

/-- Real-division lower bound of Adiga, Bhowmick, and Chandran (2011, Theorem 1.2): for every
finite poset `P` with `2 ≤ (comparabilityGraph P).chromaticNumber`,
$$\frac{\mathrm{box}(\Gamma_P)}{\chi(\Gamma_P) - 1} \le \mathrm{dim}(P).$$ -/
theorem boxicity_div_chromaticNumber_sub_one_le_posetDimension
    {P : Type*} [PartialOrder P] [Finite P]
    (hchi : 2 ≤ (comparabilityGraph P).chromaticNumber) :
    0 < (((comparabilityGraph P).chromaticNumber.toNat : ℝ) - 1) ∧
      (boxicity (comparabilityGraph P) : ℝ) /
          (((comparabilityGraph P).chromaticNumber.toNat : ℝ) - 1) ≤
        (posetDimension P : ℝ) := by
  rw [chromaticNumber_comparabilityGraph_eq_cliqueNum] at hchi
  have hm : 2 ≤ (comparabilityGraph P).cliqueNum := by exact_mod_cast hchi
  rw [toNat_chromaticNumber_comparabilityGraph]
  have hden : 0 < (((comparabilityGraph P).cliqueNum : ℝ) - 1) := by
    have hmR : (2 : ℝ) ≤ ((comparabilityGraph P).cliqueNum : ℝ) := by exact_mod_cast hm
    linarith
  refine ⟨hden, (div_le_iff₀ hden).mpr ?_⟩
  have hnat := boxicity_comparabilityGraph_le_cliqueNum_sub_one_mul_posetDimension hm
  have hcast : (boxicity (comparabilityGraph P) : ℝ) ≤
      ((((comparabilityGraph P).cliqueNum - 1) * posetDimension P : ℕ) : ℝ) :=
    Nat.cast_le.mpr hnat
  have h1 : 1 ≤ (comparabilityGraph P).cliqueNum := by omega
  have hsub : (((comparabilityGraph P).cliqueNum - 1 : ℕ) : ℝ) =
      ((comparabilityGraph P).cliqueNum : ℝ) - 1 := by
    rw [Nat.cast_sub h1, Nat.cast_one]
  rw [Nat.cast_mul, hsub] at hcast
  linarith

/-- Combined two-sided Adiga–Bhowmick–Chandran inequality: for every finite poset `P` that is
neither a chain (`comparabilityGraph P ≠ ⊤`) nor an antichain
(`2 ≤ (comparabilityGraph P).chromaticNumber`),
$$\frac{\mathrm{box}(\Gamma_P)}{\chi(\Gamma_P) - 1} \le \mathrm{dim}(P)
  \le 2 \cdot \mathrm{box}(\Gamma_P).$$ -/
theorem adiga_bhowmick_chandran_bounds {P : Type*} [PartialOrder P] [Finite P]
    (hG : comparabilityGraph P ≠ ⊤) (hchi : 2 ≤ (comparabilityGraph P).chromaticNumber) :
    (boxicity (comparabilityGraph P) : ℝ) /
        (((comparabilityGraph P).chromaticNumber.toNat : ℝ) - 1) ≤
      (posetDimension P : ℝ) ∧
    posetDimension P ≤ 2 * boxicity (comparabilityGraph P) :=
  ⟨(boxicity_div_chromaticNumber_sub_one_le_posetDimension hchi).2,
    posetDimension_le_two_mul_boxicity hG⟩

/-! ### Sharp boundary counterexamples for chains and antichains -/

/-- Counterexample showing `posetDimension P ≤ 2 * boxicity (comparabilityGraph P)` fails on the
2-element chain `Fin 2` (`posetDimension (Fin 2) = 1` whereas
`boxicity (comparabilityGraph (Fin 2)) = 0`). -/
theorem not_posetDimension_fin_two_le_two_mul_boxicity :
    posetDimension (Fin 2) = 1 ∧
      boxicity (comparabilityGraph (Fin 2)) = 0 ∧
      ¬ (posetDimension (Fin 2) ≤ 2 * boxicity (comparabilityGraph (Fin 2))) := by
  have hchain : IsChain (· ≤ ·) (Set.univ : Set (Fin 2)) := fun x _ y _ _ ↦ le_total x y
  have hdim : posetDimension (Fin 2) = 1 := posetDimension_eq_one_iff_isChain.mpr hchain
  have hbox : boxicity (comparabilityGraph (Fin 2)) = 0 := by
    rw [comparabilityGraph_eq_top_iff_isChain.mpr hchain, boxicity_top]
  exact ⟨hdim, hbox, by omega⟩

section

open PaperLib

/-- Graph isomorphism between the comparability graph of `Order.AntichainPoset α` and the edgeless
graph `(⊥ : SimpleGraph α)`. -/
def antichainComparabilityIsoBot (α : Type*) :
    comparabilityGraph (Order.AntichainPoset α) ≃g (⊥ : SimpleGraph α) where
  toEquiv := Order.AntichainPoset.equiv α
  map_rel_iff' := by
    intro x y
    simp only [SimpleGraph.bot_adj, comparabilityGraph_adj]
    exact ⟨fun h ↦ False.elim h, fun ⟨hne, h⟩ ↦ h.elim hne hne.symm⟩

/-- Counterexample showing the cleared-denominator lower bound
`boxicity (comparabilityGraph P) ≤ (chromaticNumber.toNat - 1) * posetDimension P` fails on the
2-element antichain `Order.AntichainPoset (Fin 2)`, where `chromaticNumber = 1`, `boxicity = 1`,
and `posetDimension = 2`. -/
theorem not_boxicity_le_chromaticNumber_sub_one_mul_posetDimension_antichain :
    (comparabilityGraph (Order.AntichainPoset (Fin 2))).chromaticNumber = 1 ∧
      boxicity (comparabilityGraph (Order.AntichainPoset (Fin 2))) = 1 ∧
      posetDimension (Order.AntichainPoset (Fin 2)) = 2 ∧
      ¬ (boxicity (comparabilityGraph (Order.AntichainPoset (Fin 2))) ≤
          ((comparabilityGraph (Order.AntichainPoset (Fin 2))).chromaticNumber.toNat - 1) *
            posetDimension (Order.AntichainPoset (Fin 2))) := by
  let P := Order.AntichainPoset (Fin 2)
  have hchi : (comparabilityGraph P).chromaticNumber = 1 := by
    rw [SimpleGraph.chromaticNumber_congr (antichainComparabilityIsoBot (Fin 2)),
      SimpleGraph.chromaticNumber_bot]
  have hbox : boxicity (comparabilityGraph P) = 1 := by
    rw [boxicity_congr (antichainComparabilityIsoBot (Fin 2)), boxicity_bot_fin_two]
  have hnot_top : comparabilityGraph P ≠ ⊤ := by
    rw [← boxicity_pos_iff, hbox]; exact Nat.one_pos
  have hdim_le : posetDimension P ≤ 2 := by
    simpa [hbox] using posetDimension_le_two_mul_boxicity hnot_top
  have hdim_ne_one : posetDimension P ≠ 1 := fun hdim1 ↦ by
    rw [posetDimension_eq_one_iff_isChain, ← comparabilityGraph_eq_top_iff_isChain] at hdim1
    exact hnot_top hdim1
  have hdim_pos : 0 < posetDimension P := posetDimension_pos P
  have hdim : posetDimension P = 2 := by omega
  have htoNat : (comparabilityGraph P).chromaticNumber.toNat = 1 := by rw [hchi]; rfl
  exact ⟨hchi, hbox, hdim, by rw [hbox, htoNat, hdim]; omega⟩

end

end Papers.arxiv_2501_16233

end
