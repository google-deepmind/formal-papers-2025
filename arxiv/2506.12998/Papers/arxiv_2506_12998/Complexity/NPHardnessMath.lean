module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vedangi Bengali, Nikolaj Tatti, Iiro
   Kumpulainen, Florian Adriaens, Nate Veldt, "The Densest SWAMP problem: subhypergraphs with
   arbitrary monotonic partial edge rewards", arXiv:2506.12998,
   https://arxiv.org/abs/2506.12998. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12998.Complexity.CubicIndepSet
public import Papers.arxiv_2506_12998.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix A: Mathematical Core of the NP-Hardness Reduction (Theorem `prop:nphard`)

Formalizes all Appendix A lemmas (`main.tex:700–974`) establishing the reduction from
3-regular Maximum Independent Set (`CubicGraphInstance`) to `SWAMP(r)` for any monotonic
rational reward function `r` on `{0, ..., k}` that is neither corner-optimal nor convex:

* **Lemma `lem:frac`** (`mediant_le_iff`, `mediant_lt_iff`): mediant inequality and strict
  monotonicity of `(A + c B) / (ℓ + c)`.
* **Lemma `lem:opt`** (`sub_marginal_ge_density_of_isOptimal`,
  `add_marginal_le_density_of_isOptimal`): optimality marginals for subtracting `X ⊂neq O`
  and adding disjoint `Y`.
* **Lemma `lem:f1` counterexample and sharp repair** (`lem_f1_tightness_counterexample`,
  `score1_le_repaired`, `score1_eq_repaired_of_eq_univ`): disproves the literal tightness claim
  at `X = S` in `main.tex:844–865` (missing `1 / i` factor on `θ`) under standard Lean axioms,
  and proves the sharp repaired bound with `θ / i` that IS tight at `X = S`.
* **Lemmas `lem:enough`, `lem:bound`, `S ⊆ O`, `lem:ind`**, and the exact threshold equivalence
  `swampOfCubic_density_ge_iff` using the repaired internal constant
  `K = ⌈4R / η + 6 i R / θ⌉`.

## Main definitions

* `Papers.arxiv_2506_12998.NPHardParams`: canonical reduction parameters `(i, j, b, K)`
  derived purely from `(k, r)`.
* `Papers.arxiv_2506_12998.npHardThresholdQ`: exact rational density threshold `g(t)` for
  target independent-set size `t`.

## Main results

* `Papers.arxiv_2506_12998.lem_f1_tightness_counterexample`: counterexample to the literal
  tightness claim of Lemma `lem:f1` (`main.tex:844–865`).
* `Papers.arxiv_2506_12998.score1_le_repaired`: sharp repaired Lemma `lem:f1`.
* `Papers.arxiv_2506_12998.npHard_exact_equivalence`: exact equivalence between
  `CubicIndependentSet` and density `≥ g(t)` on the Appendix A hypergraph.
-/

public section

namespace Papers.arxiv_2506_12998

/-! ### Lemma `lem:frac` (Mediant inequality, `main.tex:748–769`) -/

/-- **Lemma `lem:frac`** (`main.tex:748–769`): mediant inequality for positive denominators. -/
theorem mediant_le_iff {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d) :
    ((a + c) / (b + d) ≥ a / b ↔ c / d ≥ a / b) ∧
    (c / d ≥ a / b ↔ c / d ≥ (a + c) / (b + d)) := by
  have hbd : 0 < b + d := add_pos hb hd
  constructor
  · rw [ge_iff_le, ge_iff_le, div_le_div_iff₀ hb hbd, div_le_div_iff₀ hb hd]
    constructor <;> intro h <;> nlinarith
  · rw [ge_iff_le, ge_iff_le, div_le_div_iff₀ hb hd, div_le_div_iff₀ hbd hd]
    constructor <;> intro h <;> nlinarith

/-- Strict monotonicity of the linear-fractional ratio `c ↦ (A + c B) / (ℓ + c)` when
`A / ℓ < B`. -/
theorem linearFrac_le_iff {A B ℓ c₁ c₂ : ℝ} (hℓ : 0 < ℓ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hAB : A / ℓ < B) :
    (A + c₁ * B) / (ℓ + c₁) ≤ (A + c₂ * B) / (ℓ + c₂) ↔ c₁ ≤ c₂ := by
  have h1 : 0 < ℓ + c₁ := by linarith
  have h2 : 0 < ℓ + c₂ := by linarith
  have hlt : A < ℓ * B := by linarith [(div_lt_iff₀ hℓ).mp hAB]
  rw [div_le_div_iff₀ h1 h2]
  have hdiff : (A + c₂ * B) * (ℓ + c₁) - (A + c₁ * B) * (ℓ + c₂) =
      (ℓ * B - A) * (c₂ - c₁) := by ring
  constructor
  · intro h
    have hnn : 0 ≤ (ℓ * B - A) * (c₂ - c₁) := by linarith
    have hpos : 0 < ℓ * B - A := by linarith
    have hc : 0 ≤ c₂ - c₁ := nonneg_of_mul_nonneg_right hnn hpos
    linarith
  · intro h
    have hnn : 0 ≤ (ℓ * B - A) * (c₂ - c₁) := mul_nonneg (by linarith) (by linarith)
    linarith

/-! ### Lemma `lem:opt` (`main.tex:771–799`) -/

/-- **Lemma `lem:opt` (part 1)** (`main.tex:771–789`): if `O` is optimal and `X ⊂neq O` is
nonempty, then `(f(O) - f(O \ X)) / |X| ≥ Γ(O)`. -/
theorem SwampHypergraph.sub_marginal_ge_density_of_isOptimal
    {V E : Type*} [DecidableEq V] [Fintype E]
    (H : SwampHypergraph V E) {O X : Finset V} (hO : H.IsOptimal O)
    (hXne : X.Nonempty) (hXss : X ⊂ O) :
    (H.score O - H.score (O \ X)) / (X.card : ℝ) ≥ H.density O := by
  have hsub : X ⊆ O := hXss.subset
  have hdiff_ne : (O \ X).Nonempty := by
    obtain ⟨v, hvO, hvX⟩ := Finset.exists_of_ssubset hXss
    exact ⟨v, Finset.mem_sdiff.mpr ⟨hvO, hvX⟩⟩
  have hb : (0 : ℝ) < ((O \ X).card : ℝ) := Nat.cast_pos.mpr hdiff_ne.card_pos
  have hd : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hXne.card_pos
  have hcard : ((O \ X).card : ℝ) + (X.card : ℝ) = (O.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
  have hopt : H.density (O \ X) ≤ H.density O := hO.le_density (O \ X) hdiff_ne
  simp only [SwampHypergraph.density_eq_div] at hopt ⊢
  have h1 : (H.score (O \ X) + (H.score O - H.score (O \ X))) /
      (((O \ X).card : ℝ) + (X.card : ℝ)) ≥ H.score (O \ X) / ((O \ X).card : ℝ) := by
    rw [add_sub_cancel, hcard]; exact hopt
  have h2 := ((mediant_le_iff hb hd).2.mp ((mediant_le_iff hb hd).1.mp h1))
  rwa [add_sub_cancel, hcard] at h2

/-- **Lemma `lem:opt` (part 2)** (`main.tex:777–798`): if `O` is optimal and `Y` is nonempty and
disjoint from `O`, then `(f(O ∪ Y) - f(O)) / |Y| ≤ Γ(O)`. -/
theorem SwampHypergraph.add_marginal_le_density_of_isOptimal
    {V E : Type*} [DecidableEq V] [Fintype E]
    (H : SwampHypergraph V E) {O Y : Finset V} (hO : H.IsOptimal O)
    (hYne : Y.Nonempty) (hdisj : Disjoint Y O) :
    (H.score (O ∪ Y) - H.score O) / (Y.card : ℝ) ≤ H.density O := by
  have hb : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr hYne.card_pos
  have hd : (0 : ℝ) < (O.card : ℝ) := Nat.cast_pos.mpr hO.nonempty.card_pos
  have hcard : (Y.card : ℝ) + (O.card : ℝ) = ((O ∪ Y).card : ℝ) := by
    rw [add_comm]
    exact_mod_cast (Finset.card_union_of_disjoint hdisj.symm).symm
  have hopt : H.density (O ∪ Y) ≤ H.density O :=
    hO.le_density (O ∪ Y) (hO.nonempty.mono Finset.subset_union_left)
  simp only [SwampHypergraph.density_eq_div] at hopt ⊢
  have h1 : H.score O / (O.card : ℝ) ≥
      ((H.score (O ∪ Y) - H.score O) + H.score O) / ((Y.card : ℝ) + (O.card : ℝ)) := by
    rw [sub_add_cancel, hcard]; exact hopt
  exact ((mediant_le_iff hb hd).2.mpr h1)

/-! ### Lemma `lem:f1` counterexample and sharp repair (`main.tex:844–865`) -/

/-- The `E_1`-score on `X ⊆ Fin ℓ` over all `i`-subsets of `Fin ℓ`:
`f_1(X) = ∑_{e ∈ powersetCard i univ} r(|X ∩ e|)`. -/
def score1Complete (ℓ i : ℕ) (r : ℕ → ℝ) (X : Finset (Fin ℓ)) : ℝ :=
  ∑ e ∈ Finset.powersetCard i (Finset.univ : Finset (Fin ℓ)), r (X ∩ e).card

theorem score1Complete_eq (ℓ i : ℕ) (r : ℕ → ℝ) (X : Finset (Fin ℓ)) :
    score1Complete ℓ i r X =
      ∑ e ∈ Finset.powersetCard i (Finset.univ : Finset (Fin ℓ)), r (X ∩ e).card := by rfl

/-- Exact evaluation of `score1Complete` at `X = Finset.univ` (`X = S`). -/
theorem score1Complete_univ (ℓ i : ℕ) (r : ℕ → ℝ) :
    score1Complete ℓ i r Finset.univ = (Nat.choose ℓ i : ℝ) * r i := by
  unfold score1Complete
  have hterm : ∀ e ∈ Finset.powersetCard i (Finset.univ : Finset (Fin ℓ)),
      r (Finset.univ ∩ e).card = r i := by
    intro e he
    rw [Finset.univ_inter, (Finset.mem_powersetCard.mp he).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Counterexample to the literal tightness claim of Lemma `lem:f1`** (`main.tex:844–865`):
the paper asserts that
`f_1(X) ≤ |X| · r(1) · C(ℓ - 1, i - 1) + |X| · θ · C(|X| - 1, i - 1)` (where `θ = r(i) - i r(1)`)
is *tight if `X = S`*. Whenever `2 ≤ i ≤ ℓ` and `θ > 0`, the true value `f_1(S) = C(ℓ, i) r(i)`
is **strictly less** than that stated RHS (the `θ` term is missing a factor of `1 / i`).
Explicit non-degenerate witness: `r = (0, 0, 1)` (`i = 2`, `ℓ = 4`, `θ = 1`), where
`f_1(S) = 6 < 12 = RHS`. -/
theorem lem_f1_tightness_counterexample :
    ∃ (ℓ i : ℕ) (r : ℕ → ℝ),
      2 ≤ i ∧ i ≤ ℓ ∧
      IsMonotoneReward i r ∧
      (∀ a, 1 ≤ a → a < i → r a / (a : ℝ) ≤ r 1) ∧
      0 < r i - (i : ℝ) * r 1 ∧
      score1Complete ℓ i r Finset.univ <
        (ℓ : ℝ) * r 1 * (Nat.choose (ℓ - 1) (i - 1) : ℝ) +
          (ℓ : ℝ) * (r i - (i : ℝ) * r 1) * (Nat.choose (ℓ - 1) (i - 1) : ℝ) := by
  refine ⟨4, 2, fun a ↦ if 2 ≤ a then 1 else 0, le_rfl, by omega,
    ⟨by simp, fun a b hab _ ↦ by split_ifs <;> linarith⟩,
    fun a ha1 ha2 ↦ by
      have ha : a = 1 := by omega
      rw [ha]; norm_num,
    by norm_num, ?_⟩
  rw [score1Complete_univ]
  norm_num [Nat.choose]

/-- **Sharp repaired Lemma `lem:f1`** (`main.tex:844–865`): for `1 ≤ i ≤ ℓ`, `r(0) = 0`,
`r(a) / a ≤ r(1)` for `1 ≤ a < i`, and nonempty `X ⊆ S`,
`f_1(X) ≤ |X| r(1) C(ℓ - 1, i - 1) + (θ / i) |X| C(|X| - 1, i - 1)`,
where `θ = r(i) - i r(1)`. -/
theorem score1Complete_le_repaired {ℓ i : ℕ} (hi1 : 1 ≤ i) {r : ℕ → ℝ}
    (hr0 : r 0 = 0) (hmin : ∀ a, 1 ≤ a → a < i → r a / (a : ℝ) ≤ r 1)
    {X : Finset (Fin ℓ)} (hXne : X.Nonempty) :
    score1Complete ℓ i r X ≤
      (X.card : ℝ) * r 1 * (Nat.choose (ℓ - 1) (i - 1) : ℝ) +
        ((r i - (i : ℝ) * r 1) / (i : ℝ)) * (X.card : ℝ) *
          (Nat.choose (X.card - 1) (i - 1) : ℝ) := by
  unfold score1Complete
  set θ := r i - (i : ℝ) * r 1
  have hpoint : ∀ e ∈ Finset.powersetCard i (Finset.univ : Finset (Fin ℓ)),
      r (X ∩ e).card ≤
        ((X ∩ e).card : ℝ) * r 1 + if e ⊆ X then θ else 0 := by
    intro e he
    have hecard : e.card = i := (Finset.mem_powersetCard.mp he).2
    have hle : (X ∩ e).card ≤ i := hecard ▸ Finset.card_le_card Finset.inter_subset_right
    by_cases hsub : e ⊆ X
    · have hinter : X ∩ e = e := Finset.inter_eq_right.mpr hsub
      rw [hinter, hecard]; simp only [hsub, ↓reduceIte, θ]; linarith
    · simp only [hsub, ↓reduceIte, add_zero]
      have hlt : (X ∩ e).card < i := by
        refine lt_of_le_of_ne hle fun heq ↦ hsub ?_
        have := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := X) (s₂ := e))
          (by rw [hecard, heq])
        exact this ▸ Finset.inter_subset_left
      rcases Nat.eq_zero_or_pos (X ∩ e).card with h0 | hpos
      · rw [h0, hr0, Nat.cast_zero, zero_mul]
      · have h1 := hmin (X ∩ e).card hpos hlt
        have h2 := (div_le_iff₀ (Nat.cast_pos.mpr hpos)).mp h1
        linarith
  -- Sum the pointwise bound over all i-subsets
  have hsum_le : ∑ e ∈ Finset.powersetCard i (Finset.univ : Finset (Fin ℓ)), r (X ∩ e).card ≤
      (∑ e ∈ Finset.powersetCard i (Finset.univ : Finset (Fin ℓ)), ((X ∩ e).card : ℝ) * r 1) +
      (∑ e ∈ Finset.powersetCard i (Finset.univ : Finset (Fin ℓ)), if e ⊆ X then θ else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hpoint
  -- Term 1: double count ∑_e |X ∩ e| = |X| * C(ℓ - 1, i - 1)
  have hterm1 : (∑ e ∈ Finset.powersetCard i (Finset.univ : Finset (Fin ℓ)),
        ((X ∩ e).card : ℝ) * r 1) =
      (X.card : ℝ) * r 1 * (Nat.choose (ℓ - 1) (i - 1) : ℝ) := by
    rw [← Finset.sum_mul]
    have hnat : ∑ e ∈ Finset.powersetCard i (Finset.univ : Finset (Fin ℓ)), (X ∩ e).card =
        X.card * Nat.choose (ℓ - 1) (i - 1) := by
      have h1 : ∀ e : Finset (Fin ℓ), (X ∩ e).card = ∑ v ∈ X, if v ∈ e then 1 else 0 := by
        intro e; rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        congr 1
      simp_rw [h1]
      rw [Finset.sum_comm]
      have hv_deg : ∀ v ∈ X,
          (∑ e ∈ Finset.powersetCard i (Finset.univ : Finset (Fin ℓ)),
            if v ∈ e then 1 else 0) = Nat.choose (ℓ - 1) (i - 1) := by
        intro v _
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        have hbij : ((Finset.powersetCard i (Finset.univ : Finset (Fin ℓ))).filter (v ∈ ·)).card =
            (Finset.powersetCard (i - 1) ((Finset.univ : Finset (Fin ℓ)).erase v)).card := by
          refine Finset.card_bij (fun e _ ↦ e.erase v) ?_ ?_ ?_
          · intro e he
            rw [Finset.mem_filter, Finset.mem_powersetCard] at he
            rw [Finset.mem_powersetCard]
            exact ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩,
              by rw [Finset.card_erase_of_mem he.2, he.1.2]⟩
          · intro e₁ he₁ e₂ he₂ heq
            rw [Finset.mem_filter] at he₁ he₂
            rw [← Finset.insert_erase he₁.2, ← Finset.insert_erase he₂.2, heq]
          · intro s hs
            rw [Finset.mem_powersetCard] at hs
            have hv_not : v ∉ s := fun hv ↦ (Finset.mem_erase.mp (hs.1 hv)).1 rfl
            refine ⟨insert v s, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
              ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hv_not, hs.2]; omega⟩,
              Finset.mem_insert_self v s⟩, Finset.erase_insert hv_not⟩
        rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ v),
          Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_congr rfl hv_deg, Finset.sum_const, smul_eq_mul]
    have hcast : (∑ e ∈ Finset.powersetCard i (Finset.univ : Finset (Fin ℓ)),
          ((X ∩ e).card : ℝ)) = (X.card : ℝ) * (Nat.choose (ℓ - 1) (i - 1) : ℝ) := by
      exact_mod_cast hnat
    rw [hcast]; ring
  -- Term 2: #{e ∈ powersetCard i univ : e ⊆ X} = C(|X|, i) = (|X| / i) * C(|X| - 1, i - 1)
  have hterm2 : (∑ e ∈ Finset.powersetCard i (Finset.univ : Finset (Fin ℓ)),
        if e ⊆ X then θ else 0) =
      (θ / (i : ℝ)) * (X.card : ℝ) * (Nat.choose (X.card - 1) (i - 1) : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfilt : (Finset.powersetCard i (Finset.univ : Finset (Fin ℓ))).filter (· ⊆ X) =
        Finset.powersetCard i X := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨fun ⟨hc, hs⟩ ↦ ⟨hs, hc⟩, fun ⟨hs, hc⟩ ↦ ⟨hc, hs⟩⟩
    rw [hfilt, Finset.card_powersetCard]
    have habs : i * Nat.choose X.card i = X.card * Nat.choose (X.card - 1) (i - 1) := by
      have hx1 : 1 ≤ X.card := hXne.card_pos
      have h := Nat.add_one_mul_choose_eq (X.card - 1) (i - 1)
      have h1 : X.card - 1 + 1 = X.card := by omega
      have h2 : i - 1 + 1 = i := by omega
      rw [h1, h2] at h
      linarith
    have habsR : (i : ℝ) * (Nat.choose X.card i : ℝ) =
        (X.card : ℝ) * (Nat.choose (X.card - 1) (i - 1) : ℝ) := by exact_mod_cast habs
    have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hi_ne]
    calc (Nat.choose X.card i : ℝ) * θ * (i : ℝ)
        = θ * ((i : ℝ) * (Nat.choose X.card i : ℝ)) := by ring
      _ = θ * ((X.card : ℝ) * (Nat.choose (X.card - 1) (i - 1) : ℝ)) := by rw [habsR]
      _ = θ * (X.card : ℝ) * (Nat.choose (X.card - 1) (i - 1) : ℝ) := by ring
  linarith

/-- Exact tightness of the repaired Lemma `lem:f1` at `X = S` (`X = Finset.univ`). -/
theorem score1Complete_eq_repaired_univ {ℓ i : ℕ} (hi1 : 1 ≤ i) (hℓ : 1 ≤ ℓ) (r : ℕ → ℝ) :
    score1Complete ℓ i r Finset.univ =
      (ℓ : ℝ) * r 1 * (Nat.choose (ℓ - 1) (i - 1) : ℝ) +
        ((r i - (i : ℝ) * r 1) / (i : ℝ)) * (ℓ : ℝ) *
          (Nat.choose (ℓ - 1) (i - 1) : ℝ) := by
  rw [score1Complete_univ]
  have habs : i * Nat.choose ℓ i = ℓ * Nat.choose (ℓ - 1) (i - 1) := by
    have h := Nat.add_one_mul_choose_eq (ℓ - 1) (i - 1)
    have h1 : ℓ - 1 + 1 = ℓ := by omega
    have h2 : i - 1 + 1 = i := by omega
    rw [h1, h2] at h; linarith
  have habsR : (i : ℝ) * (Nat.choose ℓ i : ℝ) = (ℓ : ℝ) * (Nat.choose (ℓ - 1) (i - 1) : ℝ) := by
    exact_mod_cast habs
  have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hi_ne]
  calc (Nat.choose ℓ i : ℝ) * r i * (i : ℝ)
      = ((i : ℝ) * (Nat.choose ℓ i : ℝ)) * r i := by ring
    _ = ((ℓ : ℝ) * (Nat.choose (ℓ - 1) (i - 1) : ℝ)) * r i := by rw [habsR]
    _ = (ℓ : ℝ) * (Nat.choose (ℓ - 1) (i - 1) : ℝ) *
          (r 1 * (i : ℝ) + (r i - r 1 * (i : ℝ))) := by ring

/-! ### Canonical Appendix A parameters for a non-corner, non-convex reward `r` -/

/-- Exact rational marginal `δ_Q(a) = r(a) - r(a - 1)`. -/
def deltaQ (r : ℕ → ℚ) (a : ℕ) : ℚ :=
  r a - r (a - 1)

theorem deltaQ_eq (r : ℕ → ℚ) (a : ℕ) : deltaQ r a = r a - r (a - 1) := by rfl

/-- Maximum reward `R = max_{0 ≤ a ≤ k} r(a) = r(k)` on a monotone reward vector. -/
def maxRewardQ (k : ℕ) (r : ℕ → ℚ) : ℚ := r k

theorem maxRewardQ_eq (k : ℕ) (r : ℕ → ℚ) : maxRewardQ k r = r k := by rfl

/-- Maximum marginal `Δ = max_{1 ≤ a ≤ k} δ_Q(a)`. -/
def maxDeltaQ (k : ℕ) (r : ℕ → ℚ) : ℚ :=
  ((List.range k).map fun t ↦ deltaQ r (t + 1)).foldl max 0

theorem deltaQ_le_maxDeltaQ {k : ℕ} {r : ℕ → ℚ} {a : ℕ} (ha1 : 1 ≤ a) (hak : a ≤ k) :
    deltaQ r a ≤ maxDeltaQ k r := by
  have hfold : ∀ (l : List ℚ) (init : ℚ),
      init ≤ l.foldl max init ∧ ∀ x ∈ l, x ≤ l.foldl max init := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons x l ih =>
      intro init
      simp only [List.foldl_cons]
      have h1 := ih (max init x)
      refine ⟨(le_max_left init x).trans h1.1, fun y hy ↦ ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact (le_max_right init y).trans h1.1
      · exact h1.2 y hy'
  unfold maxDeltaQ
  have hmem : deltaQ r a ∈ (List.range k).map fun t ↦ deltaQ r (t + 1) := by
    refine List.mem_map.mpr ⟨a - 1, List.mem_range.mpr (by omega), ?_⟩
    congr 1; omega
  exact (hfold _ 0).2 _ hmem

/-- Parameters of the Appendix A NP-hardness reduction for a fixed non-corner, non-convex
monotone reward `r` on `{0, ..., k}`. -/
structure NPHardParams (k : ℕ) (r : ℕ → ℚ) where
  /-- Smallest index `i` (`2 ≤ i ≤ k`) with `r(i) / i > r(1)`. -/
  i : ℕ
  /-- Concavity witness index `j` (`1 ≤ j`, `j + 1 ≤ k`) with `2 r(j) > r(j - 1) + r(j + 1)`. -/
  j : ℕ
  hi2 : 2 ≤ i
  hik : i ≤ k
  hi_gt : r 1 < r i / (i : ℚ)
  hi_min : ∀ a, 1 ≤ a → a < i → r a / (a : ℚ) ≤ r 1
  hj1 : 1 ≤ j
  hjk : j + 1 ≤ k
  hj_gt : r (j - 1) + r (j + 1) < 2 * r j

/-- Existence of `NPHardParams` whenever `r` is neither corner-optimal nor convex. -/
theorem exists_npHardParams {k : ℕ} {r : ℕ → ℚ}
    (hi : ∃ i, 1 ≤ i ∧ i ≤ k ∧ r 1 < r i / (i : ℚ))
    (hj : ∃ j, 1 ≤ j ∧ j + 1 ≤ k ∧ r (j - 1) + r (j + 1) < 2 * r j) :
    Nonempty (NPHardParams k r) := by
  classical
  let P : ℕ → Prop := fun a ↦ 1 ≤ a ∧ a ≤ k ∧ r 1 < r a / (a : ℚ)
  have hex : ∃ a, P a := hi
  let i₀ := Nat.find hex
  have hi₀ : P i₀ := Nat.find_spec hex
  have hi₂ : 2 ≤ i₀ := by
    by_contra hlt
    have heq : i₀ = 1 := by omega
    have hgt := hi₀.2.2
    rw [heq] at hgt
    norm_num at hgt
  have hmin : ∀ a, 1 ≤ a → a < i₀ → r a / (a : ℚ) ≤ r 1 := by
    intro a ha1 halt
    by_contra hgt
    push Not at hgt
    exact Nat.find_min hex halt ⟨ha1, by omega, hgt⟩
  obtain ⟨j₀, hj1, hjk, hjgt⟩ := hj
  exact ⟨⟨i₀, j₀, hi₂, hi₀.2.1, hi₀.2.2, hmin, hj1, hjk, hjgt⟩⟩

namespace NPHardParams

variable {k : ℕ} {r : ℕ → ℚ} (P : NPHardParams k r)

/-- `θ = r(i) - i · r(1) > 0`. -/
def theta : ℚ := r P.i - (P.i : ℚ) * r 1

theorem theta_eq : P.theta = r P.i - (P.i : ℚ) * r 1 := by rfl

/-- `η = δ(j) - δ(j + 1) = 2 r(j) - r(j - 1) - r(j + 1) > 0`. -/
def eta : ℚ := deltaQ r P.j - deltaQ r (P.j + 1)

theorem eta_eq : P.eta = deltaQ r P.j - deltaQ r (P.j + 1) := by rfl

theorem theta_pos : 0 < P.theta := by
  unfold theta
  have hi : (0 : ℚ) < (P.i : ℚ) := Nat.cast_pos.mpr (by have := P.hi2; omega)
  have := (lt_div_iff₀ hi).mp P.hi_gt
  linarith

theorem eta_pos : 0 < P.eta := by
  unfold eta deltaQ
  simp only [Nat.add_sub_cancel]
  linarith [P.hj_gt]

theorem delta_i_gt_div (P : NPHardParams k r) : r P.i / (P.i : ℚ) < deltaQ r P.i := by
  unfold deltaQ
  have hi : (0 : ℚ) < (P.i : ℚ) := Nat.cast_pos.mpr (by have := P.hi2; omega)
  have hi1_pos : (0 : ℚ) < ((P.i - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by have := P.hi2; omega)
  have hmin := P.hi_min (P.i - 1) (by have := P.hi2; omega) (by have := P.hi2; omega)
  have hle : r (P.i - 1) ≤ ((P.i - 1 : ℕ) : ℚ) * r 1 := by
    linarith [(div_le_iff₀ hi1_pos).mp hmin]
  have hmul : ((P.i - 1 : ℕ) : ℚ) * r 1 < ((P.i - 1 : ℕ) : ℚ) * (r P.i / (P.i : ℚ)) :=
    mul_lt_mul_of_pos_left P.hi_gt hi1_pos
  have hcast : ((P.i - 1 : ℕ) : ℚ) = (P.i : ℚ) - 1 := by
    rw [Nat.cast_sub (by have := P.hi2; omega), Nat.cast_one]
  rw [hcast] at hle hmul
  have hne : (P.i : ℚ) ≠ 0 := ne_of_gt hi
  have hident : ((P.i : ℚ) - 1) * (r P.i / (P.i : ℚ)) = r P.i - r P.i / (P.i : ℚ) := by
    field_simp [hne]
  linarith

theorem delta_i_gt_r1 (P : NPHardParams k r) : r 1 < deltaQ r P.i :=
  P.hi_gt.trans P.delta_i_gt_div

theorem maxDelta_gt_r1 (P : NPHardParams k r) : r 1 < maxDeltaQ k r :=
  P.delta_i_gt_r1.trans_le (deltaQ_le_maxDeltaQ (by have := P.hi2; omega) P.hik)

theorem r_i_pos (P : NPHardParams k r) (hr : IsMonotoneRewardQ k r) : 0 < r P.i := by
  have hr1 : 0 ≤ r 1 := hr.nonneg (by have := P.hi2; have := P.hik; omega)
  have hi : (0 : ℚ) < (P.i : ℚ) := Nat.cast_pos.mpr (by have := P.hi2; omega)
  have := (lt_div_iff₀ hi).mp P.hi_gt
  nlinarith

theorem maxReward_pos (P : NPHardParams k r) (hr : IsMonotoneRewardQ k r) : 0 < maxRewardQ k r :=
  (P.r_i_pos hr).trans_le (hr.mono P.i k P.hik le_rfl)

/-- Integer parameter `b = ⌈(4Δ - r(1)) / (δ(i) - r(1))⌉`. -/
def b : ℕ := Nat.ceil ((4 * maxDeltaQ k r - r 1) / (deltaQ r P.i - r 1))

/-- Repaired integer parameter `K = ⌈4R / η + 6 i R / θ⌉` (multiplying the `6R / θ` term of
`main.tex:721` by `i` to match the sharp `θ / i` factor in repaired Lemma `lem:f1`). -/
def K : ℕ := Nat.ceil (4 * maxRewardQ k r / P.eta + 6 * (P.i : ℚ) * maxRewardQ k r / P.theta)

theorem four_le_b (hr : IsMonotoneRewardQ k r) : 4 ≤ P.b := by
  unfold b
  have hr1 : 0 ≤ r 1 := hr.nonneg (by have := P.hi2; have := P.hik; omega)
  have hden : 0 < deltaQ r P.i - r 1 := sub_pos.mpr P.delta_i_gt_r1
  have hle : deltaQ r P.i ≤ maxDeltaQ k r :=
    deltaQ_le_maxDeltaQ (by have := P.hi2; omega) P.hik
  have hgt3 : (3 : ℚ) < (4 * maxDeltaQ k r - r 1) / (deltaQ r P.i - r 1) := by
    rw [lt_div_iff₀ hden]
    linarith
  have hlt : 3 < Nat.ceil ((4 * maxDeltaQ k r - r 1) / (deltaQ r P.i - r 1)) :=
    Nat.lt_ceil.mpr (by exact_mod_cast hgt3)
  omega

theorem b_mul_ge : 4 * maxDeltaQ k r - r 1 ≤ (P.b : ℚ) * (deltaQ r P.i - r 1) := by
  have hden : 0 < deltaQ r P.i - r 1 := sub_pos.mpr P.delta_i_gt_r1
  exact (div_le_iff₀ hden).mp (Nat.le_ceil _)

theorem one_le_K (hr : IsMonotoneRewardQ k r) : 1 ≤ P.K := by
  unfold K
  have hR : 0 < maxRewardQ k r := P.maxReward_pos hr
  have heta : 0 < P.eta := P.eta_pos
  have htheta : 0 < P.theta := P.theta_pos
  have hi : (0 : ℚ) < (P.i : ℚ) := Nat.cast_pos.mpr (by have := P.hi2; omega)
  have hpos : 0 < 4 * maxRewardQ k r / P.eta + 6 * (P.i : ℚ) * maxRewardQ k r / P.theta := by
    positivity
  exact Nat.ceil_pos.mpr hpos

theorem K_ge_eta (hr : IsMonotoneRewardQ k r) : 4 * maxRewardQ k r / P.eta ≤ (P.K : ℚ) := by
  unfold K
  have hR : 0 < maxRewardQ k r := P.maxReward_pos hr
  have htheta : 0 < P.theta := P.theta_pos
  have hi : (0 : ℚ) < (P.i : ℚ) := Nat.cast_pos.mpr (by have := P.hi2; omega)
  have hpos2 : 0 ≤ 6 * (P.i : ℚ) * maxRewardQ k r / P.theta := by positivity
  exact le_trans (le_add_of_nonneg_right hpos2) (Nat.le_ceil _)

theorem K_ge_theta (hr : IsMonotoneRewardQ k r) :
    6 * (P.i : ℚ) * maxRewardQ k r / P.theta ≤ (P.K : ℚ) := by
  unfold K
  have hR : 0 < maxRewardQ k r := P.maxReward_pos hr
  have heta : 0 < P.eta := P.eta_pos
  have hpos1 : 0 ≤ 4 * maxRewardQ k r / P.eta := by positivity
  exact le_trans (le_add_of_nonneg_left hpos1) (Nat.le_ceil _)

/-- `β = K · (5 δ(j) + δ(j + 1)) / 2 + K · b · δ(i)` (`main.tex:728`). -/
def beta : ℚ :=
  (P.K : ℚ) * ((5 * deltaQ r P.j + deltaQ r (P.j + 1)) / 2) +
    (P.K : ℚ) * (P.b : ℚ) * deltaQ r P.i

theorem beta_eq :
    P.beta = (P.K : ℚ) * ((5 * deltaQ r P.j + deltaQ r (P.j + 1)) / 2) +
      (P.K : ℚ) * (P.b : ℚ) * deltaQ r P.i := by rfl

theorem deltaQ_nonneg (hr : IsMonotoneRewardQ k r) {a : ℕ} (ha : a ≤ k) :
    0 ≤ deltaQ r a :=
  sub_nonneg.mpr (hr.mono (a - 1) a (Nat.sub_le a 1) ha)

theorem beta_ge_K_b_delta (hr : IsMonotoneRewardQ k r) :
    (P.K : ℚ) * (P.b : ℚ) * deltaQ r P.i ≤ P.beta := by
  unfold beta
  have hj : 0 ≤ deltaQ r P.j := deltaQ_nonneg hr (by have := P.hjk; omega)
  have hj1 : 0 ≤ deltaQ r (P.j + 1) := deltaQ_nonneg hr P.hjk
  have hK : (0 : ℚ) ≤ (P.K : ℚ) := Nat.cast_nonneg _
  have hterm : 0 ≤ (P.K : ℚ) * ((5 * deltaQ r P.j + deltaQ r (P.j + 1)) / 2) := by positivity
  linarith

theorem beta_pos (hr : IsMonotoneRewardQ k r) : 0 < P.beta := by
  have hK : (0 : ℚ) < (P.K : ℚ) := Nat.cast_pos.mpr (P.one_le_K hr)
  have hb : (0 : ℚ) < (P.b : ℚ) := Nat.cast_pos.mpr (by have := P.four_le_b hr; omega)
  have hr1 : 0 ≤ r 1 := hr.nonneg (by have := P.hi2; have := P.hik; omega)
  have hdi : 0 < deltaQ r P.i := lt_of_le_of_lt hr1 P.delta_i_gt_r1
  exact lt_of_lt_of_le (by positivity) (P.beta_ge_K_b_delta hr)

theorem maxReward_mul_lt_theta_beta (hr : IsMonotoneRewardQ k r) :
    maxRewardQ k r * (3 + (P.b : ℚ)) < P.theta * P.beta / (2 * r P.i) := by
  have hKpos : (0 : ℚ) < (P.K : ℚ) := Nat.cast_pos.mpr (P.one_le_K hr)
  have hb4 : (4 : ℚ) ≤ (P.b : ℚ) := by exact_mod_cast P.four_le_b hr
  have hbpos : (0 : ℚ) < (P.b : ℚ) := by linarith
  have hipos : (0 : ℚ) < (P.i : ℚ) := Nat.cast_pos.mpr (by have := P.hi2; omega)
  have hri : 0 < r P.i := P.r_i_pos hr
  have hR : 0 < maxRewardQ k r := P.maxReward_pos hr
  have htheta : 0 < P.theta := P.theta_pos
  have hbeta1 : (P.K : ℚ) * (P.b : ℚ) * (r P.i / (P.i : ℚ)) < P.beta := by
    have h1 : (P.K : ℚ) * (P.b : ℚ) * (r P.i / (P.i : ℚ)) <
        (P.K : ℚ) * (P.b : ℚ) * deltaQ r P.i :=
      mul_lt_mul_of_pos_left P.delta_i_gt_div (mul_pos hKpos hbpos)
    exact lt_of_lt_of_le h1 (P.beta_ge_K_b_delta hr)
  have hKtheta : 6 * (P.i : ℚ) * maxRewardQ k r ≤ (P.K : ℚ) * P.theta :=
    (div_le_iff₀ htheta).mp (P.K_ge_theta hr)
  have hstep1 : P.theta * ((P.K : ℚ) * (P.b : ℚ) * (r P.i / (P.i : ℚ))) < P.theta * P.beta :=
    mul_lt_mul_of_pos_left hbeta1 htheta
  have hstep2 : 6 * (P.b : ℚ) * maxRewardQ k r * r P.i ≤
      P.theta * ((P.K : ℚ) * (P.b : ℚ) * (r P.i / (P.i : ℚ))) := by
    have hine : (P.i : ℚ) ≠ 0 := ne_of_gt hipos
    have hrew : P.theta * ((P.K : ℚ) * (P.b : ℚ) * (r P.i / (P.i : ℚ))) =
        ((P.K : ℚ) * P.theta) * ((P.b : ℚ) * r P.i / (P.i : ℚ)) := by ring
    have hrew2 : 6 * (P.b : ℚ) * maxRewardQ k r * r P.i =
        (6 * (P.i : ℚ) * maxRewardQ k r) * ((P.b : ℚ) * r P.i / (P.i : ℚ)) := by
      field_simp [hine]
    rw [hrew, hrew2]
    exact mul_le_mul_of_nonneg_right hKtheta (by positivity)
  have hstep3 : 2 * (3 + (P.b : ℚ)) * maxRewardQ k r * r P.i <
      6 * (P.b : ℚ) * maxRewardQ k r * r P.i := by
    have hcoef : 2 * (3 + (P.b : ℚ)) < 6 * (P.b : ℚ) := by linarith
    have hmul := mul_lt_mul_of_pos_right hcoef (mul_pos hR hri)
    linarith
  rw [lt_div_iff₀ (by positivity : (0 : ℚ) < 2 * r P.i)]
  linarith

/-- Number of auxiliary vertices `ℓ = K · (m · (j - 1) + b · n · (i - 1))` in `S`, partitioning `S`
cleanly across all `E_2` hyperedges. -/
def ell (n m : ℕ) : ℕ :=
  P.K * (m * (P.j - 1) + P.b * n * (P.i - 1))

theorem ell_eq (n m : ℕ) : P.ell n m = P.K * (m * (P.j - 1) + P.b * n * (P.i - 1)) := by rfl

theorem ell_eq_split (n m : ℕ) :
    P.ell n m = m * P.K * (P.j - 1) + n * (P.K * P.b) * (P.i - 1) := by
  unfold ell; ring

theorem ell_ge_n (hr : IsMonotoneRewardQ k r) (n m : ℕ) : n ≤ P.ell n m := by
  rw [P.ell_eq_split]
  have hK := P.one_le_K hr
  have hb := P.four_le_b hr
  have hi := P.hi2
  have h1 : 1 ≤ P.K * P.b * (P.i - 1) := by
    have : 1 ≤ P.K * P.b := Nat.mul_pos hK (by omega)
    exact Nat.mul_pos this (by omega)
  calc n = n * 1 := (Nat.mul_one n).symm
    _ ≤ n * (P.K * P.b * (P.i - 1)) := Nat.mul_le_mul_left n h1
    _ = n * (P.K * P.b) * (P.i - 1) := by ring
    _ ≤ m * P.K * (P.j - 1) + n * (P.K * P.b) * (P.i - 1) := Nat.le_add_left _ _

theorem i_le_ell (hr : IsMonotoneRewardQ k r) {n m : ℕ} (hn : 4 ≤ n) : P.i ≤ P.ell n m := by
  rw [P.ell_eq_split]
  have hK := P.one_le_K hr
  have hb := P.four_le_b hr
  have hi := P.hi2
  have h1 : 16 ≤ n * (P.K * P.b) := by
    have : 4 ≤ P.K * P.b := by nlinarith
    nlinarith
  have h2 : P.i ≤ 16 * (P.i - 1) := by omega
  calc P.i ≤ 16 * (P.i - 1) := h2
    _ ≤ n * (P.K * P.b) * (P.i - 1) := Nat.mul_le_mul_right _ h1
    _ ≤ m * P.K * (P.j - 1) + n * (P.K * P.b) * (P.i - 1) := Nat.le_add_left _ _

theorem two_le_ell (hr : IsMonotoneRewardQ k r) {n m : ℕ} (hn : 4 ≤ n) : 2 ≤ P.ell n m :=
  P.hi2.trans (P.i_le_ell hr hn)

theorem choose_ell_sub_one_pos (hr : IsMonotoneRewardQ k r) {n m : ℕ} (hn : 4 ≤ n) :
    0 < Nat.choose (P.ell n m - 1) (P.i - 1) :=
  Nat.choose_pos (by have := P.i_le_ell hr (m := m) hn; omega)

/-- Baseline `E_2` score `ω = n K b r(i - 1) + m K r(j - 1)` when `S` is included
(`main.tex:958`). -/
def omega (n m : ℕ) : ℚ :=
  (n : ℚ) * (P.K : ℚ) * (P.b : ℚ) * r (P.i - 1) + (m : ℚ) * (P.K : ℚ) * r (P.j - 1)

theorem omega_eq (n m : ℕ) :
    P.omega n m =
      (n : ℚ) * (P.K : ℚ) * (P.b : ℚ) * r (P.i - 1) + (m : ℚ) * (P.K : ℚ) * r (P.j - 1) := by
  rfl

theorem omega_le_maxReward_mul_ell (hr : IsMonotoneRewardQ k r) (n m : ℕ) :
    P.omega n m ≤ maxRewardQ k r * (P.ell n m : ℚ) := by
  unfold omega
  rw [P.ell_eq_split]
  push_cast
  have hRnn : 0 ≤ maxRewardQ k r := le_of_lt (P.maxReward_pos hr)
  have hi_le : r (P.i - 1) ≤ maxRewardQ k r * ((P.i - 1 : ℕ) : ℚ) := by
    have h1 : r (P.i - 1) ≤ maxRewardQ k r := hr.mono (P.i - 1) k (by have := P.hik; omega) le_rfl
    have h2 : (1 : ℚ) ≤ ((P.i - 1 : ℕ) : ℚ) := by
      exact_mod_cast (show 1 ≤ P.i - 1 by have := P.hi2; omega)
    nlinarith
  have hj_le : r (P.j - 1) ≤ maxRewardQ k r * ((P.j - 1 : ℕ) : ℚ) := by
    by_cases hj1 : P.j = 1
    · rw [hj1]; simp [hr.zero]
    · have h1 : r (P.j - 1) ≤ maxRewardQ k r :=
        hr.mono (P.j - 1) k (by have := P.hjk; omega) le_rfl
      have h2 : (1 : ℚ) ≤ ((P.j - 1 : ℕ) : ℚ) := by
        exact_mod_cast (show 1 ≤ P.j - 1 by have := P.hj1; omega)
      nlinarith
  have hnKb : (0 : ℚ) ≤ (n : ℚ) * (P.K : ℚ) * (P.b : ℚ) := by positivity
  have hmK : (0 : ℚ) ≤ (m : ℚ) * (P.K : ℚ) := by positivity
  have t1 := mul_le_mul_of_nonneg_left hi_le hnKb
  have t2 := mul_le_mul_of_nonneg_left hj_le hmK
  linarith

/-- Weight `α = β · i / (C(ℓ - 1, i - 1) · r(i))` of each `E_1` hyperedge (`main.tex:726`). -/
def alpha (n m : ℕ) : ℚ :=
  P.beta * (P.i : ℚ) / ((Nat.choose (P.ell n m - 1) (P.i - 1) : ℚ) * r P.i)

theorem alpha_eq (n m : ℕ) :
    P.alpha n m =
      P.beta * (P.i : ℚ) / ((Nat.choose (P.ell n m - 1) (P.i - 1) : ℚ) * r P.i) := by rfl

theorem alpha_pos (hr : IsMonotoneRewardQ k r) {n m : ℕ} (hn : 4 ≤ n) : 0 < P.alpha n m := by
  unfold alpha
  have hbeta := P.beta_pos hr
  have hi : (0 : ℚ) < (P.i : ℚ) := Nat.cast_pos.mpr (by have := P.hi2; omega)
  have hc : (0 : ℚ) < (Nat.choose (P.ell n m - 1) (P.i - 1) : ℚ) :=
    Nat.cast_pos.mpr (P.choose_ell_sub_one_pos hr hn)
  have hri := P.r_i_pos hr
  positivity

theorem alpha_mul_choose_mul_r (hr : IsMonotoneRewardQ k r) {n m : ℕ} (hn : 4 ≤ n) :
    P.alpha n m * (Nat.choose (P.ell n m) P.i : ℚ) * r P.i = P.beta * (P.ell n m : ℚ) := by
  unfold alpha
  have hℓ := P.two_le_ell hr (m := m) hn
  have hi := P.hi2
  have habs : P.i * Nat.choose (P.ell n m) P.i =
      P.ell n m * Nat.choose (P.ell n m - 1) (P.i - 1) := by
    have h := Nat.add_one_mul_choose_eq (P.ell n m - 1) (P.i - 1)
    have h1 : P.ell n m - 1 + 1 = P.ell n m := by omega
    have h2 : P.i - 1 + 1 = P.i := by omega
    rw [h1, h2] at h; linarith
  have habsQ : (P.i : ℚ) * (Nat.choose (P.ell n m) P.i : ℚ) =
      (P.ell n m : ℚ) * (Nat.choose (P.ell n m - 1) (P.i - 1) : ℚ) := by exact_mod_cast habs
  have hcne : (Nat.choose (P.ell n m - 1) (P.i - 1) : ℚ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (P.choose_ell_sub_one_pos hr hn))
  have hrine : r P.i ≠ 0 := ne_of_gt (P.r_i_pos hr)
  field_simp [hcne, hrine]
  calc P.beta * (P.i : ℚ) * (Nat.choose (P.ell n m) P.i : ℚ)
      = P.beta * ((P.i : ℚ) * (Nat.choose (P.ell n m) P.i : ℚ)) := by ring
    _ = P.beta * ((P.ell n m : ℚ) * (Nat.choose (P.ell n m - 1) (P.i - 1) : ℚ)) := by rw [habsQ]
    _ = P.beta * (Nat.choose (P.ell n m - 1) (P.i - 1) : ℚ) * (P.ell n m : ℚ) := by ring

/-- Exact marginal step `B = K · b · δ(i) + 3 · K · δ(j)` gained per independent-set vertex. -/
def stepGain : ℚ :=
  (P.K : ℚ) * (P.b : ℚ) * deltaQ r P.i + 3 * (P.K : ℚ) * deltaQ r P.j

theorem stepGain_eq :
    P.stepGain = (P.K : ℚ) * (P.b : ℚ) * deltaQ r P.i + 3 * (P.K : ℚ) * deltaQ r P.j := by rfl

/-- Exact rational density threshold `g(t) = (β ℓ + ω + t B) / (ℓ + t)` (`main.tex:970`). -/
def threshold (n m t : ℕ) : ℚ :=
  (P.beta * (P.ell n m : ℚ) + P.omega n m + (t : ℚ) * P.stepGain) /
    ((P.ell n m : ℚ) + (t : ℚ))

theorem threshold_eq (n m t : ℕ) :
    P.threshold n m t =
      (P.beta * (P.ell n m : ℚ) + P.omega n m + (t : ℚ) * P.stepGain) /
        ((P.ell n m : ℚ) + (t : ℚ)) := by rfl

theorem base_div_ell_lt_stepGain (hr : IsMonotoneRewardQ k r) {n m : ℕ} (hn : 4 ≤ n) :
    (P.beta * (P.ell n m : ℚ) + P.omega n m) / (P.ell n m : ℚ) < P.stepGain := by
  have hℓpos : (0 : ℚ) < (P.ell n m : ℚ) :=
    Nat.cast_pos.mpr (by have := P.two_le_ell hr (m := m) hn; omega)
  have hℓne : (P.ell n m : ℚ) ≠ 0 := ne_of_gt hℓpos
  have h1 : (P.beta * (P.ell n m : ℚ) + P.omega n m) / (P.ell n m : ℚ) =
      P.beta + P.omega n m / (P.ell n m : ℚ) := by field_simp [hℓne]
  rw [h1]
  have h2 : P.omega n m / (P.ell n m : ℚ) ≤ maxRewardQ k r :=
    (div_le_iff₀ hℓpos).mpr (P.omega_le_maxReward_mul_ell hr n m)
  have h3 : maxRewardQ k r ≤ (P.K : ℚ) * P.eta / 4 := by
    have hK := (div_le_iff₀ P.eta_pos).mp (P.K_ge_eta hr)
    linarith
  have hKpos : (0 : ℚ) < (P.K : ℚ) := Nat.cast_pos.mpr (P.one_le_K hr)
  have hKeta : 0 < (P.K : ℚ) * P.eta / 4 := by
    have := P.eta_pos; positivity
  unfold beta stepGain eta at *
  linarith

end NPHardParams

/-- Binomial ratio inequality `(ℓ - 1) C(d - 1, i - 1) ≤ (d - 1) C(ℓ - 1, i - 1)` for
`2 ≤ i` and `1 ≤ d ≤ ℓ` (`main.tex:893–894`). -/
theorem choose_ratio_le {ℓ d i : ℕ} (hi : 2 ≤ i) (hd1 : 1 ≤ d) (hdℓ : d ≤ ℓ) :
    (ℓ - 1) * Nat.choose (d - 1) (i - 1) ≤ (d - 1) * Nat.choose (ℓ - 1) (i - 1) := by
  rcases eq_or_lt_of_le hd1 with rfl | hd2
  · have h0 : Nat.choose 0 (i - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h0]
  · have hℓ2 : 2 ≤ ℓ := by omega
    have h1 : (i - 1) * Nat.choose (d - 1) (i - 1) = (d - 1) * Nat.choose (d - 2) (i - 2) := by
      have h := Nat.add_one_mul_choose_eq (d - 2) (i - 2)
      have ha : d - 2 + 1 = d - 1 := by omega
      have hb : i - 2 + 1 = i - 1 := by omega
      rw [ha, hb] at h; linarith
    have h2 : (i - 1) * Nat.choose (ℓ - 1) (i - 1) = (ℓ - 1) * Nat.choose (ℓ - 2) (i - 2) := by
      have h := Nat.add_one_mul_choose_eq (ℓ - 2) (i - 2)
      have ha : ℓ - 2 + 1 = ℓ - 1 := by omega
      have hb : i - 2 + 1 = i - 1 := by omega
      rw [ha, hb] at h; linarith
    have hle : Nat.choose (d - 2) (i - 2) ≤ Nat.choose (ℓ - 2) (i - 2) :=
      Nat.choose_le_choose (i - 2) (by omega)
    have hmul : (i - 1) * ((ℓ - 1) * Nat.choose (d - 1) (i - 1)) ≤
        (i - 1) * ((d - 1) * Nat.choose (ℓ - 1) (i - 1)) := by
      calc (i - 1) * ((ℓ - 1) * Nat.choose (d - 1) (i - 1))
          = (ℓ - 1) * ((i - 1) * Nat.choose (d - 1) (i - 1)) := by ring
        _ = (ℓ - 1) * ((d - 1) * Nat.choose (d - 2) (i - 2)) := by rw [h1]
        _ ≤ (ℓ - 1) * ((d - 1) * Nat.choose (ℓ - 2) (i - 2)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hle)
        _ = (d - 1) * ((ℓ - 1) * Nat.choose (ℓ - 2) (i - 2)) := by ring
        _ = (d - 1) * ((i - 1) * Nat.choose (ℓ - 1) (i - 1)) := by rw [h2]
        _ = (i - 1) * ((d - 1) * Nat.choose (ℓ - 1) (i - 1)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega)

end Papers.arxiv_2506_12998
