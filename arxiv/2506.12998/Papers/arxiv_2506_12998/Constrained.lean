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

public import Papers.arxiv_2506_12998.Peeling
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constrained SWAMP Approximation Algorithms (Section 6 & Appendix C)

Formalizes Section 6 and Appendix C (`main.tex:535–580, 1027–1097`) of `arXiv:2506.12998`:
hypergraph contraction `contract(H, U)`, Algorithm 2 (`algo:card`), Theorem `thr:card`, and
Theorem `thr:fair`.

## Main definitions

* `Papers.arxiv_2506_12998.SwampHypergraph.contract`: contracted hypergraph `contract(H, U)`
  on `V \ U` with shifted rewards `r'_e(i) = r_e(i + |e ∩ U|) - r_e(|e ∩ U|)` (`main.tex:543–545`).
* `Papers.arxiv_2506_12998.SwampHypergraph.cardSwampLoop`, `cardSwampAlgo`: Algorithm 2
  (`algo:card`, `main.tex:546–562`) parameterized by an `α`-approximate SWAMP subroutine.
* `Papers.arxiv_2506_12998.SwampHypergraph.fairSwampPad`: the fairness padding algorithm
  from Theorem `thr:fair` (`main.tex:573–578`).

## Main results

* `Papers.arxiv_2506_12998.SwampHypergraph.score_contract`: contraction identity
  `f_{contract(H, U)}(X) = f_H(X ∪ U) - f_H(U)`.
* `Papers.arxiv_2506_12998.SwampHypergraph.cardSwampAlgo_isCardApprox`: Theorem `thr:card`
  — an `α`-approximation for SWAMP yields an `α / (α + 1)`-approximation for `CARD-SWAMP`.
* `Papers.arxiv_2506_12998.SwampHypergraph.cardSwamp_peeling_isCardApprox`: corollary combining
  Algorithms 1 and 2 to obtain a `1 / (k + 1)`-approximation for `CARD-SWAMP`.
* `Papers.arxiv_2506_12998.SwampHypergraph.fairSwampPad_isFairApprox`: Theorem `thr:fair`
  — an `α`-approximation for `CARD-SWAMP` yields an `α / 2`-approximation for `FAIR-SWAMP`.
* `Papers.arxiv_2506_12998.SwampHypergraph.fairSwamp_peeling_isFairApprox`: corollary combining
  Algorithms 1, 2, and padding to obtain a `1 / (2k + 2)`-approximation for `FAIR-SWAMP`.
-/

public section

namespace Papers.arxiv_2506_12998

namespace SwampHypergraph

variable {V E : Type*}

/-! ### Hypergraph contraction `contract(H, U)` -/

/-- Contract a vertex subset `U` out of `H` (`main.tex:543–545`): the vertex set becomes
`{v : V // v ∉ U}`, each hyperedge `e` loses `U`, weights are unchanged, and the shifted reward
is `r'_e(i) = r_e(i + |e ∩ U|) - r_e(|e ∩ U|)`. -/
def contract [DecidableEq V] (H : SwampHypergraph V E) (U : Finset V) :
    SwampHypergraph {v : V // v ∉ U} E where
  edge e := (H.edge e).subtype (fun v ↦ v ∉ U)
  weight := H.weight
  weight_nonneg := H.weight_nonneg
  reward e i := H.reward e (i + (H.edge e ∩ U).card) - H.reward e (H.edge e ∩ U).card
  reward_zero e := by simp
  reward_mono e i j hij hjk := by
    have hcard : ((H.edge e).subtype (fun v ↦ v ∉ U)).card + (H.edge e ∩ U).card =
        (H.edge e).card := by
      have hsub : ((H.edge e).subtype (fun v ↦ v ∉ U)).card = (H.edge e \ U).card := by
        rw [Finset.card_subtype]
        congr 1
        ext v
        simp [Finset.mem_sdiff]
      rw [hsub]
      exact Finset.card_sdiff_add_card_inter (H.edge e) U
    exact sub_le_sub_right (H.reward_mono e _ _ (by omega) (by omega)) _

/-- Contraction preserves maximum hyperedge size bounds. -/
theorem hasMaxEdgeSize_contract [DecidableEq V] (H : SwampHypergraph V E) (U : Finset V)
    {k : ℕ} (hk : H.HasMaxEdgeSize k) :
    (H.contract U).HasMaxEdgeSize k := by
  refine ⟨fun e ↦ ?_⟩
  have hle : ((H.contract U).edge e).card ≤ (H.edge e).card := by
    change ((H.edge e).subtype (fun v ↦ v ∉ U)).card ≤ (H.edge e).card
    rw [Finset.card_subtype]
    exact Finset.card_filter_le _ _
  exact hle.trans (hk.card_le e)

/-- Contraction score identity: `f_{contract(H, U)}(X) = f_H(X ∪ U) - f_H(U)`
(`main.tex:1051`). -/
theorem score_contract [Fintype E] [DecidableEq V] (H : SwampHypergraph V E) (U : Finset V)
    (X : Finset {v : V // v ∉ U}) :
    (H.contract U).score X =
      H.score (X.map (Function.Embedding.subtype _) ∪ U) - H.score U := by
  rw [(H.contract U).score_eq_sum, H.score_eq_sum, H.score_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  change H.weight e * (H.reward e (((H.edge e).subtype (fun v ↦ v ∉ U) ∩ X).card +
      (H.edge e ∩ U).card) - H.reward e (H.edge e ∩ U).card) = _
  rw [← mul_sub]
  congr 2
  have hdisj : Disjoint (H.edge e ∩ X.map (Function.Embedding.subtype _)) (H.edge e ∩ U) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_inter.mp hv1).2
    exact x.2 (Finset.mem_inter.mp hv2).2
  have hunion : H.edge e ∩ (X.map (Function.Embedding.subtype _) ∪ U) =
      (H.edge e ∩ X.map (Function.Embedding.subtype _)) ∪ (H.edge e ∩ U) :=
    Finset.inter_union_distrib_left _ _ _
  have hmap_card : ((H.edge e).subtype (fun v ↦ v ∉ U) ∩ X).card =
      (H.edge e ∩ X.map (Function.Embedding.subtype _)).card := by
    have heq : ((H.edge e).subtype (fun v ↦ v ∉ U) ∩ X).map (Function.Embedding.subtype _) =
        H.edge e ∩ X.map (Function.Embedding.subtype _) := by
      ext v
      simp only [Finset.mem_map, Finset.mem_inter, Finset.mem_subtype,
        Function.Embedding.subtype_apply, Subtype.exists]
      constructor
      · rintro ⟨w, hw, ⟨hwe, hwX⟩, rfl⟩
        exact ⟨hwe, w, hw, hwX, rfl⟩
      · rintro ⟨hve, w, hw, hwX, rfl⟩
        exact ⟨w, hw, ⟨hve, hwX⟩, rfl⟩
    rw [← heq, Finset.card_map]
  rw [hunion, Finset.card_union_of_disjoint hdisj, hmap_card]

/-! ### Algorithm 2 (`algo:card`) and Theorem `thr:card` -/

/-- Lift a subset of `{v : V // v ∉ U}` back to a subset of `V`. -/
def liftFromContract {U : Finset V} (X : Finset {v : V // v ∉ U}) : Finset V :=
  X.map (Function.Embedding.subtype _)

theorem disjoint_liftFromContract {U : Finset V} (X : Finset {v : V // v ∉ U}) :
    Disjoint (liftFromContract X) U := by
  rw [Finset.disjoint_left]
  intro v hv hvU
  obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hv
  exact x.2 hvU

@[simp]
theorem card_liftFromContract {U : Finset V} (X : Finset {v : V // v ∉ U}) :
    (liftFromContract X).card = X.card :=
  Finset.card_map _

/-- Restrict `O \ U` into `{v : V // v ∉ U}`. -/
def restrictToContract [DecidableEq V] (U O : Finset V) : Finset {v : V // v ∉ U} :=
  O.subtype (fun v ↦ v ∉ U)

theorem liftFromContract_restrictToContract_union [DecidableEq V] (U O : Finset V) :
    liftFromContract (restrictToContract U O) ∪ U = O ∪ U := by
  ext v
  simp only [liftFromContract, restrictToContract, Finset.mem_union, Finset.mem_map,
    Finset.mem_subtype, Function.Embedding.subtype_apply, Subtype.exists]
  constructor
  · rintro (⟨w, _, hwO, rfl⟩ | hvU)
    · exact Or.inl hwO
    · exact Or.inr hvU
  · rintro (hvO | hvU)
    · by_cases hv : v ∈ U
      · exact Or.inr hv
      · exact Or.inl ⟨v, hv, hvO, rfl⟩
    · exact Or.inr hvU

theorem card_restrictToContract [DecidableEq V] (U O : Finset V) :
    (restrictToContract U O).card = (O \ U).card := by
  rw [restrictToContract, Finset.card_subtype]
  congr 1
  ext v
  simp [Finset.mem_sdiff]

private theorem card_univ_sdiff [Fintype V] [DecidableEq V] (W : Finset V) :
    (Finset.univ \ W).card = Fintype.card V - W.card := by
  simp [Finset.card_sdiff]

private theorem nonempty_complement_of_card_lt [Fintype V]
    {W : Finset V} {ℓ : ℕ} (hW : W.card < ℓ) (hℓ : ℓ ≤ Fintype.card V) :
    Nonempty {v : V // v ∉ W} := by
  classical
  have hne : (Finset.univ \ W).Nonempty := by
    rw [← Finset.card_pos, card_univ_sdiff]
    omega
  obtain ⟨v, hv⟩ := hne
  exact ⟨⟨v, (Finset.mem_sdiff.mp hv).2⟩⟩

/-- Pad a subset `W ⊆ V` with `|W| ≤ ℓ ≤ |V|` to a superset `S'` of cardinality `ℓ`
(Algorithm 2, line 8). -/
noncomputable def padToCard [Fintype V] [DecidableEq V] (ℓ : ℕ) (W : Finset V)
    (hW : W.card ≤ ℓ) (hℓ : ℓ ≤ Fintype.card V) : Finset V :=
  have hrest : ℓ - W.card ≤ (Finset.univ \ W).card := by
    rw [card_univ_sdiff]
    omega
  W ∪ (Finset.exists_subset_card_eq hrest).choose

theorem subset_padToCard [Fintype V] [DecidableEq V] (ℓ : ℕ) (W : Finset V)
    (hW : W.card ≤ ℓ) (hℓ : ℓ ≤ Fintype.card V) :
    W ⊆ padToCard ℓ W hW hℓ :=
  Finset.subset_union_left

theorem card_padToCard [Fintype V] [DecidableEq V] (ℓ : ℕ) (W : Finset V)
    (hW : W.card ≤ ℓ) (hℓ : ℓ ≤ Fintype.card V) :
    (padToCard ℓ W hW hℓ).card = ℓ := by
  unfold padToCard
  have hrest : ℓ - W.card ≤ (Finset.univ \ W).card := by
    rw [card_univ_sdiff]
    omega
  have hspec := (Finset.exists_subset_card_eq hrest).choose_spec
  have hdisj : Disjoint W _ := Finset.disjoint_sdiff.mono_right hspec.1
  rw [Finset.card_union_of_disjoint hdisj, hspec.2]
  omega

/-- Iterative loop of Algorithm 2 (`algo:card`, `main.tex:546–562`), returning `(S, W)` where
`S` is the final set with `|S| ≥ ℓ` and `W` is the previous-round set with `|W| < ℓ`. -/
noncomputable def cardSwampLoop [Fintype V] [DecidableEq V]
    (ℓ : ℕ) (hℓ : ℓ ≤ Fintype.card V)
    (oracle : ∀ U : Finset V, Nonempty {v : V // v ∉ U} → Finset {v : V // v ∉ U})
    (horacle_ne : ∀ U hU, (oracle U hU).Nonempty)
    (W : Finset V) (hW : W.card < ℓ) : Finset V × Finset V :=
  have hU : Nonempty {v : V // v ∉ W} := nonempty_complement_of_card_lt hW hℓ
  let Si := oracle W hU
  let Wnext := W ∪ liftFromContract Si
  if hdone : ℓ ≤ Wnext.card then
    (Wnext, W)
  else
    cardSwampLoop ℓ hℓ oracle horacle_ne Wnext (Nat.lt_of_not_ge hdone)
termination_by Fintype.card V - W.card
decreasing_by
  have hdisj : Disjoint W (liftFromContract (oracle W hU)) := (disjoint_liftFromContract _).symm
  have hcard : (W ∪ liftFromContract (oracle W hU)).card = W.card + (oracle W hU).card := by
    rw [Finset.card_union_of_disjoint hdisj, card_liftFromContract]
  have hpos : 0 < (oracle W hU).card := (horacle_ne W hU).card_pos
  have hleV : (W ∪ liftFromContract (oracle W hU)).card ≤ Fintype.card V := Finset.card_le_univ _
  have hleW : W.card ≤ Fintype.card V := Finset.card_le_univ W
  omega

private theorem cardSwampLoop_bounds [Fintype V] [DecidableEq V]
    (ℓ : ℕ) (hℓ : ℓ ≤ Fintype.card V)
    (oracle : ∀ U : Finset V, Nonempty {v : V // v ∉ U} → Finset {v : V // v ∉ U})
    (horacle_ne : ∀ U hU, (oracle U hU).Nonempty)
    (W : Finset V) (hW : W.card < ℓ) :
    ℓ ≤ (cardSwampLoop ℓ hℓ oracle horacle_ne W hW).1.card ∧
    (cardSwampLoop ℓ hℓ oracle horacle_ne W hW).2.card < ℓ ∧
    W ⊆ (cardSwampLoop ℓ hℓ oracle horacle_ne W hW).2 := by
  induction hn : Fintype.card V - W.card using Nat.strong_induction_on generalizing W with
  | ind n ih =>
    rw [cardSwampLoop]
    split_ifs with hdone
    · exact ⟨hdone, hW, Finset.Subset.refl _⟩
    · have hU := nonempty_complement_of_card_lt hW hℓ
      set Wnext := W ∪ liftFromContract (oracle W hU)
      have hdisj : Disjoint W (liftFromContract (oracle W hU)) :=
        (disjoint_liftFromContract _).symm
      have hcard : Wnext.card = W.card + (oracle W hU).card := by
        rw [Finset.card_union_of_disjoint hdisj, card_liftFromContract]
      have hpos : 0 < (oracle W hU).card := (horacle_ne W hU).card_pos
      have hleV : Wnext.card ≤ Fintype.card V := Finset.card_le_univ Wnext
      have hleW : W.card ≤ Fintype.card V := Finset.card_le_univ W
      have hrec := ih _ (by omega) Wnext (Nat.lt_of_not_ge hdone) rfl
      exact ⟨hrec.1, hrec.2.1, Finset.subset_union_left.trans hrec.2.2⟩

/-- Algorithm 2 (`algo:card`, `main.tex:546–562`): run `cardSwampLoop` starting from `∅` to get
`(S, W)`, pad `W` to size `ℓ` to form `S'`, and return whichever of `S` and `S'` has higher
density. -/
noncomputable def cardSwampAlgo [Fintype V] [Fintype E] [DecidableEq V]
    (H : SwampHypergraph V E) (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓV : ℓ ≤ Fintype.card V)
    (oracle : ∀ U : Finset V, Nonempty {v : V // v ∉ U} → Finset {v : V // v ∉ U})
    (horacle_ne : ∀ U hU, (oracle U hU).Nonempty) : Finset V :=
  have h0 : (∅ : Finset V).card < ℓ := by simp only [Finset.card_empty]; omega
  let res := cardSwampLoop ℓ hℓV oracle horacle_ne ∅ h0
  have hWle : res.2.card ≤ ℓ := (cardSwampLoop_bounds ℓ hℓV oracle horacle_ne ∅ h0).2.1.le
  let S' := padToCard ℓ res.2 hWle hℓV
  if H.density S' ≤ H.density res.1 then res.1 else S'

private theorem cardSwampLoop_score_bound [Fintype V] [Fintype E] [DecidableEq V]
    (H : SwampHypergraph V E) {ℓ : ℕ} (hℓV : ℓ ≤ Fintype.card V)
    {α : ℝ} (hα : 0 < α)
    (oracle : ∀ U : Finset V, Nonempty {v : V // v ∉ U} → Finset {v : V // v ∉ U})
    (horacle : ∀ U hU, (H.contract U).IsApprox α (oracle U hU))
    {O : Finset V} (hO : IsCardFeasible ℓ O)
    (W : Finset V) (hW : W.card < ℓ)
    (hinv : (α / (α + 1)) * H.density O * (W.card : ℝ) ≤ H.score W)
    (hres2 : H.score (cardSwampLoop ℓ hℓV oracle (fun U hU ↦ (horacle U hU).nonempty) W hW).2 ≤
      (α / (α + 1)) * H.score O) :
    (α / (α + 1)) * H.density O *
        ((cardSwampLoop ℓ hℓV oracle (fun U hU ↦ (horacle U hU).nonempty) W hW).1.card : ℝ) ≤
      H.score (cardSwampLoop ℓ hℓV oracle (fun U hU ↦ (horacle U hU).nonempty) W hW).1 := by
  have horacle_ne : ∀ U hU, (oracle U hU).Nonempty := fun U hU ↦ (horacle U hU).nonempty
  induction hn : Fintype.card V - W.card using Nat.strong_induction_on generalizing W with
  | ind n ih =>
    have hWsub : W ⊆ (cardSwampLoop ℓ hℓV oracle horacle_ne W hW).2 :=
      (cardSwampLoop_bounds ℓ hℓV oracle horacle_ne W hW).2.2
    have hWscore : H.score W ≤ (α / (α + 1)) * H.score O :=
      (H.score_mono hWsub).trans hres2
    have hU := nonempty_complement_of_card_lt hW hℓV
    set Si := oracle W hU
    set Wnext := W ∪ liftFromContract Si
    have hdisj : Disjoint W (liftFromContract Si) := (disjoint_liftFromContract Si).symm
    have hcard_next : Wnext.card = W.card + Si.card := by
      rw [Finset.card_union_of_disjoint hdisj, card_liftFromContract]
    have hnext_inv : (α / (α + 1)) * H.density O * (Wnext.card : ℝ) ≤ H.score Wnext := by
      have hα1 : (0 : ℝ) < α + 1 := by linarith
      set R := restrictToContract W O
      have hOdiff_pos : 0 < (O \ W).card := by
        have hle := Finset.card_sdiff_add_card_inter O W
        have hinter : (O ∩ W).card ≤ W.card := Finset.card_le_card Finset.inter_subset_right
        have : ℓ ≤ O.card := hO.le_card
        omega
      have hRne : R.Nonempty :=
        Finset.card_pos.mp (by rw [card_restrictToContract]; exact hOdiff_pos)
      have hRcard_pos : (0 : ℝ) < (R.card : ℝ) := Nat.cast_pos.mpr hRne.card_pos
      have hRcard_le_O : (R.card : ℝ) ≤ (O.card : ℝ) := by
        rw [card_restrictToContract]
        exact_mod_cast Finset.card_le_card Finset.sdiff_subset
      have hcontr_R : H.density O / (α + 1) ≤ (H.contract W).density R := by
        rw [(H.contract W).density_eq_div, H.score_contract,
          show R.map (Function.Embedding.subtype _) ∪ W = O ∪ W from
            liftFromContract_restrictToContract_union W O]
        have hOU : H.score O ≤ H.score (O ∪ W) := H.score_mono Finset.subset_union_left
        have hnum : H.score O / (α + 1) ≤ H.score (O ∪ W) - H.score W := by
          have h1 : (1 - α / (α + 1)) * H.score O = H.score O / (α + 1) := by
            field_simp [ne_of_gt hα1]
            ring
          linarith
        have hdiv_le : H.score O / (O.card : ℝ) ≤ H.score O / (R.card : ℝ) :=
          div_le_div_of_nonneg_left (H.score_nonneg O) hRcard_pos hRcard_le_O
        have hdiv2 : (H.score O / (α + 1)) / (R.card : ℝ) ≤
            (H.score (O ∪ W) - H.score W) / (R.card : ℝ) :=
          div_le_div_of_nonneg_right hnum hRcard_pos.le
        calc H.density O / (α + 1)
            = (H.score O / (O.card : ℝ)) / (α + 1) := by rw [H.density_eq_div]
          _ ≤ (H.score O / (R.card : ℝ)) / (α + 1) :=
              div_le_div_of_nonneg_right hdiv_le hα1.le
          _ = (H.score O / (α + 1)) / (R.card : ℝ) := by ring
          _ ≤ (H.score (O ∪ W) - H.score W) / (R.card : ℝ) := hdiv2
      have hSi_dens : (α / (α + 1)) * H.density O ≤ (H.contract W).density Si := by
        calc (α / (α + 1)) * H.density O
            = α * (H.density O / (α + 1)) := by ring
          _ ≤ α * (H.contract W).density R := mul_le_mul_of_nonneg_left hcontr_R hα.le
          _ ≤ (H.contract W).density Si := (horacle W hU).approx R hRne
      have hSi_score : (α / (α + 1)) * H.density O * (Si.card : ℝ) ≤
          H.score Wnext - H.score W := by
        have h := (le_density_iff (H.contract W) (horacle W hU).nonempty _).mp hSi_dens
        rw [H.score_contract, Finset.union_comm] at h
        exact h
      rw [hcard_next, Nat.cast_add]
      linarith
    rw [cardSwampLoop] at hres2 ⊢
    split_ifs at hres2 ⊢ with hdone
    · exact hnext_inv
    · have hpos : 0 < Si.card := (horacle_ne W hU).card_pos
      have hleV : Wnext.card ≤ Fintype.card V := Finset.card_le_univ Wnext
      have hleW : W.card ≤ Fintype.card V := Finset.card_le_univ W
      exact ih _ (by omega) Wnext (Nat.lt_of_not_ge hdone) hnext_inv hres2 rfl

/-- **Theorem `thr:card`** (`main.tex:566–569, 1029–1097`): given an `α`-approximation oracle
for SWAMP (`α > 0`), Algorithm 2 (`cardSwampAlgo`) yields an `α / (α + 1)`-approximation for
`CARD-SWAMP` whenever `1 ≤ ℓ ≤ |V|`. -/
theorem cardSwampAlgo_isCardApprox [Fintype V] [Fintype E] [DecidableEq V]
    (H : SwampHypergraph V E) {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓV : ℓ ≤ Fintype.card V)
    {α : ℝ} (hα : 0 < α)
    (oracle : ∀ U : Finset V, Nonempty {v : V // v ∉ U} → Finset {v : V // v ∉ U})
    (horacle : ∀ U hU, (H.contract U).IsApprox α (oracle U hU)) :
    H.IsCardApprox ℓ (α / (α + 1))
      (H.cardSwampAlgo ℓ hℓ1 hℓV oracle (fun U hU ↦ (horacle U hU).nonempty)) := by
  have horacle_ne : ∀ U hU, (oracle U hU).Nonempty := fun U hU ↦ (horacle U hU).nonempty
  have h0 : (∅ : Finset V).card < ℓ := by simp only [Finset.card_empty]; omega
  unfold cardSwampAlgo
  dsimp only
  set res := cardSwampLoop ℓ hℓV oracle horacle_ne ∅ h0
  have hbounds := cardSwampLoop_bounds ℓ hℓV oracle horacle_ne ∅ h0
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ1
  set S' := padToCard ℓ res.2 hbounds.2.1.le hℓV
  have hS'_card : S'.card = ℓ := card_padToCard ℓ res.2 hbounds.2.1.le hℓV
  have hS'_feas : IsCardFeasible ℓ S' := ⟨by rw [hS'_card]⟩
  have hS_feas : IsCardFeasible ℓ res.1 := ⟨hbounds.1⟩
  refine ⟨?_, ?_⟩
  · split_ifs
    · exact hS_feas
    · exact hS'_feas
  · intro O hO
    have hbest : max (H.density res.1) (H.density S') ≤
        H.density (if H.density S' ≤ H.density res.1 then res.1 else S') := by
      split_ifs with hle
      · exact max_le le_rfl hle
      · exact max_le (le_of_not_ge hle) le_rfl
    refine le_trans ?_ hbest
    by_cases hcase : H.score res.2 ≤ (α / (α + 1)) * H.score O
    · have hS1_pos : (0 : ℝ) < (res.1.card : ℝ) := Nat.cast_pos.mpr (hℓ1.trans hbounds.1)
      have hS1_ge : (α / (α + 1)) * H.density O ≤ H.density res.1 := by
        rw [H.density_eq_div res.1, le_div_iff₀ hS1_pos]
        exact H.cardSwampLoop_score_bound hℓV hα oracle horacle hO ∅ h0 (by simp) hcase
      exact hS1_ge.trans (le_max_left _ _)
    · have hge : (α / (α + 1)) * H.score O ≤ H.score res.2 := le_of_not_ge hcase
      have hW_sub_S' : res.2 ⊆ S' := subset_padToCard ℓ res.2 hbounds.2.1.le hℓV
      have hOcard : (ℓ : ℝ) ≤ (O.card : ℝ) := by exact_mod_cast hO.le_card
      have hβ_nn : 0 ≤ α / (α + 1) := by positivity
      have hS'_ge : (α / (α + 1)) * H.density O ≤ H.density S' := by
        rw [H.density_eq_div S', hS'_card]
        calc (α / (α + 1)) * H.density O
            = (α / (α + 1)) * (H.score O / (O.card : ℝ)) := by rw [H.density_eq_div]
          _ ≤ (α / (α + 1)) * (H.score O / (ℓ : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left (H.score_nonneg O) hℓpos hOcard) hβ_nn
          _ = ((α / (α + 1)) * H.score O) / (ℓ : ℝ) := by ring
          _ ≤ H.score res.2 / (ℓ : ℝ) := div_le_div_of_nonneg_right hge hℓpos.le
          _ ≤ H.score S' / (ℓ : ℝ) := div_le_div_of_nonneg_right (H.score_mono hW_sub_S') hℓpos.le
      exact hS'_ge.trans (le_max_right _ _)

/-- **Corollary of Theorem `thr:card`** (`main.tex:568–569`): combining Algorithm 1 (`PeelMax`)
with Algorithm 2 yields a `1 / (k + 1)`-approximation for `CARD-SWAMP`. -/
theorem cardSwamp_peeling_isCardApprox [Fintype V] [Fintype E] [DecidableEq V]
    (H : SwampHypergraph V E) {k ℓ : ℕ} (hk_pos : 1 ≤ k) (hk : H.HasMaxEdgeSize k)
    (hℓ1 : 1 ≤ ℓ) (hℓV : ℓ ≤ Fintype.card V) :
    let oracle : ∀ U : Finset V, Nonempty {v : V // v ∉ U} → Finset {v : V // v ∉ U} :=
      fun U _ ↦ (H.contract U).peelingRun (H.contract U).peelMax
    ∃ hne, H.IsCardApprox ℓ (1 / ((k : ℝ) + 1))
      (H.cardSwampAlgo ℓ hℓ1 hℓV oracle hne) := by
  intro oracle
  have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have horacle : ∀ U (hU : Nonempty {v : V // v ∉ U}),
      (H.contract U).IsApprox (1 / (k : ℝ)) (oracle U hU) := fun U hU ↦
    (H.contract U).peelMax_isApprox hk_pos (H.hasMaxEdgeSize_contract U hk)
  refine ⟨fun U hU ↦ (horacle U hU).nonempty, ?_⟩
  have hmain := H.cardSwampAlgo_isCardApprox hℓ1 hℓV (by positivity) oracle horacle
  have hratio : (1 / (k : ℝ)) / (1 / (k : ℝ) + 1) = 1 / ((k : ℝ) + 1) := by
    field_simp [ne_of_gt hk_real]
    ring
  rwa [hratio] at hmain

/-! ### Theorem `thr:fair`: `FAIR-SWAMP` padding approximation -/

private theorem fairPad_card_le {C : Type*} [DecidableEq V] (P : FairPartition V C)
    (S : Finset V) (c : C) :
    P.quota c - (S ∩ P.classOf c).card ≤ (P.classOf c \ S).card := by
  have h1 := Finset.card_sdiff_add_card_inter (P.classOf c) S
  have h2 := P.quota_le c
  rw [Finset.inter_comm] at h1
  omega

/-- Pad a subset `S` with `ℓ_c - |S ∩ C_c|` vertices from `C_c \ S` for each color class `c`
(Theorem `thr:fair`, `main.tex:573–578`). -/
noncomputable def fairSwampPad {C : Type*} [Fintype C] [DecidableEq V]
    (P : FairPartition V C) (S : Finset V) : Finset V :=
  S ∪ Finset.univ.biUnion fun c : C ↦
    (Finset.exists_subset_card_eq (fairPad_card_le P S c)).choose

/-- **Theorem `thr:fair`** (`main.tex:573–579`): if `S` is an `α`-approximation for
`CARD-SWAMP` with threshold `ℓ = ∑_c ℓ_c ≥ 1`, then `fairSwampPad P S` yields an
`α / 2`-approximation for `FAIR-SWAMP`. -/
theorem fairSwampPad_isFairApprox {C : Type*} [Fintype E] [Fintype C] [DecidableEq V]
    (H : SwampHypergraph V E) (P : FairPartition V C)
    (hℓ1 : 1 ≤ P.totalQuota) {α : ℝ} {S : Finset V}
    (hS : H.IsCardApprox P.totalQuota α S) :
    H.IsFairApprox P (α / 2) (fairSwampPad P S) := by
  classical
  set add : C → Finset V := fun c ↦
    (Finset.exists_subset_card_eq (fairPad_card_le P S c)).choose
  have hadd_spec : ∀ c : C,
      add c ⊆ P.classOf c \ S ∧ (add c).card = P.quota c - (S ∩ P.classOf c).card :=
    fun c ↦ (Finset.exists_subset_card_eq (fairPad_card_le P S c)).choose_spec
  have hpad_eq : fairSwampPad P S = S ∪ Finset.univ.biUnion add := rfl
  have hfeas : IsFairFeasible P (fairSwampPad P S) := by
    refine ⟨fun c ↦ ?_⟩
    have hsub : (S ∩ P.classOf c) ∪ add c ⊆ fairSwampPad P S ∩ P.classOf c := by
      intro v hv
      rw [hpad_eq, Finset.mem_inter]
      rcases Finset.mem_union.mp hv with hv1 | hv2
      · exact ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hv1).1, (Finset.mem_inter.mp hv1).2⟩
      · have hvc := (hadd_spec c).1 hv2
        exact ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, hv2⟩),
          (Finset.mem_sdiff.mp hvc).1⟩
    have hdisj : Disjoint (S ∩ P.classOf c) (add c) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact (Finset.mem_sdiff.mp ((hadd_spec c).1 hv2)).2 (Finset.mem_inter.mp hv1).1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, (hadd_spec c).2] at hcard
    omega
  refine ⟨hfeas, fun O hO ↦ ?_⟩
  have hOcard : IsCardFeasible P.totalQuota O := ⟨hO.totalQuota_le_card⟩
  have hS_approx : α * H.density O ≤ H.density S := hS.approx O hOcard
  have hS_card : P.totalQuota ≤ S.card := hS.feasible.le_card
  have hpad_card_le : (fairSwampPad P S).card ≤ 2 * S.card := by
    calc (fairSwampPad P S).card
        ≤ S.card + (Finset.univ.biUnion add).card := Finset.card_union_le _ _
      _ ≤ S.card + ∑ c : C, (add c).card := Nat.add_le_add_left Finset.card_biUnion_le _
      _ = S.card + ∑ c : C, (P.quota c - (S ∩ P.classOf c).card) := by
          congr 1; exact Finset.sum_congr rfl fun c _ ↦ (hadd_spec c).2
      _ ≤ S.card + ∑ c : C, P.quota c :=
          Nat.add_le_add_left (Finset.sum_le_sum fun c _ ↦ Nat.sub_le _ _) _
      _ = S.card + P.totalQuota := by rw [P.totalQuota_eq_sum]
      _ ≤ 2 * S.card := by omega
  have hpad_pos : (0 : ℝ) < ((fairSwampPad P S).card : ℝ) :=
    Nat.cast_pos.mpr (hℓ1.trans (hS_card.trans (Finset.card_le_card Finset.subset_union_left)))
  have hpad_le_real : ((fairSwampPad P S).card : ℝ) ≤ 2 * (S.card : ℝ) := by
    exact_mod_cast hpad_card_le
  have hdens_ge : H.density S / 2 ≤ H.density (fairSwampPad P S) := by
    rw [H.density_eq_div, H.density_eq_div]
    calc H.score S / (S.card : ℝ) / 2
        = H.score S / (2 * (S.card : ℝ)) := by ring
      _ ≤ H.score S / ((fairSwampPad P S).card : ℝ) :=
          div_le_div_of_nonneg_left (H.score_nonneg S) hpad_pos hpad_le_real
      _ ≤ H.score (fairSwampPad P S) / ((fairSwampPad P S).card : ℝ) :=
          div_le_div_of_nonneg_right (H.score_mono Finset.subset_union_left) hpad_pos.le
  calc (α / 2) * H.density O
      = (α * H.density O) / 2 := by ring
    _ ≤ H.density S / 2 := div_le_div_of_nonneg_right hS_approx (by norm_num)
    _ ≤ H.density (fairSwampPad P S) := hdens_ge

/-- **Corollary of Theorem `thr:fair`** (`main.tex:577–578`): combining Algorithms 1 and 2 with
fairness padding yields a `1 / (2k + 2)`-approximation for `FAIR-SWAMP`. -/
theorem fairSwamp_peeling_isFairApprox {C : Type*} [Finite V] [Fintype E] [Fintype C]
    [DecidableEq V] (H : SwampHypergraph V E) (P : FairPartition V C)
    {k : ℕ} (hk_pos : 1 ≤ k) (hk : H.HasMaxEdgeSize k) (hℓ1 : 1 ≤ P.totalQuota) :
    ∃ S : Finset V, H.IsFairApprox P (1 / (2 * (k : ℝ) + 2)) S := by
  let _ : Fintype V := Fintype.ofFinite V
  have hℓV : P.totalQuota ≤ Fintype.card V := by
    have hall : IsFairFeasible P Finset.univ := ⟨fun c ↦ by simpa using P.quota_le c⟩
    simpa using hall.totalQuota_le_card
  obtain ⟨hne, hcard⟩ := H.cardSwamp_peeling_isCardApprox hk_pos hk hℓ1 hℓV
  set S0 := H.cardSwampAlgo P.totalQuota hℓ1 hℓV
    (fun U _ ↦ (H.contract U).peelingRun (H.contract U).peelMax) hne
  refine ⟨fairSwampPad P S0, ?_⟩
  have hfair := H.fairSwampPad_isFairApprox P hℓ1 hcard
  have hratio : (1 / ((k : ℝ) + 1)) / 2 = 1 / (2 * (k : ℝ) + 2) := by
    have hne0 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hne1 : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp
  rwa [hratio] at hfair

end SwampHypergraph

end Papers.arxiv_2506_12998
