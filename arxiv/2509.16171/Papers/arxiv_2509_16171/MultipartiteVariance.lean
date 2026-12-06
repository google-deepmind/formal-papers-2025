module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Sorci, "Analyzing and improving a
   classical Betti number estimation algorithm", arXiv:2509.16171v1,
   https://arxiv.org/abs/2509.16171. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16171.MultipartiteER

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Multipartite Erdős–Rényi Concentration, Theorem 12, and Example 3

Continuation of Section 5.1 of `arXiv:2509.16171v1` (`main.tex:523-595`):

- `multipartiteER_prob_empty_kSimplices_le`: greedy clique-extension bound showing `S_k` is
  nonempty almost always in `G_{n,k,p}`.
- `multipartiteER_almostAlways_minDeg_ge_of_delta`, `multipartiteER_almostAlways_minDeg_ge`:
  Lemma 11 (`main.tex:523-555`).
- `multipartiteER_almostAlways_variance_exponential_fixed_ell`,
  `multipartiteER_almostAlways_variance_exponential_as_ell`: Theorem 12
  (`main.tex:561-587`), establishing exponential variance growth in both fixed-`\ell` and
  `\ell \to \infty` regimes.
- `one_sub_inv_pow_lt_exp_neg_one`, `one_sub_inv_pow_ge_quarter`,
  `example_multipartite_exp_variance_exists`: Example 3 (`main.tex:589-594`) and clarification of
  `(1 - 1/k)^k < e^{-1}`.
-/

public section

namespace Papers.arxiv_2509_16171

open MeasureTheory ProbabilityTheory Finset Filter Asymptotics

/-- Finite-`n` greedy bound showing `S_k` is nonempty with high probability in `G_{n,k,p}`:
whenever `k + 1 ≤ n`,
`\Pr[S_k = \emptyset] \le k \exp(-\lfloor n / (k + 1) \rfloor p^k)`. -/
theorem multipartiteER_prob_empty_kSimplices_le {n k : ℕ}
    (hkn : k + 1 ≤ n) (p : Set.Icc (0 : ℝ) 1) :
    (multipartiteERMeasure n k p).real
        {G : SimpleGraph (Fin n) |
          IsEmpty (KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex k)} ≤
      (k : ℝ) * Real.exp (-(((n / (k + 1) : ℕ) : ℝ) * (p : ℝ) ^ k)) := by
  classical
  let m := n / (k + 1)
  have hm_le : m * (k + 1) ≤ n := Nat.div_mul_le_self n (k + 1)
  have hm_pos : 1 ≤ m := Nat.div_pos hkn (Nat.succ_pos k)
  -- For `r ≤ k`, let `part r := {v : Fin n | v.val % (k + 1) = r}`.
  let part (r : ℕ) : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ v.val % (k + 1) = r
  have hcard_part : ∀ r < k + 1, m ≤ (part r).card := by
    intro r hr
    rw [← Fintype.card_fin m, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn
      (fun (j : Fin m) ↦ (⟨j.val * (k + 1) + r, by
        have h1 : (j.val + 1) * (k + 1) ≤ m * (k + 1) :=
          Nat.mul_le_mul_right (k + 1) j.isLt
        have h2 : j.val * (k + 1) + (k + 1) ≤ m * (k + 1) := by
          simpa [Nat.add_one_mul] using h1
        omega⟩ : Fin n))
      ?_ ?_
    · intro j _
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]⟩
    · intro j₁ _ j₂ _ hEq
      have hval : j₁.val * (k + 1) + r = j₂.val * (k + 1) + r := congrArg Fin.val hEq
      have hmul : j₁.val * (k + 1) = j₂.val * (k + 1) := by omega
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) hmul)
  -- Event `HasCliqueUpTo r G`: there exists a tuple `f : Fin (r + 1) → Fin n` with
  -- `(f j).val % (k + 1) = j.val` forming a clique in `G`.
  let HasCliqueUpTo (r : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
    ∃ f : Fin (r + 1) → Fin n,
      (∀ j : Fin (r + 1), (f j).val % (k + 1) = j.val) ∧
      (∀ i j : Fin (r + 1), i ≠ j → G.Adj (f i) (f j))
  -- Inductively bound `Pr[¬ HasCliqueUpTo r] ≤ r * (1 - p^k)^m` for `r ≤ k`.
  have hind : ∀ r ≤ k,
      (multipartiteERMeasure n k p).real {G | ¬ HasCliqueUpTo r G} ≤
        (r : ℝ) * (1 - (p : ℝ) ^ k) ^ m := by
    intro r hr
    induction r with
    | zero =>
      have hzero : {G : SimpleGraph (Fin n) | ¬ HasCliqueUpTo 0 G} = ∅ := by
        ext G
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
        refine ⟨fun _ ↦ ⟨0, by omega⟩, fun j ↦ by fin_cases j; simp,
          fun i j hij ↦ by fin_cases i; fin_cases j; exact absurd rfl hij⟩
      rw [hzero, measureReal_empty]
      simp
    | succ r ih =>
      have hrk : r < k := by omega
      have hstep :
          (multipartiteERMeasure n k p).real {G | HasCliqueUpTo r G ∧ ¬ HasCliqueUpTo (r + 1) G} ≤
            (1 - (p : ℝ) ^ k) ^ m := by
        -- Split edge space into `S = lowEdges r` (both endpoints have `% (k + 1) ≤ r`) and `Sᶜ`.
        let S : Finset (EdgeIdx n) := Finset.univ.filter fun e : EdgeIdx n ↦
          ∀ v ∈ e.1, v.val % (k + 1) ≤ r
        -- `HasCliqueUpTo r (edgeBoolToGraph ω)` depends ONLY on `ω|_S`.
        let HasLow (ω₁ : {e : EdgeIdx n // e ∈ S} → Bool) : Prop :=
          ∃ f : Fin (r + 1) → Fin n,
            (∀ j : Fin (r + 1), (f j).val % (k + 1) = j.val) ∧
            (∀ i j : Fin (r + 1), i ≠ j →
              ∃ (hne : f i ≠ f j) (he : (⟨s(f i, f j),
                  by simp [Sym2.mk_isDiag_iff, hne]⟩ : EdgeIdx n) ∈ S),
                ω₁ ⟨_, he⟩ = true)
        have hlow_iff : ∀ ω : EdgeIdx n → Bool,
            HasCliqueUpTo r (edgeBoolToGraph ω) ↔ HasLow (fun e ↦ ω e.1) := by
          intro ω
          constructor
          · rintro ⟨f, hmod, hadj⟩
            refine ⟨f, hmod, fun i j hij ↦ ?_⟩
            obtain ⟨hne, htrue⟩ := (edgeBoolToGraph_adj_iff ω (f i) (f j)).mp (hadj i j hij)
            have he : (⟨s(f i, f j), by simp [Sym2.mk_isDiag_iff, hne]⟩ : EdgeIdx n) ∈ S := by
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, fun v hv ↦ ?_⟩
              rcases Sym2.mem_iff.mp hv with rfl | rfl
              · rw [hmod i]; omega
              · rw [hmod j]; omega
            exact ⟨hne, he, htrue⟩
          · rintro ⟨f, hmod, hadj⟩
            exact ⟨f, hmod, fun i j hij ↦ by
              obtain ⟨hne, _, ht⟩ := hadj i j hij
              exact (edgeBoolToGraph_adj_iff ω (f i) (f j)).mpr ⟨hne, ht⟩⟩
        -- For every fixed `ω₁` satisfying `HasLow ω₁`, choose a fixed `r`-clique `f` and bound
        -- the conditional probability over `ω₂` that NO `w ∈ part (r + 1)` connects to all of `f`.
        have hcond : ∀ ω₁ : {e : EdgeIdx n // e ∈ S} → Bool, HasLow ω₁ →
            ∑ ω₂ : {e : EdgeIdx n // e ∉ S} → Bool,
                (if ¬ HasCliqueUpTo (r + 1) (edgeBoolToGraph (fun e ↦
                  if h : e ∈ S then ω₁ ⟨e, h⟩ else ω₂ ⟨e, h⟩)) then
                  ∏ e : {e : EdgeIdx n // e ∉ S},
                    singleEdgeWeight (multipartiteEdgeProb n k p e.1) (ω₂ e)
                else 0) ≤
              (1 - (p : ℝ) ^ k) ^ m := by
          intro ω₁ hlow
          obtain ⟨f, hmod, hadj⟩ := hlow
          -- Event `NoExt G`: no `w ∈ part (r + 1)` is adjacent to every `f j` (`j : Fin (r + 1)`).
          let NoExt : Set (SimpleGraph (Fin n)) :=
            {G | ∀ w ∈ part (r + 1), ¬ ∀ j : Fin (r + 1), G.Adj w (f j)}
          have hwf_ne : ∀ w ∈ part (r + 1), ∀ j : Fin (r + 1), w ≠ f j := by
            intro w hw j hEq
            have hwmod := (Finset.mem_filter.mp hw).2
            have hfmod := hmod j
            rw [hEq, hfmod] at hwmod
            omega
          have hwf_notS : ∀ (w : Fin n) (hw : w ∈ part (r + 1)) (j : Fin (r + 1)),
              (⟨s(w, f j), not_isDiag_mk_iff.mpr (hwf_ne w hw j)⟩ : EdgeIdx n) ∉ S := by
            intro w hw j hmem
            have hle := (Finset.mem_filter.mp hmem).2 w (Sym2.mem_mk_left w (f j))
            have hwmod := (Finset.mem_filter.mp hw).2
            omega
          -- On any extension `ω₂`, `¬ HasCliqueUpTo (r + 1)` implies `NoExt`.
          have hsub_noext : ∀ ω₂ : {e : EdgeIdx n // e ∉ S} → Bool,
              ¬ HasCliqueUpTo (r + 1) (edgeBoolToGraph (fun e ↦
                if h : e ∈ S then ω₁ ⟨e, h⟩ else ω₂ ⟨e, h⟩)) →
              edgeBoolToGraph (fun e ↦ if h : e ∈ S then ω₁ ⟨e, h⟩ else ω₂ ⟨e, h⟩) ∈ NoExt := by
            intro ω₂ hnot w hw hall
            apply hnot
            let f' : Fin (r + 2) → Fin n := Fin.snoc f w
            refine ⟨f', fun j ↦ ?_, fun i j ↦ ?_⟩
            · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
              · simp [f', (Finset.mem_filter.mp hw).2]
              · simp [f', hmod j']
            · refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;>
              refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
              intro hij
              · exact absurd rfl hij
              · simpa [f'] using hall j'
              · simpa [f'] using (hall i').symm
              · have hij' : i' ≠ j' := fun h ↦ hij (congrArg Fin.castSucc h)
                obtain ⟨hne, he, htrue⟩ := hadj i' j' hij'
                simp only [f', Fin.snoc_castSucc, edgeBoolToGraph_adj_iff]
                exact ⟨hne, by simp [he, htrue]⟩
          -- Express the `ω₂`-sum of `NoExt` as `(multipartiteERMeasure n k p).real NoExt`.
          let P_noext (ω₂ : {e : EdgeIdx n // e ∉ S} → Bool) : Prop :=
            ∀ (w : Fin n) (hw : w ∈ part (r + 1)),
              ¬ ∀ j : Fin (r + 1),
                ω₂ ⟨⟨s(w, f j), not_isDiag_mk_iff.mpr (hwf_ne w hw j)⟩, hwf_notS w hw j⟩ = true
          have hnoext_iff : ∀ ω : EdgeIdx n → Bool,
              edgeBoolToGraph ω ∈ NoExt ↔ P_noext (fun e ↦ ω e.1) := by
            intro ω
            simp only [NoExt, P_noext, Set.mem_ofPred_eq, edgeBoolToGraph_adj_iff]
            refine forall_congr' fun w ↦ forall_congr' fun hw ↦ not_congr ?_
            refine forall_congr' fun j ↦ ?_
            simp [hwf_ne w hw j]
          have hsum_le_prob :
              ∑ ω₂ : {e : EdgeIdx n // e ∉ S} → Bool,
                  (if ¬ HasCliqueUpTo (r + 1) (edgeBoolToGraph (fun e ↦
                    if h : e ∈ S then ω₁ ⟨e, h⟩ else ω₂ ⟨e, h⟩)) then
                    ∏ e : {e : EdgeIdx n // e ∉ S},
                      singleEdgeWeight (multipartiteEdgeProb n k p e.1) (ω₂ e)
                  else 0) ≤
                (multipartiteERMeasure n k p).real NoExt := by
            have hprob_eq : (multipartiteERMeasure n k p).real NoExt =
                ∑ ω₂ : {e : EdgeIdx n // e ∉ S} → Bool,
                  (∏ e : {e : EdgeIdx n // e ∉ S},
                    singleEdgeWeight (multipartiteEdgeProb n k p e.1) (ω₂ e)) *
                  (if P_noext ω₂ then (1 : ℝ) else 0) := by
              rw [multipartiteERMeasure_eq, indepEdgeGraphMeasure_real_apply,
                indepEdgePiMeasure_real_apply, Finset.sum_filter]
              have hrew :
                  ∑ ω : EdgeIdx n → Bool,
                      (if ω ∈ edgeBoolToGraph ⁻¹' NoExt then
                        edgeWeight (multipartiteEdgeProb n k p) ω else 0) =
                    ∑ ω : EdgeIdx n → Bool,
                      edgeWeight (multipartiteEdgeProb n k p) ω * (1 : ℝ) *
                        (if P_noext (fun e ↦ ω e.1) then (1 : ℝ) else 0) := by
                refine Finset.sum_congr rfl fun ω _ ↦ ?_
                simp only [Set.mem_preimage, hnoext_iff ω, mul_one]
                split_ifs <;> ring
              rw [hrew, sum_edgeWeight_mul_split (multipartiteEdgeProb n k p) S (fun _ ↦ 1)
                (fun ω₂ ↦ if P_noext ω₂ then (1 : ℝ) else 0)]
              have h1 : (∑ ω₁' : {e : EdgeIdx n // e ∈ S} → Bool,
                  (∏ e : {e : EdgeIdx n // e ∈ S},
                    singleEdgeWeight (multipartiteEdgeProb n k p e.1) (ω₁' e)) * 1) = 1 := by
                simp_rw [mul_one]
                exact sum_prod_singleEdgeWeight_eq_one (multipartiteEdgeProb n k p) S
              rw [h1, one_mul]
            rw [hprob_eq]
            refine Finset.sum_le_sum fun ω₂ _ ↦ ?_
            have hwt_nn : 0 ≤ ∏ e : {e : EdgeIdx n // e ∉ S},
                singleEdgeWeight (multipartiteEdgeProb n k p e.1) (ω₂ e) :=
              Finset.prod_nonneg fun e _ ↦ singleEdgeWeight_nonneg _ _
            by_cases h1 : ¬ HasCliqueUpTo (r + 1) (edgeBoolToGraph (fun e ↦
                if h : e ∈ S then ω₁ ⟨e, h⟩ else ω₂ ⟨e, h⟩))
            · by_cases h2 : P_noext ω₂
              · simp [h1, h2]
              · exfalso
                have hmem := hsub_noext ω₂ h1
                rw [hnoext_iff] at hmem
                have heq : (fun e : {e : EdgeIdx n // e ∉ S} ↦
                    (fun e : EdgeIdx n ↦ if h : e ∈ S then ω₁ ⟨e, h⟩ else ω₂ ⟨e, h⟩) e.1) = ω₂ := by
                  funext ⟨e, he⟩; simp [he]
                rw [heq] at hmem
                exact h2 hmem
            · by_cases h2 : P_noext ω₂
              · simp only [h1, h2, ↓reduceIte, mul_one]; exact hwt_nn
              · simp [h1, h2]
          -- Compute `(multipartiteERMeasure n k p).real NoExt = (1 - p^(r + 1))^m ≤ (1 - p^k)^m`.
          let E (w : part (r + 1)) : Finset (EdgeIdx n) :=
            Finset.univ.filter fun e : EdgeIdx n ↦ ∃ j : Fin (r + 1), e.1 = s(w.1, f j)
          have hE_card : ∀ w : part (r + 1), (E w).card = r + 1 := by
            intro w
            rw [← Fintype.card_fin (r + 1), ← Finset.card_univ]
            refine (Finset.card_bij
              (fun j _ ↦ (⟨s(w.1, f j), not_isDiag_mk_iff.mpr (hwf_ne w.1 w.2 j)⟩ : EdgeIdx n))
              ?_ ?_ ?_).symm
            · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, rfl⟩
            · intro j₁ _ j₂ _ hEq
              have hs : s(w.1, f j₁) = s(w.1, f j₂) := congrArg Subtype.val hEq
              have hmem : f j₁ ∈ s(w.1, f j₂) := by rw [← hs]; exact Sym2.mem_mk_right _ _
              rcases Sym2.mem_iff.mp hmem with h1 | h2
              · exact absurd h1.symm (hwf_ne w.1 w.2 j₁)
              · have hmodEq : (f j₁).val % (k + 1) = (f j₂).val % (k + 1) := by rw [h2]
                rw [hmod j₁, hmod j₂] at hmodEq
                exact Fin.ext hmodEq
            · intro ⟨e, hnd⟩ he
              obtain ⟨j, hEq⟩ := (Finset.mem_filter.mp he).2
              exact ⟨j, Finset.mem_univ _, Subtype.ext hEq.symm⟩
          have hE_disj : Pairwise fun w₁ w₂ : part (r + 1) ↦ Disjoint (E w₁) (E w₂) := by
            intro w₁ w₂ hne
            rw [Finset.disjoint_left]
            intro ⟨e, hnd⟩ he₁ he₂
            obtain ⟨j₁, hEq₁⟩ := (Finset.mem_filter.mp he₁).2
            obtain ⟨j₂, hEq₂⟩ := (Finset.mem_filter.mp he₂).2
            have hs : s(w₁.1, f j₁) = s(w₂.1, f j₂) := hEq₁.symm.trans hEq₂
            have hmem : w₁.1 ∈ s(w₂.1, f j₂) := by rw [← hs]; exact Sym2.mem_mk_left _ _
            rcases Sym2.mem_iff.mp hmem with h1 | h2
            · exact hne (Subtype.ext h1)
            · exact hwf_ne w₁.1 w₁.2 j₂ h2
          let fail (w : part (r + 1)) (G : SimpleGraph (Fin n)) : Bool :=
            @decide (¬ ∀ j : Fin (r + 1), G.Adj w.1 (f j)) (Classical.propDecidable _)
          have hfail_dep : ∀ w : part (r + 1),
              ∃ g : ({e : EdgeIdx n // e ∈ E w} → Bool) → Bool,
                ∀ ω : EdgeIdx n → Bool, fail w (edgeBoolToGraph ω) = g (fun e ↦ ω e.1) := by
            intro w
            refine ⟨fun ω' ↦ @decide (¬ ∀ e : {e : EdgeIdx n // e ∈ E w}, ω' e = true)
                (Classical.propDecidable _), fun ω ↦ ?_⟩
            simp only [fail]
            congr 1
            refine propext (not_congr ⟨fun h ⟨⟨e, hnd⟩, he⟩ ↦ ?_, fun h j ↦ ?_⟩)
            · obtain ⟨j, rfl⟩ := (Finset.mem_filter.mp he).2
              exact ((edgeBoolToGraph_adj_iff ω w.1 (f j)).mp (h j)).2
            · have he : (⟨s(w.1, f j), not_isDiag_mk_iff.mpr (hwf_ne w.1 w.2 j)⟩ : EdgeIdx n) ∈
                  E w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, rfl⟩
              exact (edgeBoolToGraph_adj_iff ω w.1 (f j)).mpr ⟨hwf_ne w.1 w.2 j, h ⟨_, he⟩⟩
          have hindep := iIndepFun_indepEdgeGraphMeasure_of_disjoint (multipartiteEdgeProb n k p)
            E hE_disj fail hfail_dep
          have hprob_fail : ∀ w : part (r + 1),
              (multipartiteERMeasure n k p).real {G | fail w G = true} = 1 - (p : ℝ) ^ (r + 1) := by
            intro w
            have hprob_all : (multipartiteERMeasure n k p).real {G | fail w G = false} =
                (p : ℝ) ^ (r + 1) := by
              rw [multipartiteERMeasure_eq, indepEdgeGraphMeasure_real_apply,
                indepEdgePiMeasure_real_apply, Finset.sum_filter]
              let g₁ : ({e : EdgeIdx n // e ∈ E w} → Bool) → ℝ :=
                fun ω₁ ↦ if ∀ e, ω₁ e = true then 1 else 0
              have hrew :
                  ∑ ω : EdgeIdx n → Bool,
                      (if ω ∈ edgeBoolToGraph ⁻¹' {G | fail w G = false} then
                        edgeWeight (multipartiteEdgeProb n k p) ω else 0) =
                    ∑ ω : EdgeIdx n → Bool,
                      edgeWeight (multipartiteEdgeProb n k p) ω * g₁ (fun e ↦ ω e.1) * (1 : ℝ) := by
                refine Finset.sum_congr rfl fun ω _ ↦ ?_
                have hiff : fail w (edgeBoolToGraph ω) = false ↔
                    ∀ e : {e : EdgeIdx n // e ∈ E w}, ω e.1 = true := by
                  simp only [fail, decide_eq_false_iff_not, not_not]
                  constructor
                  · intro h ⟨⟨e, hnd⟩, he⟩
                    obtain ⟨j, rfl⟩ := (Finset.mem_filter.mp he).2
                    exact ((edgeBoolToGraph_adj_iff ω w.1 (f j)).mp (h j)).2
                  · intro h j
                    have he : (⟨s(w.1, f j), not_isDiag_mk_iff.mpr (hwf_ne w.1 w.2 j)⟩ :
                        EdgeIdx n) ∈ E w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, rfl⟩
                    exact (edgeBoolToGraph_adj_iff ω w.1 (f j)).mpr ⟨hwf_ne w.1 w.2 j, h ⟨_, he⟩⟩
                simp only [Set.mem_preimage, Set.mem_ofPred_eq, hiff, g₁, mul_one]
                split_ifs <;> ring
              rw [hrew, sum_edgeWeight_mul_split (multipartiteEdgeProb n k p) (E w) g₁ (fun _ ↦ 1)]
              have h1 : (∑ ω₂ : {e : EdgeIdx n // e ∉ E w} → Bool,
                  (∏ e : {e : EdgeIdx n // e ∉ E w},
                    singleEdgeWeight (multipartiteEdgeProb n k p e.1) (ω₂ e)) * 1) = 1 := by
                simp_rw [mul_one]
                exact sum_prod_singleEdgeWeight_compl_eq_one (multipartiteEdgeProb n k p) (E w)
              rw [h1, mul_one, Finset.sum_eq_single (fun _ ↦ true)]
              · dsimp only [g₁]
                simp only [implies_true, ↓reduceIte, mul_one, singleEdgeWeight_true]
                have hall : ∀ e : {e : EdgeIdx n // e ∈ E w},
                    (multipartiteEdgeProb n k p e.1 : ℝ) = (p : ℝ) := by
                  rintro ⟨⟨e, hnd⟩, he⟩
                  obtain ⟨j, rfl⟩ := (Finset.mem_filter.mp he).2
                  have hwmod := (Finset.mem_filter.mp w.2).2
                  have hfmod := hmod j
                  have hne_mod : w.1.val % (k + 1) ≠ (f j).val % (k + 1) := by omega
                  exact multipartiteEdgeProb_of_mod_ne p (hwf_ne w.1 w.2 j) hne_mod
                rw [Finset.prod_congr rfl fun e _ ↦ hall e, Finset.prod_const, Finset.card_univ,
                  Fintype.card_coe, hE_card w]
              · intro ω₁ _ hne
                have hnot : ¬ ∀ e, ω₁ e = true := fun h ↦ hne (funext h)
                dsimp only [g₁]
                simp only [hnot, ↓reduceIte, mul_zero]
              · intro h; exact absurd (Finset.mem_univ _) h
            have hdisj_tf : Disjoint {G : SimpleGraph (Fin n) | fail w G = true}
                {G : SimpleGraph (Fin n) | fail w G = false} :=
              Set.disjoint_left.mpr fun G h1 h2 ↦ by
                rw [Set.mem_ofPred_eq] at h1 h2
                rw [h1] at h2
                exact Bool.noConfusion h2
            have hunion : {G : SimpleGraph (Fin n) | fail w G = true} ∪
                {G : SimpleGraph (Fin n) | fail w G = false} = Set.univ := by
              ext G; cases fail w G <;> simp
            have hu := measureReal_union (μ := multipartiteERMeasure n k p) hdisj_tf
              (measurableSet_simpleGraph_fin _)
            rw [hunion, probReal_univ, hprob_all] at hu
            linarith
          have hNoExt_eq : (multipartiteERMeasure n k p).real NoExt =
              (1 - (p : ℝ) ^ (r + 1)) ^ (part (r + 1)).card := by
            have hset : NoExt = ⋂ w ∈ (Finset.univ : Finset (part (r + 1))),
                fail w ⁻¹' {true} := by
              ext G
              simp only [NoExt, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
                Set.mem_singleton_iff, fail, decide_eq_true_eq]
              constructor
              · intro h w _; exact h w.1 w.2
              · intro h w hw; exact h ⟨w, hw⟩ (Finset.mem_univ _)
            rw [hset, measureReal_def, multipartiteERMeasure_eq]
            rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hindep
            rw [hindep Finset.univ fun _ _ ↦ MeasurableSet.of_discrete, ENNReal.toReal_prod]
            have hfac : ∀ w : part (r + 1),
                ((indepEdgeGraphMeasure (multipartiteEdgeProb n k p))
                  (fail w ⁻¹' {true})).toReal = 1 - (p : ℝ) ^ (r + 1) := by
              intro w
              rw [← multipartiteERMeasure_eq, ← measureReal_def]
              exact hprob_fail w
            rw [Finset.prod_congr rfl fun w _ ↦ hfac w, Finset.prod_const, Finset.card_univ,
              Fintype.card_coe]
          have hpow_le : (1 - (p : ℝ) ^ (r + 1)) ^ (part (r + 1)).card ≤ (1 - (p : ℝ) ^ k) ^ m := by
            have hp_pow : (p : ℝ) ^ k ≤ (p : ℝ) ^ (r + 1) :=
              pow_le_pow_of_le_one p.2.1 p.2.2 (by omega)
            have hnn : 0 ≤ 1 - (p : ℝ) ^ (r + 1) := by
              have := pow_le_one₀ p.2.1 p.2.2 (n := r + 1)
              linarith
            have hle1 : 1 - (p : ℝ) ^ (r + 1) ≤ 1 := by linarith [pow_nonneg p.2.1 (r + 1)]
            calc
              (1 - (p : ℝ) ^ (r + 1)) ^ (part (r + 1)).card
                ≤ (1 - (p : ℝ) ^ (r + 1)) ^ m :=
                  pow_le_pow_of_le_one hnn hle1 (hcard_part (r + 1) (by omega))
              _ ≤ (1 - (p : ℝ) ^ k) ^ m := pow_le_pow_left₀ hnn (by linarith) m
          exact (hsum_le_prob.trans (le_of_eq hNoExt_eq)).trans hpow_le
        -- Integrate `hcond` over `ω₁` satisfying `HasLow ω₁`.
        rw [multipartiteERMeasure_eq, indepEdgeGraphMeasure_real_apply,
          indepEdgePiMeasure_real_apply, Finset.sum_filter]
        let equiv : (EdgeIdx n → Bool) ≃
            ({e : EdgeIdx n // e ∈ S} → Bool) × ({e : EdgeIdx n // e ∉ S} → Bool) :=
          { toFun := fun ω ↦ (fun e ↦ ω e.1, fun e ↦ ω e.1)
            invFun := fun q e ↦ if h : e ∈ S then q.1 ⟨e, h⟩ else q.2 ⟨e, h⟩
            left_inv := fun ω ↦ funext fun e ↦ by dsimp only; split_ifs <;> rfl
            right_inv := fun ⟨ω₁, ω₂⟩ ↦ Prod.ext
              (funext fun ⟨e, he⟩ ↦ by simp [he])
              (funext fun ⟨e, he⟩ ↦ by simp [he]) }
        rw [← Equiv.sum_comp equiv.symm, Fintype.sum_prod_type]
        have hterm_le : ∀ ω₁ : {e : EdgeIdx n // e ∈ S} → Bool,
            ∑ ω₂ : {e : EdgeIdx n // e ∉ S} → Bool,
                (if equiv.symm (ω₁, ω₂) ∈ edgeBoolToGraph ⁻¹'
                    {G | HasCliqueUpTo r G ∧ ¬ HasCliqueUpTo (r + 1) G} then
                  edgeWeight (multipartiteEdgeProb n k p) (equiv.symm (ω₁, ω₂)) else 0) ≤
              (∏ e : {e : EdgeIdx n // e ∈ S},
                singleEdgeWeight (multipartiteEdgeProb n k p e.1) (ω₁ e)) *
                (1 - (p : ℝ) ^ k) ^ m := by
          intro ω₁
          have hwt_split : ∀ ω₂ : {e : EdgeIdx n // e ∉ S} → Bool,
              edgeWeight (multipartiteEdgeProb n k p) (equiv.symm (ω₁, ω₂)) =
                (∏ e : {e : EdgeIdx n // e ∈ S},
                  singleEdgeWeight (multipartiteEdgeProb n k p e.1) (ω₁ e)) *
                (∏ e : {e : EdgeIdx n // e ∉ S},
                  singleEdgeWeight (multipartiteEdgeProb n k p e.1) (ω₂ e)) := by
            intro ω₂
            rw [edgeWeight_eq, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)]
            congr 1
            · refine (Finset.prod_bij (fun e _ ↦ e.1) ?_ ?_ ?_ ?_).symm
              · intro e _; simp [e.2]
              · intro _ _ _ _ h; exact Subtype.ext h
              · intro e he; exact ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩
              · intro e _; simp [equiv, e.2]
            · refine (Finset.prod_bij (fun e _ ↦ e.1) ?_ ?_ ?_ ?_).symm
              · intro e _; simp [e.2]
              · intro _ _ _ _ h; exact Subtype.ext h
              · intro e he; exact ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩
              · intro e _; simp [equiv, e.2]
          by_cases hlow : HasLow ω₁
          · have hrew :
                ∑ ω₂ : {e : EdgeIdx n // e ∉ S} → Bool,
                    (if equiv.symm (ω₁, ω₂) ∈ edgeBoolToGraph ⁻¹'
                        {G | HasCliqueUpTo r G ∧ ¬ HasCliqueUpTo (r + 1) G} then
                      edgeWeight (multipartiteEdgeProb n k p) (equiv.symm (ω₁, ω₂)) else 0) =
                  (∏ e : {e : EdgeIdx n // e ∈ S},
                    singleEdgeWeight (multipartiteEdgeProb n k p e.1) (ω₁ e)) *
                  ∑ ω₂ : {e : EdgeIdx n // e ∉ S} → Bool,
                    (if ¬ HasCliqueUpTo (r + 1) (edgeBoolToGraph (equiv.symm (ω₁, ω₂))) then
                      ∏ e : {e : EdgeIdx n // e ∉ S},
                        singleEdgeWeight (multipartiteEdgeProb n k p e.1) (ω₂ e) else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ω₂ _ ↦ ?_
              have hlow' : HasCliqueUpTo r (edgeBoolToGraph (equiv.symm (ω₁, ω₂))) := by
                have hfeq : (fun e : {e : EdgeIdx n // e ∈ S} ↦ equiv.symm (ω₁, ω₂) e.1) = ω₁ :=
                  funext fun ⟨e, he⟩ ↦ by simp [equiv, he]
                rwa [hlow_iff, hfeq]
              simp only [Set.mem_preimage, Set.mem_ofPred_eq, hlow', true_and, hwt_split ω₂]
              split_ifs <;> ring
            rw [hrew]
            exact mul_le_mul_of_nonneg_left (hcond ω₁ hlow)
              (Finset.prod_nonneg fun e _ ↦ singleEdgeWeight_nonneg _ _)
          · have hz :
                ∑ ω₂ : {e : EdgeIdx n // e ∉ S} → Bool,
                    (if equiv.symm (ω₁, ω₂) ∈ edgeBoolToGraph ⁻¹'
                        {G | HasCliqueUpTo r G ∧ ¬ HasCliqueUpTo (r + 1) G} then
                      edgeWeight (multipartiteEdgeProb n k p) (equiv.symm (ω₁, ω₂)) else 0) =
                        0 := by
              refine Finset.sum_eq_zero fun ω₂ _ ↦ ?_
              have hnot : ¬ HasCliqueUpTo r (edgeBoolToGraph (equiv.symm (ω₁, ω₂))) := by
                have hfeq : (fun e : {e : EdgeIdx n // e ∈ S} ↦ equiv.symm (ω₁, ω₂) e.1) = ω₁ :=
                  funext fun ⟨e, he⟩ ↦ by simp [equiv, he]
                rwa [hlow_iff, hfeq]
              simp only [Set.mem_preimage, Set.mem_ofPred_eq, hnot, false_and, ↓reduceIte]
            rw [hz]
            refine mul_nonneg (Finset.prod_nonneg fun e _ ↦ singleEdgeWeight_nonneg _ _) ?_
            exact pow_nonneg (by linarith [pow_le_one₀ p.2.1 p.2.2 (n := k)]) m
        calc
          ∑ ω₁ : {e : EdgeIdx n // e ∈ S} → Bool,
              ∑ ω₂ : {e : EdgeIdx n // e ∉ S} → Bool,
                (if equiv.symm (ω₁, ω₂) ∈ edgeBoolToGraph ⁻¹'
                    {G | HasCliqueUpTo r G ∧ ¬ HasCliqueUpTo (r + 1) G} then
                  edgeWeight (multipartiteEdgeProb n k p) (equiv.symm (ω₁, ω₂)) else 0)
            ≤ ∑ ω₁ : {e : EdgeIdx n // e ∈ S} → Bool,
                (∏ e : {e : EdgeIdx n // e ∈ S},
                  singleEdgeWeight (multipartiteEdgeProb n k p e.1) (ω₁ e)) *
                  (1 - (p : ℝ) ^ k) ^ m := Finset.sum_le_sum fun ω₁ _ ↦ hterm_le ω₁
          _ = (∑ ω₁ : {e : EdgeIdx n // e ∈ S} → Bool,
                ∏ e : {e : EdgeIdx n // e ∈ S},
                  singleEdgeWeight (multipartiteEdgeProb n k p e.1) (ω₁ e)) *
                (1 - (p : ℝ) ^ k) ^ m := (Finset.sum_mul _ _ _).symm
          _ = (1 - (p : ℝ) ^ k) ^ m := by
              rw [sum_prod_singleEdgeWeight_eq_one, one_mul]
      have hsub : {G : SimpleGraph (Fin n) | ¬ HasCliqueUpTo (r + 1) G} ⊆
          {G | ¬ HasCliqueUpTo r G} ∪ {G | HasCliqueUpTo r G ∧ ¬ HasCliqueUpTo (r + 1) G} := by
        intro G hG
        by_cases hrG : HasCliqueUpTo r G
        · exact Or.inr ⟨hrG, hG⟩
        · exact Or.inl hrG
      have hle := (measureReal_mono (μ := multipartiteERMeasure n k p) hsub).trans
        (measureReal_union_le _ _)
      have hih := ih (by omega)
      push_cast
      linarith
  -- `HasCliqueUpTo k G` implies `Nonempty (KSimplex (cliqueComplex G) k)`.
  have hsub_empty :
      {G : SimpleGraph (Fin n) |
          IsEmpty (KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex k)} ⊆
        {G | ¬ HasCliqueUpTo k G} := by
    intro G hemp ⟨f, hmod, hadj⟩
    have hfinj : Function.Injective f := by
      intro i j hEq
      have hm : (f i).val % (k + 1) = (f j).val % (k + 1) := by rw [hEq]
      rw [hmod i, hmod j] at hm
      exact Fin.ext hm
    let σ : Finset (Fin n) := Finset.univ.image f
    have hcard : σ.card = k + 1 := by rw [Finset.card_image_of_injective _ hfinj]; simp
    have hcl : G.IsClique (σ : Set (Fin n)) := by
      intro u hu v hv hne
      simp only [σ, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hu hv
      obtain ⟨i, rfl⟩ := hu
      obtain ⟨j, rfl⟩ := hv
      exact hadj i j (fun h ↦ hne (congrArg f h))
    have hmem : σ ∈ (cliqueComplex G).toPreAbstractSimplicialComplex :=
      (mem_cliqueComplex_toPre_iff G σ).mpr ⟨Finset.card_pos.mp (by omega), hcl⟩
    exact hemp.false ⟨σ, hmem, hcard⟩
  have h1 : 1 - (p : ℝ) ^ k ≤ Real.exp (-((p : ℝ) ^ k)) := by
    linarith [Real.add_one_le_exp (-((p : ℝ) ^ k))]
  have hpow : (1 - (p : ℝ) ^ k) ^ m ≤ Real.exp (-((m : ℝ) * (p : ℝ) ^ k)) := by
    have hnn : 0 ≤ 1 - (p : ℝ) ^ k := by linarith [pow_le_one₀ p.2.1 p.2.2 (n := k)]
    calc
      (1 - (p : ℝ) ^ k) ^ m ≤ (Real.exp (-((p : ℝ) ^ k))) ^ m := pow_le_pow_left₀ hnn h1 m
      _ = Real.exp (-((m : ℝ) * (p : ℝ) ^ k)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  calc
    (multipartiteERMeasure n k p).real
        {G | IsEmpty (KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex k)}
      ≤ (multipartiteERMeasure n k p).real {G | ¬ HasCliqueUpTo k G} := measureReal_mono hsub_empty
    _ ≤ (k : ℝ) * (1 - (p : ℝ) ^ k) ^ m := hind k le_rfl
    _ ≤ (k : ℝ) * Real.exp (-((m : ℝ) * (p : ℝ) ^ k)) :=
        mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg k)

/-- If `k_n = o(n / log n)`, then `(k_n + 1) log n / n → 0`. -/
private lemma tendsto_add_one_mul_log_div {k : ℕ → ℕ}
    (hk_o : (fun n : ℕ ↦ (k n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ))) :
    Tendsto (fun n : ℕ ↦ ((k n : ℝ) + 1) * Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (k n : ℝ) * Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    refine (hk_o.tendsto_div_nhds_zero).congr' (Filter.Eventually.of_forall fun n ↦ ?_)
    rw [div_div_eq_mul_div]
  have h2 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa [Function.comp_def] using h.comp tendsto_natCast_atTop_atTop
  have hadd := h1.add h2
  rw [add_zero] at hadd
  exact hadd.congr fun n ↦ by ring

/-- If `k_n = o(n / log n)`, then `(k_n + 1) / n → 0`. -/
private lemma tendsto_add_one_div_of_isLittleO_div_log {k : ℕ → ℕ}
    (hk_o : (fun n : ℕ ↦ (k n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ))) :
    Tendsto (fun n : ℕ ↦ ((k n : ℝ) + 1) / (n : ℝ)) atTop (nhds 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_add_one_mul_log_div hk_o)
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le (Nat.cast_pos.mpr (by omega))]
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [Real.exp_one_lt_d9]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hmul : ((k n : ℝ) + 1) * 1 ≤ ((k n : ℝ) + 1) * Real.log (n : ℝ) :=
    mul_le_mul_of_nonneg_left hlog1 (by positivity)
  rw [mul_one] at hmul
  exact div_le_div_of_nonneg_right hmul (Nat.cast_nonneg n)

/-- General `(1 - δ)` version of Lemma 11 (`main.tex:523-555`):
if `k_n \in o(n / \log n)`, `0 < k_n` eventually, `p_n^{k_n} \in \Omega(1)`, and `0 < \delta`, then
`G_{n, k_n, p_n}` almost always is `(k_n + 1)`-partite, has clique-complex dimension `k_n`
(in particular `S_{k_n} \ne \emptyset`), and has
`minSimplexDeg ≥ (1 - δ) (n - k_n - 1) p_n^{k_n}`. -/
theorem multipartiteER_almostAlways_minDeg_ge_of_delta
    (k : ℕ → ℕ) (p : ℕ → Set.Icc (0 : ℝ) 1)
    (hk_pos : ∀ᶠ n in atTop, 0 < k n)
    (hk_o : (fun n : ℕ ↦ (k n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ)))
    (hp_lb : ∃ c > (0 : ℝ), ∀ᶠ n in atTop, c ≤ (p n : ℝ) ^ (k n))
    {δ : ℝ} (hδ0 : 0 < δ) :
    Tendsto (fun n ↦ (multipartiteERMeasure n (k n) (p n)).real
      {G : SimpleGraph (Fin n) |
        IsKPartiteGraph n (k n) G ∧
        HasComplexDim (cliqueComplex G).toPreAbstractSimplicialComplex (k n) ∧
        (1 - δ) * (((n - k n - 1 : ℕ) : ℝ) * (p n : ℝ) ^ (k n)) ≤
          (minSimplexDeg (cliqueComplex G).toPreAbstractSimplicialComplex (k n) : ℝ)})
      atTop (nhds 1) := by
  obtain ⟨c, hc, hp_ev⟩ := hp_lb
  -- Show `(k n + 1) * log n / n → 0` and `(k n + 1) / n → 0`.
  have hklog_tendsto := tendsto_add_one_mul_log_div hk_o
  have hkn_tendsto := tendsto_add_one_div_of_isLittleO_div_log hk_o
  -- Define bad probability upper bound `err n → 0`.
  let err (n : ℕ) : ℝ :=
    (n : ℝ) ^ (k n + 1) *
        Real.exp (-(δ ^ 2 * (((n - k n - 1 : ℕ) : ℝ) * (p n : ℝ) ^ (k n)) / 2)) +
      (k n : ℝ) * Real.exp (-(((n / (k n + 1) : ℕ) : ℝ) * (p n : ℝ) ^ (k n)))
  have herr_tendsto : Tendsto err atTop (nhds 0) := by
    -- Term 1: `≤ exp((k n + 1) log n - (δ^2 c / 4) n) ≤ exp(- (δ^2 c / 8) n) → 0`.
    have hterm1 : Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ (k n + 1) *
          Real.exp (-(δ ^ 2 * (((n - k n - 1 : ℕ) : ℝ) * (p n : ℝ) ^ (k n)) / 2)))
        atTop (nhds 0) := by
      have hexp0 : Tendsto (fun n : ℕ ↦ Real.exp (-(δ ^ 2 * c / 8) * (n : ℝ))) atTop (nhds 0) := by
        have hlin : Tendsto (fun n : ℕ ↦ -(δ ^ 2 * c / 8) * (n : ℝ)) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos (by positivity))
            tendsto_natCast_atTop_atTop
        exact Real.tendsto_exp_atBot.comp hlin
      refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ by positivity) ?_ hexp0
      filter_upwards [eventually_ge_atTop 3, hp_ev,
        hkn_tendsto.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
        hklog_tendsto.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < δ ^ 2 * c / 8))]
        with n hn hpn hkn_half hklog_small
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpow_le : (n : ℝ) ^ (k n + 1) ≤
          Real.exp (((k n : ℝ) + 1) * Real.log (n : ℝ)) := by
        calc
          (n : ℝ) ^ (k n + 1)
            = (Real.exp (Real.log (n : ℝ))) ^ (k n + 1) := by rw [Real.exp_log hn_pos]
          _ = Real.exp (((k n : ℝ) + 1) * Real.log (n : ℝ)) := by
              rw [← Real.exp_nat_mul]; push_cast; rfl
          _ ≤ Real.exp (((k n : ℝ) + 1) * Real.log (n : ℝ)) := le_rfl
      have hkn_nat : k n + 1 ≤ n := by
        have h1 : ((k n : ℝ) + 1) ≤ (1 / 2 : ℝ) * (n : ℝ) := by
          rwa [div_le_iff₀ hn_pos] at hkn_half
        have h2 : ((k n + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
        exact_mod_cast h2
      have hsub_ge : (n : ℝ) / 2 ≤ ((n - k n - 1 : ℕ) : ℝ) := by
        have hcast : ((n - k n - 1 : ℕ) : ℝ) = (n : ℝ) - ((k n : ℝ) + 1) := by
          have : n - k n - 1 = n - (k n + 1) := by omega
          rw [this, Nat.cast_sub hkn_nat]; push_cast; ring
        have h1 : ((k n : ℝ) + 1) ≤ (1 / 2 : ℝ) * (n : ℝ) := by
          rwa [div_le_iff₀ hn_pos] at hkn_half
        linarith
      have hd_ge : (c / 2) * (n : ℝ) ≤ ((n - k n - 1 : ℕ) : ℝ) * (p n : ℝ) ^ (k n) := by
        calc
          (c / 2) * (n : ℝ) = ((n : ℝ) / 2) * c := by ring
          _ ≤ ((n - k n - 1 : ℕ) : ℝ) * (p n : ℝ) ^ (k n) :=
              mul_le_mul hsub_ge hpn hc.le (by positivity)
      have hklog_n : ((k n : ℝ) + 1) * Real.log (n : ℝ) ≤ (δ ^ 2 * c / 8) * (n : ℝ) := by
        rwa [div_le_iff₀ hn_pos] at hklog_small
      calc
        (n : ℝ) ^ (k n + 1) *
            Real.exp (-(δ ^ 2 * (((n - k n - 1 : ℕ) : ℝ) * (p n : ℝ) ^ (k n)) / 2))
          ≤ Real.exp (((k n : ℝ) + 1) * Real.log (n : ℝ)) *
              Real.exp (-(δ ^ 2 * (((n - k n - 1 : ℕ) : ℝ) * (p n : ℝ) ^ (k n)) / 2)) :=
            mul_le_mul_of_nonneg_right hpow_le (Real.exp_nonneg _)
        _ = Real.exp (((k n : ℝ) + 1) * Real.log (n : ℝ) -
              δ ^ 2 * (((n - k n - 1 : ℕ) : ℝ) * (p n : ℝ) ^ (k n)) / 2) := by
            rw [← Real.exp_add, sub_eq_add_neg]
        _ ≤ Real.exp (-(δ ^ 2 * c / 8) * (n : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have hδ2 : 0 ≤ δ ^ 2 := sq_nonneg δ
            nlinarith
    -- Term 2: `k n * exp(-\lfloor n / (k n + 1) \rfloor * p^{k n}) ≤ n * n^{-2} = 1/n → 0`.
    have hterm2 : Tendsto (fun n ↦
        (k n : ℝ) * Real.exp (-(((n / (k n + 1) : ℕ) : ℝ) * (p n : ℝ) ^ (k n))))
        atTop (nhds 0) := by
      refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ by positivity) ?_
        tendsto_one_div_atTop_nhds_zero_nat
      filter_upwards [eventually_ge_atTop 3, hp_ev,
        hkn_tendsto.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
        hklog_tendsto.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < c / 4))]
        with n hn hpn hkn_half hklog_small
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk_le_n : (k n : ℝ) ≤ (n : ℝ) := by
        have h1 : ((k n : ℝ) + 1) ≤ (1 / 2 : ℝ) * (n : ℝ) := by
          rwa [div_le_iff₀ hn_pos] at hkn_half
        linarith
      have hdiv_ge : (n : ℝ) / (2 * ((k n : ℝ) + 1)) ≤ ((n / (k n + 1) : ℕ) : ℝ) := by
        have hlt_nat : n < (n / (k n + 1) + 1) * (k n + 1) := by
          have hdm := Nat.div_add_mod n (k n + 1)
          have hmod : n % (k n + 1) < k n + 1 := Nat.mod_lt n (Nat.succ_pos (k n))
          have hmul : (n / (k n + 1) + 1) * (k n + 1) =
            (k n + 1) * (n / (k n + 1)) + (k n + 1) := by
            ring
          omega
        have hlt_real : (n : ℝ) < (((n / (k n + 1) : ℕ) : ℝ) + 1) * ((k n : ℝ) + 1) := by
          exact_mod_cast hlt_nat
        have hkn1 : ((k n : ℝ) + 1) ≤ (n : ℝ) / 2 := by
          have h1 : ((k n : ℝ) + 1) ≤ (1 / 2 : ℝ) * (n : ℝ) := by
            rwa [div_le_iff₀ hn_pos] at hkn_half
          linarith
        have hdiv1 : (n : ℝ) / ((k n : ℝ) + 1) - 1 ≤ ((n / (k n + 1) : ℕ) : ℝ) := by
          have h1 : (n : ℝ) / ((k n : ℝ) + 1) < ((n / (k n + 1) : ℕ) : ℝ) + 1 :=
            (div_lt_iff₀ (by positivity : (0 : ℝ) < (k n : ℝ) + 1)).mpr hlt_real
          linarith
        have hge2 : (2 : ℝ) ≤ (n : ℝ) / ((k n : ℝ) + 1) := by
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < (k n : ℝ) + 1)]
          linarith
        have hhalf : (n : ℝ) / (2 * ((k n : ℝ) + 1)) = ((n : ℝ) / ((k n : ℝ) + 1)) / 2 := by
          field_simp
        linarith
      have hmp_ge : 2 * Real.log (n : ℝ) ≤ ((n / (k n + 1) : ℕ) : ℝ) * (p n : ℝ) ^ (k n) := by
        have h1 : ((k n : ℝ) + 1) * Real.log (n : ℝ) ≤ (c / 4) * (n : ℝ) := by
          rwa [div_le_iff₀ hn_pos] at hklog_small
        have h2 : 2 * Real.log (n : ℝ) ≤ ((n : ℝ) / (2 * ((k n : ℝ) + 1))) * c := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((k n : ℝ) + 1))]
          linarith
        have h3 : ((n : ℝ) / (2 * ((k n : ℝ) + 1))) * c ≤
            ((n / (k n + 1) : ℕ) : ℝ) * (p n : ℝ) ^ (k n) :=
          mul_le_mul hdiv_ge hpn hc.le (Nat.cast_nonneg _)
        exact h2.trans h3
      have hexp_le : Real.exp (-(((n / (k n + 1) : ℕ) : ℝ) * (p n : ℝ) ^ (k n))) ≤
          ((n : ℝ) ^ 2)⁻¹ := by
        calc
          Real.exp (-(((n / (k n + 1) : ℕ) : ℝ) * (p n : ℝ) ^ (k n)))
            ≤ Real.exp (-(2 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (by linarith)
          _ = (Real.exp (2 * Real.log (n : ℝ)))⁻¹ := Real.exp_neg _
          _ = ((Real.exp (Real.log (n : ℝ))) ^ 2)⁻¹ := by
              rw [show (2 : ℝ) * Real.log (n : ℝ) = ((2 : ℕ) : ℝ) * Real.log (n : ℝ) by
                push_cast; rfl, Real.exp_nat_mul]
          _ = ((n : ℝ) ^ 2)⁻¹ := by rw [Real.exp_log hn_pos]
      calc
        (k n : ℝ) * Real.exp (-(((n / (k n + 1) : ℕ) : ℝ) * (p n : ℝ) ^ (k n)))
          ≤ (n : ℝ) * ((n : ℝ) ^ 2)⁻¹ :=
            mul_le_mul hk_le_n hexp_le (Real.exp_nonneg _) hn_pos.le
        _ = 1 / (n : ℝ) := by field_simp [hn_pos.ne']
    simpa [err] using hterm1.add hterm2
  -- Squeeze good-event probability between `1 - err n` and `1`.
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub herr_tendsto)
    tendsto_const_nhds ?_ (Filter.Eventually.of_forall fun n ↦ by
      calc
        (multipartiteERMeasure n (k n) (p n)).real _ ≤
            (multipartiteERMeasure n (k n) (p n)).real Set.univ :=
          measureReal_mono (Set.subset_univ _)
        _ = 1 := probReal_univ)
  filter_upwards [eventually_ge_atTop 3, hk_pos,
    hkn_tendsto.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with n hn hk_n hkn_half
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkn_nat : k n + 1 ≤ n := by
    have h1 : ((k n : ℝ) + 1) ≤ (1 / 2 : ℝ) * (n : ℝ) := by rwa [div_le_iff₀ hn_pos] at hkn_half
    have h2 : ((k n + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
    exact_mod_cast h2
  let Good : Set (SimpleGraph (Fin n)) :=
    {G | IsKPartiteGraph n (k n) G ∧
      HasComplexDim (cliqueComplex G).toPreAbstractSimplicialComplex (k n) ∧
      (1 - δ) * (((n - k n - 1 : ℕ) : ℝ) * (p n : ℝ) ^ (k n)) ≤
        (minSimplexDeg (cliqueComplex G).toPreAbstractSimplicialComplex (k n) : ℝ)}
  let Bad1 : Set (SimpleGraph (Fin n)) := {G | ¬ IsKPartiteGraph n (k n) G}
  let Bad2 : Set (SimpleGraph (Fin n)) :=
    {G | IsEmpty (KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex (k n))}
  let Bad3 : Set (SimpleGraph (Fin n)) :=
    {G | ∃ σ : KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex (k n),
      (simplexDeg (cliqueComplex G).toPreAbstractSimplicialComplex (k n) σ : ℝ) ≤
        (1 - δ) * (((n - k n - 1 : ℕ) : ℝ) * (p n : ℝ) ^ (k n))}
  have hcover : Set.univ ⊆ Good ∪ (Bad1 ∪ (Bad2 ∪ Bad3)) := by
    intro G _
    by_cases h1 : IsKPartiteGraph n (k n) G
    · by_cases h2 : Nonempty (KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex (k n))
      · by_cases h3 : ∃ σ : KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex (k n),
            (simplexDeg (cliqueComplex G).toPreAbstractSimplicialComplex (k n) σ : ℝ) ≤
              (1 - δ) * (((n - k n - 1 : ℕ) : ℝ) * (p n : ℝ) ^ (k n))
        · exact Or.inr (Or.inr (Or.inr h3))
        · left
          refine ⟨h1, h1.hasComplexDim h2, ?_⟩
          push Not at h3
          have hall : ∀ σ : KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex (k n),
              Nat.ceil ((1 - δ) * (((n - k n - 1 : ℕ) : ℝ) * (p n : ℝ) ^ (k n))) ≤
                simplexDeg (cliqueComplex G).toPreAbstractSimplicialComplex (k n) σ :=
            fun σ ↦ Nat.ceil_le.mpr (h3 σ).le
          have hle_nat := le_minSimplexDeg_of_forall
            (cliqueComplex G).toPreAbstractSimplicialComplex (k := k n) hall
          exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hle_nat)
      · exact Or.inr (Or.inr (Or.inl (not_nonempty_iff.mp h2)))
    · exact Or.inr (Or.inl h1)
  have hbad1 : (multipartiteERMeasure n (k n) (p n)).real Bad1 = 0 := by
    have hkp := multipartiteER_prob_isKPartiteGraph n (k n) (p n)
    have hdisj : Disjoint {G : SimpleGraph (Fin n) | IsKPartiteGraph n (k n) G} Bad1 :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1
    have hunion : {G : SimpleGraph (Fin n) | IsKPartiteGraph n (k n) G} ∪ Bad1 = Set.univ := by
      ext G; simp [Bad1, em]
    have hu := measureReal_union (μ := multipartiteERMeasure n (k n) (p n)) hdisj
      (measurableSet_simpleGraph_fin _)
    rw [hunion, probReal_univ, hkp] at hu
    linarith
  have hbad2 := multipartiteER_prob_empty_kSimplices_le hkn_nat (p n)
  have hbad3 := multipartiteER_prob_exists_low_deg_le_general (n := n) (k := k n) (p n) hδ0.le
  have hunion_le : (1 : ℝ) ≤ (multipartiteERMeasure n (k n) (p n)).real Good +
      ((multipartiteERMeasure n (k n) (p n)).real Bad1 +
        ((multipartiteERMeasure n (k n) (p n)).real Bad2 +
          (multipartiteERMeasure n (k n) (p n)).real Bad3)) := by
    calc
      (1 : ℝ) = (multipartiteERMeasure n (k n) (p n)).real Set.univ := probReal_univ.symm
      _ ≤ (multipartiteERMeasure n (k n) (p n)).real (Good ∪ (Bad1 ∪ (Bad2 ∪ Bad3))) :=
          measureReal_mono hcover
      _ ≤ (multipartiteERMeasure n (k n) (p n)).real Good +
            (multipartiteERMeasure n (k n) (p n)).real (Bad1 ∪ (Bad2 ∪ Bad3)) :=
          measureReal_union_le _ _
      _ ≤ (multipartiteERMeasure n (k n) (p n)).real Good +
            ((multipartiteERMeasure n (k n) (p n)).real Bad1 +
              (multipartiteERMeasure n (k n) (p n)).real (Bad2 ∪ Bad3)) := by
          linarith [measureReal_union_le (μ :=
            multipartiteERMeasure n (k n) (p n)) Bad1 (Bad2 ∪ Bad3)]
      _ ≤ (multipartiteERMeasure n (k n) (p n)).real Good +
            ((multipartiteERMeasure n (k n) (p n)).real Bad1 +
              ((multipartiteERMeasure n (k n) (p n)).real Bad2 +
                (multipartiteERMeasure n (k n) (p n)).real Bad3)) := by
          linarith [measureReal_union_le (μ := multipartiteERMeasure n (k n) (p n)) Bad2 Bad3]
  dsimp only [err]
  linarith

/-- Lemma 11 (`main.tex:523-555`):
let `d = (n - k - 1) p^k`. If `k \in o(n / \log n)`, `0 < k`, and `p^k \in \Omega(1)`, then
`G_{n,k,p}` almost always has a nonempty `k`-simplex graph of dimension `k` with minimum degree at
least `d / 2`. -/
theorem multipartiteER_almostAlways_minDeg_ge
    (k : ℕ → ℕ) (p : ℕ → Set.Icc (0 : ℝ) 1)
    (hk_pos : ∀ᶠ n in atTop, 0 < k n)
    (hk_o : (fun n : ℕ ↦ (k n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ)))
    (hp_lb : ∃ c > (0 : ℝ), ∀ᶠ n in atTop, c ≤ (p n : ℝ) ^ (k n)) :
    Tendsto (fun n ↦ (multipartiteERMeasure n (k n) (p n)).real
      {G : SimpleGraph (Fin n) |
        IsKPartiteGraph n (k n) G ∧
        HasComplexDim (cliqueComplex G).toPreAbstractSimplicialComplex (k n) ∧
        (((n - k n - 1 : ℕ) : ℝ) * (p n : ℝ) ^ (k n)) / 2 ≤
          (minSimplexDeg (cliqueComplex G).toPreAbstractSimplicialComplex (k n) : ℝ)})
      atTop (nhds 1) := by
  have h := multipartiteER_almostAlways_minDeg_ge_of_delta k p hk_pos hk_o hp_lb
    (δ := 1 / 2) (by norm_num)
  refine h.congr fun n ↦ ?_
  congr 2
  ext G
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by linarith⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by linarith⟩⟩

/-- Cast identity `(n - k - 1) / n = 1 - (k + 1) / n` when `(k + 1) / n ≤ 1` and `0 < n`. -/
private lemma sub_sub_one_div_eq {n k : ℕ} (hn_pos : (0 : ℝ) < (n : ℝ))
    (hkn : ((k : ℝ) + 1) / (n : ℝ) ≤ 1) :
    ((n - k - 1 : ℕ) : ℝ) / (n : ℝ) = 1 - ((k : ℝ) + 1) / (n : ℝ) := by
  have hkn_nat : k + 1 ≤ n := by
    have h1 : ((k : ℝ) + 1) ≤ (n : ℝ) := by simpa using (div_le_iff₀ hn_pos).mp hkn
    have h2 : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
    exact_mod_cast h2
  have hcast : ((n - k - 1 : ℕ) : ℝ) = (n : ℝ) - ((k : ℝ) + 1) := by
    have : n - k - 1 = n - (k + 1) := by omega
    rw [this, Nat.cast_sub hkn_nat]; push_cast; ring
  rw [hcast, sub_div, div_self hn_pos.ne']

/-- Lower bound `\mathrm{Var}[f_k] \ge \mathbb{E}[f_k^2] - 1` for `k > 0`, since
`\mathbb{E}[f_k] \in [0, 1]`. -/
private lemma variance_pathEstimator_ge_secondMoment_sub_one {n k ℓ : ℕ}
    (Γ : PreAbstractSimplicialComplex (Fin n)) [Nonempty (KSimplex Γ k)] (hk : 0 < k) :
    (∫ ω, (pathEstimator Γ k ℓ ω) ^ 2 ∂(pathMeasure Γ k ℓ)) - 1 ≤
      variance (pathEstimator Γ k ℓ) (pathMeasure Γ k ℓ) := by
  have hvar_eq : variance (pathEstimator Γ k ℓ) (pathMeasure Γ k ℓ) =
      (∫ ω, (pathEstimator Γ k ℓ ω) ^ 2 ∂(pathMeasure Γ k ℓ)) -
        (∫ ω, pathEstimator Γ k ℓ ω ∂(pathMeasure Γ k ℓ)) ^ 2 :=
    variance_eq_sub MemLp.of_discrete
  have hmean_sq : (∫ ω, pathEstimator Γ k ℓ ω ∂(pathMeasure Γ k ℓ)) ^ 2 ≤ 1 := by
    have hm := expectation_pathEstimator_mem_Icc Γ hk (ℓ := ℓ)
    nlinarith [hm.1, hm.2]
  linarith

/-! ### Theorem 12 (`main.tex:561-587`): Exponential Variance Growth -/

/-- Theorem 12 (`main.tex:561-587`), fixed-`\ell` formulation:
if `k_n \in o(n / \log n)`, `0 < k_n`, and `p_n^{k_n} \ge c > 0` eventually, then for every fixed
path length `\ell \ge 1` there exists a positive constant `C > 0` (independent of `n`) such that
`G_{n, k_n, p_n}` almost always has a `k_n`-dimensional clique complex with
`\mathrm{Var}[f_{k_n}] \ge C (1 + p_n^{k_n})^\ell`. -/
theorem multipartiteER_almostAlways_variance_exponential_fixed_ell
    (k : ℕ → ℕ) (p : ℕ → Set.Icc (0 : ℝ) 1)
    (hk_pos : ∀ᶠ n in atTop, 0 < k n)
    (hk_o : (fun n : ℕ ↦ (k n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ)))
    (hp_lb : ∃ c > (0 : ℝ), ∀ᶠ n in atTop, c ≤ (p n : ℝ) ^ (k n))
    {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ∃ C > (0 : ℝ),
      Tendsto (fun n ↦ (multipartiteERMeasure n (k n) (p n)).real
        {G : SimpleGraph (Fin n) |
          ∃ hdim : HasComplexDim (cliqueComplex G).toPreAbstractSimplicialComplex (k n),
            have : Nonempty (KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex (k n)) :=
              hdim.nonempty
            C * (1 + (p n : ℝ) ^ (k n)) ^ ℓ ≤
              variance (pathEstimator (cliqueComplex G).toPreAbstractSimplicialComplex (k n) ℓ)
                (pathMeasure (cliqueComplex G).toPreAbstractSimplicialComplex (k n) ℓ)})
        atTop (nhds 1) := by
  obtain ⟨c, hc, hp_ev⟩ := hp_lb
  have h1c_gt : (1 : ℝ) < (1 + c / 4) ^ ℓ := one_lt_pow₀ (by linarith) hℓ.ne'
  let α : ℝ := ((1 + c / 4) ^ ℓ - 1) / (2 * (1 + c / 4) ^ ℓ)
  have hα_pos : 0 < α := div_pos (by linarith) (by positivity)
  let θ : ℝ := (1 + (1 + c / 4) ^ ℓ) / (2 * (1 + c / 4) ^ ℓ)
  have hθ_lt : θ < 1 := by
    rw [div_lt_one (by positivity : (0 : ℝ) < 2 * (1 + c / 4) ^ ℓ)]
    linarith
  refine ⟨α * (1 / 2 : ℝ) ^ ℓ, mul_pos hα_pos (by positivity), ?_⟩
  have hlem11 := multipartiteER_almostAlways_minDeg_ge k p hk_pos hk_o ⟨c, hc, hp_ev⟩
  have hkn_tendsto := tendsto_add_one_div_of_isLittleO_div_log hk_o
  have hratio : Tendsto (fun n : ℕ ↦ (1 - ((k n : ℝ) + 1) / (n : ℝ)) ^ ℓ) atTop (nhds 1) := by
    have hsub : Tendsto (fun n : ℕ ↦ 1 - ((k n : ℝ) + 1) / (n : ℝ)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hkn_tendsto
    simpa using hsub.pow ℓ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlem11 tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun n ↦ by
      calc
        (multipartiteERMeasure n (k n) (p n)).real _ ≤
            (multipartiteERMeasure n (k n) (p n)).real Set.univ :=
          measureReal_mono (Set.subset_univ _)
        _ = 1 := probReal_univ)
  filter_upwards [eventually_ge_atTop 3, hk_pos, hp_ev,
    hkn_tendsto.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < min (1 / 2) (c / 6))),
    hratio.eventually (Ici_mem_nhds hθ_lt)]
    with n hn hk_n hpn hkn_small hθ_le
  refine measureReal_mono fun G ⟨_, hdim, hdeg⟩ ↦ ?_
  let Γ := (cliqueComplex G).toPreAbstractSimplicialComplex
  have : Nonempty (KSimplex Γ (k n)) := hdim.nonempty
  refine ⟨hdim, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_nn : 0 ≤ (p n : ℝ) ^ (k n) := pow_nonneg (p n).2.1 _
  have hkn_half : ((k n : ℝ) + 1) / (n : ℝ) ≤ 1 / 2 := hkn_small.trans (min_le_left _ _)
  have hkn_c : ((k n : ℝ) + 1) / (n : ℝ) ≤ c / 6 := hkn_small.trans (min_le_right _ _)
  have hsub_eq : ((n - k n - 1 : ℕ) : ℝ) / (n : ℝ) = 1 - ((k n : ℝ) + 1) / (n : ℝ) :=
    sub_sub_one_div_eq hn_pos (by linarith)
  have hbase_ge : 1 + (p n : ℝ) ^ (k n) / 4 ≤
      1 + ((minSimplexDeg Γ (k n) : ℝ) - (k n : ℝ) - 1) / (n : ℝ) := by
    have hp_le1 : (p n : ℝ) ^ (k n) ≤ 1 := pow_le_one₀ (p n).2.1 (p n).2.2
    have hdeg_div : ((n - k n - 1 : ℕ) : ℝ) / (n : ℝ) * ((p n : ℝ) ^ (k n) / 2) ≤
        (minSimplexDeg Γ (k n) : ℝ) / (n : ℝ) := by
      have h1 := div_le_div_of_nonneg_right hdeg hn_pos.le
      calc
        ((n - k n - 1 : ℕ) : ℝ) / (n : ℝ) * ((p n : ℝ) ^ (k n) / 2)
          = (((n - k n - 1 : ℕ) : ℝ) * (p n : ℝ) ^ (k n) / 2) / (n : ℝ) := by ring
        _ ≤ (minSimplexDeg Γ (k n) : ℝ) / (n : ℝ) := h1
    rw [hsub_eq] at hdeg_div
    have hrew : ((minSimplexDeg Γ (k n) : ℝ) - (k n : ℝ) - 1) / (n : ℝ) =
        (minSimplexDeg Γ (k n) : ℝ) / (n : ℝ) - ((k n : ℝ) + 1) / (n : ℝ) := by
      field_simp [hn_pos.ne']; ring
    rw [hrew]
    have h1 : (1 - ((k n : ℝ) + 1) / (n : ℝ)) * ((p n : ℝ) ^ (k n) / 2) =
        (p n : ℝ) ^ (k n) / 2 - (((k n : ℝ) + 1) / (n : ℝ)) * ((p n : ℝ) ^ (k n) / 2) := by ring
    have h2 : (((k n : ℝ) + 1) / (n : ℝ)) * ((p n : ℝ) ^ (k n) / 2) ≤ (c / 6) * (1 / 2) :=
      mul_le_mul hkn_c (by linarith) (by linarith) (by positivity)
    linarith
  have h2nd_ge : θ * (1 + (p n : ℝ) ^ (k n) / 4) ^ ℓ ≤
      ∫ ω, (pathEstimator Γ (k n) ℓ ω) ^ 2 ∂(pathMeasure Γ (k n) ℓ) := by
    have hlo := (secondMoment_bounds_of_dim_eq Γ hk_n hdim (ℓ := ℓ)).1
    have hbase_nn : 0 ≤ 1 + (p n : ℝ) ^ (k n) / 4 := by linarith
    have h1_nn : 0 ≤ 1 - ((k n : ℝ) + 1) / (n : ℝ) := by linarith
    calc
      θ * (1 + (p n : ℝ) ^ (k n) / 4) ^ ℓ
        ≤ (1 - ((k n : ℝ) + 1) / (n : ℝ)) ^ ℓ * (1 + (p n : ℝ) ^ (k n) / 4) ^ ℓ :=
          mul_le_mul_of_nonneg_right hθ_le (pow_nonneg hbase_nn ℓ)
      _ ≤ (1 - ((k n : ℝ) + 1) / (n : ℝ)) ^ ℓ *
            (1 + ((minSimplexDeg Γ (k n) : ℝ) - (k n : ℝ) - 1) / (n : ℝ)) ^ ℓ :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase_nn hbase_ge ℓ) (pow_nonneg h1_nn ℓ)
      _ ≤ ∫ ω, (pathEstimator Γ (k n) ℓ ω) ^ 2 ∂(pathMeasure Γ (k n) ℓ) := hlo
  have hvar_ge := variance_pathEstimator_ge_secondMoment_sub_one Γ hk_n (ℓ := ℓ)
  have hpow_c : (1 + c / 4) ^ ℓ ≤ (1 + (p n : ℝ) ^ (k n) / 4) ^ ℓ :=
    pow_le_pow_left₀ (by linarith) (by linarith) ℓ
  have h1_le : (1 : ℝ) ≤ (1 + (p n : ℝ) ^ (k n) / 4) ^ ℓ / (1 + c / 4) ^ ℓ := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have halg : θ * (1 + (p n : ℝ) ^ (k n) / 4) ^ ℓ -
      (1 + (p n : ℝ) ^ (k n) / 4) ^ ℓ / (1 + c / 4) ^ ℓ =
      α * (1 + (p n : ℝ) ^ (k n) / 4) ^ ℓ := by
    dsimp only [θ, α]
    have hpos : (1 + c / 4) ^ ℓ ≠ 0 := by positivity
    field_simp [hpos]
    ring
  have hhalf_base : (1 / 2 : ℝ) * (1 + (p n : ℝ) ^ (k n)) ≤ 1 + (p n : ℝ) ^ (k n) / 4 := by
    have hp_le1 : (p n : ℝ) ^ (k n) ≤ 1 := pow_le_one₀ (p n).2.1 (p n).2.2
    linarith
  have hhalf_pow : (1 / 2 : ℝ) ^ ℓ * (1 + (p n : ℝ) ^ (k n)) ^ ℓ ≤
      (1 + (p n : ℝ) ^ (k n) / 4) ^ ℓ := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) hhalf_base ℓ
  have hmul_α := mul_le_mul_of_nonneg_left hhalf_pow hα_pos.le
  linarith

/-- Theorem 12 (`main.tex:561-587`), growing-`\ell` formulation:
under the same hypotheses `k_n \in o(n / \log n)`, `0 < k_n`, and `p_n^{k_n} \in \Omega(1)`,
`G_{n, k_n, p_n}` almost always is `(k_n + 1)`-partite with `k_n`-dimensional clique complex AND
has variance growing at least as `(1 + p_n^{k_n})^\ell` as `\ell \to \infty` (in fact
`(1 + p_n^{k_n})^\ell \le \mathrm{Var}[f_{k_n}]` for all sufficiently large `\ell`, proved via
`secondMoment_ge_spectral_lower_bound`). -/
theorem multipartiteER_almostAlways_variance_exponential_as_ell
    (k : ℕ → ℕ) (p : ℕ → Set.Icc (0 : ℝ) 1)
    (hk_pos : ∀ᶠ n in atTop, 0 < k n)
    (hk_o : (fun n : ℕ ↦ (k n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ)))
    (hp_lb : ∃ c > (0 : ℝ), ∀ᶠ n in atTop, c ≤ (p n : ℝ) ^ (k n)) :
    Tendsto (fun n ↦ (multipartiteERMeasure n (k n) (p n)).real
      {G : SimpleGraph (Fin n) |
        IsKPartiteGraph n (k n) G ∧
        ∃ hdim : HasComplexDim (cliqueComplex G).toPreAbstractSimplicialComplex (k n),
          have : Nonempty (KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex (k n)) :=
            hdim.nonempty
          ∀ᶠ ℓ in atTop,
            (1 + (p n : ℝ) ^ (k n)) ^ ℓ ≤
              variance (pathEstimator (cliqueComplex G).toPreAbstractSimplicialComplex (k n) ℓ)
                (pathMeasure (cliqueComplex G).toPreAbstractSimplicialComplex (k n) ℓ)})
      atTop (nhds 1) := by
  obtain ⟨c, hc, hp_ev⟩ := hp_lb
  have hlem11 := multipartiteER_almostAlways_minDeg_ge k p hk_pos hk_o ⟨c, hc, hp_ev⟩
  have hkn_tendsto := tendsto_add_one_div_of_isLittleO_div_log hk_o
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlem11 tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun n ↦ by
      calc
        (multipartiteERMeasure n (k n) (p n)).real _ ≤
            (multipartiteERMeasure n (k n) (p n)).real Set.univ :=
          measureReal_mono (Set.subset_univ _)
        _ = 1 := probReal_univ)
  filter_upwards [eventually_ge_atTop 3, hk_pos, hp_ev,
    hkn_tendsto.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < min (1 / 2) (c ^ 2 / 32)))]
    with n hn hk_n hpn hkn_small
  refine measureReal_mono fun G ⟨hkp, hdim, hdeg⟩ ↦ ?_
  let Γ := (cliqueComplex G).toPreAbstractSimplicialComplex
  have : Nonempty (KSimplex Γ (k n)) := hdim.nonempty
  refine ⟨hkp, hdim, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_nn : 0 ≤ (p n : ℝ) ^ (k n) := pow_nonneg (p n).2.1 _
  have hkn_half : ((k n : ℝ) + 1) / (n : ℝ) ≤ 1 / 2 := hkn_small.trans (min_le_left _ _)
  have hkn_c2 : ((k n : ℝ) + 1) / (n : ℝ) ≤ c ^ 2 / 32 := hkn_small.trans (min_le_right _ _)
  have hsub_eq : ((n - k n - 1 : ℕ) : ℝ) / (n : ℝ) = 1 - ((k n : ℝ) + 1) / (n : ℝ) :=
    sub_sub_one_div_eq hn_pos (by linarith)
  set m₁ : ℝ := 1 + (p n : ℝ) ^ (k n) / 2 - 2 * (((k n : ℝ) + 1) / (n : ℝ))
  have hm₁_pos : 0 < m₁ := by
    have hp_le1 : (p n : ℝ) ^ (k n) ≤ 1 := pow_le_one₀ (p n).2.1 (p n).2.2
    have hc_le1 : c ≤ 1 := hpn.trans hp_le1
    have h1 : 2 * (((k n : ℝ) + 1) / (n : ℝ)) ≤ c ^ 2 / 16 := by linarith
    dsimp only [m₁]
    nlinarith
  have hm₁_le : ∀ σ : KSimplex Γ (k n), m₁ ≤ colOneNormH Γ (k n) σ := by
    intro σ
    rw [colOneNormH_eq Γ hk_n σ, hdim.upDegree_eq_zero σ, Nat.cast_zero, sub_zero]
    have hdeg_σ : ((n - k n - 1 : ℕ) : ℝ) * (p n : ℝ) ^ (k n) / 2 ≤ (simplexDeg Γ (k n) σ : ℝ) :=
      hdeg.trans (Nat.cast_le.mpr (minSimplexDeg_le_simplexDeg Γ σ))
    have hdeg_div : ((n - k n - 1 : ℕ) : ℝ) / (n : ℝ) * ((p n : ℝ) ^ (k n) / 2) ≤
        (simplexDeg Γ (k n) σ : ℝ) / (n : ℝ) := by
      have h1 := div_le_div_of_nonneg_right hdeg_σ hn_pos.le
      calc
        ((n - k n - 1 : ℕ) : ℝ) / (n : ℝ) * ((p n : ℝ) ^ (k n) / 2)
          = (((n - k n - 1 : ℕ) : ℝ) * (p n : ℝ) ^ (k n) / 2) / (n : ℝ) := by ring
        _ ≤ (simplexDeg Γ (k n) σ : ℝ) / (n : ℝ) := h1
    rw [hsub_eq] at hdeg_div
    have hp_le1 : (p n : ℝ) ^ (k n) ≤ 1 := pow_le_one₀ (p n).2.1 (p n).2.2
    have hrew : (n : ℝ)⁻¹ * ((simplexDeg Γ (k n) σ : ℝ) - (k n : ℝ) - 1) =
        (simplexDeg Γ (k n) σ : ℝ) / (n : ℝ) - ((k n : ℝ) + 1) / (n : ℝ) := by
      field_simp [hn_pos.ne']; ring
    rw [hrew]
    have h1 : (((k n : ℝ) + 1) / (n : ℝ)) * ((p n : ℝ) ^ (k n) / 2) ≤
        ((k n : ℝ) + 1) / (n : ℝ) := by
      nlinarith [show (0 : ℝ) ≤ ((k n : ℝ) + 1) / (n : ℝ) by positivity]
    dsimp only [m₁]
    linarith
  have hm₁_sq_gt : 1 + (p n : ℝ) ^ (k n) < m₁ ^ 2 := by
    have hp_le1 : (p n : ℝ) ^ (k n) ≤ 1 := pow_le_one₀ (p n).2.1 (p n).2.2
    have hc_le1 : c ≤ 1 := hpn.trans hp_le1
    have hp2 : c ^ 2 ≤ ((p n : ℝ) ^ (k n)) ^ 2 := sq_le_sq' (by linarith) hpn
    dsimp only [m₁]
    nlinarith [sq_nonneg (((k n : ℝ) + 1) / (n : ℝ))]
  let A : ℝ := (Fintype.card (KSimplex Γ (k n)) : ℝ)⁻¹ *
      min 1 ((1 - ((maxUpDegree Γ (k n) : ℝ) + (k n : ℝ) + 1) / (n : ℝ)) / m₁)
  have hA_pos : 0 < A := by
    have hcard_pos : (0 : ℝ) < (Fintype.card (KSimplex Γ (k n)) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have h1_pos : 0 < 1 - ((maxUpDegree Γ (k n) : ℝ) + (k n : ℝ) + 1) / (n : ℝ) := by
      rw [hdim.maxUpDegree_eq_zero, Nat.cast_zero, zero_add]
      linarith
    exact mul_pos (inv_pos.mpr hcard_pos) (lt_min one_pos (div_pos h1_pos hm₁_pos))
  let r : ℝ := m₁ ^ 2 / (1 + (p n : ℝ) ^ (k n))
  have hr_gt1 : 1 < r := (one_lt_div (by linarith : (0 : ℝ) < 1 + (p n : ℝ) ^ (k n))).mpr hm₁_sq_gt
  have hr_atTop : Tendsto (fun ℓ : ℕ ↦ r ^ ℓ) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hr_gt1
  filter_upwards [hr_atTop.eventually (eventually_ge_atTop (2 / A))] with ℓ hℓ_ge
  have hspec := secondMoment_ge_spectral_lower_bound Γ hk_n hm₁_pos hm₁_le (ℓ := ℓ)
  have hvar_ge := variance_pathEstimator_ge_secondMoment_sub_one Γ hk_n (ℓ := ℓ)
  have h2_le : 2 * (1 + (p n : ℝ) ^ (k n)) ^ ℓ ≤ A * m₁ ^ (2 * ℓ) := by
    have hAr : 2 ≤ A * r ^ ℓ := by
      have := mul_le_mul_of_nonneg_left hℓ_ge hA_pos.le
      rwa [mul_div_cancel₀ _ hA_pos.ne'] at this
    have hmul := mul_le_mul_of_nonneg_right hAr
      (pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + (p n : ℝ) ^ (k n)) ℓ)
    have hr_eq : r ^ ℓ * (1 + (p n : ℝ) ^ (k n)) ^ ℓ = m₁ ^ (2 * ℓ) := by
      rw [← mul_pow, div_mul_cancel₀ _ (by linarith : (1 + (p n : ℝ) ^ (k n)) ≠ 0), pow_mul]
    rwa [mul_assoc, hr_eq] at hmul
  have hpow_ge1 : (1 : ℝ) ≤ (1 + (p n : ℝ) ^ (k n)) ^ ℓ :=
    one_le_pow₀ (by linarith : (1 : ℝ) ≤ 1 + (p n : ℝ) ^ (k n))
  dsimp only [A] at h2_le
  linarith

/-! ### Example 3 (`main.tex:589-594`): `p = 1 - 1/k` and `(1 + 1/e)^\ell` Variance -/

/-- Counterexample to the inequality `p^k \ge 1/e` stated in Example 3 (`main.tex:590`) for
`p = 1 - 1/k`: in fact `(1 - 1/k)^k < e^{-1}` for EVERY positive integer `k \ge 1`.
See `README.md` (`## Formalization Notes`). -/
theorem one_sub_inv_pow_lt_exp_neg_one {k : ℕ} (hk : 0 < k) :
    (1 - (k : ℝ)⁻¹) ^ k < Real.exp (-1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hneg_ne : -((k : ℝ)⁻¹) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hk_pos.ne')
  have hlt : 1 - (k : ℝ)⁻¹ < Real.exp (-((k : ℝ)⁻¹)) := by
    have h := Real.add_one_lt_exp hneg_ne
    linarith
  have hnn : 0 ≤ 1 - (k : ℝ)⁻¹ := by
    have h1 : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hk)
    linarith
  calc
    (1 - (k : ℝ)⁻¹) ^ k < (Real.exp (-((k : ℝ)⁻¹))) ^ k := pow_lt_pow_left₀ hlt hnn hk.ne'
    _ = Real.exp (-1) := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp [hk_pos.ne']

/-- Sharp lower bound for Example 3 (`main.tex:590`): for every `k \ge 2`,
`(1 - 1/k)^k \ge 1/4`. -/
theorem one_sub_inv_pow_ge_quarter {k : ℕ} (hk : 2 ≤ k) :
    (1 / 4 : ℝ) ≤ (1 - (k : ℝ)⁻¹) ^ k := by
  suffices hmono : ∀ m : ℕ, 2 ≤ m → (1 - (m : ℝ)⁻¹) ^ m ≤ (1 - ((m + 1 : ℕ) : ℝ)⁻¹) ^ (m + 1) by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ m hm ih => exact ih.trans (hmono m hm)
  intro m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hmp1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 - 1 := by nlinarith
  have hbern : 1 + (m : ℝ) * ((m : ℝ) ^ 2 - 1)⁻¹ ≤ (1 + ((m : ℝ) ^ 2 - 1)⁻¹) ^ m := by
    have h := one_add_mul_le_pow (a := ((m : ℝ) ^ 2 - 1)⁻¹) (by linarith [inv_pos.mpr hm2_pos]) m
    linarith
  have hratio_eq : (1 - ((m + 1 : ℕ) : ℝ)⁻¹) / (1 - (m : ℝ)⁻¹) = 1 + ((m : ℝ) ^ 2 - 1)⁻¹ := by
    push_cast
    field_simp [hm_pos.ne', hm1_pos.ne', hmp1_pos.ne', hm2_pos.ne']
    ring
  have h1m_pos : 0 < 1 - (m : ℝ)⁻¹ := by
    rw [sub_pos, inv_lt_one_iff₀]; right; exact_mod_cast (by omega : 1 < m)
  have hstep : (1 + (m : ℝ) * ((m : ℝ) ^ 2 - 1)⁻¹) * (1 - ((m + 1 : ℕ) : ℝ)⁻¹) ≥ 1 := by
    push_cast
    have hdiff : (1 + (m : ℝ) * ((m : ℝ) ^ 2 - 1)⁻¹) * (1 - ((m : ℝ) + 1)⁻¹) - 1 =
        (1 : ℝ) / (((m : ℝ) ^ 2 - 1) * ((m : ℝ) + 1)) := by
      field_simp [hm2_pos.ne', hmp1_pos.ne']
      ring
    have hnn : 0 ≤ (1 : ℝ) / (((m : ℝ) ^ 2 - 1) * ((m : ℝ) + 1)) := by positivity
    linarith
  have hpow_ge : 1 ≤ ((1 - ((m + 1 : ℕ) : ℝ)⁻¹) / (1 - (m : ℝ)⁻¹)) ^ m *
      (1 - ((m + 1 : ℕ) : ℝ)⁻¹) := by
    rw [hratio_eq]
    have hnn : 0 ≤ 1 - ((m + 1 : ℕ) : ℝ)⁻¹ := by
      have : (((m + 1 : ℕ) : ℝ))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ m + 1))
      linarith
    exact hstep.trans (mul_le_mul_of_nonneg_right hbern hnn)
  have hdiv : (1 - (m : ℝ)⁻¹) ^ m ≤ (1 - ((m + 1 : ℕ) : ℝ)⁻¹) ^ (m + 1) := by
    have hmul := mul_le_mul_of_nonneg_left hpow_ge (pow_nonneg h1m_pos.le m)
    rw [mul_one, div_pow, ← mul_assoc, mul_div_cancel₀ _ (pow_pos h1m_pos m).ne',
      ← pow_succ] at hmul
    exact hmul
  exact hdiv

/-- Example 3 (`main.tex:589-594`, repaired): for `k_n \in o(n / \log n)` with `2 \le k_n`
eventually, for all sufficiently large `n` there exists a `(k_n + 1)`-partite graph `G` on `Fin n`
whose clique complex has dimension `k_n` and whose variance grows at least as `(1 + 1/e)^\ell` as
`\ell \to \infty` (in fact `(1 + e^{-1})^\ell \le \mathrm{Var}[f_{k_n}]` for all sufficiently large
`\ell`). -/
theorem example_multipartite_exp_variance_exists
    (k : ℕ → ℕ)
    (hk_ge2 : ∀ᶠ n in atTop, 2 ≤ k n)
    (hk_o : (fun n : ℕ ↦ (k n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ))) :
    ∀ᶠ n in atTop,
      ∃ (G : SimpleGraph (Fin n))
        (hdim : HasComplexDim (cliqueComplex G).toPreAbstractSimplicialComplex (k n)),
        have : Nonempty (KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex (k n)) :=
          hdim.nonempty
        IsKPartiteGraph n (k n) G ∧
        ∀ᶠ ℓ in atTop,
          (1 + Real.exp (-1)) ^ ℓ ≤
            variance (pathEstimator (cliqueComplex G).toPreAbstractSimplicialComplex (k n) ℓ)
              (pathMeasure (cliqueComplex G).toPreAbstractSimplicialComplex (k n) ℓ) := by
  let p : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦
    if h : 2 ≤ k n then
      ⟨1 - (k n : ℝ)⁻¹,
        by
          have : (k n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ k n))
          linarith,
        by linarith [inv_pos.mpr (Nat.cast_pos (α := ℝ).mpr (by omega : 0 < k n))]⟩
    else ⟨1 / 2, by norm_num, by norm_num⟩
  have hk_pos : ∀ᶠ n in atTop, 0 < k n := hk_ge2.mono fun _ h ↦ by omega
  have hp_lb : ∃ c > (0 : ℝ), ∀ᶠ n in atTop, c ≤ (p n : ℝ) ^ (k n) := by
    refine ⟨1 / 4, by norm_num, hk_ge2.mono fun n hn ↦ ?_⟩
    simp only [p, hn, ↓reduceDIte]
    exact one_sub_inv_pow_ge_quarter hn
  have hconc := multipartiteER_almostAlways_minDeg_ge_of_delta k p hk_pos hk_o hp_lb
    (δ := 1 / 4) (by norm_num)
  have hkn_tendsto := tendsto_add_one_div_of_isLittleO_div_log hk_o
  have hprob_pos : ∀ᶠ n in atTop,
      (0 : ℝ) < (multipartiteERMeasure n (k n) (p n)).real
        {G : SimpleGraph (Fin n) |
          IsKPartiteGraph n (k n) G ∧
          HasComplexDim (cliqueComplex G).toPreAbstractSimplicialComplex (k n) ∧
          (1 - 1 / 4) * (((n - k n - 1 : ℕ) : ℝ) * (p n : ℝ) ^ (k n)) ≤
            (minSimplexDeg (cliqueComplex G).toPreAbstractSimplicialComplex (k n) : ℝ)} :=
    hconc.eventually (Ioi_mem_nhds one_pos)
  filter_upwards [eventually_ge_atTop 3, hk_ge2, hprob_pos,
    hkn_tendsto.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1000))]
    with n hn hk2 hpos hkn_small
  have hne_set : ({G : SimpleGraph (Fin n) |
      IsKPartiteGraph n (k n) G ∧
      HasComplexDim (cliqueComplex G).toPreAbstractSimplicialComplex (k n) ∧
      (1 - 1 / 4) * (((n - k n - 1 : ℕ) : ℝ) * (p n : ℝ) ^ (k n)) ≤
        (minSimplexDeg (cliqueComplex G).toPreAbstractSimplicialComplex (k n) : ℝ)}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hpos
    linarith
  obtain ⟨G, hkp, hdim, hdeg⟩ := hne_set
  let Γ := (cliqueComplex G).toPreAbstractSimplicialComplex
  have : Nonempty (KSimplex Γ (k n)) := hdim.nonempty
  refine ⟨G, hdim, hkp, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_n : 0 < k n := by omega
  have hsub_eq : ((n - k n - 1 : ℕ) : ℝ) / (n : ℝ) = 1 - ((k n : ℝ) + 1) / (n : ℝ) :=
    sub_sub_one_div_eq hn_pos (by linarith)
  have hpk_ge : (1 / 4 : ℝ) ≤ (p n : ℝ) ^ (k n) := by
    simp only [p, hk2, ↓reduceDIte]
    exact one_sub_inv_pow_ge_quarter hk2
  let m₁ : ℝ := 118 / 100
  have hm₁_pos : 0 < m₁ := by norm_num
  have hm₁_le : ∀ σ : KSimplex Γ (k n), m₁ ≤ colOneNormH Γ (k n) σ := by
    intro σ
    rw [colOneNormH_eq Γ hk_n σ, hdim.upDegree_eq_zero σ, Nat.cast_zero, sub_zero]
    have hdeg_σ : (1 - 1 / 4) * (((n - k n - 1 : ℕ) : ℝ) * (p n : ℝ) ^ (k n)) ≤
        (simplexDeg Γ (k n) σ : ℝ) :=
      hdeg.trans (Nat.cast_le.mpr (minSimplexDeg_le_simplexDeg Γ σ))
    have hdeg_div : (3 / 4 : ℝ) * ((n - k n - 1 : ℕ) : ℝ) / (n : ℝ) * (p n : ℝ) ^ (k n) ≤
        (simplexDeg Γ (k n) σ : ℝ) / (n : ℝ) := by
      have h1 := div_le_div_of_nonneg_right hdeg_σ hn_pos.le
      calc
        (3 / 4 : ℝ) * ((n - k n - 1 : ℕ) : ℝ) / (n : ℝ) * (p n : ℝ) ^ (k n)
          = ((1 - 1 / 4) * (((n - k n - 1 : ℕ) : ℝ) * (p n : ℝ) ^ (k n))) / (n : ℝ) := by ring
        _ ≤ (simplexDeg Γ (k n) σ : ℝ) / (n : ℝ) := h1
    rw [mul_div_assoc, hsub_eq] at hdeg_div
    have hrew : (n : ℝ)⁻¹ * ((simplexDeg Γ (k n) σ : ℝ) - (k n : ℝ) - 1) =
        (simplexDeg Γ (k n) σ : ℝ) / (n : ℝ) - ((k n : ℝ) + 1) / (n : ℝ) := by
      field_simp [hn_pos.ne']; ring
    rw [hrew]
    have hprod_ge : (3 / 4 : ℝ) * (999 / 1000) * (1 / 4) ≤
        (3 / 4 : ℝ) * (1 - ((k n : ℝ) + 1) / (n : ℝ)) * (p n : ℝ) ^ (k n) := by
      have h1 : (999 / 1000 : ℝ) ≤ 1 - ((k n : ℝ) + 1) / (n : ℝ) := by linarith
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hpk_ge (by norm_num)
        (by linarith)
    dsimp only [m₁]
    linarith
  have hm₁_sq_gt : 1 + Real.exp (-1) < m₁ ^ 2 := by
    have he_gt : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hinv_lt : Real.exp (-1) < (2.7 : ℝ)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_strictAnti₀ (by norm_num) he_gt
    dsimp only [m₁]
    linarith [show (1 : ℝ) + (2.7 : ℝ)⁻¹ < (118 / 100 : ℝ) ^ 2 by norm_num]
  let A : ℝ := (Fintype.card (KSimplex Γ (k n)) : ℝ)⁻¹ *
      min 1 ((1 - ((maxUpDegree Γ (k n) : ℝ) + (k n : ℝ) + 1) / (n : ℝ)) / m₁)
  have hA_pos : 0 < A := by
    have hcard_pos : (0 : ℝ) < (Fintype.card (KSimplex Γ (k n)) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have h1_pos : 0 < 1 - ((maxUpDegree Γ (k n) : ℝ) + (k n : ℝ) + 1) / (n : ℝ) := by
      rw [hdim.maxUpDegree_eq_zero, Nat.cast_zero, zero_add]
      linarith
    exact mul_pos (inv_pos.mpr hcard_pos) (lt_min one_pos (div_pos h1_pos hm₁_pos))
  let r : ℝ := m₁ ^ 2 / (1 + Real.exp (-1))
  have hr_gt1 : 1 < r := (one_lt_div (by positivity : (0 : ℝ) < 1 + Real.exp (-1))).mpr hm₁_sq_gt
  have hr_atTop : Tendsto (fun ℓ : ℕ ↦ r ^ ℓ) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hr_gt1
  filter_upwards [hr_atTop.eventually (eventually_ge_atTop (2 / A))] with ℓ hℓ_ge
  have hspec := secondMoment_ge_spectral_lower_bound Γ hk_n hm₁_pos hm₁_le (ℓ := ℓ)
  have hvar_ge := variance_pathEstimator_ge_secondMoment_sub_one Γ hk_n (ℓ := ℓ)
  have h2_le : 2 * (1 + Real.exp (-1)) ^ ℓ ≤ A * m₁ ^ (2 * ℓ) := by
    have hAr : 2 ≤ A * r ^ ℓ := by
      have := mul_le_mul_of_nonneg_left hℓ_ge hA_pos.le
      rwa [mul_div_cancel₀ _ hA_pos.ne'] at this
    have hmul := mul_le_mul_of_nonneg_right hAr
      (pow_nonneg (by positivity : (0 : ℝ) ≤ 1 + Real.exp (-1)) ℓ)
    have hr_eq : r ^ ℓ * (1 + Real.exp (-1)) ^ ℓ = m₁ ^ (2 * ℓ) := by
      rw [← mul_pow, div_mul_cancel₀ _ (by positivity : (1 + Real.exp (-1)) ≠ 0), pow_mul]
    rwa [mul_assoc, hr_eq] at hmul
  have hpow_ge1 : (1 : ℝ) ≤ (1 + Real.exp (-1)) ^ ℓ :=
    one_le_pow₀ (by linarith [Real.exp_pos (-1)])
  dsimp only [A] at h2_le
  linarith

/-- Unconditional non-degenerate joint-hypothesis witness certifying non-vacuity of Lemma 11,
Theorem 12 (both fixed-`\ell` and growing-`\ell` formulations), and Example 3:
the constant dimension sequence `k_n = 2` and edge probability `p_n = 1 / 2` jointly satisfy
`2 \le k_n`, `0 < k_n`, `k_n \in o(n / \log n)`, and `p_n^{k_n} \ge 1 / 4 > 0`. -/
theorem witness_multipartite_theorem12 :
    let k : ℕ → ℕ := fun _ ↦ 2
    let p : ℕ → Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
    (∀ᶠ n in atTop, 2 ≤ k n) ∧
    (∀ᶠ n in atTop, 0 < k n) ∧
    ((fun n : ℕ ↦ (k n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ))) ∧
    (∃ c > (0 : ℝ), ∀ᶠ n in atTop, c ≤ (p n : ℝ) ^ (k n)) := by
  refine ⟨Filter.Eventually.of_forall fun _ ↦ le_rfl,
    Filter.Eventually.of_forall fun _ ↦ by norm_num, ?_,
    ⟨1 / 4, by norm_num, Filter.Eventually.of_forall fun _ ↦ by norm_num⟩⟩
  rw [Asymptotics.isLittleO_iff_tendsto' (by
    filter_upwards [eventually_ge_atTop 3] with n hn h0
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    exact absurd h0 (div_pos hn_pos hlog_pos).ne')]
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa [Function.comp_def] using h.comp tendsto_natCast_atTop_atTop
  have h2 := hlog.const_mul (2 : ℝ)
  rw [mul_zero] at h2
  refine h2.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
  simp [div_div_eq_mul_div]
  ring

end Papers.arxiv_2509_16171
