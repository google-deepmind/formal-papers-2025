module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Bera, Peter J. Cameron, "On the
   difference of the intersection power graph and the power graph of a finite group",
   arXiv:2509.03919, https://arxiv.org/abs/2509.03919, DOI:
   https://doi.org/10.1016/j.disc.2026.115387. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.SimpleGraph.Eulerian
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.GroupTheory.Nilpotent
public import Papers.arxiv_2509_03919.BasicProperties
public import Papers.arxiv_2509_03919.CyclicConnectivity

import PaperLib.Combinatorics.StructuralDecomposition.Cograph
import PaperLib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.Sylow
import Papers.arxiv_2509_03919.PGroups

/-!
# Perfectness, Bipartiteness, and Eulerian Properties of Difference Graphs

This module formalizes Section 6 of S. Bera and P. J. Cameron, *"On the difference of the
intersection power graph and the power graph of a finite group"* (`arXiv:2509.03919`), on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms:

1. **Perfectness on finite nilpotent groups** (Theorem 6.1 `\label{t:nilp}`, Proposition 6.2
   `\label{t:nilp_imperf}`, Lemma 6.3 `\label{t:nilp_imperf2}`, Lemma 6.4 `\label{t:cyc_perf}`):
   odd-hole imperfectness for $|\pi(G)| \ge 4$ (`not_isPerfect_diffGraph_of_isNilpotent_four_le`)
   and non-cyclic nilpotent groups with $|\pi(G)| = 3$
   (`not_isPerfect_diffGraph_of_isNilpotent_not_isCyclic`, together with the concrete
   counterexample `nilpotent_noncyclic_three_primes_subsingleton_primeOrderSubgroups` on
   $Q_8 \times \mathbb{Z}_3 \times \mathbb{Z}_5$ to line 964's subgroup-count claim), plus
   complete-tripartite cograph perfection and Bergeness on $\mathbb{Z}_{p_1 p_2 p_3}$
   (`isBerge_and_isPerfect_diffGraph_zmod_three_primes`,
   `isPerfect_diffGraph_of_isCyclic_card_eq_three_iff`, `isPerfect_diffGraph_of_isNilpotent_iff`).
2. **Bipartiteness when $|\pi(Z(G))| \ge 2$** (Theorem 6.5 `\label{t:bip}`):
   non-cyclic triangle existence (`exists_triangle_diffGraph_of_two_le_center_not_isCyclic`) and
   full characterization `isBipartite_diffGraph_iff` ($G \cong \mathbb{Z}_{p^\alpha q}$).
3. **Even-degree and Eulerian properties** (Theorem 6.6 `\label{t:euler}`):
   `natCard_genSet_eq_totient`, `four_le_orderOf_of_mem_diffGraphVertex`,
   `even_natCard_neighborSet_diffGraph`, `even_degree_diffGraph`,
   `hasCycleDecomposition_diffGraph`, `exists_closed_isEulerian_diffGraph_of_connected`, and
   `exists_vertex_closed_isEulerian_diffGraph_iff`.

## Source correspondence (`Diff-R2_DM_-Unmarked.tex`)

- Lines 931–933, 1009–1011 (Theorem 6.1):
  `isPerfect_diffGraph_of_isNilpotent_iff`.
- Lines 938–957 (Proposition 6.2):
  `not_isPerfect_diffGraph_of_isNilpotent_four_le`.
- Lines 959–975 (Lemma 6.3):
  `nilpotent_noncyclic_three_primes_subsingleton_primeOrderSubgroups`,
  `not_isPerfect_diffGraph_of_isNilpotent_not_isCyclic`.
- Lines 979–1007 (Lemma 6.4):
  `isBerge_and_isPerfect_diffGraph_zmod_three_primes`,
  `isPerfect_diffGraph_of_isCyclic_card_eq_three_iff`.
- Lines 1014–1066 (Theorem 6.5):
  `exists_triangle_diffGraph_of_two_le_center_not_isCyclic`, `isBipartite_diffGraph_iff`.
- Lines 1077–1093 (Theorem 6.6):
  `natCard_genSet_eq_totient`, `four_le_orderOf_of_mem_diffGraphVertex`,
  `even_natCard_neighborSet_diffGraph`, `even_degree_diffGraph`,
  `hasCycleDecomposition_diffGraph`, `exists_closed_isEulerian_diffGraph_of_connected`,
  `exists_vertex_closed_isEulerian_diffGraph_iff`.

## Formalization Notes

1. **`\label{t:nilp_imperf2}` proof (line 964)**: The proof asserts that every non-cyclic
   nilpotent group $G$ with $\lvert\pi(G)\rvert = 3$ has at least three cyclic subgroups of order
   $p_1$ for some $p_1 \in \pi(G)$, which fails on $Q_8 \times \mathbb{Z}_3 \times \mathbb{Z}_5$
   (`nilpotent_noncyclic_three_primes_subsingleton_primeOrderSubgroups`). The theorem
   statement itself holds via the Sylow $Q_8$ subgroup case
   (`not_isPerfect_diffGraph_of_isNilpotent_not_isCyclic`).
2. **`\label{t:euler}` proof (lines 1082, 1092)**: The theorem statement ("$\mathcal{D}(G)$ is an
   even graph") is true and formalized via `even_degree_diffGraph` and
   `hasCycleDecomposition_diffGraph`, whereas the proof prose conflates even degree with
   Eulerian connectedness (disconnected even difference graphs include $\mathbb{Z}_{pq}$, where
   $\mathcal{D}(G)$ is empty, as well as the explicit closed-Eulerian equivalence in
   `exists_vertex_closed_isEulerian_diffGraph_iff`).
-/

public section

namespace Papers.arxiv_2509_03919

/-! ### 1. Odd-Hole, Triangle, and Odd-Cycle Obstructions in $\mathcal{D}(G)$ -/

section GraphObstructions

variable {G : Type*} [Group G]

private def cycleFiveEmbedding {v₀ v₁ v₂ v₃ v₄ : G}
    (h01 : (undeletedDiffGraph G).Adj v₀ v₁) (h12 : (undeletedDiffGraph G).Adj v₁ v₂)
    (h23 : (undeletedDiffGraph G).Adj v₂ v₃) (h34 : (undeletedDiffGraph G).Adj v₃ v₄)
    (h40 : (undeletedDiffGraph G).Adj v₄ v₀)
    (hn02 : ¬ (undeletedDiffGraph G).Adj v₀ v₂) (hn13 : ¬ (undeletedDiffGraph G).Adj v₁ v₃)
    (hn24 : ¬ (undeletedDiffGraph G).Adj v₂ v₄) (hn30 : ¬ (undeletedDiffGraph G).Adj v₃ v₀)
    (hn41 : ¬ (undeletedDiffGraph G).Adj v₄ v₁) :
    SimpleGraph.cycleGraph 5 ↪g diffGraph G :=
  let v : Fin 5 → G := ![v₀, v₁, v₂, v₃, v₄]
  have hadj : ∀ i : Fin 5, (undeletedDiffGraph G).Adj (v i) (v (i + 1)) := fun i ↦ by
    fin_cases i; exacts [h01, h12, h23, h34, h40]
  have hnadj : ∀ i : Fin 5, ¬ (undeletedDiffGraph G).Adj (v i) (v (i + 2)) := fun i ↦ by
    fin_cases i; exacts [hn02, hn13, hn24, hn30, hn41]
  let f : Fin 5 → diffGraphVertex G := fun i ↦
    ⟨v i, mem_diffGraphVertex_iff_exists_adj.mpr ⟨v (i + 1), hadj i⟩⟩
  have hca : ∀ k : Fin 5, (SimpleGraph.cycleGraph 5).Adj k (k + 1) := by decide
  have hrel (i j : Fin 5) :
      (diffGraph G).Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph 5).Adj i j := by
    rw [diffGraph_adj]
    rcases (by revert i j; decide :
        j = i ∨ j = i + 1 ∨ i = j + 1 ∨ j = i + 2 ∨ i = j + 2) with
      rfl | rfl | rfl | rfl | rfl
    · exact ⟨fun h ↦ ((undeletedDiffGraph G).loopless.irrefl _ h).elim,
        fun h ↦ ((SimpleGraph.cycleGraph 5).loopless.irrefl _ h).elim⟩
    · exact ⟨fun _ ↦ hca i, fun _ ↦ hadj i⟩
    · exact ⟨fun _ ↦ (hca j).symm, fun _ ↦ (hadj j).symm⟩
    · have hnc : ¬ (SimpleGraph.cycleGraph 5).Adj i (i + 2) := by revert i; decide
      exact ⟨fun h ↦ (hnadj i h).elim, fun h ↦ (hnc h).elim⟩
    · have hnc : ¬ (SimpleGraph.cycleGraph 5).Adj (j + 2) j := by revert j; decide
      exact ⟨fun h ↦ (hnadj j h.symm).elim, fun h ↦ (hnc h).elim⟩
  have htwins : ∀ i j : Fin 5,
      (∀ k : Fin 5, (SimpleGraph.cycleGraph 5).Adj i k ↔ (SimpleGraph.cycleGraph 5).Adj j k) →
      i = j := by decide
  have hinj : Function.Injective f := fun i j hij ↦ htwins i j fun k ↦ by
    rw [← hrel i k, ← hrel j k, hij]
  { toFun := f, inj' := hinj, map_rel_iff' := fun {i j} ↦ hrel i j }

private lemma not_isPerfect_of_induced_cycle_five {v₀ v₁ v₂ v₃ v₄ : G}
    (h01 : (undeletedDiffGraph G).Adj v₀ v₁) (h12 : (undeletedDiffGraph G).Adj v₁ v₂)
    (h23 : (undeletedDiffGraph G).Adj v₂ v₃) (h34 : (undeletedDiffGraph G).Adj v₃ v₄)
    (h40 : (undeletedDiffGraph G).Adj v₄ v₀)
    (hn02 : ¬ (undeletedDiffGraph G).Adj v₀ v₂) (hn13 : ¬ (undeletedDiffGraph G).Adj v₁ v₃)
    (hn24 : ¬ (undeletedDiffGraph G).Adj v₂ v₄) (hn30 : ¬ (undeletedDiffGraph G).Adj v₃ v₀)
    (hn41 : ¬ (undeletedDiffGraph G).Adj v₄ v₁) :
    ¬ (diffGraph G).IsPerfect := fun hP ↦
  (PaperLib.SimpleGraph.IsPerfect.isBerge hP).not_hasOddHole ⟨5, by decide, by decide,
    ⟨cycleFiveEmbedding h01 h12 h23 h34 h40 hn02 hn13 hn24 hn30 hn41⟩⟩

private lemma not_isBipartite_of_triangle {v₀ v₁ v₂ : G}
    (h01 : (undeletedDiffGraph G).Adj v₀ v₁) (h12 : (undeletedDiffGraph G).Adj v₁ v₂)
    (h20 : (undeletedDiffGraph G).Adj v₂ v₀) : ¬ (diffGraph G).IsBipartite := by
  rintro ⟨c⟩
  let u₀ : diffGraphVertex G := ⟨v₀, mem_diffGraphVertex_iff_exists_adj.mpr ⟨v₁, h01⟩⟩
  let u₁ : diffGraphVertex G := ⟨v₁, mem_diffGraphVertex_iff_exists_adj.mpr ⟨v₂, h12⟩⟩
  let u₂ : diffGraphVertex G := ⟨v₂, mem_diffGraphVertex_iff_exists_adj.mpr ⟨v₀, h20⟩⟩
  have e01 : (diffGraph G).Adj u₀ u₁ := diffGraph_adj.mpr h01
  have e12 : (diffGraph G).Adj u₁ u₂ := diffGraph_adj.mpr h12
  have e20 : (diffGraph G).Adj u₂ u₀ := diffGraph_adj.mpr h20
  have := Fin.val_ne_of_ne (c.valid e01); have := Fin.val_ne_of_ne (c.valid e12)
  have := Fin.val_ne_of_ne (c.valid e20)
  have := (c u₀).isLt; have := (c u₁).isLt; have := (c u₂).isLt; omega

private lemma not_isBipartite_of_cycle_five {v₀ v₁ v₂ v₃ v₄ : G}
    (h01 : (undeletedDiffGraph G).Adj v₀ v₁) (h12 : (undeletedDiffGraph G).Adj v₁ v₂)
    (h23 : (undeletedDiffGraph G).Adj v₂ v₃) (h34 : (undeletedDiffGraph G).Adj v₃ v₄)
    (h40 : (undeletedDiffGraph G).Adj v₄ v₀) : ¬ (diffGraph G).IsBipartite := by
  rintro ⟨c⟩
  let u₀ : diffGraphVertex G := ⟨v₀, mem_diffGraphVertex_iff_exists_adj.mpr ⟨v₁, h01⟩⟩
  let u₁ : diffGraphVertex G := ⟨v₁, mem_diffGraphVertex_iff_exists_adj.mpr ⟨v₂, h12⟩⟩
  let u₂ : diffGraphVertex G := ⟨v₂, mem_diffGraphVertex_iff_exists_adj.mpr ⟨v₃, h23⟩⟩
  let u₃ : diffGraphVertex G := ⟨v₃, mem_diffGraphVertex_iff_exists_adj.mpr ⟨v₄, h34⟩⟩
  let u₄ : diffGraphVertex G := ⟨v₄, mem_diffGraphVertex_iff_exists_adj.mpr ⟨v₀, h40⟩⟩
  have e01 : (diffGraph G).Adj u₀ u₁ := diffGraph_adj.mpr h01
  have e12 : (diffGraph G).Adj u₁ u₂ := diffGraph_adj.mpr h12
  have e23 : (diffGraph G).Adj u₂ u₃ := diffGraph_adj.mpr h23
  have e34 : (diffGraph G).Adj u₃ u₄ := diffGraph_adj.mpr h34
  have e40 : (diffGraph G).Adj u₄ u₀ := diffGraph_adj.mpr h40
  have := Fin.val_ne_of_ne (c.valid e01); have := Fin.val_ne_of_ne (c.valid e12)
  have := Fin.val_ne_of_ne (c.valid e23); have := Fin.val_ne_of_ne (c.valid e34)
  have := Fin.val_ne_of_ne (c.valid e40)
  have := (c u₀).isLt; have := (c u₁).isLt; have := (c u₂).isLt
  have := (c u₃).isLt; have := (c u₄).isLt; omega

end GraphObstructions

/-! ### 2. Arithmetic & Subgroup Helpers for Nilpotent and Cyclic Groups -/

section GroupArithmeticHelpers

private lemma not_dvd_of_prime_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ¬ p ∣ q := fun hd ↦ hpq ((hq.dvd_iff_eq hp.ne_one).mp hd).symm

private lemma coprime_of_prime_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq

private lemma gcd_gt_one_of_prime_dvd {p a b : ℕ} (hp : p.Prime) (ha : p ∣ a) (hb : p ∣ b)
    (ha0 : 0 < a) : 1 < Nat.gcd a b :=
  hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left b ha0) (Nat.dvd_gcd ha hb))

private lemma divisor_adj {d₁ d₂ p q₁ q₂ : ℕ} (hd₁ : 0 < d₁) (hp : p.Prime)
    (hp₁ : p ∣ d₁) (hp₂ : p ∣ d₂) (hq₁ : q₁ ∣ d₁) (hnq₁ : ¬ q₁ ∣ d₂)
    (hq₂ : q₂ ∣ d₂) (hnq₂ : ¬ q₂ ∣ d₁) : ¬ d₁ ∣ d₂ ∧ ¬ d₂ ∣ d₁ ∧ 1 < Nat.gcd d₁ d₂ :=
  ⟨fun h ↦ hnq₁ (hq₁.trans h), fun h ↦ hnq₂ (hq₂.trans h),
    gcd_gt_one_of_prime_dvd hp hp₁ hp₂ hd₁⟩

private lemma mul_prime_adj {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r) : ¬ p * q ∣ p * r ∧ ¬ p * r ∣ p * q ∧ 1 < Nat.gcd (p * q) (p * r) :=
  ⟨fun hd ↦ not_dvd_of_prime_ne hq hr hqr ((Nat.mul_dvd_mul_iff_left hp.pos).mp hd),
    fun hd ↦ not_dvd_of_prime_ne hr hq hqr.symm ((Nat.mul_dvd_mul_iff_left hp.pos).mp hd),
    gcd_gt_one_of_prime_dvd hp (dvd_mul_right _ _) (dvd_mul_right _ _) (mul_pos hp.pos hq.pos)⟩

private lemma ndvd_mul {p a b : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) : ¬ p ∣ a * b :=
  fun h ↦ (hp.dvd_mul.mp h).elim ha hb

private lemma ndvd_pow {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) : ¬ p ∣ q ^ k :=
  fun h ↦ not_dvd_of_prime_ne hp hq hpq (hp.dvd_of_dvd_pow h)

private lemma ndvd_sq_mul {p b : ℕ} (hp : p.Prime) (hb : ¬ p ∣ b) : ¬ p ^ 2 ∣ p * b :=
  fun h ↦ hb ((Nat.mul_dvd_mul_iff_left hp.pos).mp (by simpa [sq] using h))

private lemma cyclic_induced_cycle_five_of_divisors {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {d₀ d₁ d₂ d₃ d₄ : ℕ}
    (hd0 : d₀ ≠ 0 ∧ d₀ ∣ Nat.card G) (hd1 : d₁ ≠ 0 ∧ d₁ ∣ Nat.card G)
    (hd2 : d₂ ≠ 0 ∧ d₂ ∣ Nat.card G) (hd3 : d₃ ≠ 0 ∧ d₃ ∣ Nat.card G)
    (hd4 : d₄ ≠ 0 ∧ d₄ ∣ Nat.card G)
    (e01 : ¬ d₀ ∣ d₁ ∧ ¬ d₁ ∣ d₀ ∧ 1 < Nat.gcd d₀ d₁)
    (e12 : ¬ d₁ ∣ d₂ ∧ ¬ d₂ ∣ d₁ ∧ 1 < Nat.gcd d₁ d₂)
    (e23 : ¬ d₂ ∣ d₃ ∧ ¬ d₃ ∣ d₂ ∧ 1 < Nat.gcd d₂ d₃)
    (e34 : ¬ d₃ ∣ d₄ ∧ ¬ d₄ ∣ d₃ ∧ 1 < Nat.gcd d₃ d₄)
    (e40 : ¬ d₄ ∣ d₀ ∧ ¬ d₀ ∣ d₄ ∧ 1 < Nat.gcd d₄ d₀)
    (n02 : d₀ ∣ d₂ ∨ d₂ ∣ d₀ ∨ Nat.gcd d₀ d₂ ≤ 1)
    (n13 : d₁ ∣ d₃ ∨ d₃ ∣ d₁ ∨ Nat.gcd d₁ d₃ ≤ 1)
    (n24 : d₂ ∣ d₄ ∨ d₄ ∣ d₂ ∨ Nat.gcd d₂ d₄ ≤ 1)
    (n30 : d₃ ∣ d₀ ∨ d₀ ∣ d₃ ∨ Nat.gcd d₃ d₀ ≤ 1)
    (n41 : d₄ ∣ d₁ ∨ d₁ ∣ d₄ ∨ Nat.gcd d₄ d₁ ≤ 1) : ¬ (diffGraph G).IsPerfect := by
  obtain ⟨v₀, hv₀⟩ := exists_orderOf_eq_of_dvd_natCard (G := G) hd0.1 hd0.2
  obtain ⟨v₁, hv₁⟩ := exists_orderOf_eq_of_dvd_natCard (G := G) hd1.1 hd1.2
  obtain ⟨v₂, hv₂⟩ := exists_orderOf_eq_of_dvd_natCard (G := G) hd2.1 hd2.2
  obtain ⟨v₃, hv₃⟩ := exists_orderOf_eq_of_dvd_natCard (G := G) hd3.1 hd3.2
  obtain ⟨v₄, hv₄⟩ := exists_orderOf_eq_of_dvd_natCard (G := G) hd4.1 hd4.2
  have nonadj {x y : G} (h : orderOf x ∣ orderOf y ∨ orderOf y ∣ orderOf x ∨
      Nat.gcd (orderOf x) (orderOf y) ≤ 1) : ¬ (undeletedDiffGraph G).Adj x y := by
    rw [undeletedDiffGraph_adj_iff_orderOf_of_isCyclic]
    rcases h with h1 | h2 | h3 <;> intro ⟨a, b, c⟩; exacts [a h1, b h2, by omega]
  exact not_isPerfect_of_induced_cycle_five (v₀ := v₀) (v₁ := v₁) (v₂ := v₂) (v₃ := v₃) (v₄ := v₄)
    (by rw [undeletedDiffGraph_adj_iff_orderOf_of_isCyclic, hv₀, hv₁]; exact e01)
    (by rw [undeletedDiffGraph_adj_iff_orderOf_of_isCyclic, hv₁, hv₂]; exact e12)
    (by rw [undeletedDiffGraph_adj_iff_orderOf_of_isCyclic, hv₂, hv₃]; exact e23)
    (by rw [undeletedDiffGraph_adj_iff_orderOf_of_isCyclic, hv₃, hv₄]; exact e34)
    (by rw [undeletedDiffGraph_adj_iff_orderOf_of_isCyclic, hv₄, hv₀]; exact e40)
    (nonadj (by rwa [hv₀, hv₂])) (nonadj (by rwa [hv₁, hv₃])) (nonadj (by rwa [hv₂, hv₄]))
    (nonadj (by rwa [hv₃, hv₀])) (nonadj (by rwa [hv₄, hv₁]))

private lemma not_isPerfect_of_isCyclic_sq_mul_two_primes {G : Type*} [Group G] [Finite G]
    [IsCyclic G] {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime)
    (h12 : p₁ ≠ p₂) (h23 : p₂ ≠ p₃) (h13 : p₁ ≠ p₃) (hdvd : p₁ ^ 2 * p₂ * p₃ ∣ Nat.card G) :
    ¬ (diffGraph G).IsPerfect := by
  have := hp₁.pos; have := hp₂.pos; have := hp₃.pos
  have c12 := coprime_of_prime_ne hp₁ hp₂ h12; have c13 := coprime_of_prime_ne hp₁ hp₃ h13
  have np1_2 := not_dvd_of_prime_ne hp₁ hp₂ h12; have np1_3 := not_dvd_of_prime_ne hp₁ hp₃ h13
  have np3_2 := not_dvd_of_prime_ne hp₃ hp₂ h23.symm
  have nsq123 : ¬ p₁ ^ 2 ∣ p₁ * p₂ * p₃ := by
    rw [mul_assoc]; exact ndvd_sq_mul hp₁ (ndvd_mul hp₁ np1_2 np1_3)
  exact cyclic_induced_cycle_five_of_divisors
    (d₀ := p₁ ^ 2) (d₁ := p₁ * p₂) (d₂ := p₂ * p₃) (d₃ := p₁ ^ 2 * p₂) (d₄ := p₁ * p₂ * p₃)
    ⟨by positivity, dvd_trans ⟨p₂ * p₃, by ring⟩ hdvd⟩
    ⟨by positivity, dvd_trans ⟨p₁ * p₃, by ring⟩ hdvd⟩
    ⟨by positivity, dvd_trans ⟨p₁ ^ 2, by ring⟩ hdvd⟩
    ⟨by positivity, dvd_trans ⟨p₃, by ring⟩ hdvd⟩ ⟨by positivity, dvd_trans ⟨p₁, by ring⟩ hdvd⟩
    (divisor_adj (by positivity) hp₁ ⟨p₁, sq p₁⟩ (dvd_mul_right _ _) dvd_rfl
      (ndvd_sq_mul hp₁ np1_2) (dvd_mul_left _ _) (ndvd_pow hp₂ hp₁ h12.symm))
    (divisor_adj (by positivity) hp₂ (dvd_mul_left _ _) (dvd_mul_right _ _) (dvd_mul_right _ _)
      (ndvd_mul hp₁ np1_2 np1_3) (dvd_mul_left _ _)
      (ndvd_mul hp₃ (not_dvd_of_prime_ne hp₃ hp₁ h13.symm) np3_2))
    (divisor_adj (by positivity) hp₂ (dvd_mul_right _ _) (dvd_mul_left _ _) (dvd_mul_left _ _)
      (ndvd_mul hp₃ (ndvd_pow hp₃ hp₁ h13.symm) np3_2) ⟨p₁ * p₂, by ring⟩
      (ndvd_mul hp₁ np1_2 np1_3))
    (divisor_adj (by positivity) hp₁ ⟨p₁ * p₂, by ring⟩ ⟨p₂ * p₃, by ring⟩ (dvd_mul_right _ _)
      nsq123 (dvd_mul_left _ _) (ndvd_mul hp₃ (ndvd_pow hp₃ hp₁ h13.symm) np3_2))
    (divisor_adj (by positivity) hp₁ ⟨p₂ * p₃, by ring⟩ ⟨p₁, sq p₁⟩ ⟨p₁ * p₃, by ring⟩
      (ndvd_pow hp₂ hp₁ h12.symm) dvd_rfl nsq123)
    (Or.inr (Or.inr ((c12.pow_left 2).mul_right (c13.pow_left 2)).gcd_eq_one.le))
    (Or.inl ⟨p₁, by ring⟩) (Or.inl ⟨p₁, by ring⟩)
    (Or.inr (Or.inl ⟨p₂, by ring⟩)) (Or.inr (Or.inl ⟨p₃, by ring⟩))

private lemma mem_zpowers_mul_left_of_coprime {G : Type*} [Group G] {x y : G}
    (hcomm : Commute x y) (hcop : Nat.Coprime (orderOf x) (orderOf y))
    (hx0 : orderOf x ≠ 0) (hy0 : orderOf y ≠ 0) : x ∈ Subgroup.zpowers (x * y) := by
  have hpow : (x * y) ^ orderOf y = x ^ orderOf y := by
    rw [hcomm.mul_pow, pow_orderOf_eq_one, mul_one]
  have hord : orderOf (x ^ orderOf y) = orderOf x := by
    rw [orderOf_pow' x hy0, hcop.gcd_eq_one, Nat.div_one]
  have : Finite (Subgroup.zpowers x) := Nat.finite_of_card_ne_zero (by rwa [Nat.card_zpowers])
  have heq : Subgroup.zpowers (x ^ orderOf y) = Subgroup.zpowers x :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (Subgroup.npow_mem_zpowers x _))
      (by rw [Nat.card_zpowers, Nat.card_zpowers, hord])
  exact Subgroup.zpowers_le.mpr (hpow ▸ Subgroup.npow_mem_zpowers (x * y) _)
    (heq ▸ Subgroup.mem_zpowers x)

private lemma mem_zpowers_mul_right_of_coprime {G : Type*} [Group G] {x y : G}
    (hcomm : Commute x y) (hcop : Nat.Coprime (orderOf x) (orderOf y))
    (hx0 : orderOf x ≠ 0) (hy0 : orderOf y ≠ 0) : y ∈ Subgroup.zpowers (x * y) :=
  hcomm.eq ▸ mem_zpowers_mul_left_of_coprime hcomm.symm hcop.symm hy0 hx0

private lemma zpowers_eq_of_prime_mem_zpowers_mul {G : Type*} [Group G] {w a x : G} {p : ℕ}
    (hp : p.Prime) (hw : orderOf w = p) (ha : orderOf a = p) (hcomm : Commute a x)
    (hx_cop : Nat.Coprime p (orderOf x)) (hx0 : orderOf x ≠ 0)
    (hmem : w ∈ Subgroup.zpowers (a * x)) : Subgroup.zpowers w = Subgroup.zpowers a := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hwm : w ^ orderOf x = (a ^ k) ^ orderOf x := by
    calc w ^ orderOf x = ((a * x) ^ k) ^ orderOf x := by rw [hk]
      _ = ((a * x) ^ orderOf x) ^ k := by
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
      _ = (a ^ orderOf x) ^ k := by rw [hcomm.mul_pow, pow_orderOf_eq_one, mul_one]
      _ = (a ^ k) ^ orderOf x := by
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  have hwm_ord : orderOf (w ^ orderOf x) = p := by
    rw [orderOf_pow' w hx0, hw, hx_cop.gcd_eq_one, Nat.div_one]
  have : Finite (Subgroup.zpowers w) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers, hw]; exact hp.ne_zero)
  have : Finite (Subgroup.zpowers a) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers, ha]; exact hp.ne_zero)
  have heq_w : Subgroup.zpowers (w ^ orderOf x) = Subgroup.zpowers w :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (Subgroup.npow_mem_zpowers w _))
      (by rw [Nat.card_zpowers, Nat.card_zpowers, hwm_ord, hw])
  have hw_in_a : w ∈ Subgroup.zpowers a :=
    Subgroup.zpowers_le.mpr (hwm ▸ pow_mem (Subgroup.zpow_mem_zpowers a k) _)
      (heq_w ▸ Subgroup.mem_zpowers w)
  exact Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hw_in_a)
    (by rw [Nat.card_zpowers, Nat.card_zpowers, hw, ha])

private lemma adj_mul_of_primeOrder_ne {G : Type*} [Group G] {a₁ a₂ x : G} {p : ℕ}
    (hp : p.Prime) (ha₁ : orderOf a₁ = p) (ha₂ : orderOf a₂ = p)
    (hne : Subgroup.zpowers a₁ ≠ Subgroup.zpowers a₂) (hc₁ : Commute a₁ x) (hc₂ : Commute a₂ x)
    (hcop : Nat.Coprime p (orderOf x)) (hx1 : x ≠ 1) (hx0 : orderOf x ≠ 0) :
    (undeletedDiffGraph G).Adj (a₁ * x) (a₂ * x) := by
  have hx_1 := mem_zpowers_mul_right_of_coprime hc₁ (ha₁ ▸ hcop) (ha₁ ▸ hp.ne_zero) hx0
  have hx_2 := mem_zpowers_mul_right_of_coprime hc₂ (ha₂ ▸ hcop) (ha₂ ▸ hp.ne_zero) hx0
  have ha₁_1 := mem_zpowers_mul_left_of_coprime hc₁ (ha₁ ▸ hcop) (ha₁ ▸ hp.ne_zero) hx0
  have ha₂_2 := mem_zpowers_mul_left_of_coprime hc₂ (ha₂ ▸ hcop) (ha₂ ▸ hp.ne_zero) hx0
  exact undeletedDiffGraph_adj.mpr
    ⟨fun hbot ↦ hx1 (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_inf.mpr ⟨hx_1, hx_2⟩)),
      fun hm ↦ hne (zpowers_eq_of_prime_mem_zpowers_mul hp ha₁ ha₂ hc₂ hcop hx0
        (Subgroup.zpowers_le.mpr hm ha₁_1)),
      fun hm ↦ hne.symm (zpowers_eq_of_prime_mem_zpowers_mul hp ha₂ ha₁ hc₁ hcop hx0
        (Subgroup.zpowers_le.mpr hm ha₂_2))⟩

private lemma sub_zpowers_inj {G : Type*} [Group G] {H : Subgroup G} {u v : H}
    (h : Subgroup.zpowers (u : G) = Subgroup.zpowers (v : G)) :
    Subgroup.zpowers u = Subgroup.zpowers v := by
  have le_of {a b : H} (hab : Subgroup.zpowers (a : G) ≤ Subgroup.zpowers (b : G)) :
      Subgroup.zpowers a ≤ Subgroup.zpowers b := by
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hab (Subgroup.mem_zpowers (a : G)))
    exact Subgroup.zpowers_le.mpr (Subgroup.mem_zpowers_iff.mpr ⟨m, Subtype.ext hm⟩)
  exact le_antisymm (le_of h.le) (le_of h.ge)

private lemma isCyclic_pi_of_pairwise_coprime {ι : Type*} [Fintype ι] {H : ι → Type*}
    [∀ i, Group (H i)] [∀ i, Finite (H i)] [∀ i, IsCyclic (H i)]
    (hcop : ((Finset.univ : Finset ι) : Set ι).Pairwise
      (Function.onFun IsCoprime fun i ↦ (Nat.card (H i) : ℤ))) : IsCyclic (∀ i, H i) := by
  choose g hg using fun i ↦ IsCyclic.exists_ofOrder_eq_natCard (α := H i)
  have hprod_dvd : (∏ i : ι, Nat.card (H i)) ∣ orderOf g := by
    rw [← Int.natCast_dvd_natCast, Nat.cast_prod]
    exact Finset.prod_dvd_of_coprime hcop fun i _ ↦
      Int.natCast_dvd_natCast.mpr (hg i ▸ orderOf_map_dvd (Pi.evalMonoidHom H i) g)
  have hord_eq : orderOf g = Nat.card (∀ i, H i) :=
    Nat.dvd_antisymm (orderOf_dvd_natCard g) (Nat.card_pi (β := H) ▸ hprod_dvd)
  exact isCyclic_iff_exists_zpowers_eq_top.mpr
    ⟨g, Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord_eq])⟩

private lemma exists_sylow_not_normal_or_not_isCyclic {G : Type*} [Group G] [Finite G]
    (hncyc : ¬ IsCyclic G) :
    ∃ p ∈ groupPrimeDivisors G, ∃ P : Sylow p G, ¬ (P : Subgroup G).Normal ∨ ¬ IsCyclic P := by
  by_contra! hall
  have hn : ∀ {p : ℕ} [Fact p.Prime] (P : Sylow p G), (P : Subgroup G).Normal := by
    intro p hp P
    by_cases hmem : p ∈ (Nat.card G).primeFactors
    · exact (hall p (mem_groupPrimeDivisors_iff.mpr (Nat.mem_primeFactors.mp hmem)) P).1
    · have hndvd : ¬ p ∣ Nat.card G :=
        fun hd ↦ hmem (Nat.mem_primeFactors.mpr ⟨hp.out, hd, Nat.card_pos.ne'⟩)
      have hbot : (P : Subgroup G) = ⊥ := (Subgroup.eq_bot_iff_card _).mpr
        (by rw [Sylow.card_eq_multiplicity, Nat.factorization_eq_zero_of_not_dvd hndvd, pow_zero])
      rw [hbot]; infer_instance
  let e := Sylow.directProductOfNormal hn
  let ps := (Nat.card G).primeFactors
  have : ∀ (p : ps) (P : Sylow p.1 G), IsCyclic P := fun p P ↦
    (hall p.1 (mem_groupPrimeDivisors_iff.mpr (Nat.mem_primeFactors.mp p.2)) P).2
  let _ : ∀ p : ps, Unique (Sylow p.1 G) := fun p ↦
    have : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    Sylow.unique_of_normal default (hn default)
  have : ∀ p : ps, IsCyclic (∀ P : Sylow p.1 G, P) := fun p ↦
    (MulEquiv.piUnique (fun P : Sylow p.1 G ↦ P)).symm.isCyclic.mp inferInstance
  have hcop : ((Finset.univ : Finset ps) : Set ps).Pairwise
      (Function.onFun IsCoprime fun p : ps ↦ (Nat.card (∀ P : Sylow p.1 G, P) : ℤ)) := by
    intro p₁ _ p₂ _ hne
    have : Fact p₁.1.Prime := ⟨Nat.prime_of_mem_primeFactors p₁.2⟩
    have : Fact p₂.1.Prime := ⟨Nat.prime_of_mem_primeFactors p₂.2⟩
    let P₁ : Sylow p₁.1 G := default; let P₂ : Sylow p₂.1 G := default
    have hc₁ : Nat.card (∀ P : Sylow p₁.1 G, P) = Nat.card P₁ :=
      Nat.card_congr (Equiv.piUnique (fun P : Sylow p₁.1 G ↦ P))
    have hc₂ : Nat.card (∀ P : Sylow p₂.1 G, P) = Nat.card P₂ :=
      Nat.card_congr (Equiv.piUnique (fun P : Sylow p₂.1 G ↦ P))
    change IsCoprime (Nat.card (∀ P : Sylow p₁.1 G, P) : ℤ) (Nat.card (∀ P : Sylow p₂.1 G, P) : ℤ)
    rw [hc₁, hc₂, Nat.isCoprime_iff_coprime]
    exact IsPGroup.coprime_card_of_ne p₁.1 p₂.1 (Subtype.coe_ne_coe.mpr hne) _ _
      P₁.isPGroup P₂.isPGroup
  exact hncyc (e.isCyclic.mp (isCyclic_pi_of_pairwise_coprime hcop))

private lemma exists_three_primeOrder_of_primeOrderSubgroups {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (h3 : 3 ≤ Nat.card (Group.primeOrderSubgroups p G)) :
    ∃ a₁ a₂ a₃ : G, orderOf a₁ = p ∧ orderOf a₂ = p ∧ orderOf a₃ = p ∧
      Subgroup.zpowers a₁ ≠ Subgroup.zpowers a₂ ∧
      Subgroup.zpowers a₂ ≠ Subgroup.zpowers a₃ ∧
      Subgroup.zpowers a₁ ≠ Subgroup.zpowers a₃ := by
  classical
  have : Finite (Group.primeOrderSubgroups p G) := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype (Group.primeOrderSubgroups p G) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ] at h3
  obtain ⟨s, _, hs_card⟩ := Finset.exists_subset_card_eq h3
  obtain ⟨K₁, K₂, K₃, h12, h13, h23, _⟩ := Finset.card_eq_three.mp hs_card
  have gen (K : Group.primeOrderSubgroups p G) :
      ∃ a : G, orderOf a = p ∧ K.1 = Subgroup.zpowers a := by
    have hcard : Nat.card K.1 = p := Group.mem_primeOrderSubgroups_iff.mp K.2
    have : Finite K.1 := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hp.ne_zero)
    obtain ⟨a, ha⟩ := isCyclic_iff_exists_zpowers_eq_top.mp
      (@isCyclic_of_prime_card K.1 _ p ⟨hp⟩ hcard)
    have ho : orderOf a.1 = p := by
      rw [Subgroup.orderOf_coe, ← Nat.card_zpowers, ha, Subgroup.card_top, hcard]
    exact ⟨a.1, ho, (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr a.2)
      (by rw [Nat.card_zpowers, ho, hcard])).symm⟩
  obtain ⟨a₁, ha₁, hK₁⟩ := gen K₁; obtain ⟨a₂, ha₂, hK₂⟩ := gen K₂; obtain ⟨a₃, ha₃, hK₃⟩ := gen K₃
  exact ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃,
    fun h ↦ h12 (Subtype.ext (hK₁.trans (h.trans hK₂.symm))),
    fun h ↦ h23 (Subtype.ext (hK₂.trans (h.trans hK₃.symm))),
    fun h ↦ h13 (Subtype.ext (hK₁.trans (h.trans hK₃.symm)))⟩

end GroupArithmeticHelpers

/-! ### 3. Perfectness on Finite Nilpotent Groups (Theorem 6.1, Prop. 6.2, Lemmas 6.3–6.4) -/

section Perfectness

/-- If `G` is a finite nilpotent group with at least four prime divisors (`4 ≤ |π(G)|`), then
`diffGraph G` is not perfect. -/
theorem not_isPerfect_diffGraph_of_isNilpotent_four_le {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] (hcard : 4 ≤ (groupPrimeDivisors G).card) :
    ¬ (diffGraph G).IsPerfect := by
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨p₁, hp₁_s⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  obtain ⟨p₂, p₃, p₄, h23, h24, h34, hs_eq⟩ := Finset.card_eq_three.mp
    (by rw [Finset.card_erase_of_mem hp₁_s, hs_card] : (s.erase p₁).card = 3)
  have hp₂_e : p₂ ∈ s.erase p₁ := hs_eq ▸ Finset.mem_insert_self _ _
  have hp₃_e : p₃ ∈ s.erase p₁ := hs_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hp₄_e : p₄ ∈ s.erase p₁ := hs_eq ▸ Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have h12 : p₁ ≠ p₂ := (Finset.ne_of_mem_erase hp₂_e).symm
  have h13 : p₁ ≠ p₃ := (Finset.ne_of_mem_erase hp₃_e).symm
  have h14 : p₁ ≠ p₄ := (Finset.ne_of_mem_erase hp₄_e).symm
  have mp (q : ℕ) (hq : q ∈ s) : q.Prime ∧ q ∣ Nat.card G :=
    let ⟨h1, h2, _⟩ := mem_groupPrimeDivisors_iff.mp (hs_sub hq); ⟨h1, h2⟩
  obtain ⟨hp₁, hd₁⟩ := mp p₁ hp₁_s; obtain ⟨hp₂, hd₂⟩ := mp p₂ (Finset.mem_of_mem_erase hp₂_e)
  obtain ⟨hp₃, hd₃⟩ := mp p₃ (Finset.mem_of_mem_erase hp₃_e)
  obtain ⟨hp₄, hd₄⟩ := mp p₄ (Finset.mem_of_mem_erase hp₄_e)
  have := hp₁.pos; have := hp₂.pos; have := hp₃.pos; have := hp₄.pos
  have : Fact p₁.Prime := ⟨hp₁⟩; have : Fact p₂.Prime := ⟨hp₂⟩
  have : Fact p₃.Prime := ⟨hp₃⟩; have : Fact p₄.Prime := ⟨hp₄⟩
  obtain ⟨x₁, hx₁⟩ := exists_prime_orderOf_dvd_card' (G := G) p₁ hd₁
  obtain ⟨x₂, hx₂⟩ := exists_prime_orderOf_dvd_card' (G := G) p₂ hd₂
  obtain ⟨x₃, hx₃⟩ := exists_prime_orderOf_dvd_card' (G := G) p₃ hd₃
  obtain ⟨x₄, hx₄⟩ := exists_prime_orderOf_dvd_card' (G := G) p₄ hd₄
  have c12 := coprime_of_prime_ne hp₁ hp₂ h12; have c13 := coprime_of_prime_ne hp₁ hp₃ h13
  have c14 := coprime_of_prime_ne hp₁ hp₄ h14; have c23 := coprime_of_prime_ne hp₂ hp₃ h23
  have c24 := coprime_of_prime_ne hp₂ hp₄ h24; have c34 := coprime_of_prime_ne hp₃ hp₄ h34
  have cm12 : Commute x₁ x₂ := Group.IsNilpotent.commute_of_orderOf_coprime (by rwa [hx₁, hx₂])
  have cm13 : Commute x₁ x₃ := Group.IsNilpotent.commute_of_orderOf_coprime (by rwa [hx₁, hx₃])
  have cm14 : Commute x₁ x₄ := Group.IsNilpotent.commute_of_orderOf_coprime (by rwa [hx₁, hx₄])
  have cm23 : Commute x₂ x₃ := Group.IsNilpotent.commute_of_orderOf_coprime (by rwa [hx₂, hx₃])
  have cm24 : Commute x₂ x₄ := Group.IsNilpotent.commute_of_orderOf_coprime (by rwa [hx₂, hx₄])
  have cm34 : Commute x₃ x₄ := Group.IsNilpotent.commute_of_orderOf_coprime (by rwa [hx₃, hx₄])
  have ho12 : orderOf (x₁ * x₂) = p₁ * p₂ := by
    rw [cm12.orderOf_mul_eq_mul_orderOf_of_coprime (by rwa [hx₁, hx₂]), hx₁, hx₂]
  have ho123 : orderOf (x₁ * x₂ * x₃) = p₁ * p₂ * p₃ := by
    rw [(cm13.mul_left cm23).orderOf_mul_eq_mul_orderOf_of_coprime
      (by rw [ho12, hx₃]; exact c13.mul_left c23), ho12, hx₃]
  have ho1234 : orderOf (x₁ * x₂ * x₃ * x₄) = p₁ * p₂ * p₃ * p₄ := by
    rw [((cm14.mul_left cm24).mul_left cm34).orderOf_mul_eq_mul_orderOf_of_coprime
      (by rw [ho123, hx₄]; exact (c14.mul_left c24).mul_left c34), ho123, hx₄]
  let H := Subgroup.zpowers (x₁ * x₂ * x₃ * x₄)
  have hcardH : Nat.card H = p₁ * p₂ * p₃ * p₄ := (Nat.card_zpowers _).trans ho1234
  have np1_3 := not_dvd_of_prime_ne hp₁ hp₃ h13; have np1_4 := not_dvd_of_prime_ne hp₁ hp₄ h14
  have np2_1 := not_dvd_of_prime_ne hp₂ hp₁ h12.symm; have np2_3 := not_dvd_of_prime_ne hp₂ hp₃ h23
  have np2_4 := not_dvd_of_prime_ne hp₂ hp₄ h24; have np3_1 := not_dvd_of_prime_ne hp₃ hp₁ h13.symm
  have np3_2 := not_dvd_of_prime_ne hp₃ hp₂ h23.symm
  have np4_1 := not_dvd_of_prime_ne hp₄ hp₁ h14.symm
  have np4_2 := not_dvd_of_prime_ne hp₄ hp₂ h24.symm
  have np4_3 := not_dvd_of_prime_ne hp₄ hp₃ h34.symm
  intro hperf
  exact cyclic_induced_cycle_five_of_divisors (G := H)
    (d₀ := p₁ * p₂) (d₁ := p₁ * p₃) (d₂ := p₃ * p₄) (d₃ := p₁ * p₂ * p₃) (d₄ := p₁ * p₃ * p₄)
    ⟨by positivity, hcardH ▸ ⟨p₃ * p₄, by ring⟩⟩ ⟨by positivity, hcardH ▸ ⟨p₂ * p₄, by ring⟩⟩
    ⟨by positivity, hcardH ▸ ⟨p₁ * p₂, by ring⟩⟩ ⟨by positivity, hcardH ▸ ⟨p₄, by ring⟩⟩
    ⟨by positivity, hcardH ▸ ⟨p₂, by ring⟩⟩
    (divisor_adj (by positivity) hp₁ (dvd_mul_right _ _) (dvd_mul_right _ _) (dvd_mul_left _ _)
      (ndvd_mul hp₂ np2_1 np2_3) (dvd_mul_left _ _) (ndvd_mul hp₃ np3_1 np3_2))
    (divisor_adj (by positivity) hp₃ (dvd_mul_left _ _) (dvd_mul_right _ _) (dvd_mul_right _ _)
      (ndvd_mul hp₁ np1_3 np1_4) (dvd_mul_left _ _) (ndvd_mul hp₄ np4_1 np4_3))
    (divisor_adj (by positivity) hp₃ (dvd_mul_right _ _) (dvd_mul_left _ _) (dvd_mul_left _ _)
      (ndvd_mul hp₄ (ndvd_mul hp₄ np4_1 np4_2) np4_3) ⟨p₂ * p₃, by ring⟩
      (ndvd_mul hp₁ np1_3 np1_4))
    (divisor_adj (by positivity) hp₁ ⟨p₂ * p₃, by ring⟩ ⟨p₃ * p₄, by ring⟩ ⟨p₁ * p₃, by ring⟩
      (ndvd_mul hp₂ (ndvd_mul hp₂ np2_1 np2_3) np2_4) (dvd_mul_left _ _)
      (ndvd_mul hp₄ (ndvd_mul hp₄ np4_1 np4_2) np4_3))
    (divisor_adj (by positivity) hp₁ ⟨p₃ * p₄, by ring⟩ (dvd_mul_right _ _) ⟨p₁ * p₄, by ring⟩
      (ndvd_mul hp₃ np3_1 np3_2) (dvd_mul_left _ _)
      (ndvd_mul hp₂ (ndvd_mul hp₂ np2_1 np2_3) np2_4))
    (Or.inr (Or.inr ((c13.mul_right c14).mul_left (c23.mul_right c24)).gcd_eq_one.le))
    (Or.inl ⟨p₂, by ring⟩) (Or.inl ⟨p₁, by ring⟩)
    (Or.inr (Or.inl ⟨p₃, by ring⟩)) (Or.inr (Or.inl ⟨p₄, by ring⟩))
    ((subgroupDiffGraphEmbedding H).isPerfect hperf)

/-- Counterexample on `QuaternionGroup 2 × Multiplicative (ZMod 3) × Multiplicative (ZMod 5)`:
a finite non-cyclic nilpotent group with three prime divisors can have at most one subgroup of
order `p` for every prime `p`. -/
theorem nilpotent_noncyclic_three_primes_subsingleton_primeOrderSubgroups :
    let G := QuaternionGroup 2 × Multiplicative (ZMod 3) × Multiplicative (ZMod 5)
    Group.IsNilpotent G ∧ ¬ IsCyclic G ∧ (groupPrimeDivisors G).card = 3 ∧
      ∀ p : ℕ, p.Prime → Nat.card (Group.primeOrderSubgroups p G) ≤ 1 := by
  let G := QuaternionGroup 2 × Multiplicative (ZMod 3) × Multiplicative (ZMod 5)
  have : Group.IsNilpotent (QuaternionGroup 2) := (QuaternionGroup.isNilpotent_iff 2).mpr ⟨1, rfl⟩
  have hncyc : ¬ IsCyclic G := fun hcyc ↦ absurd ((QuaternionGroup.isCyclic_iff (n := 2)).mp
    (isCyclic_of_surjective
      (MonoidHom.fst (QuaternionGroup 2) (Multiplicative (ZMod 3) × Multiplicative (ZMod 5)))
      Prod.fst_surjective)) (by decide)
  have hcardQ : Nat.card (QuaternionGroup 2) = 8 := by rw [QuaternionGroup.nat_card]
  have hcard3 : Nat.card (Multiplicative (ZMod 3)) = 3 :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 3)
  have hcard5 : Nat.card (Multiplicative (ZMod 5)) = 5 :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 5)
  have hcardG : Nat.card G = 120 := by
    change Nat.card (QuaternionGroup 2 × Multiplicative (ZMod 3) × Multiplicative (ZMod 5)) = 120
    rw [Nat.card_prod, Nat.card_prod, hcardQ, hcard3, hcard5]
  have hpf : (120 : ℕ).primeFactors = {2, 3, 5} := by
    ext p; simp only [Nat.mem_primeFactors, ne_eq, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hp, hd, _⟩ ↦ ?_, ?_⟩
    · have := Nat.le_of_dvd (by decide) hd; interval_cases p <;> simp_all +decide
    · rintro (rfl | rfl | rfl) <;> exact ⟨by decide, by decide, by decide⟩
  refine ⟨inferInstance, hncyc, by rw [groupPrimeDivisors_def, hcardG, hpf]; decide, fun p hp ↦ ?_⟩
  have : Finite (Group.primeOrderSubgroups p G) := Subtype.finite
  refine Finite.card_le_one_iff_subsingleton.mpr
    ⟨fun ⟨H₁, hH₁⟩ ⟨H₂, hH₂⟩ ↦ Subtype.ext (show H₁ = H₂ from ?_)⟩
  have hc₁ : Nat.card H₁ = p := Group.mem_primeOrderSubgroups_iff.mp hH₁
  have hc₂ : Nat.card H₂ = p := Group.mem_primeOrderSubgroups_iff.mp hH₂
  have hp_mem : p = 2 ∨ p = 3 ∨ p = 5 := by
    have hm : p ∈ (120 : ℕ).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hcardG ▸ hc₁ ▸ H₁.card_subgroup_dvd_card, by decide⟩
    simpa only [hpf, Finset.mem_insert, Finset.mem_singleton] using hm
  have eq_zpow {H : Subgroup G} (hc : Nat.card H = p) : ∃ x : G, orderOf x = p ∧
      H = Subgroup.zpowers x := by
    obtain ⟨a, ha⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (@isCyclic_of_prime_card H _ p ⟨hp⟩ hc)
    have ho : orderOf a.1 = p := by
      rw [Subgroup.orderOf_coe, ← Nat.card_zpowers, ha, Subgroup.card_top, hc]
    exact ⟨a.1, ho, (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr a.2)
      (by rw [Nat.card_zpowers, ho, hc])).symm⟩
  obtain ⟨x₁, hx₁, hH₁_eq⟩ := eq_zpow hc₁; obtain ⟨x₂, hx₂, hH₂_eq⟩ := eq_zpow hc₂
  rw [hH₁_eq, hH₂_eq]
  have proj_one (A : Type) [Group A] [Finite A] (f : G →* A) (x : G) (hx : orderOf x = p)
      (hcop : Nat.Coprime p (Nat.card A)) : f x = 1 :=
    orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop (hx ▸ orderOf_map_dvd f x)
      (orderOf_dvd_natCard (f x)))
  let f₁ : G →* QuaternionGroup 2 := MonoidHom.fst _ _
  let f₂ : G →* Multiplicative (ZMod 3) := (MonoidHom.fst _ _).comp (MonoidHom.snd _ _)
  let f₃ : G →* Multiplicative (ZMod 5) := (MonoidHom.snd _ _).comp (MonoidHom.snd _ _)
  have zmod_pow {n : ℕ} [NeZero n] (u : Multiplicative (ZMod n)) :
      (Multiplicative.ofAdd (1 : ZMod n)) ^ (Multiplicative.toAdd u).val = u :=
    Multiplicative.toAdd.injective (by simp [toAdd_pow])
  rcases hp_mem with rfl | rfl | rfl
  · have uniq2 (x : G) (hx : orderOf x = 2) : x = (.a 2, 1, 1) := by
      have hy : x.2.1 = 1 := proj_one _ f₂ x hx (by rw [hcard3]; decide)
      have hz : x.2.2 = 1 := proj_one _ f₃ x hx (by rw [hcard5]; decide)
      have hq1 : x.1 ≠ 1 := fun hq ↦ by
        have hx1 : x = 1 := Prod.ext hq (Prod.ext hy hz)
        rw [hx1, orderOf_one] at hx; omega
      have hdvd2 : orderOf x.1 ∣ 2 := by have h := orderOf_map_dvd f₁ x; rwa [hx] at h
      have hq2 : orderOf x.1 = 2 :=
        ((Nat.prime_two.dvd_iff_eq (mt orderOf_eq_one_iff.mp hq1)).mp hdvd2).symm
      exact Prod.ext ((QuaternionGroup.orderOf_eq_two_iff (by decide)).mp hq2) (Prod.ext hy hz)
    rw [uniq2 x₁ hx₁, uniq2 x₂ hx₂]
  · have : Fact (Nat.Prime 3) := ⟨hp⟩
    let g₃ : G := (1, .ofAdd 1, 1)
    have hg₃ : orderOf g₃ = 3 := orderOf_eq_prime
      (by
        change ((1 : QuaternionGroup 2) ^ 3, (.ofAdd 1 : Multiplicative (ZMod 3)) ^ 3,
          (1 : Multiplicative (ZMod 5)) ^ 3) = (1, 1, 1)
        exact Prod.ext (one_pow 3) (Prod.ext
          (Multiplicative.toAdd.injective (by simp [toAdd_pow]; rfl)) (one_pow 3)))
      (fun h ↦ one_ne_zero (α := ZMod 3) (congrArg (fun u : G ↦ Multiplicative.toAdd u.2.1) h))
    have eq3 (x : G) (hx : orderOf x = 3) : Subgroup.zpowers x = Subgroup.zpowers g₃ := by
      have hmem : x ∈ Subgroup.zpowers g₃ := Subgroup.mem_zpowers_iff.mpr
        ⟨(Multiplicative.toAdd x.2.1).val, by
          rw [zpow_natCast]
          change ((1 : QuaternionGroup 2) ^ _, (.ofAdd 1 : Multiplicative (ZMod 3)) ^ _,
            (1 : Multiplicative (ZMod 5)) ^ _) = x
          exact Prod.ext ((one_pow _).trans (proj_one _ f₁ x hx (by rw [hcardQ]; decide)).symm)
            (Prod.ext (zmod_pow x.2.1)
              ((one_pow _).trans (proj_one _ f₃ x hx (by rw [hcard5]; decide)).symm))⟩
      exact Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hmem)
        (by rw [Nat.card_zpowers, Nat.card_zpowers, hx, hg₃])
    exact (eq3 x₁ hx₁).trans (eq3 x₂ hx₂).symm
  · have : Fact (Nat.Prime 5) := ⟨hp⟩
    let g₅ : G := (1, 1, .ofAdd 1)
    have hg₅ : orderOf g₅ = 5 := orderOf_eq_prime
      (by
        change ((1 : QuaternionGroup 2) ^ 5, (1 : Multiplicative (ZMod 3)) ^ 5,
          (.ofAdd 1 : Multiplicative (ZMod 5)) ^ 5) = (1, 1, 1)
        exact Prod.ext (one_pow 5) (Prod.ext (one_pow 5)
          (Multiplicative.toAdd.injective (by simp [toAdd_pow]; rfl))))
      (fun h ↦ one_ne_zero (α := ZMod 5) (congrArg (fun u : G ↦ Multiplicative.toAdd u.2.2) h))
    have eq5 (x : G) (hx : orderOf x = 5) : Subgroup.zpowers x = Subgroup.zpowers g₅ := by
      have hmem : x ∈ Subgroup.zpowers g₅ := Subgroup.mem_zpowers_iff.mpr
        ⟨(Multiplicative.toAdd x.2.2).val, by
          rw [zpow_natCast]
          change ((1 : QuaternionGroup 2) ^ _, (1 : Multiplicative (ZMod 3)) ^ _,
            (.ofAdd 1 : Multiplicative (ZMod 5)) ^ _) = x
          exact Prod.ext ((one_pow _).trans (proj_one _ f₁ x hx (by rw [hcardQ]; decide)).symm)
            (Prod.ext ((one_pow _).trans (proj_one _ f₂ x hx (by rw [hcard3]; decide)).symm)
              (zmod_pow x.2.2))⟩
      exact Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hmem)
        (by rw [Nat.card_zpowers, Nat.card_zpowers, hx, hg₅])
    exact (eq5 x₁ hx₁).trans (eq5 x₂ hx₂).symm

private lemma not_isPerfect_of_three_primeOrder_and_two_primes {G : Type*} [Group G]
    {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime)
    (h12 : p₁ ≠ p₂) (h23 : p₂ ≠ p₃) (h13 : p₁ ≠ p₃) {a₁ a₂ a₃ b c : G}
    (ha₁ : orderOf a₁ = p₁) (ha₂ : orderOf a₂ = p₁) (ha₃ : orderOf a₃ = p₁)
    (hb : orderOf b = p₂) (hc : orderOf c = p₃)
    (hza12 : Subgroup.zpowers a₁ ≠ Subgroup.zpowers a₂)
    (hza23 : Subgroup.zpowers a₂ ≠ Subgroup.zpowers a₃)
    (hza13 : Subgroup.zpowers a₁ ≠ Subgroup.zpowers a₃)
    (hcb₁ : Commute a₁ b) (hcb₂ : Commute a₂ b) (hcc₁ : Commute a₁ c)
    (hcc₃ : Commute a₃ c) (hcbc : Commute b c) : ¬ (diffGraph G).IsPerfect := by
  have := hp₁.pos; have := hp₂.pos; have := hp₃.pos
  have c12 := coprime_of_prime_ne hp₁ hp₂ h12; have c23 := coprime_of_prime_ne hp₂ hp₃ h23
  have c13 := coprime_of_prime_ne hp₁ hp₃ h13
  let v₀ := a₁ * b; let v₁ := a₂ * b; let v₂ := a₁ * (b * c); let v₃ := a₃ * c; let v₄ := a₁ * c
  have ho_bc : orderOf (b * c) = p₂ * p₃ := by
    rw [hcbc.orderOf_mul_eq_mul_orderOf_of_coprime (by rwa [hb, hc]), hb, hc]
  have ho₀ : orderOf v₀ = p₁ * p₂ := by
    rw [hcb₁.orderOf_mul_eq_mul_orderOf_of_coprime (by rwa [ha₁, hb]), ha₁, hb]
  have ho₁ : orderOf v₁ = p₁ * p₂ := by
    rw [hcb₂.orderOf_mul_eq_mul_orderOf_of_coprime (by rwa [ha₂, hb]), ha₂, hb]
  have ho₂ : orderOf v₂ = p₁ * (p₂ * p₃) := by
    rw [(hcb₁.mul_right hcc₁).orderOf_mul_eq_mul_orderOf_of_coprime
      (by rw [ha₁, ho_bc]; exact c12.mul_right c13), ha₁, ho_bc]
  have ho₃ : orderOf v₃ = p₁ * p₃ := by
    rw [hcc₃.orderOf_mul_eq_mul_orderOf_of_coprime (by rwa [ha₃, hc]), ha₃, hc]
  have ho₄ : orderOf v₄ = p₁ * p₃ := by
    rw [hcc₁.orderOf_mul_eq_mul_orderOf_of_coprime (by rwa [ha₁, hc]), ha₁, hc]
  have ha₁_v₀ := mem_zpowers_mul_left_of_coprime hcb₁ (by rwa [ha₁, hb])
    (ha₁ ▸ hp₁.ne_zero) (hb ▸ hp₂.ne_zero)
  have ha₂_v₁ := mem_zpowers_mul_left_of_coprime hcb₂ (by rwa [ha₂, hb])
    (ha₂ ▸ hp₁.ne_zero) (hb ▸ hp₂.ne_zero)
  have hb_v₁ := mem_zpowers_mul_right_of_coprime hcb₂ (by rwa [ha₂, hb])
    (ha₂ ▸ hp₁.ne_zero) (hb ▸ hp₂.ne_zero)
  have ha₃_v₃ := mem_zpowers_mul_left_of_coprime hcc₃ (by rwa [ha₃, hc])
    (ha₃ ▸ hp₁.ne_zero) (hc ▸ hp₃.ne_zero)
  have hc_v₃ := mem_zpowers_mul_right_of_coprime hcc₃ (by rwa [ha₃, hc])
    (ha₃ ▸ hp₁.ne_zero) (hc ▸ hp₃.ne_zero)
  have ha₁_v₄ := mem_zpowers_mul_left_of_coprime hcc₁ (by rwa [ha₁, hc])
    (ha₁ ▸ hp₁.ne_zero) (hc ▸ hp₃.ne_zero)
  have hbc_v₂ := mem_zpowers_mul_right_of_coprime (hcb₁.mul_right hcc₁)
    (by rw [ha₁, ho_bc]; exact c12.mul_right c13) (ha₁ ▸ hp₁.ne_zero) (ho_bc ▸ by positivity)
  have hb_v₂ : b ∈ Subgroup.zpowers v₂ := Subgroup.zpowers_le.mpr hbc_v₂
    (mem_zpowers_mul_left_of_coprime hcbc (by rwa [hb, hc]) (hb ▸ hp₂.ne_zero) (hc ▸ hp₃.ne_zero))
  have hc_v₂ : c ∈ Subgroup.zpowers v₂ := Subgroup.zpowers_le.mpr hbc_v₂
    (mem_zpowers_mul_right_of_coprime hcbc (by rwa [hb, hc]) (hb ▸ hp₂.ne_zero) (hc ▸ hp₃.ne_zero))
  have inf_ne {x y w : G} (hw1 : w ≠ 1) (hx : w ∈ Subgroup.zpowers x)
      (hy : w ∈ Subgroup.zpowers y) : Subgroup.zpowers x ⊓ Subgroup.zpowers y ≠ ⊥ :=
    fun hbot ↦ hw1 (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_inf.mpr ⟨hx, hy⟩))
  have hb1 : b ≠ 1 := fun h ↦ hp₂.ne_one (by rw [h, orderOf_one] at hb; exact hb.symm)
  have hc1 : c ≠ 1 := fun h ↦ hp₃.ne_one (by rw [h, orderOf_one] at hc; exact hc.symm)
  have ha₁1 : a₁ ≠ 1 := fun h ↦ hp₁.ne_one (by rw [h, orderOf_one] at ha₁; exact ha₁.symm)
  have hnd (x y : G) {q : ℕ} (hq : q ∣ orderOf x) (hnq : ¬ q ∣ orderOf y) :
      x ∉ Subgroup.zpowers y := fun hm ↦ hnq (hq.trans (orderOf_dvd_of_mem_zpowers hm))
  have inf_bot {ai aj : G} (hai : orderOf ai = p₁) (haj : orderOf aj = p₁)
      (hne_ij : Subgroup.zpowers ai ≠ Subgroup.zpowers aj)
      (hci : Commute ai b) (hcj : Commute aj c) :
      Subgroup.zpowers (ai * b) ⊓ Subgroup.zpowers (aj * c) = ⊥ := by
    rw [eq_bot_iff]; intro w hw; rw [Subgroup.mem_inf] at hw; obtain ⟨hw₁, hw₂⟩ := hw
    rw [Subgroup.mem_bot]; by_contra hw1
    have ho_ib : orderOf (ai * b) = p₁ * p₂ := by
      rw [hci.orderOf_mul_eq_mul_orderOf_of_coprime (by rwa [hai, hb]), hai, hb]
    have ho_jc : orderOf (aj * c) = p₁ * p₃ := by
      rw [hcj.orderOf_mul_eq_mul_orderOf_of_coprime (by rwa [haj, hc]), haj, hc]
    have hd₁ : orderOf w ∣ p₁ * p₂ := ho_ib ▸ orderOf_dvd_of_mem_zpowers hw₁
    have hd₂ : orderOf w ∣ p₁ * p₃ := ho_jc ▸ orderOf_dvd_of_mem_zpowers hw₂
    have hwp : orderOf w = p₁ := ((hp₁.dvd_iff_eq (mt orderOf_eq_one_iff.mp hw1)).mp
      ((by rw [Nat.gcd_mul_left, c23.gcd_eq_one, mul_one] :
        Nat.gcd (p₁ * p₂) (p₁ * p₃) = p₁) ▸ Nat.dvd_gcd hd₁ hd₂)).symm
    exact hne_ij ((zpowers_eq_of_prime_mem_zpowers_mul hp₁ hwp hai hci (hb ▸ c12)
      (hb ▸ hp₂.ne_zero) hw₁).symm.trans
      (zpowers_eq_of_prime_mem_zpowers_mul hp₁ hwp haj hcj (hc ▸ c13) (hc ▸ hp₃.ne_zero) hw₂))
  refine not_isPerfect_of_induced_cycle_five (v₀ := v₀) (v₁ := v₁) (v₂ := v₂) (v₃ := v₃) (v₄ := v₄)
    (adj_mul_of_primeOrder_ne hp₁ ha₁ ha₂ hza12 hcb₁ hcb₂ (hb ▸ c12) hb1 (hb ▸ hp₂.ne_zero))
    ?_ ?_
    (adj_mul_of_primeOrder_ne hp₁ ha₃ ha₁ hza13.symm hcc₃ hcc₁ (hc ▸ c13) hc1 (hc ▸ hp₃.ne_zero))
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact undeletedDiffGraph_adj.mpr ⟨inf_ne hb1 hb_v₁ hb_v₂, fun hm ↦ hza12.symm
      (zpowers_eq_of_prime_mem_zpowers_mul hp₁ ha₂ ha₁ (hcb₁.mul_right hcc₁)
        (ho_bc ▸ c12.mul_right c13) (ho_bc ▸ by positivity) (Subgroup.zpowers_le.mpr hm ha₂_v₁)),
      hnd v₂ v₁ (ho₂ ▸ ⟨p₁ * p₂, by ring⟩) (ho₁ ▸ ndvd_mul hp₃
        (not_dvd_of_prime_ne hp₃ hp₁ h13.symm) (not_dvd_of_prime_ne hp₃ hp₂ h23.symm))⟩
  · exact undeletedDiffGraph_adj.mpr ⟨inf_ne hc1 hc_v₂ hc_v₃,
      hnd v₂ v₃ (ho₂ ▸ ⟨p₁ * p₃, by ring⟩) (ho₃ ▸ ndvd_mul hp₂
        (not_dvd_of_prime_ne hp₂ hp₁ h12.symm) (not_dvd_of_prime_ne hp₂ hp₃ h23)),
      fun hm ↦ hza13.symm (zpowers_eq_of_prime_mem_zpowers_mul hp₁ ha₃ ha₁ (hcb₁.mul_right hcc₁)
        (ho_bc ▸ c12.mul_right c13) (ho_bc ▸ by positivity) (Subgroup.zpowers_le.mpr hm ha₃_v₃))⟩
  · exact undeletedDiffGraph_adj.mpr ⟨inf_ne ha₁1 ha₁_v₄ ha₁_v₀,
      hnd v₄ v₀ (ho₄ ▸ dvd_mul_left p₃ p₁) (ho₀ ▸ ndvd_mul hp₃
        (not_dvd_of_prime_ne hp₃ hp₁ h13.symm) (not_dvd_of_prime_ne hp₃ hp₂ h23.symm)),
      hnd v₀ v₄ (ho₀ ▸ dvd_mul_left p₂ p₁) (ho₄ ▸ ndvd_mul hp₂
        (not_dvd_of_prime_ne hp₂ hp₁ h12.symm) (not_dvd_of_prime_ne hp₂ hp₃ h23))⟩
  · rw [undeletedDiffGraph_adj]; intro ⟨_, hnot, _⟩
    have heq : v₂ = v₀ * c := (mul_assoc a₁ b c).symm
    exact hnot (heq ▸ mem_zpowers_mul_left_of_coprime (hcc₁.mul_left hcbc)
      (by rw [ho₀, hc]; exact c13.mul_left c23) (ho₀ ▸ by positivity) (hc ▸ hp₃.ne_zero))
  · rw [undeletedDiffGraph_adj]; exact fun ⟨hinf, _, _⟩ ↦ hinf (inf_bot ha₂ ha₃ hza23 hcb₂ hcc₃)
  · rw [undeletedDiffGraph_adj]; intro ⟨_, _, hnot⟩
    have heq : v₂ = v₄ * b := (congrArg (a₁ * ·) hcbc.eq).trans (mul_assoc a₁ c b).symm
    exact hnot (heq ▸ mem_zpowers_mul_left_of_coprime (hcb₁.mul_left hcbc.symm)
      (by rw [ho₄, hb]; exact c12.mul_left c23.symm) (ho₄ ▸ by positivity) (hb ▸ hp₂.ne_zero))
  · rw [undeletedDiffGraph_adj]; intro ⟨hinf, _, _⟩
    rw [inf_comm] at hinf; exact hinf (inf_bot ha₁ ha₃ hza13 hcb₁ hcc₃)
  · rw [undeletedDiffGraph_adj]; intro ⟨hinf, _, _⟩
    rw [inf_comm] at hinf; exact hinf (inf_bot ha₂ ha₁ hza12.symm hcb₂ hcc₁)

/-- If `G` is a finite non-cyclic nilpotent group with `(groupPrimeDivisors G).card = 3`, then
`diffGraph G` is not perfect. -/
theorem not_isPerfect_diffGraph_of_isNilpotent_not_isCyclic {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] (hncyc : ¬ IsCyclic G) (hcard : (groupPrimeDivisors G).card = 3) :
    ¬ (diffGraph G).IsPerfect := by
  obtain ⟨p₁, hp₁_mem, P, hP_or⟩ := exists_sylow_not_normal_or_not_isCyclic hncyc
  obtain ⟨hp₁, -, -⟩ := mem_groupPrimeDivisors_iff.mp hp₁_mem
  have : Fact p₁.Prime := ⟨hp₁⟩
  have hP_ncyc : ¬ IsCyclic P := hP_or.resolve_left (not_not.mpr inferInstance)
  obtain ⟨p₂, p₃, h23, hs_eq⟩ := Finset.card_eq_two.mp
    (by rw [Finset.card_erase_of_mem hp₁_mem, hcard] : ((groupPrimeDivisors G).erase p₁).card = 2)
  have hp₂_mem : p₂ ∈ (groupPrimeDivisors G).erase p₁ := hs_eq ▸ Finset.mem_insert_self _ _
  have hp₃_mem : p₃ ∈ (groupPrimeDivisors G).erase p₁ :=
    hs_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have h12 : p₁ ≠ p₂ := (Finset.ne_of_mem_erase hp₂_mem).symm
  have h13 : p₁ ≠ p₃ := (Finset.ne_of_mem_erase hp₃_mem).symm
  obtain ⟨hp₂, hd₂, -⟩ := mem_groupPrimeDivisors_iff.mp (Finset.mem_of_mem_erase hp₂_mem)
  obtain ⟨hp₃, hd₃, -⟩ := mem_groupPrimeDivisors_iff.mp (Finset.mem_of_mem_erase hp₃_mem)
  have : Fact p₂.Prime := ⟨hp₂⟩; have : Fact p₃.Prime := ⟨hp₃⟩
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := G) p₂ hd₂
  obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' (G := G) p₃ hd₃
  have hcbc : Commute b c := Group.IsNilpotent.commute_of_orderOf_coprime
    (by rw [hb, hc]; exact coprime_of_prime_ne hp₂ hp₃ h23)
  by_cases hgq : Group.IsGeneralizedQuaternion P
  · obtain ⟨k, _, ⟨e⟩⟩ := Group.isGeneralizedQuaternion_iff_exists_pos.mp hgq
    have hp₁_eq_2 : p₁ = 2 := by
      have hcP : Nat.card P = 2 ^ (k + 2) :=
        (Nat.card_congr e.toEquiv).trans (QuaternionGroup.nat_card_two_pow k)
      have hpos : 1 < Nat.card P := hcP ▸ one_lt_pow₀ (by decide) (by omega)
      obtain ⟨m, hm⟩ := P.isPGroup.exists_card_eq
      have hm1 : 1 ≤ m := by by_contra h; rw [show m = 0 by omega, pow_zero] at hm; omega
      exact ((Nat.prime_two.dvd_iff_eq hp₁.ne_one).mp
        (hp₁.dvd_of_dvd_pow (hcP ▸ hm ▸ dvd_pow_self p₁ (by omega)))).symm
    have : NeZero (2 ^ k) := ⟨(Nat.two_pow_pos k).ne'⟩
    let u : G := (e.symm (.xa 0) : P).1
    have hu : orderOf u = 2 ^ 2 := by
      rw [Subgroup.orderOf_coe, MulEquiv.orderOf_eq, QuaternionGroup.orderOf_xa]; rfl
    subst hp₁_eq_2
    have c4_2 : Nat.Coprime (2 ^ 2) p₂ := (coprime_of_prime_ne Nat.prime_two hp₂ h12).pow_left 2
    have c4_3 : Nat.Coprime (2 ^ 2) p₃ := (coprime_of_prime_ne Nat.prime_two hp₃ h13).pow_left 2
    have hcu_b : Commute u b := Group.IsNilpotent.commute_of_orderOf_coprime (by rwa [hu, hb])
    have hcu_c : Commute u c := Group.IsNilpotent.commute_of_orderOf_coprime (by rwa [hu, hc])
    have houb : orderOf (u * b) = 2 ^ 2 * p₂ := by
      rw [hcu_b.orderOf_mul_eq_mul_orderOf_of_coprime (by rwa [hu, hb]), hu, hb]
    have houbc : orderOf (u * b * c) = 2 ^ 2 * p₂ * p₃ := by
      rw [(hcu_c.mul_left hcbc).orderOf_mul_eq_mul_orderOf_of_coprime
        (by rw [houb, hc]; exact c4_3.mul_left (coprime_of_prime_ne hp₂ hp₃ h23)), houb, hc]
    let H := Subgroup.zpowers (u * b * c)
    exact fun hperf ↦ not_isPerfect_of_isCyclic_sq_mul_two_primes (G := H)
      Nat.prime_two hp₂ hp₃ h12 h23 h13 (by rw [Nat.card_zpowers, houbc])
      ((subgroupDiffGraphEmbedding H).isPerfect hperf)
  · obtain ⟨x₁, x₂, x₃, hx₁, hx₂, hx₃, hz12, hz23, hz13⟩ :=
      exists_three_primeOrder_of_primeOrderSubgroups hp₁
        (Group.three_le_natCard_primeOrderSubgroups_of_not_isCyclic hp₁ P.isPGroup hP_ncyc hgq)
    have ho₁ : orderOf (x₁ : G) = p₁ := (Subgroup.orderOf_coe x₁).trans hx₁
    have ho₂ : orderOf (x₂ : G) = p₁ := (Subgroup.orderOf_coe x₂).trans hx₂
    have ho₃ : orderOf (x₃ : G) = p₁ := (Subgroup.orderOf_coe x₃).trans hx₃
    exact not_isPerfect_of_three_primeOrder_and_two_primes hp₁ hp₂ hp₃ h12 h23 h13
      ho₁ ho₂ ho₃ hb hc (mt sub_zpowers_inj hz12) (mt sub_zpowers_inj hz23)
      (mt sub_zpowers_inj hz13)
      (Group.IsNilpotent.commute_of_orderOf_coprime
        (by rw [ho₁, hb]; exact coprime_of_prime_ne hp₁ hp₂ h12))
      (Group.IsNilpotent.commute_of_orderOf_coprime
        (by rw [ho₂, hb]; exact coprime_of_prime_ne hp₁ hp₂ h12))
      (Group.IsNilpotent.commute_of_orderOf_coprime
        (by rw [ho₁, hc]; exact coprime_of_prime_ne hp₁ hp₃ h13))
      (Group.IsNilpotent.commute_of_orderOf_coprime
        (by rw [ho₃, hc]; exact coprime_of_prime_ne hp₁ hp₃ h13)) hcbc

private lemma isCograph_diffGraph_of_isCyclic_three_primes {G : Type*} [Group G] [Finite G]
    [IsCyclic G] {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime)
    (h12 : p₁ ≠ p₂) (h23 : p₂ ≠ p₃) (h13 : p₁ ≠ p₃) (hcard : Nat.card G = p₁ * p₂ * p₃) :
    (diffGraph G).IsCograph := by
  by_cases hemp : IsEmpty (diffGraphVertex G)
  · exact @SimpleGraph.isCograph_of_subsingleton _ _ (Subsingleton.intro fun a ↦ hemp.elim a)
  · have hne : Nonempty (diffGraphVertex G) := not_isEmpty_iff.mp hemp
    have ord_cases (u : diffGraphVertex G) :
        orderOf u.1 = p₁ * p₂ ∨ orderOf u.1 = p₁ * p₃ ∨ orderOf u.1 = p₂ * p₃ := by
      obtain ⟨hu1, hung, hunp⟩ := (mem_diffGraphVertex_of_isCyclic_iff hne).mp u.2
      have hne1 : orderOf u.1 ≠ 1 := mt orderOf_eq_one_iff.mp hu1
      have hnen : orderOf u.1 ≠ p₁ * p₂ * p₃ := fun h ↦ hung (mem_cyclicGenSet_iff.mpr
        (Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, h, hcard])))
      obtain ⟨d₁₂, d₃, hd₁₂, hd₃, hmul₁⟩ := Nat.dvd_mul.mp (hcard ▸ orderOf_dvd_natCard u.1)
      obtain ⟨d₁, d₂, hd₁, hd₂, hmul₂⟩ := Nat.dvd_mul.mp hd₁₂
      have hu_eq : orderOf u.1 = d₁ * d₂ * d₃ := by rw [← hmul₁, ← hmul₂]
      rcases (Nat.dvd_prime hp₁).mp hd₁ with e1 | e1 <;>
        rcases (Nat.dvd_prime hp₂).mp hd₂ with e2 | e2 <;>
        rcases (Nat.dvd_prime hp₃).mp hd₃ with e3 | e3 <;>
        rw [e1, e2, e3] at hu_eq
      · exact (hne1 (by simpa using hu_eq)).elim
      · exact (hunp ((by simpa using hu_eq : orderOf u.1 = p₃) ▸ hp₃)).elim
      · exact (hunp ((by simpa using hu_eq : orderOf u.1 = p₂) ▸ hp₂)).elim
      · exact Or.inr (Or.inr (by simpa using hu_eq))
      · exact (hunp ((by simpa using hu_eq : orderOf u.1 = p₁) ▸ hp₁)).elim
      · exact Or.inr (Or.inl (by simpa using hu_eq))
      · exact Or.inl (by simpa using hu_eq)
      · exact (hnen hu_eq).elim
    have adj_iff (u v : diffGraphVertex G) :
        (diffGraph G).Adj u v ↔ orderOf u.1 ≠ orderOf v.1 := by
      refine ⟨fun hadj heq ↦ not_diffGraph_adj_of_mem_genSet (self_mem_genSet u.1)
        (mem_genSet_iff.mpr (IsCyclic.subgroup_eq_iff_card_eq.mpr
          (by rw [Nat.card_zpowers, Nat.card_zpowers, heq.symm]))) hadj, fun hne_ord ↦ ?_⟩
      rw [diffGraph_adj, undeletedDiffGraph_adj_iff_orderOf_of_isCyclic]
      rcases ord_cases u with hu | hu | hu <;> rcases ord_cases v with hv | hv | hv <;>
        rw [hu, hv] at hne_ord ⊢
      exacts [(hne_ord rfl).elim, mul_prime_adj hp₁ hp₂ hp₃ h23,
        by rw [mul_comm p₁ p₂]; exact mul_prime_adj hp₂ hp₁ hp₃ h13,
        mul_prime_adj hp₁ hp₃ hp₂ h23.symm, (hne_ord rfl).elim,
        by rw [mul_comm p₁ p₃, mul_comm p₂ p₃]; exact mul_prime_adj hp₃ hp₁ hp₂ h12,
        by rw [mul_comm p₁ p₂]; exact mul_prime_adj hp₂ hp₃ hp₁ h13.symm,
        by rw [mul_comm p₁ p₃, mul_comm p₂ p₃]; exact mul_prime_adj hp₃ hp₂ hp₁ h12.symm,
        (hne_ord rfl).elim]
    rw [SimpleGraph.isCograph_iff_forall_four]
    rintro a b c d ⟨hab, -, -, -, hnad, hnbd⟩
    rw [adj_iff] at hab hnad hnbd; push Not at hnad hnbd
    exact hab (hnad.trans hnbd.symm)

/-- For pairwise distinct primes `p₁`, `p₂`, `p₃`, the difference graph of
`Multiplicative (ZMod (p₁ * p₂ * p₃))` is both Berge and perfect under standard Lean axioms. -/
theorem isBerge_and_isPerfect_diffGraph_zmod_three_primes {p₁ p₂ p₃ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime)
    (h12 : p₁ ≠ p₂) (h23 : p₂ ≠ p₃) (h13 : p₁ ≠ p₃) :
    PaperLib.SimpleGraph.IsBerge (diffGraph (Multiplicative (ZMod (p₁ * p₂ * p₃)))) ∧
      (diffGraph (Multiplicative (ZMod (p₁ * p₂ * p₃)))).IsPerfect := by
  have : NeZero (p₁ * p₂ * p₃) :=
    ⟨mul_ne_zero (mul_ne_zero hp₁.ne_zero hp₂.ne_zero) hp₃.ne_zero⟩
  have : IsCyclic (Multiplicative (ZMod (p₁ * p₂ * p₃))) :=
    isAddCyclic_additive_iff.mp inferInstance
  have hcog := isCograph_diffGraph_of_isCyclic_three_primes hp₁ hp₂ hp₃ h12 h23 h13
    ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod (p₁ * p₂ * p₃)))
  exact ⟨PaperLib.SimpleGraph.IsCograph.isBerge hcog, hcog.isPerfect⟩

/-- For a finite cyclic group `G` with `(groupPrimeDivisors G).card = 3`, `diffGraph G` is perfect
if and only if `G ≃* Multiplicative (ZMod (p₁ * p₂ * p₃))` for three distinct primes. -/
theorem isPerfect_diffGraph_of_isCyclic_card_eq_three_iff {G : Type*} [Group G] [Finite G]
    [IsCyclic G] (hcard : (groupPrimeDivisors G).card = 3) :
    (diffGraph G).IsPerfect ↔
      ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₁ ≠ p₂ ∧ p₂ ≠ p₃ ∧ p₁ ≠ p₃ ∧
        Nonempty (G ≃* Multiplicative (ZMod (p₁ * p₂ * p₃))) := by
  refine ⟨fun hperf ↦ ?_, fun ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, h12, h23, h13, ⟨e⟩⟩ ↦
    (diffGraphIso e).isPerfect_iff.mpr
      (isBerge_and_isPerfect_diffGraph_zmod_three_primes hp₁ hp₂ hp₃ h12 h23 h13).2⟩
  obtain ⟨p₁, p₂, p₃, h12, h13, h23, hpf_eq⟩ := Finset.card_eq_three.mp hcard
  have mp (q : ℕ) (hq : q ∈ ({p₁, p₂, p₃} : Finset ℕ)) : q.Prime ∧ q ∣ Nat.card G :=
    let ⟨h1, h2, _⟩ := mem_groupPrimeDivisors_iff.mp (hpf_eq ▸ hq); ⟨h1, h2⟩
  obtain ⟨hp₁, hd₁⟩ := mp p₁ (by simp); obtain ⟨hp₂, hd₂⟩ := mp p₂ (by simp)
  obtain ⟨hp₃, hd₃⟩ := mp p₃ (by simp)
  have := hp₁.pos; have := hp₂.pos; have := hp₃.pos
  obtain ⟨k, hk⟩ : p₁ * p₂ * p₃ ∣ Nat.card G :=
    ((coprime_of_prime_ne hp₁ hp₃ h13).mul_left (coprime_of_prime_ne hp₂ hp₃ h23))
      |>.mul_dvd_of_dvd_of_dvd
        ((coprime_of_prime_ne hp₁ hp₂ h12).mul_dvd_of_dvd_of_dvd hd₁ hd₂) hd₃
  by_cases hk1 : k = 1
  · rw [hk1, mul_one] at hk
    exact ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, h12, h23, h13,
      (natCard_eq_iff_nonempty_mulEquiv_zmod (by positivity)).mp hk⟩
  · have hq := Nat.minFac_prime hk1; have hqk := Nat.minFac_dvd k
    have hq_mem : k.minFac ∈ ({p₁, p₂, p₃} : Finset ℕ) := hpf_eq ▸
      mem_groupPrimeDivisors_iff.mpr ⟨hq, dvd_trans hqk ⟨p₁ * p₂ * p₃, by linarith⟩,
        (Nat.card_pos (α := G)).ne'⟩
    have hdvd_q : p₁ * p₂ * p₃ * k.minFac ∣ Nat.card G :=
      hk ▸ Nat.mul_dvd_mul_left (p₁ * p₂ * p₃) hqk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
    rcases hq_mem with heq | heq | heq
    · exact (not_isPerfect_of_isCyclic_sq_mul_two_primes hp₁ hp₂ hp₃ h12 h23 h13
        (dvd_trans ⟨1, by rw [heq]; ring⟩ hdvd_q) hperf).elim
    · exact (not_isPerfect_of_isCyclic_sq_mul_two_primes hp₂ hp₁ hp₃ h12.symm h13 h23
        (dvd_trans ⟨1, by rw [heq]; ring⟩ hdvd_q) hperf).elim
    · exact (not_isPerfect_of_isCyclic_sq_mul_two_primes hp₃ hp₁ hp₂ h13.symm h12 h23.symm
        (dvd_trans ⟨1, by rw [heq]; ring⟩ hdvd_q) hperf).elim

/-- For a finite nilpotent group `G` with `3 ≤ (groupPrimeDivisors G).card`, `diffGraph G` is
perfect if and only if `G ≃* Multiplicative (ZMod (p₁ * p₂ * p₃))` for three distinct primes. -/
theorem isPerfect_diffGraph_of_isNilpotent_iff {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] (hcard : 3 ≤ (groupPrimeDivisors G).card) :
    (diffGraph G).IsPerfect ↔
      ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₁ ≠ p₂ ∧ p₂ ≠ p₃ ∧ p₁ ≠ p₃ ∧
        Nonempty (G ≃* Multiplicative (ZMod (p₁ * p₂ * p₃))) := by
  refine ⟨fun hperf ↦ ?_, fun ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, h12, h23, h13, ⟨e⟩⟩ ↦
    (diffGraphIso e).isPerfect_iff.mpr
      (isBerge_and_isPerfect_diffGraph_zmod_three_primes hp₁ hp₂ hp₃ h12 h23 h13).2⟩
  have heq3 : (groupPrimeDivisors G).card = 3 := le_antisymm
    (by by_contra hgt; exact not_isPerfect_diffGraph_of_isNilpotent_four_le (by omega) hperf) hcard
  have : IsCyclic G := by
    by_contra hncyc; exact not_isPerfect_diffGraph_of_isNilpotent_not_isCyclic hncyc heq3 hperf
  exact (isPerfect_diffGraph_of_isCyclic_card_eq_three_iff heq3).mp hperf

end Perfectness

/-! ### 4. Bipartiteness Characterization When $|\pi(Z(G))| \ge 2$ (Theorem 6.5) -/

section Bipartiteness

private lemma exists_third_primeOrder_of_two {G : Type*} [Group G] {q : ℕ} (hq : q.Prime)
    {a₁ a₂ : G} (ha₁ : orderOf a₁ = q) (ha₂ : orderOf a₂ = q)
    (hne : Subgroup.zpowers a₁ ≠ Subgroup.zpowers a₂) :
    ∃ a₃ : G, orderOf a₃ = q ∧ Subgroup.zpowers a₃ ≠ Subgroup.zpowers a₁ ∧
      Subgroup.zpowers a₃ ≠ Subgroup.zpowers a₂ := by
  have : Fact q.Prime := ⟨hq⟩
  have zpow_eq {x y : G} (hx : orderOf x = q) (hy : orderOf y = q) (hm : x ∈ Subgroup.zpowers y) :
      Subgroup.zpowers x = Subgroup.zpowers y := by
    have : Finite (Subgroup.zpowers y) :=
      Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers, hy]; exact hq.ne_zero)
    exact Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hm)
      (by rw [Nat.card_zpowers, Nat.card_zpowers, hx, hy])
  by_cases hcomm : Commute a₁ a₂
  · refine ⟨a₁ * a₂, orderOf_eq_prime
      (by rw [hcomm.mul_pow, ← ha₁, pow_orderOf_eq_one, ha₁, ← ha₂, pow_orderOf_eq_one, mul_one])
      (fun h1 ↦ hne (zpow_eq ha₁ ha₂
        (eq_inv_of_mul_eq_one_left h1 ▸ inv_mem (Subgroup.mem_zpowers a₂)))),
      fun heq ↦ hne (zpow_eq ha₂ ha₁ (inv_mul_cancel_left a₁ a₂ ▸
        mul_mem (inv_mem (Subgroup.mem_zpowers a₁))
          (heq ▸ Subgroup.mem_zpowers (a₁ * a₂)))).symm,
      fun heq ↦ hne (zpow_eq ha₁ ha₂ (mul_inv_cancel_right a₁ a₂ ▸
        mul_mem (heq ▸ Subgroup.mem_zpowers (a₁ * a₂))
          (inv_mem (Subgroup.mem_zpowers a₂))))⟩
  · let a₃ := a₁ * a₂ * a₁⁻¹
    refine ⟨a₃, (MulEquiv.orderOf_eq (MulAut.conj a₁) a₂).trans ha₂, fun heq ↦ ?_, fun heq ↦ ?_⟩
    · obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (heq ▸ Subgroup.mem_zpowers a₃)
      have ha₂_eq : a₂ = a₁ ^ n := by
        calc a₂ = a₁⁻¹ * a₃ * a₁ := by simp [a₃, mul_assoc]
          _ = a₁⁻¹ * a₁ ^ n * a₁ := by rw [hn]
          _ = a₁ ^ n := by
            rw [mul_assoc, ((Commute.refl a₁).zpow_left n).eq, ← mul_assoc, inv_mul_cancel, one_mul]
      exact hne (zpow_eq ha₂ ha₁ (Subgroup.mem_zpowers_iff.mpr ⟨n, ha₂_eq.symm⟩)).symm
    · obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (heq ▸ Subgroup.mem_zpowers a₃)
      let k : ℕ := (n % (q : ℤ)).toNat
      have h0 : 0 ≤ n % (q : ℤ) := Int.emod_nonneg n (by exact_mod_cast hq.ne_zero)
      have ha₂q : a₂ ^ (q : ℤ) = 1 := by rw [zpow_natCast, ← ha₂, pow_orderOf_eq_one]
      have hconj : a₁ * a₂ * a₁⁻¹ = a₂ ^ k := by
        calc a₁ * a₂ * a₁⁻¹ = a₂ ^ ((q : ℤ) * (n / (q : ℤ)) + n % (q : ℤ)) :=
              hn.symm.trans (congrArg (a₂ ^ ·) (Int.mul_ediv_add_emod n q).symm)
          _ = (a₂ ^ (q : ℤ)) ^ (n / (q : ℤ)) * a₂ ^ (n % (q : ℤ)) := by rw [zpow_add, zpow_mul]
          _ = a₂ ^ (k : ℤ) := by rw [ha₂q, one_zpow, one_mul, Int.toNat_of_nonneg h0]
          _ = a₂ ^ k := zpow_natCast a₂ k
      have hiter : ∀ m : ℕ, a₁ ^ m * a₂ * (a₁ ^ m)⁻¹ = a₂ ^ (k ^ m) := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          calc a₁ ^ (m + 1) * a₂ * (a₁ ^ (m + 1))⁻¹
              = (MulAut.conj a₁) (a₁ ^ m * a₂ * (a₁ ^ m)⁻¹) := by
                change _ = a₁ * _ * a₁⁻¹; rw [pow_succ', mul_inv_rev]; simp [mul_assoc]
            _ = ((MulAut.conj a₁) a₂) ^ (k ^ m) := by rw [ih, map_pow]
            _ = a₂ ^ (k ^ (m + 1)) := by
              change (a₁ * a₂ * a₁⁻¹) ^ (k ^ m) = _; rw [hconj, ← pow_mul, ← pow_succ']
      have hkq_eq : a₂ ^ (k ^ q) = a₂ := by
        have h := hiter q; rw [← ha₁, pow_orderOf_eq_one, ha₁, one_mul, inv_one, mul_one] at h
        exact h.symm
      have hmod_eq : k ^ q % q = k % q := by
        have hv := congrArg ZMod.val (show ((k ^ q : ℕ) : ZMod q) = (k : ZMod q) by
          rw [Nat.cast_pow, ZMod.pow_card])
        rwa [ZMod.val_natCast, ZMod.val_natCast] at hv
      have ha₂k : a₂ ^ k = a₂ := by
        calc a₂ ^ k = a₂ ^ (k % orderOf a₂) := (pow_mod_orderOf a₂ k).symm
          _ = a₂ ^ (k ^ q % orderOf a₂) := by rw [ha₂, hmod_eq]
          _ = a₂ := (pow_mod_orderOf a₂ (k ^ q)).trans hkq_eq
      exact hcomm (mul_inv_eq_iff_eq_mul.mp (hconj.trans ha₂k))

private lemma exists_triangle_of_three_primeOrder {G : Type*} [Group G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {z a₁ a₂ a₃ : G}
    (hz_cent : z ∈ Subgroup.center G) (hz : orderOf z = p)
    (ha₁ : orderOf a₁ = q) (ha₂ : orderOf a₂ = q) (ha₃ : orderOf a₃ = q)
    (h12 : Subgroup.zpowers a₁ ≠ Subgroup.zpowers a₂)
    (h23 : Subgroup.zpowers a₂ ≠ Subgroup.zpowers a₃)
    (h13 : Subgroup.zpowers a₁ ≠ Subgroup.zpowers a₃) :
    ∃ v₀ v₁ v₂ : G, (undeletedDiffGraph G).Adj v₀ v₁ ∧
      (undeletedDiffGraph G).Adj v₁ v₂ ∧ (undeletedDiffGraph G).Adj v₂ v₀ := by
  have hz1 : z ≠ 1 := fun h ↦ hp.ne_one (by rw [h, orderOf_one] at hz; exact hz.symm)
  have cz (x : G) : Commute x z := Subgroup.mem_center_iff.mp hz_cent x
  have hcop : Nat.Coprime q (orderOf z) := hz ▸ coprime_of_prime_ne hq hp hpq.symm
  exact ⟨a₁ * z, a₂ * z, a₃ * z,
    adj_mul_of_primeOrder_ne hq ha₁ ha₂ h12 (cz a₁) (cz a₂) hcop hz1 (hz ▸ hp.ne_zero),
    adj_mul_of_primeOrder_ne hq ha₂ ha₃ h23 (cz a₂) (cz a₃) hcop hz1 (hz ▸ hp.ne_zero),
    adj_mul_of_primeOrder_ne hq ha₃ ha₁ h13.symm (cz a₃) (cz a₁) hcop hz1 (hz ▸ hp.ne_zero)⟩

private lemma exists_triangle_of_isGeneralizedQuaternion {G : Type*} [Group G]
    (hG : Group.IsGeneralizedQuaternion G) :
    ∃ v₀ v₁ v₂ : G, (undeletedDiffGraph G).Adj v₀ v₁ ∧
      (undeletedDiffGraph G).Adj v₁ v₂ ∧ (undeletedDiffGraph G).Adj v₂ v₀ := by
  obtain ⟨k, hk, ⟨e⟩⟩ := Group.isGeneralizedQuaternion_iff_exists_pos.mp hG
  have hQ := Group.isGeneralizedQuaternion_quaternionGroup_two_pow hk
  have : NeZero (2 ^ k) := ⟨(Nat.two_pow_pos k).ne'⟩
  have h2k : 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  let u₀ : QuaternionGroup (2 ^ k) := .xa 0; let u₁ : QuaternionGroup (2 ^ k) := .xa 1
  let u₂ : QuaternionGroup (2 ^ k) := .a 1
  have ho_u₂ : orderOf u₂ = 2 * 2 ^ k := QuaternionGroup.orderOf_a_one
  have e02 : (undeletedDiffGraph _).Adj u₀ u₂ :=
    undeletedDiffGraph_adj_of_isGeneralizedQuaternion hQ (TauCeti.index_quaternionRotations _)
      (TauCeti.xa_notMem_quaternionRotations 0) (TauCeti.a_mem_quaternionRotations 1)
      (fun h ↦ by rw [h, orderOf_one] at ho_u₂; omega) (by omega)
  have e12 : (undeletedDiffGraph _).Adj u₁ u₂ :=
    undeletedDiffGraph_adj_of_isGeneralizedQuaternion hQ (TauCeti.index_quaternionRotations _)
      (TauCeti.xa_notMem_quaternionRotations 1) (TauCeti.a_mem_quaternionRotations 1)
      (fun h ↦ by rw [h, orderOf_one] at ho_u₂; omega) (by omega)
  have hmul_ne : u₀ * u₁ ≠ u₁ * u₀ := fun hm ↦ by
    have heq : (2 ^ k : ZMod (2 * 2 ^ k)) + 1 = (2 ^ k : ZMod (2 * 2 ^ k)) - 1 :=
      QuaternionGroup.a.inj (by simpa [u₀, u₁] using hm)
    have htwo : ((2 : ℕ) : ZMod (2 * 2 ^ k)) = 0 := by
      have hsub := sub_eq_zero.mpr heq; norm_num at hsub ⊢; linear_combination hsub
    have := Nat.le_of_dvd (by positivity) ((ZMod.natCast_eq_zero_iff 2 (2 * 2 ^ k)).mp htwo); omega
  have e01 : (undeletedDiffGraph _).Adj u₀ u₁ := by
    rw [undeletedDiffGraph_adj_iff_sdiff,
      Group.intersectionPowerGraph_eq_top_of_isGeneralizedQuaternion hQ, SimpleGraph.top_adj,
      Group.powerGraph_adj]
    refine ⟨fun h ↦ hmul_ne (by rw [h]), ?_⟩
    rintro ⟨-, h01 | h10⟩
    · obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp h01
      exact hmul_ne (hn ▸ ((Commute.refl u₁).zpow_left n).eq)
    · obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp h10
      exact hmul_ne (hn ▸ ((Commute.refl u₀).zpow_right n).eq)
  exact ⟨e.symm u₀, e.symm u₁, e.symm u₂,
    by simpa only [undeletedDiffGraphIso_apply] using
      (undeletedDiffGraphIso e.symm).map_rel_iff.mpr e01,
    by simpa only [undeletedDiffGraphIso_apply] using
      (undeletedDiffGraphIso e.symm).map_rel_iff.mpr e12,
    by simpa only [undeletedDiffGraphIso_apply] using
      (undeletedDiffGraphIso e.symm).map_rel_iff.mpr e02.symm⟩

/-- Every finite non-cyclic group `G` whose center has at least two distinct prime divisors
(`2 ≤ (groupPrimeDivisors (Subgroup.center G)).card`) contains a triangle in `diffGraph G`. -/
theorem exists_triangle_diffGraph_of_two_le_center_not_isCyclic {G : Type*} [Group G] [Finite G]
    (hcenter : 2 ≤ (groupPrimeDivisors (Subgroup.center G)).card) (hncyc : ¬ IsCyclic G) :
    ∃ u₀ u₁ u₂ : diffGraphVertex G,
      (diffGraph G).Adj u₀ u₁ ∧ (diffGraph G).Adj u₁ u₂ ∧ (diffGraph G).Adj u₂ u₀ := by
  suffices ∃ v₀ v₁ v₂ : G, (undeletedDiffGraph G).Adj v₀ v₁ ∧
      (undeletedDiffGraph G).Adj v₁ v₂ ∧ (undeletedDiffGraph G).Adj v₂ v₀ by
    obtain ⟨v₀, v₁, v₂, h01, h12, h20⟩ := this
    exact ⟨⟨v₀, mem_diffGraphVertex_iff_exists_adj.mpr ⟨v₁, h01⟩⟩,
      ⟨v₁, mem_diffGraphVertex_iff_exists_adj.mpr ⟨v₂, h12⟩⟩,
      ⟨v₂, mem_diffGraphVertex_iff_exists_adj.mpr ⟨v₀, h20⟩⟩,
      diffGraph_adj.mpr h01, diffGraph_adj.mpr h12, diffGraph_adj.mpr h20⟩
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hcenter
  obtain ⟨p₁, p₂, hp₁₂, hs_eq⟩ := Finset.card_eq_two.mp hs_card
  obtain ⟨hp₁, hd₁, -⟩ := mem_groupPrimeDivisors_iff.mp
    (hs_sub (hs_eq ▸ Finset.mem_insert_self p₁ {p₂}))
  obtain ⟨hp₂, hd₂, -⟩ := mem_groupPrimeDivisors_iff.mp
    (hs_sub (hs_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p₂)))
  have : Fact p₁.Prime := ⟨hp₁⟩; have : Fact p₂.Prime := ⟨hp₂⟩
  obtain ⟨z₁, hz₁⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center G) p₁ hd₁
  obtain ⟨z₂, hz₂⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center G) p₂ hd₂
  obtain ⟨q, hq_mem, P, hP_or⟩ := exists_sylow_not_normal_or_not_isCyclic hncyc
  obtain ⟨hq, hqd, -⟩ := mem_groupPrimeDivisors_iff.mp hq_mem
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨p, z, hp, hpq, hz_cent, hz_ord⟩ :
      ∃ p : ℕ, ∃ z : G, p.Prime ∧ p ≠ q ∧ z ∈ Subgroup.center G ∧ orderOf z = p := by
    by_cases hq1 : p₁ = q
    · exact ⟨p₂, z₂.1, hp₂, hq1 ▸ hp₁₂.symm, z₂.2, (Subgroup.orderOf_coe z₂).trans hz₂⟩
    · exact ⟨p₁, z₁.1, hp₁, hq1, z₁.2, (Subgroup.orderOf_coe z₁).trans hz₁⟩
  by_cases hP_cyc : IsCyclic P
  · have hP_nnorm : ¬ (P : Subgroup G).Normal := hP_or.resolve_right (not_not.mpr hP_cyc)
    have hnsub : ¬ Subsingleton (Sylow q G) := fun hsub ↦ hP_nnorm
      (Subgroup.normalizer_eq_top_iff.mp (eq_top_iff.mpr fun g _ ↦
        Sylow.smul_eq_iff_mem_normalizer.mp (hsub.elim _ _)))
    obtain ⟨P₁, P₂, hP12⟩ := @exists_pair_ne (Sylow q G) (not_subsingleton_iff_nontrivial.mp hnsub)
    have : IsCyclic P₁ := (Sylow.equiv P P₁).isCyclic.mp hP_cyc
    have : IsCyclic P₂ := (Sylow.equiv P P₂).isCyclic.mp hP_cyc
    let c := (Nat.card G).factorization q
    have hc_pos : 1 ≤ c := Nat.Prime.factorization_pos_of_dvd hq Nat.card_pos.ne' hqd
    have hcP₁ : Nat.card P₁ = q ^ c := P₁.card_eq_multiplicity
    have hcP₂ : Nat.card P₂ = q ^ c := P₂.card_eq_multiplicity
    obtain ⟨u₁, hu₁⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := P₁)
    obtain ⟨u₂, hu₂⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := P₂)
    have ho_u₁ : orderOf (u₁ : G) = q ^ c := (Subgroup.orderOf_coe u₁).trans (hu₁.trans hcP₁)
    have ho_u₂ : orderOf (u₂ : G) = q ^ c := (Subgroup.orderOf_coe u₂).trans (hu₂.trans hcP₂)
    have hP₁_eq : (P₁ : Subgroup G) = Subgroup.zpowers (u₁ : G) :=
      (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr u₁.2)
        (by rw [Nat.card_zpowers, ho_u₁, hcP₁])).symm
    have hP₂_eq : (P₂ : Subgroup G) = Subgroup.zpowers (u₂ : G) :=
      (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr u₂.2)
        (by rw [Nat.card_zpowers, ho_u₂, hcP₂])).symm
    let a₁ : G := (u₁ : G) ^ (q ^ (c - 1)); let a₂ : G := (u₂ : G) ^ (q ^ (c - 1))
    have ha₁_ord : orderOf a₁ = q := by
      rw [orderOf_pow' _ (pow_ne_zero _ hq.ne_zero), ho_u₁,
        Nat.gcd_eq_right (Nat.pow_dvd_pow q (by omega)),
        Nat.pow_div (by omega) hq.pos, show c - (c - 1) = 1 by omega, pow_one]
    have ha₂_ord : orderOf a₂ = q := by
      rw [orderOf_pow' _ (pow_ne_zero _ hq.ne_zero), ho_u₂,
        Nat.gcd_eq_right (Nat.pow_dvd_pow q (by omega)),
        Nat.pow_div (by omega) hq.pos, show c - (c - 1) = 1 by omega, pow_one]
    by_cases ha_eq : Subgroup.zpowers a₁ = Subgroup.zpowers a₂
    · have hc2 : 2 ≤ c := by
        by_contra hc_lt; have hc1 : c = 1 := by omega
        exact hP12 (Sylow.ext (by rw [hP₁_eq, hP₂_eq]; simpa [a₁, a₂, hc1] using ha_eq))
      have ha₁_ne1 : a₁ ≠ 1 :=
        fun h ↦ hq.ne_one (by rw [h, orderOf_one] at ha₁_ord; exact ha₁_ord.symm)
      have ha₁_u₁ : a₁ ∈ Subgroup.zpowers (u₁ : G) := Subgroup.npow_mem_zpowers _ _
      have ha₁_u₂ : a₁ ∈ Subgroup.zpowers (u₂ : G) :=
        Subgroup.zpowers_le.mpr (Subgroup.npow_mem_zpowers _ _) (ha_eq ▸ Subgroup.mem_zpowers a₁)
      have cz : Commute z a₁ := (Subgroup.mem_center_iff.mp hz_cent a₁).symm
      have cpq := coprime_of_prime_ne hp hq hpq
      have ho_za : orderOf (z * a₁) = p * q := by
        rw [cz.orderOf_mul_eq_mul_orderOf_of_coprime (by rwa [hz_ord, ha₁_ord]), hz_ord, ha₁_ord]
      have ha₁_za : a₁ ∈ Subgroup.zpowers (z * a₁) :=
        mem_zpowers_mul_right_of_coprime cz (by rwa [hz_ord, ha₁_ord])
          (hz_ord ▸ hp.ne_zero) (ha₁_ord ▸ hq.ne_zero)
      have hnd_p_qc : ¬ p * q ∣ q ^ c := fun hd ↦ ndvd_pow hp hq hpq ((dvd_mul_right p q).trans hd)
      have hnd_qc_pq : ¬ q ^ c ∣ p * q := fun hd ↦ ndvd_sq_mul hq
        (not_dvd_of_prime_ne hq hp hpq.symm) ((Nat.pow_dvd_pow q hc2).trans (mul_comm p q ▸ hd))
      have e12 : (undeletedDiffGraph G).Adj (u₁ : G) (u₂ : G) := undeletedDiffGraph_adj.mpr
        ⟨fun hbot ↦ ha₁_ne1 (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_inf.mpr ⟨ha₁_u₁, ha₁_u₂⟩)),
          fun hm ↦ hP12 (Sylow.ext (by
            rw [hP₁_eq, hP₂_eq]; exact Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hm)
              (by rw [Nat.card_zpowers, Nat.card_zpowers, ho_u₁, ho_u₂]))),
          fun hm ↦ hP12 (Sylow.ext (by
            rw [hP₁_eq, hP₂_eq]; exact (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hm)
              (by rw [Nat.card_zpowers, Nat.card_zpowers, ho_u₂, ho_u₁])).symm))⟩
      have ew (u : G) (ho : orderOf u = q ^ c) (ha_u : a₁ ∈ Subgroup.zpowers u) :
          (undeletedDiffGraph G).Adj u (z * a₁) := undeletedDiffGraph_adj.mpr
        ⟨fun hbot ↦ ha₁_ne1 (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_inf.mpr ⟨ha_u, ha₁_za⟩)),
          fun hm ↦ hnd_qc_pq (ho ▸ ho_za ▸ orderOf_dvd_of_mem_zpowers hm),
          fun hm ↦ hnd_p_qc (ho_za ▸ ho ▸ orderOf_dvd_of_mem_zpowers hm)⟩
      exact ⟨u₁.1, u₂.1, z * a₁, e12, ew u₂.1 ho_u₂ ha₁_u₂, (ew u₁.1 ho_u₁ ha₁_u₁).symm⟩
    · obtain ⟨a₃, ha₃_ord, h31, h32⟩ := exists_third_primeOrder_of_two hq ha₁_ord ha₂_ord ha_eq
      exact exists_triangle_of_three_primeOrder hp hq hpq hz_cent hz_ord ha₁_ord ha₂_ord ha₃_ord
        ha_eq h32.symm h31.symm
  · by_cases hgq : Group.IsGeneralizedQuaternion P
    · obtain ⟨w₀, w₁, w₂, h01, h12, h20⟩ := exists_triangle_of_isGeneralizedQuaternion hgq
      exact ⟨w₀.1, w₁.1, w₂.1, (subgroup_undeletedDiffGraph_adj_iff _).mp h01,
        (subgroup_undeletedDiffGraph_adj_iff _).mp h12,
        (subgroup_undeletedDiffGraph_adj_iff _).mp h20⟩
    · obtain ⟨x₁, x₂, x₃, hx₁, hx₂, hx₃, hz12, hz23, hz13⟩ :=
        exists_three_primeOrder_of_primeOrderSubgroups hq
          (Group.three_le_natCard_primeOrderSubgroups_of_not_isCyclic hq P.isPGroup hP_cyc hgq)
      exact exists_triangle_of_three_primeOrder hp hq hpq hz_cent hz_ord
        ((Subgroup.orderOf_coe x₁).trans hx₁) ((Subgroup.orderOf_coe x₂).trans hx₂)
        ((Subgroup.orderOf_coe x₃).trans hx₃)
        (mt sub_zpowers_inj hz12) (mt sub_zpowers_inj hz23) (mt sub_zpowers_inj hz13)

private lemma isBipartite_diffGraph_zmod_prime_pow_mul_prime {p q α : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hα : 1 ≤ α) :
    (diffGraph (Multiplicative (ZMod (p ^ α * q)))).IsBipartite := by
  let G := Multiplicative (ZMod (p ^ α * q))
  have _ := hα
  have : NeZero (p ^ α * q) := ⟨mul_ne_zero (pow_ne_zero α hp.ne_zero) hq.ne_zero⟩
  have : IsCyclic G := isAddCyclic_additive_iff.mp inferInstance
  have hcard : Nat.card G = p ^ α * q :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod _)
  let V₁ : Set (diffGraphVertex G) := {u | ∃ t : ℕ, orderOf u.1 = p ^ t}
  let V₂ : Set (diffGraphVertex G) := {u | ∃ t : ℕ, orderOf u.1 = p ^ t * q}
  refine SimpleGraph.IsBipartiteWith.isBipartite (s := V₁) (t := V₂) ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    exact fun u ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ ↦ ndvd_pow hq hp hpq.symm (ht₁ ▸ ht₂ ▸ dvd_mul_left q (p ^ t₂))
  · intro u v hadj
    rw [diffGraph_adj, undeletedDiffGraph_adj_iff_orderOf_of_isCyclic] at hadj
    have mem_part (w : diffGraphVertex G) : w ∈ V₁ ∨ w ∈ V₂ := by
      obtain ⟨d₁, d₂, hd₁, hd₂, hmul⟩ := Nat.dvd_mul.mp (hcard ▸ orderOf_dvd_natCard w.1)
      obtain ⟨t, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd₁
      rcases (Nat.dvd_prime hq).mp hd₂ with rfl | rfl
      · exact Or.inl ⟨t, by simpa using hmul.symm⟩
      · exact Or.inr ⟨t, hmul.symm⟩
    rcases mem_part u with ⟨t₁, ht₁⟩ | ⟨t₁, ht₁⟩ <;> rcases mem_part v with ⟨t₂, ht₂⟩ | ⟨t₂, ht₂⟩
    · exact ((le_total t₁ t₂).elim (fun h ↦ hadj.1 (ht₁ ▸ ht₂ ▸ Nat.pow_dvd_pow p h))
        (fun h ↦ hadj.2.1 (ht₂ ▸ ht₁ ▸ Nat.pow_dvd_pow p h))).elim
    · exact Or.inl ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩
    · exact Or.inr ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩
    · exact ((le_total t₁ t₂).elim
        (fun h ↦ hadj.1 (ht₁ ▸ ht₂ ▸ mul_dvd_mul_right (Nat.pow_dvd_pow p h) q))
        (fun h ↦ hadj.2.1 (ht₂ ▸ ht₁ ▸ mul_dvd_mul_right (Nat.pow_dvd_pow p h) q))).elim

/-- For a finite group `G` whose center has at least two prime divisors
(`2 ≤ (groupPrimeDivisors (Subgroup.center G)).card`), `diffGraph G` is bipartite if and only if
`G ≃* Multiplicative (ZMod (p ^ α * q))` for distinct primes `p` and `q` and `1 ≤ α`. -/
theorem isBipartite_diffGraph_iff {G : Type*} [Group G] [Finite G]
    (hcenter : 2 ≤ (groupPrimeDivisors (Subgroup.center G)).card) :
    (diffGraph G).IsBipartite ↔
      ∃ p q α : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ 1 ≤ α ∧
        Nonempty (G ≃* Multiplicative (ZMod (p ^ α * q))) := by
  refine ⟨fun hbip ↦ ?_, fun ⟨p, q, α, hp, hq, hpq, hα, ⟨e⟩⟩ ↦
    let ⟨c⟩ := isBipartite_diffGraph_zmod_prime_pow_mul_prime hp hq hpq hα
    ⟨c.comp (diffGraphIso e).toHom⟩⟩
  have : IsCyclic G := by
    by_contra hncyc
    obtain ⟨u₀, u₁, u₂, h01, h12, h20⟩ :=
      exists_triangle_diffGraph_of_two_le_center_not_isCyclic hcenter hncyc
    exact not_isBipartite_of_triangle
      (diffGraph_adj.mp h01) (diffGraph_adj.mp h12) (diffGraph_adj.mp h20) hbip
  have hsub_pf : groupPrimeDivisors (Subgroup.center G) ⊆ groupPrimeDivisors G := fun p hp ↦
    let ⟨hpp, hpd, _⟩ := mem_groupPrimeDivisors_iff.mp hp
    mem_groupPrimeDivisors_iff.mpr
      ⟨hpp, hpd.trans (Subgroup.card_subgroup_dvd_card _), Nat.card_pos.ne'⟩
  have hle2 : (groupPrimeDivisors G).card ≤ 2 := by
    by_contra hgt
    obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq
      (by omega : 3 ≤ (groupPrimeDivisors G).card)
    obtain ⟨p₁, p₂, p₃, h12, h13, h23, hs_eq⟩ := Finset.card_eq_three.mp hs_card
    have mp (q : ℕ) (hq : q ∈ ({p₁, p₂, p₃} : Finset ℕ)) : q.Prime ∧ q ∣ Nat.card G :=
      let ⟨h1, h2, _⟩ := mem_groupPrimeDivisors_iff.mp (hs_sub (hs_eq ▸ hq)); ⟨h1, h2⟩
    obtain ⟨hp₁, hd₁⟩ := mp p₁ (Finset.mem_insert_self _ _)
    obtain ⟨hp₂, hd₂⟩ := mp p₂ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    obtain ⟨hp₃, hd₃⟩ := mp p₃
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have := hp₁.pos; have := hp₂.pos; have := hp₃.pos
    obtain ⟨v₀, hv₀⟩ := exists_orderOf_eq_of_dvd_natCard (G := G) (d := p₁ * p₂) (by positivity)
      ((coprime_of_prime_ne hp₁ hp₂ h12).mul_dvd_of_dvd_of_dvd hd₁ hd₂)
    obtain ⟨v₁, hv₁⟩ := exists_orderOf_eq_of_dvd_natCard (G := G) (d := p₂ * p₃) (by positivity)
      ((coprime_of_prime_ne hp₂ hp₃ h23).mul_dvd_of_dvd_of_dvd hd₂ hd₃)
    obtain ⟨v₂, hv₂⟩ := exists_orderOf_eq_of_dvd_natCard (G := G) (d := p₁ * p₃) (by positivity)
      ((coprime_of_prime_ne hp₁ hp₃ h13).mul_dvd_of_dvd_of_dvd hd₁ hd₃)
    exact not_isBipartite_of_triangle (v₀ := v₀) (v₁ := v₁) (v₂ := v₂)
      (by rw [undeletedDiffGraph_adj_iff_orderOf_of_isCyclic, hv₀, hv₁, mul_comm p₁ p₂]
          exact mul_prime_adj hp₂ hp₁ hp₃ h13)
      (by rw [undeletedDiffGraph_adj_iff_orderOf_of_isCyclic, hv₁, hv₂, mul_comm p₂ p₃,
            mul_comm p₁ p₃]; exact mul_prime_adj hp₃ hp₂ hp₁ h12.symm)
      (by rw [undeletedDiffGraph_adj_iff_orderOf_of_isCyclic, hv₂, hv₀]
          exact mul_prime_adj hp₁ hp₃ hp₂ h23.symm) hbip
  obtain ⟨p₁, p₂, hp₁₂, hpf_eq⟩ := Finset.card_eq_two.mp
    (le_antisymm hle2 (hcenter.trans (Finset.card_le_card hsub_pf)))
  obtain ⟨hp₁, hd₁, -⟩ := mem_groupPrimeDivisors_iff.mp (hpf_eq ▸ Finset.mem_insert_self p₁ {p₂})
  obtain ⟨hp₂, hd₂, -⟩ := mem_groupPrimeDivisors_iff.mp
    (hpf_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p₂))
  have := hp₁.pos; have := hp₂.pos
  let α₁ := (Nat.card G).factorization p₁; let α₂ := (Nat.card G).factorization p₂
  have hα₁ : 1 ≤ α₁ := Nat.Prime.factorization_pos_of_dvd hp₁ Nat.card_pos.ne' hd₁
  have hα₂ : 1 ≤ α₂ := Nat.Prime.factorization_pos_of_dvd hp₂ Nat.card_pos.ne' hd₂
  have hcardG : Nat.card G = p₁ ^ α₁ * p₂ ^ α₂ := by
    have hprod := (Nat.prod_primeFactors_pow_factorization (Nat.card_pos (α := G)).ne').symm
    rw [← groupPrimeDivisors_def, hpf_eq, Finset.prod_pair hp₁₂] at hprod; exact hprod.symm
  by_cases hboth : 2 ≤ α₁ ∧ 2 ≤ α₂
  · exfalso
    have hdvd22 : p₁ ^ 2 * p₂ ^ 2 ∣ Nat.card G := hcardG ▸
      mul_dvd_mul (Nat.pow_dvd_pow p₁ hboth.1) (Nat.pow_dvd_pow p₂ hboth.2)
    obtain ⟨v₀, hv₀⟩ := exists_orderOf_eq_of_dvd_natCard (G := G) (d := p₁ ^ 2)
      (by positivity) (dvd_trans ⟨p₂ ^ 2, by ring⟩ hdvd22)
    obtain ⟨v₁, hv₁⟩ := exists_orderOf_eq_of_dvd_natCard (G := G) (d := p₁ * p₂ ^ 2)
      (by positivity) (dvd_trans ⟨p₁, by ring⟩ hdvd22)
    obtain ⟨v₂, hv₂⟩ := exists_orderOf_eq_of_dvd_natCard (G := G) (d := p₁ ^ 2 * p₂)
      (by positivity) (dvd_trans ⟨p₂, by ring⟩ hdvd22)
    obtain ⟨v₃, hv₃⟩ := exists_orderOf_eq_of_dvd_natCard (G := G) (d := p₂ ^ 2)
      (by positivity) (dvd_trans ⟨p₁ ^ 2, by ring⟩ hdvd22)
    obtain ⟨v₄, hv₄⟩ := exists_orderOf_eq_of_dvd_natCard (G := G) (d := p₁ * p₂)
      (by positivity) (dvd_trans ⟨p₁ * p₂, by ring⟩ hdvd22)
    exact not_isBipartite_of_cycle_five (v₀ := v₀) (v₁ := v₁) (v₂ := v₂) (v₃ := v₃) (v₄ := v₄)
      (by rw [undeletedDiffGraph_adj_iff_orderOf_of_isCyclic, hv₀, hv₁]
          exact divisor_adj (by positivity) hp₁ ⟨p₁, sq p₁⟩ (dvd_mul_right _ _) dvd_rfl
            (ndvd_sq_mul hp₁ (ndvd_pow hp₁ hp₂ hp₁₂)) ⟨p₁ * p₂, by ring⟩
            (ndvd_pow hp₂ hp₁ hp₁₂.symm))
      (by rw [undeletedDiffGraph_adj_iff_orderOf_of_isCyclic, hv₁, hv₂]
          exact divisor_adj (by positivity) hp₁ (dvd_mul_right _ _) ⟨p₁ * p₂, by ring⟩
            (dvd_mul_left _ _)
            (mul_comm (p₁ ^ 2) p₂ ▸ ndvd_sq_mul hp₂ (ndvd_pow hp₂ hp₁ hp₁₂.symm))
            (dvd_mul_right _ _) (ndvd_sq_mul hp₁ (ndvd_pow hp₁ hp₂ hp₁₂)))
      (by rw [undeletedDiffGraph_adj_iff_orderOf_of_isCyclic, hv₂, hv₃]
          exact divisor_adj (by positivity) hp₂ (dvd_mul_left _ _) ⟨p₂, sq p₂⟩
            ⟨p₁ * p₂, by ring⟩ (ndvd_pow hp₁ hp₂ hp₁₂) dvd_rfl
            (by rw [mul_comm]; exact ndvd_sq_mul hp₂ (ndvd_pow hp₂ hp₁ hp₁₂.symm)))
      (by rw [undeletedDiffGraph_adj_iff_orderOf_of_isCyclic, hv₃, hv₄]
          exact divisor_adj (by positivity) hp₂ ⟨p₂, sq p₂⟩ (dvd_mul_left _ _) dvd_rfl
            (by rw [mul_comm]; exact ndvd_sq_mul hp₂ (not_dvd_of_prime_ne hp₂ hp₁ hp₁₂.symm))
            (dvd_mul_right _ _) (ndvd_pow hp₁ hp₂ hp₁₂))
      (by rw [undeletedDiffGraph_adj_iff_orderOf_of_isCyclic, hv₄, hv₀]
          exact divisor_adj (by positivity) hp₁ (dvd_mul_right _ _) ⟨p₁, sq p₁⟩
            (dvd_mul_left _ _) (ndvd_pow hp₂ hp₁ hp₁₂.symm) dvd_rfl
            (ndvd_sq_mul hp₁ (not_dvd_of_prime_ne hp₁ hp₂ hp₁₂))) hbip
  · rcases (by omega : α₁ = 1 ∨ α₂ = 1) with h1 | h2
    · rw [h1, pow_one, mul_comm] at hcardG
      exact ⟨p₂, p₁, α₂, hp₂, hp₁, hp₁₂.symm, hα₂,
        (natCard_eq_iff_nonempty_mulEquiv_zmod (by positivity)).mp hcardG⟩
    · rw [h2, pow_one] at hcardG
      exact ⟨p₁, p₂, α₁, hp₁, hp₂, hp₁₂, hα₁,
        (natCard_eq_iff_nonempty_mulEquiv_zmod (by positivity)).mp hcardG⟩

end Bipartiteness

/-! ### 5. Even-Degree and Eulerian Properties of $\mathcal{D}(G)$ (Theorem 6.6) -/

section EulerianProperties

/-- In any finite group `G`, the generator equivalence class `genSet x` of `x : G` has cardinality
`(orderOf x).totient`. -/
theorem natCard_genSet_eq_totient {G : Type*} [Group G] [Finite G] (x : G) :
    Nat.card (genSet x) = (orderOf x).totient := by
  classical
  let H := Subgroup.zpowers x
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype (genSet x) := Fintype.ofFinite _
  have hcardH : Fintype.card H = orderOf x := Fintype.card_eq_nat_card.trans (Nat.card_zpowers x)
  have hmem_iff (g : G) :
      g ∈ genSet x ↔ g ∈ H ∧ ∀ hg : g ∈ H, orderOf (⟨g, hg⟩ : H) = Fintype.card H := by
    rw [mem_genSet_iff]
    refine ⟨fun heq ↦ ⟨show g ∈ Subgroup.zpowers x from heq ▸ Subgroup.mem_zpowers g, fun hg ↦ ?_⟩,
      fun ⟨hg, ho⟩ ↦ Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hg) ?_⟩
    · rw [← Subgroup.orderOf_coe, hcardH, ← Nat.card_zpowers, ← Nat.card_zpowers, heq]
    · have ho' : orderOf g = orderOf x :=
        (Subgroup.orderOf_coe (⟨g, hg⟩ : H)).trans ((ho hg).trans hcardH)
      rw [Nat.card_zpowers, Nat.card_zpowers, ho']
  let S := Finset.univ.filter (fun a : H ↦ orderOf a = Fintype.card H)
  let e : {a : H // a ∈ S} ≃ genSet x :=
    { toFun := fun ⟨a, ha⟩ ↦
        ⟨a.1, (hmem_iff a.1).mpr ⟨a.2, fun _ ↦ (Finset.mem_filter.mp ha).2⟩⟩
      invFun := fun ⟨g, hg⟩ ↦
        let h := (hmem_iff g).mp hg
        ⟨⟨g, h.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2 h.1⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Nat.card_eq_fintype_card, ← Fintype.card_congr e, Fintype.card_coe,
    IsCyclic.card_orderOf_eq_totient dvd_rfl, hcardH]

/-- Every element `g ∈ diffGraphVertex G` of a finite group `G` has `4 ≤ orderOf g`. -/
theorem four_le_orderOf_of_mem_diffGraphVertex {G : Type*} [Group G] [Finite G]
    {g : G} (hg : g ∈ diffGraphVertex G) : 4 ≤ orderOf g := by
  have hpos : 0 < orderOf g := orderOf_pos g
  have hne1 : orderOf g ≠ 1 :=
    mt orderOf_eq_one_iff.mp (fun h ↦ one_notMem_diffGraphVertex (h ▸ hg))
  have hnp : ¬ (orderOf g).Prime :=
    fun hp ↦ (mem_diffGraphVertex_iff.mp hg) (isIsolated_undeletedDiffGraph_of_prime_orderOf hp)
  have hne2 : orderOf g ≠ 2 := fun h ↦ hnp (h ▸ Nat.prime_two)
  have hne3 : orderOf g ≠ 3 := fun h ↦ hnp (h ▸ Nat.prime_three)
  omega

/-- Every vertex `u` of `diffGraph G` on a finite group `G` has an even number of neighbors:
`Even (Nat.card ((diffGraph G).neighborSet u))`. -/
theorem even_natCard_neighborSet_diffGraph {G : Type*} [Group G] [Finite G]
    (u : diffGraphVertex G) : Even (Nat.card ((diffGraph G).neighborSet u)) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (diffGraphVertex G) := Fintype.ofFinite _
  let N : Finset (diffGraphVertex G) := ((diffGraph G).neighborSet u).toFinset
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, even_iff_two_dvd,
    Finset.card_eq_sum_card_image diffGraphToBaseGraph N]
  refine Finset.dvd_sum fun S hS ↦ ?_
  obtain ⟨w, hwN, rfl⟩ := Finset.mem_image.mp hS
  have hadj_uw : (diffGraph G).Adj u w := Set.mem_toFinset.mp hwN
  have hfib_iff (v : diffGraphVertex G) :
      v ∈ N.filter (fun a ↦ diffGraphToBaseGraph a = diffGraphToBaseGraph w) ↔
        v.1 ∈ genSet w.1 := by
    simp only [Finset.mem_filter, Set.mem_toFinset, SimpleGraph.mem_neighborSet, N]
    refine ⟨fun ⟨_, heq⟩ ↦ mem_genSet_iff.mpr ?_, fun hgen ↦ ⟨diffGraph_adj_of_mem_genSet
      (self_mem_genSet u.1) (self_mem_genSet w.1) hadj_uw (self_mem_genSet u.1) hgen, ?_⟩⟩
    · have hsub := congrArg (fun b : baseGraphVertex G ↦ ((b : cyclicSubgroups G) : Subgroup G)) heq
      simpa only [coe_diffGraphToBaseGraph] using hsub
    · apply Subtype.ext; apply Subtype.ext; simp only [coe_diffGraphToBaseGraph]
      exact mem_genSet_iff.mp hgen
  let F := N.filter (fun a ↦ diffGraphToBaseGraph a = diffGraphToBaseGraph w)
  let _ : Fintype (genSet w.1) := Fintype.ofFinite _
  let efib : {v : diffGraphVertex G // v ∈ F} ≃ genSet w.1 :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨v.1, (hfib_iff v).mp hv⟩
      invFun := fun ⟨g, hg⟩ ↦
        let hg_mem := mem_diffGraphVertex_of_mem_genSet (self_mem_genSet w.1) hg w.2
        ⟨⟨g, hg_mem⟩, (hfib_iff ⟨g, hg_mem⟩).mpr hg⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  change 2 ∣ F.card
  rw [← Fintype.card_coe, Fintype.card_congr efib, ← Nat.card_eq_fintype_card,
    natCard_genSet_eq_totient, ← even_iff_two_dvd]
  have hw4 := four_le_orderOf_of_mem_diffGraphVertex w.2
  exact Nat.totient_even (by omega)

/-- Every vertex `u` of `diffGraph G` on a finite group `G` has even degree. -/
theorem even_degree_diffGraph {G : Type*} [Group G] [Finite G] (u : diffGraphVertex G)
    [Fintype ((diffGraph G).neighborSet u)] : Even ((diffGraph G).degree u) := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  exact even_natCard_neighborSet_diffGraph u

/-- For every finite group `G`, the edge set of `diffGraph G` decomposes into pairwise
edge-disjoint cycles (`(diffGraph G).HasCycleDecomposition`). -/
theorem hasCycleDecomposition_diffGraph (G : Type*) [Group G] [Finite G] :
    (diffGraph G).HasCycleDecomposition := by
  classical
  let _ : Fintype (diffGraphVertex G) := Fintype.ofFinite _
  exact SimpleGraph.forall_even_degree_iff_hasCycleDecomposition.mp fun w ↦ even_degree_diffGraph w

/-- Whenever `diffGraph G` is connected on a finite group `G`, every vertex `u` of `diffGraph G`
admits a closed Eulerian trail starting and ending at `u`. -/
theorem exists_closed_isEulerian_diffGraph_of_connected {G : Type*} [Group G] [Finite G]
    [DecidableEq (diffGraphVertex G)] (hconn : (diffGraph G).Connected) (u : diffGraphVertex G) :
    ∃ p : (diffGraph G).Walk u u, p.IsEulerian := by
  let _ : Fintype (diffGraphVertex G) := Fintype.ofFinite _
  let _ : DecidableRel (diffGraph G).Adj := Classical.decRel _
  exact SimpleGraph.exists_closed_isEulerian_iff_eq_bot_or_not_isIsolated.mpr
    ⟨hconn.isActiveConnected, fun w ↦ even_degree_diffGraph w, Or.inr (not_isIsolated_diffGraph u)⟩

/-- For any finite group `G`, `diffGraph G` possesses a closed Eulerian trail if and only if
`diffGraph G` is connected. -/
theorem exists_vertex_closed_isEulerian_diffGraph_iff {G : Type*} [Group G] [Finite G]
    [DecidableEq (diffGraphVertex G)] :
    (∃ (u : diffGraphVertex G) (p : (diffGraph G).Walk u u), p.IsEulerian) ↔
      (diffGraph G).Connected := by
  let _ : Fintype (diffGraphVertex G) := Fintype.ofFinite _
  let _ : DecidableRel (diffGraph G).Adj := Classical.decRel _
  rw [SimpleGraph.exists_vertex_closed_isEulerian_iff]
  refine ⟨fun ⟨hne, hact, _⟩ ↦ ?_, fun hconn ↦
    ⟨hconn.nonempty, hconn.isActiveConnected, fun w ↦ even_degree_diffGraph w⟩⟩
  exact (@SimpleGraph.isActiveConnected_iff_connected_of_forall_not_isIsolated
    (diffGraphVertex G) hne (diffGraph G) not_isIsolated_diffGraph).mp hact

end EulerianProperties

end Papers.arxiv_2509_03919
