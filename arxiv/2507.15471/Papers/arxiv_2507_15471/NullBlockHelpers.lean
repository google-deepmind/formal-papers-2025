module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chetkar Jha, Mingyao Li, Ian Barnett,
   "Multiple Hypothesis Testing To Estimate The Number Of Communities in Stochastic Block
   Models", arXiv:2507.15471 (v2), https://arxiv.org/abs/2507.15471. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15471.TWRefutation

/-!
# Block-Subgraph Helpers and Estimated Null Statistic for Balanced SBMs

Balanced modulo community partitions, equi-assortative block probability matrices (`1 / 2` on the
diagonal and `1 / 4` off the diagonal), the normalized estimated block statistic `estNullBlockStat`
from Eq., and deterministic/concentration helpers for block subgraphs.

## Main declarations

* `Papers.arxiv_2507_15471.modBlockPartition`: cyclic balanced community assignment on
  `Fin (n + 1) → Fin K`, with `modBlockPartition_isBalanced`.
* `Papers.arxiv_2507_15471.equiAssortativeMatrix`: symmetric `K × K` matrix with `1 / 2` on the
  diagonal and `1 / 4` off the diagonal, satisfying `equiAssortativeMatrix_isBlockProbMatrix`,
  `equiAssortativeMatrix_isAssortative`, and `equiAssortativeMatrix_mem_Ioo`.
* `Papers.arxiv_2507_15471.estNullBlockStat`: normalized plug-in block statistic
  `((n + 1) / K)^(2/3) * (λ₂(M̂^{(k)}) - 2 - 1 / (N_k p̂_{kk}))`.
* `Papers.arxiv_2507_15471.estBlockProbMatrix_reindex_eq`,
  `Papers.arxiv_2507_15471.secondEigenvalue_estScaled_eq_smul`,
  `Papers.arxiv_2507_15471.binomialRandom_edgeSum_chebyshev`,
  `Papers.arxiv_2507_15471.gamma_bounds_of_density`,
  `Papers.arxiv_2507_15471.gamma_edge_algebra`: shared block-subgraph density and spectral
  algebra helpers.

## Source correspondence

* `main.tex` (`arXiv:2507.15471v2`):
  Assumption `\label{A1}`, Eq. (`\label{est.tW}`, line 352), Theorem `\label{est.TW.thm}`
  (lines 348–356), and Corollary `\label{cor.est.TW}` (lines 364–371).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval

namespace Papers.arxiv_2507_15471

/-! ### Balanced Modulo Partitions and Equi-Assortative Block Matrices -/

/-- Cyclic balanced community assignment `i ↦ i mod K` on `Fin (n + 1)` into `K` blocks. -/
def modBlockPartition (n K : ℕ) (hK : 1 ≤ K) : Fin (n + 1) → Fin K :=
  fun i ↦ ⟨i.1 % K, Nat.mod_lt _ hK⟩

/-- Definitional expansion of `modBlockPartition`. -/
theorem modBlockPartition_def (n K : ℕ) (hK : 1 ≤ K) :
    modBlockPartition n K hK = fun i : Fin (n + 1) ↦ ⟨i.1 % K, Nat.mod_lt _ hK⟩ := by
  unfold modBlockPartition; rfl

/-- Pointwise evaluation of `modBlockPartition`. -/
@[simp]
theorem modBlockPartition_apply (n K : ℕ) (hK : 1 ≤ K) (i : Fin (n + 1)) :
    modBlockPartition n K hK i = ⟨i.1 % K, Nat.mod_lt _ hK⟩ := by
  unfold modBlockPartition; rfl

/-- When `1 ≤ K ≤ n + 1`, `modBlockPartition n K hK` is balanced with constants `(1 / 2, 2)`. -/
theorem modBlockPartition_isBalanced {n K : ℕ} (hK1 : 1 ≤ K) (hKn : K ≤ n + 1) :
    IsBalancedPartition (1 / 2) 2 (modBlockPartition n K hK1) := by
  let g := modBlockPartition n K hK1
  refine (isBalancedPartition_iff (1 / 2) 2 g).mpr ⟨by norm_num, by norm_num, fun k ↦ ?_⟩
  let q := (n + 1) / K
  have hq1 : 1 ≤ q := Nat.div_pos hKn hK1
  have hcard_ge : q ≤ (Finset.univ.filter (fun i : Fin (n + 1) ↦ g i = k)).card := by
    rw [← Finset.card_range q]
    refine Finset.card_le_card_of_injOn
      (fun j : ℕ ↦ if h : j * K + k.1 < n + 1 then ⟨j * K + k.1, h⟩ else ⟨0, Nat.succ_pos n⟩)
      ?_ ?_
    · intro j hj
      have hjk : j < q := Finset.mem_range.mp hj
      have hlt : j * K + k.1 < n + 1 :=
        calc j * K + k.1 < j * K + K := Nat.add_lt_add_left k.2 _
          _ = (j + 1) * K := by ring
          _ ≤ q * K := Nat.mul_le_mul_right K hjk
          _ ≤ n + 1 := Nat.div_mul_le_self (n + 1) K
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        dite_eq_left hlt, g, modBlockPartition_apply, Fin.ext_iff]
      rw [mul_comm j K, Nat.mul_add_mod, Nat.mod_eq_of_lt k.2]
    · intro j₁ hj₁ j₂ hj₂ heq
      have hjk₁ : j₁ < q := Finset.mem_range.mp hj₁
      have hjk₂ : j₂ < q := Finset.mem_range.mp hj₂
      have hlt₁ : j₁ * K + k.1 < n + 1 :=
        calc j₁ * K + k.1 < j₁ * K + K := Nat.add_lt_add_left k.2 _
          _ = (j₁ + 1) * K := by ring
          _ ≤ q * K := Nat.mul_le_mul_right K hjk₁
          _ ≤ n + 1 := Nat.div_mul_le_self (n + 1) K
      have hlt₂ : j₂ * K + k.1 < n + 1 :=
        calc j₂ * K + k.1 < j₂ * K + K := Nat.add_lt_add_left k.2 _
          _ = (j₂ + 1) * K := by ring
          _ ≤ q * K := Nat.mul_le_mul_right K hjk₂
          _ ≤ n + 1 := Nat.div_mul_le_self (n + 1) K
      dsimp only at heq
      rw [dite_eq_left hlt₁, dite_eq_left hlt₂] at heq
      have hval := congrArg Fin.val heq
      dsimp only at hval
      have hk_eq : j₁ * K = j₂ * K := by omega
      exact mul_right_cancel₀ (by omega : K ≠ 0) hk_eq
  have hcard_le : (Finset.univ.filter (fun i : Fin (n + 1) ↦ g i = k)).card ≤ q + 1 := by
    rw [← Finset.card_range (q + 1)]
    refine Finset.card_le_card_of_injOn (fun i : Fin (n + 1) ↦ i.1 / K) ?_ ?_
    · intro i _
      simp only [Finset.mem_coe, Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt i.2))
    · intro i₁ hi₁ i₂ hi₂ heq
      dsimp only at heq
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, g,
        modBlockPartition_apply, Fin.ext_iff] at hi₁ hi₂
      exact Fin.ext (by rw [← Nat.div_add_mod i₁.1 K, ← Nat.div_add_mod i₂.1 K, heq, hi₁, hi₂])
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
  have hq_le : (q : ℝ) ≤ (((n + 1 : ℕ) : ℝ) / K) := by
    rw [le_div_iff₀ hK_pos]
    exact_mod_cast Nat.div_mul_le_self (n + 1) K
  have h_le_q1 : (((n + 1 : ℕ) : ℝ) / K) ≤ (q : ℝ) + 1 := by
    rw [div_le_iff₀ hK_pos]
    have hdiv := Nat.div_add_mod (n + 1) K
    have hmod := Nat.mod_lt (n + 1) hK1
    have hlt : n + 1 < (q + 1) * K := by
      dsimp only [q]
      rw [add_mul, one_mul, mul_comm _ K]
      omega
    exact_mod_cast hlt.le
  have hq1_r : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hcg : (q : ℝ) ≤ ((Finset.univ.filter (fun i : Fin (n + 1) ↦ g i = k)).card : ℝ) := by
    exact_mod_cast hcard_ge
  have hcl : ((Finset.univ.filter (fun i : Fin (n + 1) ↦ g i = k)).card : ℝ) ≤ (q : ℝ) + 1 := by
    exact_mod_cast hcard_le
  push_cast at hq_le h_le_q1 ⊢
  constructor <;> linarith

/-- Symmetric `K × K` equi-assortative block probability matrix with `1 / 2` on the diagonal and
`1 / 4` off the diagonal. -/
noncomputable def equiAssortativeMatrix (K : ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun k k' ↦ if k = k' then (1 / 2 : ℝ) else 1 / 4

/-- Definitional expansion of `equiAssortativeMatrix`. -/
theorem equiAssortativeMatrix_def (K : ℕ) :
    equiAssortativeMatrix K =
      Matrix.of fun k k' : Fin K ↦ if k = k' then (1 / 2 : ℝ) else 1 / 4 := by
  unfold equiAssortativeMatrix; rfl

/-- Entry evaluation of `equiAssortativeMatrix`. -/
@[simp]
theorem equiAssortativeMatrix_apply (K : ℕ) (k k' : Fin K) :
    equiAssortativeMatrix K k k' = if k = k' then (1 / 2 : ℝ) else 1 / 4 := by
  rw [equiAssortativeMatrix_def, Matrix.of_apply]

/-- `equiAssortativeMatrix K` is a valid block probability matrix. -/
theorem equiAssortativeMatrix_isBlockProbMatrix (K : ℕ) :
    IsBlockProbMatrix (equiAssortativeMatrix K) := by
  refine (isBlockProbMatrix_iff _).mpr ⟨?_, fun k k' ↦ ?_⟩
  · ext k k'
    simp [eq_comm]
  · simp only [equiAssortativeMatrix_apply]
    split_ifs <;> norm_num

/-- `equiAssortativeMatrix K` is strictly assortative (`1 / 4 < 1 / 2`). -/
theorem equiAssortativeMatrix_isAssortative (K : ℕ) :
    IsAssortative (equiAssortativeMatrix K) := by
  rw [isAssortative_iff]
  intro k k' hne
  simp only [equiAssortativeMatrix_apply, ↓reduceIte, hne]
  norm_num

/-- Every entry of `equiAssortativeMatrix K` lies strictly in `(0, 1)`. -/
theorem equiAssortativeMatrix_mem_Ioo {K : ℕ} (k k' : Fin K) :
    equiAssortativeMatrix K k k' ∈ Set.Ioo (0 : ℝ) 1 := by
  simp only [equiAssortativeMatrix_apply]
  split_ifs <;> norm_num

/-! ### Estimated Null Block Statistic and Deterministic/Density Helpers -/

/-- Normalized plug-in second eigenvalue statistic
`((n + 1) / K)^(2/3) * (λ₂(M̂^{(k)}) - 2 - 1 / (N_k p̂_{kk}))` from Theorem `\label{est.TW.thm}`
(`main.tex:352`). -/
noncomputable def estNullBlockStat (n K : ℕ) (A : SimpleGraph (Fin (n + 1))) [DecidableRel A.Adj]
    (gHat : Fin (n + 1) → Fin K) (k : Fin K) : ℝ :=
  let N_k : ℝ := Fintype.card {v : Fin (n + 1) // gHat v = k}
  ((n + 1 : ℝ) / (K : ℝ)) ^ ((2 : ℝ) / 3) *
    (secondEigenvalue (estScaledAdjMatrix A gHat k)
      (isHermitian_estScaledAdjMatrix A gHat k) - 2 -
      1 / (N_k * estBlockProbMatrix A gHat k k))

/-- Definitional expansion of `estNullBlockStat`. -/
theorem estNullBlockStat_def (n K : ℕ) (A : SimpleGraph (Fin (n + 1))) [DecidableRel A.Adj]
    (gHat : Fin (n + 1) → Fin K) (k : Fin K) :
    estNullBlockStat n K A gHat k =
      ((n + 1 : ℝ) / (K : ℝ)) ^ ((2 : ℝ) / 3) *
        (secondEigenvalue (estScaledAdjMatrix A gHat k)
          (isHermitian_estScaledAdjMatrix A gHat k) - 2 -
          1 / ((Fintype.card {v : Fin (n + 1) // gHat v = k} : ℝ) *
            estBlockProbMatrix A gHat k k)) := by
  unfold estNullBlockStat; rfl

/-- Congruence of block cardinality, plug-in edge density, and `secondEigenvalue` under
`g₁ = g₂`. -/
theorem estBlock_congr {n K : ℕ} (A : SimpleGraph (Fin n)) [DecidableRel A.Adj]
    {g₁ g₂ : Fin n → Fin K} (h : g₁ = g₂) (k : Fin K) :
    (Finset.univ.filter (fun v : Fin n ↦ g₁ v = k)).card =
      (Finset.univ.filter (fun v : Fin n ↦ g₂ v = k)).card ∧
    estBlockProbMatrix A g₁ k k = estBlockProbMatrix A g₂ k k ∧
    secondEigenvalue (estScaledAdjMatrix A g₁ k) (isHermitian_estScaledAdjMatrix A g₁ k) =
      secondEigenvalue (estScaledAdjMatrix A g₂ k) (isHermitian_estScaledAdjMatrix A g₂ k) := by
  subst h
  exact ⟨rfl, rfl, rfl⟩

/-- Reindexing `estBlockProbMatrix A g k k` to `Fin N₀` via `e : {v // g v = k} ≃ Fin N₀` yields
the `edgeSum` density on the induced block graph. -/
theorem estBlockProbMatrix_reindex_eq {n K : ℕ} (A : SimpleGraph (Fin n)) [DecidableRel A.Adj]
    (g : Fin n → Fin K) (k : Fin K) {N₀ : ℕ} (e : {v : Fin n // g v = k} ≃ Fin N₀) :
    let H : SimpleGraph (Fin N₀) := (blockSubgraph A g k).comap e.symm
    let _ := Classical.decRel H.Adj
    estBlockProbMatrix A g k k =
      edgeSum (fun _ : Sym2 (Fin N₀) ↦ 2 / (N₀ : ℝ) ^ 2) H := by
  intro H _
  rw [← estBlockProbMatrix_fin_one_eq H (fun _ ↦ (0 : Fin 1)),
    estBlockProbMatrix_apply, estBlockProbMatrix_apply]
  have hnum : (Finset.univ.filter (fun p : Fin n × Fin n ↦
      g p.1 = k ∧ g p.2 = k ∧ A.Adj p.1 p.2)).card =
      (Finset.univ.filter (fun p : Fin N₀ × Fin N₀ ↦
        (0 : Fin 1) = 0 ∧ (0 : Fin 1) = 0 ∧ H.Adj p.1 p.2)).card := by
    refine Finset.card_bij
      (fun p hp ↦
        let hp' := (Finset.mem_filter.mp hp).2
        (e ⟨p.1, hp'.1⟩, e ⟨p.2, hp'.2.1⟩)) ?_ ?_ ?_
    · intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, H, SimpleGraph.comap_adj,
        blockSubgraph_adj, Equiv.symm_apply_apply]
      exact hp'.2.2
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := congrArg Subtype.val (e.injective (Prod.mk.inj heq).1)
      have h2 := congrArg Subtype.val (e.injective (Prod.mk.inj heq).2)
      exact Prod.ext h1 h2
    · intro q hq
      have hq' := (Finset.mem_filter.mp hq).2.2.2
      simp only [H, SimpleGraph.comap_adj, blockSubgraph_adj] at hq'
      refine ⟨((e.symm q.1).1, (e.symm q.2).1), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(e.symm q.1).2, (e.symm q.2).2, hq'⟩
      · ext <;> simp
  have hden : (Finset.univ.filter (fun p : Fin n × Fin n ↦ g p.1 = k ∧ g p.2 = k)).card =
      (Finset.univ.filter (fun _ : Fin N₀ × Fin N₀ ↦ (0 : Fin 1) = 0 ∧ (0 : Fin 1) = 0)).card := by
    refine Finset.card_bij
      (fun p hp ↦
        let hp' := (Finset.mem_filter.mp hp).2
        (e ⟨p.1, hp'.1⟩, e ⟨p.2, hp'.2⟩)) ?_ ?_ ?_
    · intro _ _
      simp
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := congrArg Subtype.val (e.injective (Prod.mk.inj heq).1)
      have h2 := congrArg Subtype.val (e.injective (Prod.mk.inj heq).2)
      exact Prod.ext h1 h2
    · intro q _
      refine ⟨((e.symm q.1).1, (e.symm q.2).1), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(e.symm q.1).2, (e.symm q.2).2⟩
      · ext <;> simp
  rw [hnum, hden]

private lemma sqrt_quarter_helper : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Expressing `secondEigenvalue (estScaledAdjMatrix A g k)` as `γ * secondEigenvalue` of the
`1 / 2`-scaled induced block graph `H`, where `γ = √((1 / 4) / (p̂ * (1 - p̂)))`. -/
theorem secondEigenvalue_estScaled_eq_smul {n K : ℕ} (A : SimpleGraph (Fin n))
    [DecidableRel A.Adj] (g : Fin n → Fin K) (k : Fin K) {N₀ : ℕ} (hN0 : 1 ≤ N₀)
    (e : {v : Fin n // g v = k} ≃ Fin N₀) (hp : estBlockProbMatrix A g k k ∈ Set.Ioo (0 : ℝ) 1) :
    let H : SimpleGraph (Fin N₀) := (blockSubgraph A g k).comap e.symm
    let _ := Classical.decRel H.Adj
    let pHat := estBlockProbMatrix A g k k
    let γ := Real.sqrt ((1 / 4 : ℝ) / (pHat * (1 - pHat)))
    0 < γ ∧
      secondEigenvalue (estScaledAdjMatrix A g k)
          (isHermitian_estScaledAdjMatrix A g k) =
        γ * secondEigenvalue (scaledAdjMatrix H (1 / 2))
          (isHermitian_scaledAdjMatrix H (1 / 2)) := by
  intro H _ pHat γ
  have hp_prod : 0 < pHat * (1 - pHat) := mul_pos hp.1 (sub_pos.mpr hp.2)
  have hγ_pos : 0 < γ := Real.sqrt_pos.mpr (div_pos (by norm_num) hp_prod)
  have hcard : Fintype.card {v : Fin n // g v = k} = N₀ := by
    simpa using Fintype.card_congr e
  have hN0_pos : (0 : ℝ) < N₀ := Nat.cast_pos.mpr hN0
  have hmat :
      Matrix.reindex e e (estScaledAdjMatrix A g k) = γ • scaledAdjMatrix H (1 / 2) := by
    ext u v
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, estScaledAdjMatrix_apply,
      Matrix.smul_apply, scaledAdjMatrix_apply, smul_eq_mul, hcard, Fintype.card_fin]
    have hadj : A.Adj (e.symm u).1 (e.symm v).1 ↔ H.Adj u v := by
      simp [H, SimpleGraph.comap_adj, blockSubgraph_adj]
    by_cases hH : H.Adj u v
    · have hA : A.Adj (e.symm u).1 (e.symm v).1 := hadj.mpr hH
      rw [ite_eq_left hA, ite_eq_left hH]
      have hsq_half : Real.sqrt ((N₀ : ℝ) * (1 / 2 : ℝ) * (1 - 1 / 2)) =
          Real.sqrt N₀ * (1 / 2) := by
        rw [show (N₀ : ℝ) * (1 / 2 : ℝ) * (1 - 1 / 2) = (N₀ : ℝ) * (1 / 4) by ring,
          Real.sqrt_mul hN0_pos.le, sqrt_quarter_helper]
      have hsq_p : Real.sqrt ((N₀ : ℝ) * pHat * (1 - pHat)) =
          Real.sqrt N₀ * Real.sqrt (pHat * (1 - pHat)) := by
        rw [mul_assoc, Real.sqrt_mul hN0_pos.le]
      have hγ_eq : γ = (1 / 2) / Real.sqrt (pHat * (1 - pHat)) := by
        dsimp only [γ]
        rw [Real.sqrt_div (by norm_num), sqrt_quarter_helper]
      rw [hsq_half, hsq_p, hγ_eq]
      have h1 : 0 < Real.sqrt (N₀ : ℝ) := Real.sqrt_pos.mpr hN0_pos
      have h2 : 0 < Real.sqrt (pHat * (1 - pHat)) := Real.sqrt_pos.mpr hp_prod
      change 1 / (Real.sqrt N₀ * Real.sqrt (pHat * (1 - pHat))) =
        (1 / 2) / Real.sqrt (pHat * (1 - pHat)) * (1 / (Real.sqrt N₀ * (1 / 2)))
      field_simp [h1.ne', h2.ne']
    · have hA : ¬ A.Adj (e.symm u).1 (e.symm v).1 := mt hadj.mp hH
      rw [ite_eq_right hA, ite_eq_right hH, mul_zero]
  have hReind :
      (Matrix.reindex e e (estScaledAdjMatrix A g k)).IsHermitian := by
    rw [hmat]
    exact (isHermitian_scaledAdjMatrix H (1 / 2)).smul (star_trivial γ)
  have h1 := secondEigenvalue_reindex e (isHermitian_estScaledAdjMatrix A g k) hReind
  have hSmulHerm : (γ • scaledAdjMatrix H (1 / 2)).IsHermitian :=
    (isHermitian_scaledAdjMatrix H (1 / 2)).smul (star_trivial γ)
  have h2 := secondEigenvalue_smul_of_pos (isHermitian_scaledAdjMatrix H (1 / 2)) hγ_pos hSmulHerm
  have hcong := secondEigenvalue_congr hmat hReind hSmulHerm
  exact ⟨hγ_pos, h1.symm.trans (hcong.trans h2)⟩

/-- Expected edge density `1 / 2 - 1 / (2 N₀)` for `G(N₀, 1 / 2)`. -/
theorem edgeSum_half_expectation (N₀ : ℕ) (hN₀ : 1 ≤ N₀) :
    ∑ _ ∈ SimpleGraph.nonDiagSym2Finset (Fin N₀),
        (2 / (N₀ : ℝ) ^ 2) * (halfUnitProb : ℝ) =
      1 / 2 - 1 / (2 * (N₀ : ℝ)) := by
  rw [Finset.sum_const, SimpleGraph.card_nonDiagSym2Finset, Fintype.card_fin, nsmul_eq_mul,
    Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self N₀).two_dvd (by norm_num)]
  have hN_pos : (0 : ℝ) < N₀ := Nat.cast_pos.mpr hN₀
  rw [Nat.cast_mul, Nat.cast_sub hN₀, Nat.cast_one, Nat.cast_ofNat, coe_halfUnitProb]
  field_simp [hN_pos.ne']

/-- Chebyshev tail bound for the empirical edge density of `G(N₀, 1 / 2)`. -/
theorem binomialRandom_edgeSum_chebyshev {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {ε : ℝ} (hε : 0 < ε) :
    (SimpleGraph.binomialRandom (Fin N₀) halfUnitProb).real
        {H : SimpleGraph (Fin N₀) |
          ε ≤ |edgeSum (fun _ : Sym2 (Fin N₀) ↦ 2 / (N₀ : ℝ) ^ 2) H -
            (1 / 2 - 1 / (2 * (N₀ : ℝ)))|} ≤
      (1 / (2 * (N₀ : ℝ) ^ 2)) / ε ^ 2 := by
  have hN_pos : (0 : ℝ) < N₀ := Nat.cast_pos.mpr hN₀
  have hcheb := measureReal_edgeSum_sub_ge_le (fun _ : Sym2 (Fin N₀) ↦ halfUnitProb)
    (fun _ : Sym2 (Fin N₀) ↦ 2 / (N₀ : ℝ) ^ 2) hε
  rw [SimpleGraph.inhomogeneousRandomMeasure_const_eq_binomialRandom,
    edgeSum_half_expectation N₀ hN₀] at hcheb
  refine hcheb.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg ε))
  rw [Finset.sum_const, SimpleGraph.card_nonDiagSym2Finset, Fintype.card_fin, nsmul_eq_mul,
    coe_halfUnitProb]
  have hchoose : (N₀.choose 2 : ℝ) ≤ (N₀ : ℝ) ^ 2 / 2 := by
    rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self N₀).two_dvd (by norm_num),
      Nat.cast_mul, Nat.cast_sub hN₀, Nat.cast_one, Nat.cast_ofNat]
    nlinarith
  have hterm : 0 ≤ (2 / (N₀ : ℝ) ^ 2) ^ 2 * (1 / 2) * (1 - 1 / 2 : ℝ) := by positivity
  calc (N₀.choose 2 : ℝ) * ((2 / (N₀ : ℝ) ^ 2) ^ 2 * (1 / 2) * (1 - 1 / 2 : ℝ))
      ≤ ((N₀ : ℝ) ^ 2 / 2) * ((2 / (N₀ : ℝ) ^ 2) ^ 2 * (1 / 2) * (1 - 1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hchoose hterm
    _ = 1 / (2 * (N₀ : ℝ) ^ 2) := by
        field_simp [hN_pos.ne']
        ring

/-- Deterministic variance-ratio `γ = √((1 / 4) / (p̂ (1 - p̂)))` bounds from concentration of
`p̂` near `1 / 2 - 1 / (2 N₀)`. -/
theorem gamma_bounds_of_density {N₀ : ℕ} (hN₀ : 16 ≤ N₀) {pHat : ℝ}
    (hp : |pHat - (1 / 2 - 1 / (2 * (N₀ : ℝ)))| ≤ (N₀ : ℝ) ^ (-(3 : ℝ) / 4)) :
    pHat ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) ∧
      1 ≤ Real.sqrt ((1 / 4 : ℝ) / (pHat * (1 - pHat))) ∧
      Real.sqrt ((1 / 4 : ℝ) / (pHat * (1 - pHat))) ≤ 1 + 16 * (N₀ : ℝ) ^ (-(3 : ℝ) / 2) := by
  have hN_pos : (0 : ℝ) < N₀ := by positivity
  have hN16 : (16 : ℝ) ≤ N₀ := by exact_mod_cast hN₀
  have h1_N : 1 ≤ (N₀ : ℝ) := by linarith
  have hdiag_le : 1 / (2 * (N₀ : ℝ)) ≤ (N₀ : ℝ) ^ (-(3 : ℝ) / 4) := by
    have hpow : (N₀ : ℝ) ^ ((3 : ℝ) / 4) ≤ (N₀ : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1_N (by norm_num)
    rw [Real.rpow_one] at hpow
    rw [show (-(3 : ℝ) / 4 : ℝ) = -((3 : ℝ) / 4) by norm_num, Real.rpow_neg hN_pos.le, one_div]
    refine inv_anti₀ (Real.rpow_pos_of_pos hN_pos _) ?_
    linarith
  have habs_half : |pHat - 1 / 2| ≤ 2 * (N₀ : ℝ) ^ (-(3 : ℝ) / 4) := by
    have hsub : pHat - 1 / 2 =
        (pHat - (1 / 2 - 1 / (2 * (N₀ : ℝ)))) + (-(1 / (2 * (N₀ : ℝ)))) := by ring
    calc |pHat - 1 / 2|
        = |(pHat - (1 / 2 - 1 / (2 * (N₀ : ℝ)))) + (-(1 / (2 * (N₀ : ℝ))))| := by rw [hsub]
      _ ≤ |pHat - (1 / 2 - 1 / (2 * (N₀ : ℝ)))| + |-(1 / (2 * (N₀ : ℝ)))| := abs_add_le _ _
      _ = |pHat - (1 / 2 - 1 / (2 * (N₀ : ℝ)))| + 1 / (2 * (N₀ : ℝ)) := by
          rw [abs_neg, abs_of_pos (show (0 : ℝ) < 1 / (2 * (N₀ : ℝ)) by positivity)]
      _ ≤ 2 * (N₀ : ℝ) ^ (-(3 : ℝ) / 4) := by linarith
  have hrpow_16 : (N₀ : ℝ) ^ (-(3 : ℝ) / 4) ≤ 1 / 8 := by
    have h16_eq : (16 : ℝ) ^ (-(3 : ℝ) / 4) = 1 / 8 := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
        show (4 : ℝ) * (-(3 : ℝ) / 4) = -3 by norm_num, Real.rpow_neg (by norm_num),
        show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num]
      norm_num
    calc (N₀ : ℝ) ^ (-(3 : ℝ) / 4) ≤ (16 : ℝ) ^ (-(3 : ℝ) / 4) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hN16 (by norm_num)
      _ = 1 / 8 := h16_eq
  have hp_Icc : pHat ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
    have hq := (abs_le.mp habs_half)
    constructor <;> linarith
  have hdelta_sq : (pHat - 1 / 2) ^ 2 ≤ 4 * (N₀ : ℝ) ^ (-(3 : ℝ) / 2) := by
    have hsq : |pHat - 1 / 2| ^ 2 ≤ (2 * (N₀ : ℝ) ^ (-(3 : ℝ) / 4)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs_half 2
    rw [sq_abs] at hsq
    have hr : ((N₀ : ℝ) ^ (-(3 : ℝ) / 4)) ^ 2 = (N₀ : ℝ) ^ (-(3 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
      norm_num
    linarith [show (2 * (N₀ : ℝ) ^ (-(3 : ℝ) / 4)) ^ 2 =
      4 * ((N₀ : ℝ) ^ (-(3 : ℝ) / 4)) ^ 2 by ring]
  have hprod_eq : pHat * (1 - pHat) = 1 / 4 - (pHat - 1 / 2) ^ 2 := by ring
  have hprod_lo : 3 / 16 ≤ pHat * (1 - pHat) := by
    have h16 : (pHat - 1 / 2) ^ 2 ≤ 1 / 16 := by
      have h14 : |pHat - 1 / 2| ≤ 1 / 4 := by linarith
      have := pow_le_pow_left₀ (abs_nonneg _) h14 2
      rw [sq_abs] at this
      linarith
    linarith
  have hprod_hi : pHat * (1 - pHat) ≤ 1 / 4 := by
    linarith [sq_nonneg (pHat - 1 / 2)]
  have hge1 : 1 ≤ (1 / 4 : ℝ) / (pHat * (1 - pHat)) := by
    rw [one_le_div (by linarith)]
    exact hprod_hi
  have hsqrt_ge1 : 1 ≤ Real.sqrt ((1 / 4 : ℝ) / (pHat * (1 - pHat))) := by
    simpa using Real.sqrt_le_sqrt hge1
  have hratio_le : (1 / 4 : ℝ) / (pHat * (1 - pHat)) ≤
      (1 + 16 * (N₀ : ℝ) ^ (-(3 : ℝ) / 2)) ^ 2 := by
    have h1 : (1 / 4 : ℝ) / (pHat * (1 - pHat)) =
        1 + (pHat - 1 / 2) ^ 2 / (pHat * (1 - pHat)) := by
      have hne : pHat * (1 - pHat) ≠ 0 := by linarith
      calc (1 / 4 : ℝ) / (pHat * (1 - pHat))
          = (pHat * (1 - pHat) + (pHat - 1 / 2) ^ 2) / (pHat * (1 - pHat)) := by ring
        _ = 1 + (pHat - 1 / 2) ^ 2 / (pHat * (1 - pHat)) := by rw [add_div, div_self hne]
    have h2 : (pHat - 1 / 2) ^ 2 / (pHat * (1 - pHat)) ≤ 32 * (N₀ : ℝ) ^ (-(3 : ℝ) / 2) := by
      calc (pHat - 1 / 2) ^ 2 / (pHat * (1 - pHat))
          ≤ (4 * (N₀ : ℝ) ^ (-(3 : ℝ) / 2)) / (3 / 16) :=
            div_le_div₀ (by positivity) hdelta_sq (by norm_num) hprod_lo
        _ = (64 / 3 : ℝ) * (N₀ : ℝ) ^ (-(3 : ℝ) / 2) := by ring
        _ ≤ 32 * (N₀ : ℝ) ^ (-(3 : ℝ) / 2) := by
            have hnn : 0 ≤ (N₀ : ℝ) ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg hN_pos.le _
            linarith
    have hsq_ge : 1 + 32 * (N₀ : ℝ) ^ (-(3 : ℝ) / 2) ≤
        (1 + 16 * (N₀ : ℝ) ^ (-(3 : ℝ) / 2)) ^ 2 := by
      have hnn : 0 ≤ (16 * (N₀ : ℝ) ^ (-(3 : ℝ) / 2)) ^ 2 := sq_nonneg _
      linarith [show (1 + 16 * (N₀ : ℝ) ^ (-(3 : ℝ) / 2)) ^ 2 =
        1 + 32 * (N₀ : ℝ) ^ (-(3 : ℝ) / 2) + (16 * (N₀ : ℝ) ^ (-(3 : ℝ) / 2)) ^ 2 by ring]
    linarith
  have hsqrt_le : Real.sqrt ((1 / 4 : ℝ) / (pHat * (1 - pHat))) ≤
      1 + 16 * (N₀ : ℝ) ^ (-(3 : ℝ) / 2) := by
    have hr := Real.sqrt_le_sqrt hratio_le
    rwa [Real.sqrt_sq (by positivity)] at hr
  exact ⟨hp_Icc, hsqrt_ge1, hsqrt_le⟩

/-- Quantitative negative drift `γ * lam2 - 2 - 1 / (N₀ * pHat) ≤ -(1 / 4) * N₀ ^ (-1 / 2)`
for `4096 ≤ N₀`. -/
theorem gamma_edge_algebra {N₀ : ℕ} (hN₀ : 4096 ≤ N₀) {γ lam2 pHat : ℝ}
    (hγ_pos : 0 ≤ γ) (hγ_le : γ ≤ 1 + 16 * (N₀ : ℝ) ^ (-(3 : ℝ) / 2))
    (hlam2 : lam2 ≤ 2 + (N₀ : ℝ) ^ (-(7 : ℝ) / 12) - (N₀ : ℝ) ^ (-(1 : ℝ) / 2))
    (hp_pos : 0 < pHat) :
    γ * lam2 - 2 - 1 / ((N₀ : ℝ) * pHat) ≤ -(1 / 4 : ℝ) * (N₀ : ℝ) ^ (-(1 : ℝ) / 2) := by
  have hN_pos : (0 : ℝ) < N₀ := by positivity
  have hN_ge : (4096 : ℝ) ≤ N₀ := by exact_mod_cast hN₀
  have h1_N : 1 ≤ (N₀ : ℝ) := by linarith
  have hB_nn : 0 ≤ 2 + (N₀ : ℝ) ^ (-(7 : ℝ) / 12) - (N₀ : ℝ) ^ (-(1 : ℝ) / 2) := by
    have h_mhalf : (N₀ : ℝ) ^ (-(1 : ℝ) / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1_N
      (by norm_num)
    have h_m7 : 0 ≤ (N₀ : ℝ) ^ (-(7 : ℝ) / 12) := Real.rpow_nonneg hN_pos.le _
    linarith
  have hB_le3 : 2 + (N₀ : ℝ) ^ (-(7 : ℝ) / 12) - (N₀ : ℝ) ^ (-(1 : ℝ) / 2) ≤ 3 := by
    have h_m7 : (N₀ : ℝ) ^ (-(7 : ℝ) / 12) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1_N
      (by norm_num)
    have h_mhalf : 0 ≤ (N₀ : ℝ) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hN_pos.le _
    linarith
  have hγlam_le : γ * lam2 ≤
      (1 + 16 * (N₀ : ℝ) ^ (-(3 : ℝ) / 2)) *
        (2 + (N₀ : ℝ) ^ (-(7 : ℝ) / 12) - (N₀ : ℝ) ^ (-(1 : ℝ) / 2)) :=
    calc γ * lam2 ≤ γ * (2 + (N₀ : ℝ) ^ (-(7 : ℝ) / 12) - (N₀ : ℝ) ^ (-(1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hlam2 hγ_pos
      _ ≤ (1 + 16 * (N₀ : ℝ) ^ (-(3 : ℝ) / 2)) *
            (2 + (N₀ : ℝ) ^ (-(7 : ℝ) / 12) - (N₀ : ℝ) ^ (-(1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right hγ_le hB_nn
  have hmul_3 : 16 * (N₀ : ℝ) ^ (-(3 : ℝ) / 2) *
      (2 + (N₀ : ℝ) ^ (-(7 : ℝ) / 12) - (N₀ : ℝ) ^ (-(1 : ℝ) / 2)) ≤
      48 * (N₀ : ℝ) ^ (-(3 : ℝ) / 2) := by
    calc 16 * (N₀ : ℝ) ^ (-(3 : ℝ) / 2) *
          (2 + (N₀ : ℝ) ^ (-(7 : ℝ) / 12) - (N₀ : ℝ) ^ (-(1 : ℝ) / 2))
        ≤ 16 * (N₀ : ℝ) ^ (-(3 : ℝ) / 2) * 3 := mul_le_mul_of_nonneg_left hB_le3 (by positivity)
      _ = 48 * (N₀ : ℝ) ^ (-(3 : ℝ) / 2) := by ring
  have hm7_le : (N₀ : ℝ) ^ (-(7 : ℝ) / 12) ≤ (1 / 2 : ℝ) * (N₀ : ℝ) ^ (-(1 : ℝ) / 2) := by
    have h12 : (N₀ : ℝ) ^ (-(1 : ℝ) / 12) ≤ 1 / 2 := by
      have h4096 : (4096 : ℝ) ^ (-(1 : ℝ) / 12) = 1 / 2 := by
        rw [show (4096 : ℝ) = 2 ^ (12 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
          show (12 : ℝ) * (-(1 : ℝ) / 12) = -1 by norm_num, Real.rpow_neg (by norm_num),
          Real.rpow_one]
        norm_num
      calc (N₀ : ℝ) ^ (-(1 : ℝ) / 12) ≤ (4096 : ℝ) ^ (-(1 : ℝ) / 12) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hN_ge (by norm_num)
        _ = 1 / 2 := h4096
    have hfac : (N₀ : ℝ) ^ (-(7 : ℝ) / 12) =
        (N₀ : ℝ) ^ (-(1 : ℝ) / 12) * (N₀ : ℝ) ^ (-(1 : ℝ) / 2) := by
      rw [← Real.rpow_add hN_pos]
      norm_num
    rw [hfac]
    exact mul_le_mul_of_nonneg_right h12 (Real.rpow_nonneg hN_pos.le _)
  have hm3_le : 48 * (N₀ : ℝ) ^ (-(3 : ℝ) / 2) ≤ (1 / 4 : ℝ) * (N₀ : ℝ) ^ (-(1 : ℝ) / 2) := by
    have h48 : 48 * (N₀ : ℝ) ^ (-1 : ℝ) ≤ 1 / 4 := by
      rw [Real.rpow_neg hN_pos.le, Real.rpow_one]
      have : (192 : ℝ) ≤ N₀ := by linarith
      rw [show 48 * (N₀ : ℝ)⁻¹ = 48 / (N₀ : ℝ) by ring, div_le_iff₀ hN_pos]
      linarith
    have hfac : (N₀ : ℝ) ^ (-(3 : ℝ) / 2) =
        (N₀ : ℝ) ^ (-1 : ℝ) * (N₀ : ℝ) ^ (-(1 : ℝ) / 2) := by
      rw [← Real.rpow_add hN_pos]
      norm_num
    rw [hfac, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h48 (Real.rpow_nonneg hN_pos.le _)
  have hinv_nn : 0 ≤ 1 / ((N₀ : ℝ) * pHat) := by positivity
  linarith [show (1 + 16 * (N₀ : ℝ) ^ (-(3 : ℝ) / 2)) *
      (2 + (N₀ : ℝ) ^ (-(7 : ℝ) / 12) - (N₀ : ℝ) ^ (-(1 : ℝ) / 2)) =
      2 + (N₀ : ℝ) ^ (-(7 : ℝ) / 12) - (N₀ : ℝ) ^ (-(1 : ℝ) / 2) +
      16 * (N₀ : ℝ) ^ (-(3 : ℝ) / 2) *
        (2 + (N₀ : ℝ) ^ (-(7 : ℝ) / 12) - (N₀ : ℝ) ^ (-(1 : ℝ) / 2)) by ring]

end Papers.arxiv_2507_15471
