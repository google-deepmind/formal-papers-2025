module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Disha Shetty, Supriyo Dutta, Palak Chawla,
   Akshaya Jayashankar, Jordi Riu, Jan Nogué, K. Sugisaki, V. S. Prasannaa, "Do quantum linear
   solvers offer advantage for networks-based system of linear equations?", arXiv:2509.00913
   (v4), https://arxiv.org/abs/2509.00913. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00913.SurveyAdvantage

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Table IV & Algorithm 1 Advantage for Source/Sink-Eliminated Directed Hypercubes

This module proves that applying Algorithm 1's single-arc source/sink elimination (`addArc`
from `DirectedSurveyAndAlgorithms.lean`) to the directed hypercube family preserves asymptotic
exponential advantage for HHL, CKS(1)/AQC(1), and Dream QLS.

## Main declarations

* `Papers.arxiv_2509_00913.directedHypercubeGraph_alg1_elim_advantage`:
  `Exp, Exp, Exp` advantage classification for
  `addArc (directedHypercubeGraph (n + 2)) (fun _ ↦ 1) 0`.

## Source correspondence

* Table IV (`Directed Hypercube graph`, `main.tex:642–644, 1414–1416`) and Algorithm 1
  (Supplemental Material Section S.5.B.2, `main.tex:1422–1462`).
-/

public section

open scoped Matrix
open Filter

namespace Papers.arxiv_2509_00913

/-- **Table IV & Algorithm 1 (`directedHypercubeGraph_alg1_elim`)**: after applying Algorithm 1's
single-arc source/sink elimination `addArc (directedHypercubeGraph (n + 2)) (fun _ ↦ 1) 0`
(`DirectedSurveyAndAlgorithms.lean:752`), the resulting source/sink-free oriented directed hypercube
still achieves exponential advantage for HHL, CKS(1)/AQC(1), and Dream QLS. -/
theorem directedHypercubeGraph_alg1_elim_advantage :
    let D' := fun n : ℕ ↦ addArc (directedHypercubeGraph (n + 2)) (fun _ ↦ 1) 0
    let B := fun n : ℕ ↦ digraphArcIncMatrix ℝ (D' n)
    let N := fun n : ℕ ↦ (systemSize (Matrix.blockDilation (B n)) : ℝ)
    let s := fun n : ℕ ↦ (matrixSparsity (Matrix.blockDilation (B n)) : ℝ)
    let κ := fun n : ℕ ↦ finiteConditionNumber (Matrix.blockDilation (B n))
    HasHhlAdvantage N s κ ∧ HasCksOneAdvantage N s κ ∧ HasDreamQlsAdvantage N s κ := by
  classical
  intro D' B N s κ
  let ones : ∀ n : ℕ, Fin (n + 2) → Fin 2 := fun _ _ ↦ 1
  let G' : ∀ n : ℕ, SimpleGraph (Fin (n + 2) → Fin 2) := fun n ↦
    { Adj := fun x y ↦
        (generalizedHypercube 2 (n + 2)).Adj x y ∨
          (x = ones n ∧ y = 0) ∨ (x = 0 ∧ y = ones n)
      symm := ⟨fun _ _ h ↦ by
        rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      loopless := ⟨fun x h ↦ by
        rcases h with h | ⟨hx1, hx0⟩ | ⟨hx0, hx1⟩
        · exact (generalizedHypercube 2 (n + 2)).loopless.irrefl x h
        · have h0 := congrFun (hx1.symm.trans hx0) ⟨0, by omega⟩; simp [ones] at h0
        · have h0 := congrFun (hx0.symm.trans hx1) ⟨0, by omega⟩; simp [ones] at h0⟩ }
  have hOr : ∀ n, (D' n).IsOrientationOf (G' n) := fun n ↦ by
    refine ⟨(directedHypercubeGraph_alg1_elim (n := n + 2) (by omega)).1, ?_⟩
    have hbase := (directedHypercubeGraph_isOrientationOf (n + 2)).2
    ext x y
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, D', addArc_adj]
    constructor
    · rintro ⟨hne, (h | ⟨rfl, rfl⟩) | (h | ⟨rfl, rfl⟩)⟩
      · have hxy : (directedHypercubeGraph (n + 2)).toSimpleGraphInclusive.Adj x y :=
          ⟨hne, Or.inl h⟩
        rw [hbase] at hxy; exact Or.inl hxy
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · have hxy : (directedHypercubeGraph (n + 2)).toSimpleGraphInclusive.Adj x y :=
          ⟨hne, Or.inr h⟩
        rw [hbase] at hxy; exact Or.inl hxy
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rw [← hbase] at h; exact ⟨h.1, h.2.elim (fun h1 ↦ Or.inl (Or.inl h1))
          (fun h1 ↦ Or.inr (Or.inl h1))⟩
      · exact ⟨fun h0 ↦ by have h' := congrFun h0 ⟨0, by omega⟩; simp [ones] at h',
          Or.inl (Or.inr ⟨rfl, rfl⟩)⟩
      · exact ⟨fun h0 ↦ by have h' := congrFun h0 ⟨0, by omega⟩; simp [ones] at h',
          Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  have hN_ge : ∀ n, ((2 ^ (n + 2) : ℕ) : ℝ) ≤ N n := fun n ↦ by
    change ((2 ^ (n + 2) : ℕ) : ℝ) ≤ (systemSize (Matrix.blockDilation (B n)) : ℝ)
    rw [systemSize_blockDilation_digraphArcIncMatrix, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
    exact_mod_cast Nat.le_add_right _ _
  have hN_tend : Tendsto N atTop atTop :=
    tendsto_atTop_mono hN_ge (by
      simpa [Function.comp_def, Nat.cast_pow, Nat.cast_ofNat] using
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
          (tendsto_add_atTop_nat 2))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge (n : ℕ) : ((n + 2 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (N n) := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n + 2) := by positivity
    calc ((n + 2 : ℕ) : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (n + 2)) := (Real.log_pow 2 _).symm
      _ ≤ Real.log (N n) := Real.log_le_log h2pos (by simpa using hN_ge n)
  have hne_bot : ∀ n, D' n ≠ ⊥ := fun n hbot ↦ by
    have hadj : (D' n).Adj (ones n) 0 := Or.inr ⟨rfl, rfl⟩
    rw [hbot] at hadj; exact hadj
  have hdeg_le : ∀ n (v : Fin (n + 2) → Fin 2), (G' n).degree v ≤ n + 4 := fun n v ↦ by
    have hsub : (G' n).neighborFinset v ⊆
        insert 0 (insert (ones n) ((generalizedHypercube 2 (n + 2)).neighborFinset v)) := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      rcases hw with hw | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          ((SimpleGraph.mem_neighborFinset _ _ _).mpr hw))
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    calc (G' n).degree v = ((G' n).neighborFinset v).card := rfl
      _ ≤ (insert 0 (insert (ones n)
            ((generalizedHypercube 2 (n + 2)).neighborFinset v))).card := Finset.card_le_card hsub
      _ ≤ (insert (ones n) ((generalizedHypercube 2 (n + 2)).neighborFinset v)).card + 1 :=
            Finset.card_insert_le _ _
      _ ≤ ((generalizedHypercube 2 (n + 2)).neighborFinset v).card + 1 + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ = (generalizedHypercube 2 (n + 2)).degree v + 2 := rfl
      _ = (n + 2) * (2 - 1) + 2 := by rw [degree_generalizedHypercube]
      _ = n + 4 := by omega
  have hs1 : ∀ᶠ n in atTop, 1 ≤ s n := Eventually.of_forall fun n ↦ by
    dsimp [s, B]
    rw [matrixSparsity_blockDilation_digraphArcIncMatrix (hOr n).isOriented (hne_bot n)]
    exact_mod_cast le_trans (by decide : 1 ≤ 2) (le_max_right _ _)
  have hs_bd : ∀ᶠ n in atTop, s n ≤ 2 / Real.log 2 * (Real.log (N n)) ^ 1 :=
    Eventually.of_forall fun n ↦ by
      dsimp [s, B]
      rw [matrixSparsity_blockDilation_digraphArcIncMatrix (hOr n).isOriented (hne_bot n),
        pow_one]
      have hsup : (Finset.univ.sup fun v ↦ (D' n).inDegree v + (D' n).outDegree v) ≤ n + 4 :=
        Finset.sup_le fun v _ ↦ by
          rw [add_comm, (hOr n).outDegree_add_inDegree v]; exact hdeg_le n v
      have hmax : max (Finset.univ.sup fun v ↦ (D' n).inDegree v + (D' n).outDegree v) 2 ≤
          2 * (n + 2) := max_le (hsup.trans (by omega)) (by omega)
      have hle : ((max (Finset.univ.sup fun v ↦ (D' n).inDegree v + (D' n).outDegree v) 2 : ℕ) :
          ℝ) ≤ 2 * ((n + 2 : ℕ) : ℝ) := by exact_mod_cast hmax
      exact hle.trans (by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
        nlinarith [hlog_ge n])
  have hnt : ∀ n, Nontrivial (Fin (n + 2) → Fin 2) := fun n ↦
    Fintype.one_lt_card_iff_nontrivial.mp (by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      exact Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 2)
        (Nat.pow_le_pow_right (by decide) (by omega)))
  have hsubG : ∀ n, generalizedHypercube 2 (n + 2) ≤ G' n := fun _ _ _ h ↦ Or.inl h
  have hconn : ∀ n, (G' n).Connected := fun n ↦
    (SimpleGraph.connected_uniformHammingGraph (n + 2) (by decide)).mono (hsubG n)
  have hκ1 : ∀ᶠ n in atTop, 1 ≤ κ n := Eventually.of_forall fun n ↦ by
    dsimp [κ, B]
    rw [isOrientationOf_finiteConditionNumber_blockDilation (hOr n)]
    have _ : Nontrivial (Fin (n + 2) → Fin 2) := hnt n
    exact Real.one_le_sqrt.mpr
      (one_le_finiteConditionNumber_lapMatrix_of_connected (G' n) (hconn n))
  have hκ_bd : ∀ᶠ n in atTop, κ n ≤ 2 / Real.log 2 * (Real.log (N n)) ^ 1 :=
    Eventually.of_forall fun n ↦ by
      dsimp [κ, B]
      rw [isOrientationOf_finiteConditionNumber_blockDilation (hOr n), pow_one]
      have _ : Nontrivial (Fin (n + 2) → Fin 2) := hnt n
      rw [finiteConditionNumber_lapMatrix_of_connected (G' n) (hconn n)]
      have hHconn : (generalizedHypercube 2 (n + 2)).Connected :=
        SimpleGraph.connected_uniformHammingGraph (n + 2) (by decide)
      have haH_pos : 0 < (generalizedHypercube 2 (n + 2)).algebraicConnectivity :=
        (SimpleGraph.algebraicConnectivity_pos_iff_connected _).mpr hHconn
      have haH_mem : (generalizedHypercube 2 (n + 2)).algebraicConnectivity ∈
          nonzeroAbsSpectrum ((generalizedHypercube 2 (n + 2)).lapMatrix ℝ) := by
        refine ⟨_, ⟨?_, haH_pos.ne'⟩, abs_of_pos haH_pos⟩
        rw [mem_spectrum_lapMatrix_iff_exists_ascLapEigenvalue]
        exact ⟨⟨1, Fintype.one_lt_card⟩,
          (generalizedHypercube 2 (n + 2)).ascLapEigenvalue_one_eq_algebraicConnectivity⟩
      rw [nonzeroAbsSpectrum_lapMatrix_generalizedHypercube (by decide)] at haH_mem
      obtain ⟨k, hk1, _, hka⟩ := haH_mem
      have haH_ge : (2 : ℝ) ≤ (generalizedHypercube 2 (n + 2)).algebraicConnectivity := by
        have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        rw [hka]; norm_num; nlinarith
      obtain ⟨u, hu1, hu0, hueig⟩ :=
        SimpleGraph.exists_unit_eigenvector_algebraicConnectivity (G' n)
      have hu_dot : u ⬝ᵥ u = 1 := by simpa [dotProduct, sq] using hu1
      have hquad_eq : u ⬝ᵥ ((G' n).lapMatrix ℝ *ᵥ u) = (G' n).algebraicConnectivity := by
        rw [hueig, dotProduct_smul, smul_eq_mul, hu_dot, mul_one]
      have hquad_mono : u ⬝ᵥ ((generalizedHypercube 2 (n + 2)).lapMatrix ℝ *ᵥ u) ≤
          u ⬝ᵥ ((G' n).lapMatrix ℝ *ᵥ u) := by
        rw [← Matrix.toLinearMap₂'_apply', ← Matrix.toLinearMap₂'_apply',
          (generalizedHypercube 2 (n + 2)).lapMatrix_toLinearMap₂' ℝ u,
          (G' n).lapMatrix_toLinearMap₂' ℝ u]
        refine div_le_div_of_nonneg_right
          (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_) (by norm_num)
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact (h2 (hsubG n h1)).elim
        · positivity
        · exact le_rfl
      have hray := ((generalizedHypercube 2 (n + 2)).lapMatrix_rayleigh_sandwich hu0).1
      rw [hu_dot, mul_one] at hray
      have haG'_ge : (2 : ℝ) ≤ (G' n).algebraicConnectivity :=
        haH_ge.trans (hray.trans (hquad_mono.trans_eq hquad_eq))
      have hmax_le : (G' n).maxLapEigenvalue ≤ 2 * ((n + 4 : ℕ) : ℝ) :=
        SimpleGraph.maxLapEigenvalue_le_two_mul_of_forall_degree_le (G' n) (hdeg_le n)
      have hk_le : (G' n).maxLapEigenvalue / (G' n).algebraicConnectivity ≤ ((n + 4 : ℕ) : ℝ) := by
        calc (G' n).maxLapEigenvalue / (G' n).algebraicConnectivity
            ≤ (2 * ((n + 4 : ℕ) : ℝ)) / 2 :=
              div_le_div₀ (by positivity) hmax_le (by norm_num) haG'_ge
          _ = ((n + 4 : ℕ) : ℝ) := by ring
      have hsqrt_le : Real.sqrt ((G' n).maxLapEigenvalue / (G' n).algebraicConnectivity) ≤
          ((n + 4 : ℕ) : ℝ) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, hk_le.trans (le_self_pow₀
          (by exact_mod_cast (by omega : 1 ≤ n + 4)) (by decide))⟩
      exact hsqrt_le.trans (by
        have hn4 : ((n + 4 : ℕ) : ℝ) ≤ 2 * ((n + 2 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : n + 4 ≤ 2 * (n + 2))
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
        nlinarith [hlog_ge n])
  have h_hhl := hasHhlAdvantage_of_polylog 1 1 (div_pos two_pos hlog2) (div_pos two_pos hlog2)
    hN_tend (hs1.mono fun _ h ↦ zero_lt_one.trans_le h)
    (hκ1.mono fun _ h ↦ zero_lt_one.trans_le h) hs_bd hκ_bd
  have himp := h_hhl.to_improved_solvers (hN_tend.eventually_gt_atTop _) hs1 hκ1
  exact ⟨h_hhl, himp.2.2.1, himp.2.2.2⟩

end Papers.arxiv_2509_00913

end
