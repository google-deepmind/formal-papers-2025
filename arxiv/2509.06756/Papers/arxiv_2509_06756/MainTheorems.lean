module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Tian, Y. Zheng, Xiaoting Wang, Ching-Yi
   Lai, "Enhancing Fault-Tolerant Surface Code Decoding with Iterative Lattice Reweighting",
   arXiv:2509.06756 (v2), https://arxiv.org/abs/2509.06756. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_06756.DecodingLattice
public import Papers.arxiv_2509_06756.NoiseModel
public import Papers.arxiv_2509_06756.SurfaceCodeDistance

/-!
# Theoretical Guarantees of IRMWPM, Worked Examples, and Source Counterexamples

Formalizes the main theoretical guarantees of Section II.B.2 of `arXiv:2509.06756v2`:
- **Lemma 1**: monotonic non-increase of the joint reweighted
  matching weight $W_j \ge W_{j+0.5} \ge W_{j+1}$ across alternating MWPM updates on any
  `SymmetricReweightingSystem`, and $\mathrm{wt}(\hat{E}^{(j)}) \ge \mathrm{wt}(\hat{E}^{(j+0.5)})
  \ge \mathrm{wt}(\hat{E}^{(j+1)})$ in the code-capacity model.
- **Theorem 1 / Convergence (Section II.B.2 & Algorithm 1)**: finite-time stabilization of the
  weight sequence and pigeonhole termination of the Algorithm 1 repeat-detection stopping rule.
- **Lemma 2**: MWPM decoding radius guarantee when $\mathrm{wt}(E_X) \le
  \lfloor (d - 1)/2 \rfloor$ and $\mathrm{wt}(E_Z) \le \lfloor (d - 1)/2 \rfloor$.
- **Theorem 2**: preservation of MWPM correctability under non-increasing
  Pauli weight when $\mathrm{wt}(\hat{E}^{(0)}) \le \lfloor (d - 1)/2 \rfloor$, specialized to
  `surfaceCSSCode L`.
- **Worked 2D example (Fig. 4)** and **two compiling counterexamples** documenting the source
  formalization notes recorded in `Papers/arxiv_2509_06756/README.md`.

## Main declarations

- `Papers.arxiv_2509_06756.irmwpm_weight_chain`,
  `Papers.arxiv_2509_06756.codeCapacity_pauliWeight_nonincreasing`.
- `Papers.arxiv_2509_06756.irmwpm_weight_stabilizes_finite_time`,
  `Papers.arxiv_2509_06756.irmwpm_repeatStop_finite_time`,
  `Papers.arxiv_2509_06756.irmwpm_pair_repeats_finite_time`.
- `Papers.arxiv_2509_06756.mwpm_corrects_of_component_weight_le`,
  `Papers.arxiv_2509_06756.irmwpm_preserves_mwpm_correctability`,
  `Papers.arxiv_2509_06756.surfaceCode_irmwpm_decoding_radius`,
  `Papers.arxiv_2509_06756.surfaceCode_codeCapacity_irmwpm_corrects`.
- `Papers.arxiv_2509_06756.fig4_twoD_reweighting_improvement`,
  `Papers.arxiv_2509_06756.fig4_exact_grid_reweighting_trace`,
  `Papers.arxiv_2509_06756.erratum1_circuit_level_pauli_weight_increase`,
  `Papers.arxiv_2509_06756.erratum1_orbit_pauli_weight_increase`,
  `Papers.arxiv_2509_06756.erratum2_surfaceCode5_tie_broken_mwpm_weight`,
  `Papers.arxiv_2509_06756.witness_codeCapacity_and_decodingRadius`.

## Source correspondence

- `main_v1.4.tex` (`arXiv:2509.06756v2`, Section II.B.2,
  Lemma 1, Lemma 2, Theorem 2, Algorithm 1, Fig. 4).

## Formalization notes

Two mathematical clarifications to `arXiv:2509.06756v2` are formalized with compiling
counterexamples and repaired theorems (see `Papers/arxiv_2509_06756/README.md`):
1. Lemma 1 (`\label{lemma:nonincreasing}`, line 950) states non-increase in terms of raw Pauli
   weight $\mathrm{wt}(\hat{E}^{(j)})$ under circuit-level noise rather than reweighted matching
   weight $W_j$ (`erratum1_circuit_level_pauli_weight_increase`,
   `erratum1_orbit_pauli_weight_increase`).
2. Theorem 2's proof (`\label{thm:itMWPM}`, line 1017) asserts $\mathrm{wt}(\hat{E}^{(0)}) \le
   \mathrm{wt}(E)$ from separate $X$- and $Z$-lattice MWPM optimality
   (`erratum2_surfaceCode5_tie_broken_mwpm_weight`).
-/

@[expose] public section

namespace Papers.arxiv_2509_06756

open QuantumInformation SimpleGraph

/-! ### 1. Monotonic Non-Increase of Joint Reweighted Weight (Lemma 1) -/

section Monotonicity

variable {VX VZ : Type*} [Fintype VX] [DecidableEq VX] [Fintype VZ] [DecidableEq VZ]

/-- Half-iteration step of Lemma 1:
$W_{j+0.5} \le W_j$. -/
theorem irmwpm_weight_half_le {sys : SymmetricReweightingSystem VX VZ}
    (orb : IRMWPMOrbit sys) (j : ℕ) :
    orb.weightHalf j ≤ orb.weightFull j := by
  simp only [IRMWPMOrbit.weightHalf_def, IRMWPMOrbit.weightFull_def,
    SymmetricReweightingSystem.jointWeight_def]
  have hmin := (orb.stepZ_min j).2 (orb.matchZ j) (orb.matchZ_mem j)
  linarith

/-- Full-iteration step of Lemma 1:
$W_{j+1} \le W_{j+0.5}$. -/
theorem irmwpm_weight_full_le {sys : SymmetricReweightingSystem VX VZ}
    (orb : IRMWPMOrbit sys) (j : ℕ) :
    orb.weightFull (j + 1) ≤ orb.weightHalf j := by
  calc
    orb.weightFull (j + 1) =
        sys.latticeZ0.matchingWeight (orb.matchZ (j + 1)) +
          (sys.reweightX (orb.matchZ (j + 1)) (orb.matchZ_mem (j + 1))).matchingWeight
            (orb.matchX (j + 1)) :=
      sys.jointWeight_symm _ (orb.matchX_mem (j + 1)) _ (orb.matchZ_mem (j + 1))
    _ ≤ sys.latticeZ0.matchingWeight (orb.matchZ (j + 1)) +
          (sys.reweightX (orb.matchZ (j + 1)) (orb.matchZ_mem (j + 1))).matchingWeight
            (orb.matchX j) := by
      have hmin := (orb.stepX_min j).2 (orb.matchX j) (orb.matchX_mem j)
      linarith
    _ = orb.weightHalf j :=
      (sys.jointWeight_symm _ (orb.matchX_mem j) _ (orb.matchZ_mem (j + 1))).symm

/-- Lemma 1: across every iteration $j \ge 0$ of IRMWPM,
$W_j \ge W_{j+0.5} \ge W_{j+1}$. -/
theorem irmwpm_weight_chain {sys : SymmetricReweightingSystem VX VZ}
    (orb : IRMWPMOrbit sys) (j : ℕ) :
    orb.weightFull (j + 1) ≤ orb.weightHalf j ∧ orb.weightHalf j ≤ orb.weightFull j :=
  ⟨irmwpm_weight_full_le orb j, irmwpm_weight_half_le orb j⟩

/-- Antitonicity of the full-iteration weight sequence $j \mapsto W_j$. -/
theorem irmwpm_weightFull_antitone {sys : SymmetricReweightingSystem VX VZ}
    (orb : IRMWPMOrbit sys) :
    Antitone orb.weightFull :=
  antitone_nat_of_succ_le fun j ↦ (irmwpm_weight_full_le orb j).trans (irmwpm_weight_half_le orb j)

/-- Non-negativity of every full-iteration weight $W_j \ge 0$. -/
theorem irmwpm_weightFull_nonneg {sys : SymmetricReweightingSystem VX VZ}
    (orb : IRMWPMOrbit sys) (j : ℕ) :
    0 ≤ orb.weightFull j :=
  add_nonneg (sys.latticeX0.matchingWeight_nonneg _) ((sys.reweightZ _ _).matchingWeight_nonneg _)

/-- Code-capacity specialization of Lemma 1:
$\mathrm{wt}(\hat{E}^{(j)}) \ge \mathrm{wt}(\hat{E}^{(j+0.5)}) \ge \mathrm{wt}(\hat{E}^{(j+1)})$. -/
theorem codeCapacity_pauliWeight_nonincreasing {n : ℕ} (M : CodeCapacityModel n VX VZ)
    (orb : IRMWPMOrbit M.toReweightingSystem) (j : ℕ) :
    pauliWeight (M.pauliCorrection (orb.matchX (j + 1)) (orb.matchZ (j + 1))) ≤
        pauliWeight (M.pauliCorrection (orb.matchX j) (orb.matchZ (j + 1))) ∧
      pauliWeight (M.pauliCorrection (orb.matchX j) (orb.matchZ (j + 1))) ≤
        pauliWeight (M.pauliCorrection (orb.matchX j) (orb.matchZ j)) := by
  obtain ⟨hfull, hhalf⟩ := irmwpm_weight_chain orb j
  simp only [IRMWPMOrbit.weightFull_def, IRMWPMOrbit.weightHalf_def] at hfull hhalf
  rw [M.jointWeight_eq_pauliWeight (orb.matchX_mem (j + 1)) (orb.matchZ_mem (j + 1)),
    M.jointWeight_eq_pauliWeight (orb.matchX_mem j) (orb.matchZ_mem (j + 1))] at hfull
  rw [M.jointWeight_eq_pauliWeight (orb.matchX_mem j) (orb.matchZ_mem (j + 1)),
    M.jointWeight_eq_pauliWeight (orb.matchX_mem j) (orb.matchZ_mem j)] at hhalf
  exact ⟨by exact_mod_cast hfull, by exact_mod_cast hhalf⟩

end Monotonicity

/-! ### 2. Finite-Time Stabilization and Algorithm 1 Termination -/

section Convergence

variable {VX VZ : Type*} [Fintype VX] [DecidableEq VX] [Fintype VZ] [DecidableEq VZ]

/-- In the code-capacity model, the integer Pauli weight sequence stabilizes in at most
$\mathrm{wt}(\hat{E}^{(0)})$ full iterations. -/
theorem codeCapacity_pauliWeight_stabilizes {n : ℕ} (M : CodeCapacityModel n VX VZ)
    (orb : IRMWPMOrbit M.toReweightingSystem) :
    ∃ k ≤ pauliWeight (M.pauliCorrection (orb.matchX 0) (orb.matchZ 0)),
      pauliWeight (M.pauliCorrection (orb.matchX (k + 1)) (orb.matchZ (k + 1))) =
        pauliWeight (M.pauliCorrection (orb.matchX k) (orb.matchZ k)) := by
  let w : ℕ → ℕ := fun j ↦ pauliWeight (M.pauliCorrection (orb.matchX j) (orb.matchZ j))
  change ∃ k ≤ w 0, w (k + 1) = w k
  have hant : ∀ j : ℕ, w (j + 1) ≤ w j := fun j ↦
    (codeCapacity_pauliWeight_nonincreasing M orb j).1.trans
      (codeCapacity_pauliWeight_nonincreasing M orb j).2
  by_contra hnone
  push Not at hnone
  have hdrop : ∀ m : ℕ, m ≤ w 0 + 1 → w m + m ≤ w 0 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := hant m
      have hne : w (m + 1) ≠ w m := hnone m (by omega)
      omega
  have hcontra := hdrop (w 0 + 1) (le_refl _)
  omega

/-- Finite-time stabilization of the real-valued weight sequence $W_j$ on finite decoding
graphs (`main_v1.4.tex`, line 984): since there are finitely many subgraph pairs on finite
vertex types `VX` and `VZ`, any antitone sequence $j \mapsto W_j$ eventually becomes constant. -/
theorem irmwpm_weight_stabilizes_finite_time {sys : SymmetricReweightingSystem VX VZ}
    (orb : IRMWPMOrbit sys) :
    ∃ K : ℕ, ∀ j ≥ K,
      orb.weightFull j = orb.weightFull K ∧ orb.weightHalf j = orb.weightFull K := by
  classical
  let f : Subgraph sys.latticeX0.graph × Subgraph sys.latticeZ0.graph → ℝ :=
    fun p ↦ if h : p.1 ∈ sys.admX then sys.jointWeight p.1 h p.2 else 0
  have hmem : ∀ j : ℕ, orb.weightFull j ∈ Set.range f := fun j ↦
    ⟨(orb.matchX j, orb.matchZ j), by simp [f, IRMWPMOrbit.weightFull_def, orb.matchX_mem j]⟩
  have hfin : (Set.range f).Finite := Set.finite_range f
  let S : Finset ℝ := hfin.toFinset
  have hmemS : ∀ j : ℕ, orb.weightFull j ∈ S := fun j ↦ hfin.mem_toFinset.mpr (hmem j)
  have hant : Antitone orb.weightFull := irmwpm_weightFull_antitone orb
  have hbound : ∀ (m k : ℕ),
      (S.filter fun v ↦ v ≤ orb.weightFull k).card ≤ m →
      ∃ K ≥ k, ∀ j ≥ K, orb.weightFull j = orb.weightFull K := by
    intro m
    induction m with
    | zero =>
      intro k hk0
      exfalso
      have hk_in : orb.weightFull k ∈ S.filter (fun v ↦ v ≤ orb.weightFull k) :=
        Finset.mem_filter.mpr ⟨hmemS k, le_refl _⟩
      have hpos := Finset.card_pos.mpr ⟨_, hk_in⟩
      omega
    | succ m ih =>
      intro k hkm
      by_cases hconst : ∀ j ≥ k, orb.weightFull j = orb.weightFull k
      · exact ⟨k, le_refl k, hconst⟩
      · push Not at hconst
        obtain ⟨k', hk'ge, hk'ne⟩ := hconst
        have hk'lt : orb.weightFull k' < orb.weightFull k :=
          lt_of_le_of_ne (hant hk'ge) hk'ne
        have hsub : (S.filter fun v ↦ v ≤ orb.weightFull k') ⊂
            (S.filter fun v ↦ v ≤ orb.weightFull k) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro v hv
            simp only [Finset.mem_filter] at hv ⊢
            exact ⟨hv.1, hv.2.trans hk'lt.le⟩
          · intro heq
            have hk_in : orb.weightFull k ∈ S.filter (fun v ↦ v ≤ orb.weightFull k) :=
              Finset.mem_filter.mpr ⟨hmemS k, le_refl _⟩
            rw [← heq, Finset.mem_filter] at hk_in
            linarith
        have hcard_lt : (S.filter fun v ↦ v ≤ orb.weightFull k').card <
            (S.filter fun v ↦ v ≤ orb.weightFull k).card :=
          Finset.card_lt_card hsub
        obtain ⟨K, hKge, hK⟩ := ih k' (by omega)
        exact ⟨K, hk'ge.trans hKge, hK⟩
  obtain ⟨K, _, hK⟩ := hbound S.card 0 (Finset.card_filter_le _ _)
  refine ⟨K, fun j hj ↦ ?_⟩
  have hKj : orb.weightFull j = orb.weightFull K := hK j hj
  have hKj1 : orb.weightFull (j + 1) = orb.weightFull K := hK (j + 1) (by omega)
  obtain ⟨hfull, hhalf⟩ := irmwpm_weight_chain orb j
  exact ⟨hKj, by linarith⟩

/-- Pigeonhole termination of Algorithm 1 (`irmwpmRepeatStop`): on finite decoding graphs, a
previously visited matching $\mathcal{M}_X^{(j)}$ must recur within at most
`Fintype.card (Subgraph sys.latticeX0.graph)` iterations. -/
theorem irmwpm_repeatStop_finite_time {sys : SymmetricReweightingSystem VX VZ}
    (orb : IRMWPMOrbit sys) :
    ∃ k : ℕ, irmwpmRepeatStop orb k := by
  classical
  let N := Fintype.card (Subgraph sys.latticeX0.graph)
  have hnotinj : ¬Function.Injective (fun i : Fin (N + 1) ↦ orb.matchX i.val) := by
    intro hinj
    have hcard := Fintype.card_le_of_injective _ hinj
    simp [N] at hcard
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨a, b, heq, hne⟩ := hnotinj
  have hvalne : a.val ≠ b.val := Fin.val_ne_of_ne hne
  rcases lt_or_gt_of_ne hvalne with hlt | hgt
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b.val ≠ 0)
    rw [Nat.succ_eq_add_one] at hk
    refine ⟨k, Or.inl ⟨a.val, by omega, ?_⟩⟩
    rw [← hk]
    exact heq.symm
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a.val ≠ 0)
    rw [Nat.succ_eq_add_one] at hk
    refine ⟨k, Or.inl ⟨b.val, by omega, ?_⟩⟩
    rw [← hk]
    exact heq

/-- Full state-pair recurrence on finite decoding graphs: by pigeonhole on
`Subgraph sys.latticeX0.graph × Subgraph sys.latticeZ0.graph`, the joint matching pair
$(\mathcal{M}_X^{(j)}, \mathcal{M}_Z^{(j)})$ must repeat in finite time. -/
theorem irmwpm_pair_repeats_finite_time {sys : SymmetricReweightingSystem VX VZ}
    (orb : IRMWPMOrbit sys) :
    ∃ j₁ j₂ : ℕ, j₁ < j₂ ∧ orb.matchX j₂ = orb.matchX j₁ ∧ orb.matchZ j₂ = orb.matchZ j₁ := by
  classical
  let N := Fintype.card (Subgraph sys.latticeX0.graph × Subgraph sys.latticeZ0.graph)
  have hnotinj :
      ¬Function.Injective (fun i : Fin (N + 1) ↦ (orb.matchX i.val, orb.matchZ i.val)) := by
    intro hinj
    have hcard := Fintype.card_le_of_injective _ hinj
    simp [N] at hcard
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨a, b, heq, hne⟩ := hnotinj
  have hvalne : a.val ≠ b.val := Fin.val_ne_of_ne hne
  rcases lt_or_gt_of_ne hvalne with hlt | hgt
  · exact ⟨a.val, b.val, hlt, congrArg Prod.fst heq.symm, congrArg Prod.snd heq.symm⟩
  · exact ⟨b.val, a.val, hgt, congrArg Prod.fst heq, congrArg Prod.snd heq⟩

end Convergence

/-! ### 3. Decoding Radius Guarantees (Lemma 2 and Theorem 2) -/

section DecodingRadius

/-- **Lemma 2**: On a CSS code of minimum distance $d$, if an $n$-qubit
Pauli error $E = E_X E_Z$ satisfies $\mathrm{wt}(E_X) \le \lfloor (d - 1)/2 \rfloor$ and
$\mathrm{wt}(E_Z) \le \lfloor (d - 1)/2 \rfloor$, then any syndrome-matching correction
$\hat{E}$ whose $X$- and $Z$-components have weight no greater than those of $E$ recovers the
exact logical state (`C.Corrects hatE E`). -/
theorem mwpm_corrects_of_component_weight_le {n d : ℕ} {C : CSSCode n}
    (hDist : C.IsCodeDistance d) {E hatE : pauliQubitGroup n}
    (hSyn : C.hasTrivialSyndrome (hatE * E))
    (hxE : pauliWeight (pauliXComponent E) ≤ (d - 1) / 2)
    (hzE : pauliWeight (pauliZComponent E) ≤ (d - 1) / 2)
    (hxHat : pauliWeight (pauliXComponent hatE) ≤ pauliWeight (pauliXComponent E))
    (hzHat : pauliWeight (pauliZComponent hatE) ≤ pauliWeight (pauliZComponent E)) :
    C.Corrects hatE E := by
  obtain ⟨hd1, hclean, _⟩ := hDist
  have hphX : ∀ x y : Bool, pauliMulPhase x false y false = 0 := by decide
  have hphZ : ∀ x y : Bool, pauliMulPhase false x false y = 0 := by decide
  have hxProd : pauliXComponent (hatE * E) = pauliXComponent hatE * pauliXComponent E := by
    rw [pauliXComponent_def, pauliXComponent_def, pauliXComponent_def, mkPauli_mul]
    simp [hphX]
  have hzProd : pauliZComponent (hatE * E) = pauliZComponent hatE * pauliZComponent E := by
    rw [pauliZComponent_def, pauliZComponent_def, pauliZComponent_def, mkPauli_mul]
    simp [hphZ]
  have hxWt : pauliWeight (pauliXComponent (hatE * E)) < d := by
    rw [hxProd]
    have h1 := pauliWeight_mul_le (pauliXComponent hatE) (pauliXComponent E)
    omega
  have hzWt : pauliWeight (pauliZComponent (hatE * E)) < d := by
    rw [hzProd]
    have h1 := pauliWeight_mul_le (pauliZComponent hatE) (pauliZComponent E)
    omega
  have hxSyn : C.hasTrivialSyndrome (pauliXComponent (hatE * E)) := by
    refine ⟨?_, funext fun i ↦ by
      simp [CSSCode.xSyndrome_apply, pauliXComponent_def, binaryDot_def]⟩
    ext j
    simpa [CSSCode.zSyndrome_apply, pauliXComponent_def] using congrFun hSyn.1 j
  have hzSyn : C.hasTrivialSyndrome (pauliZComponent (hatE * E)) := by
    refine ⟨funext fun j ↦ by
      simp [CSSCode.zSyndrome_apply, pauliZComponent_def, binaryDot_def], ?_⟩
    ext i
    simpa [CSSCode.xSyndrome_apply, pauliZComponent_def] using congrFun hSyn.2 i
  obtain ⟨k', hfac⟩ := pauli_eq_phase_mul_X_mul_Z (hatE * E)
  have hmemX := hclean _ hxSyn hxWt
  have hmemZ := hclean _ hzSyn hzWt
  have hmemProd := C.inStabilizerModPhase_mul hmemX hmemZ
  obtain ⟨k, hk⟩ := hmemProd
  refine ⟨k - k', ?_⟩
  have hid :
      mkPauli (k - k') (fun _ : Fin n ↦ false) (fun _ ↦ false) * (hatE * E) =
        mkPauli k (fun _ : Fin n ↦ false) (fun _ ↦ false) *
          (pauliXComponent (hatE * E) * pauliZComponent (hatE * E)) := by
    conv_lhs => rw [hfac]
    rw [← mul_assoc (mkPauli (k - k') _ _), ← mul_assoc (mkPauli (k - k') _ _), mkPauli_mul]
    simp only [pauliMulPhase_false_false_left, Finset.sum_const_zero, add_zero, Bool.false_xor,
      sub_add_cancel, mul_assoc]
  rwa [hid]

/-- **Theorem 2**: On a CSS code of minimum distance $d$, suppose an
error $E$ is corrected by the initial MWPM estimate $\hat{E}^{(0)}$ (`C.Corrects hatE₀ E`) with
$\mathrm{wt}(\hat{E}^{(0)}) \le \lfloor (d - 1)/2 \rfloor$, and after $k$ IRMWPM iterations the
estimate $\hat{E}^{(k)}$ matches the syndrome of $E$ and satisfies $\mathrm{wt}(\hat{E}^{(k)})
\le \mathrm{wt}(\hat{E}^{(0)})$. Then $\mathrm{wt}(\hat{E}^{(0)} \hat{E}^{(k)}) < d$, so
$\hat{E}^{(0)} \hat{E}^{(k)}$ is a stabilizer up to phase and IRMWPM corrects $E$
(`C.Corrects hatEk E`). -/
theorem irmwpm_preserves_mwpm_correctability {n d : ℕ} {C : CSSCode n}
    (hDist : C.IsCodeDistance d) {E hatE₀ hatEk : pauliQubitGroup n}
    (hCorr₀ : C.Corrects hatE₀ E)
    (hSynK : C.hasTrivialSyndrome (hatEk * E))
    (hWt₀ : pauliWeight hatE₀ ≤ (d - 1) / 2)
    (hMono : pauliWeight hatEk ≤ pauliWeight hatE₀) :
    C.Corrects hatEk E := by
  obtain ⟨hd1, hclean, _⟩ := hDist
  have hSyn₀ : C.hasTrivialSyndrome (hatE₀ * E) :=
    C.hasTrivialSyndrome_of_inStabilizerModPhase hCorr₀
  have hEq₀ := (C.hasTrivialSyndrome_mul_iff_eq_syndrome hatE₀ E).mp hSyn₀
  have hEqK := (C.hasTrivialSyndrome_mul_iff_eq_syndrome hatEk E).mp hSynK
  have hSynDiff : C.hasTrivialSyndrome (hatE₀ * hatEk) :=
    (C.hasTrivialSyndrome_mul_iff_eq_syndrome hatE₀ hatEk).mpr
      ⟨hEq₀.1.trans hEqK.1.symm, hEq₀.2.trans hEqK.2.symm⟩
  have hWtDiff : pauliWeight (hatE₀ * hatEk) < d := by
    have h1 := pauliWeight_mul_le hatE₀ hatEk
    omega
  have hStabDiff : C.InStabilizerModPhase (hatE₀ * hatEk) :=
    hclean (hatE₀ * hatEk) hSynDiff hWtDiff
  obtain ⟨k₁, hk₁⟩ := hStabDiff
  obtain ⟨k₂, hk₂⟩ := hCorr₀
  have hprod_mem :
      (mkPauli k₁ (fun _ ↦ false) (fun _ ↦ false) * (hatE₀ * hatEk)) *
        (mkPauli k₂ (fun _ ↦ false) (fun _ ↦ false) * (hatE₀ * E)) ∈ C.stabilizerGroup :=
    C.stabilizerGroup.mul_mem hk₁ hk₂
  let P₁ := (hatE₀ * hatEk) * (hatE₀ * E)
  let P₂ := hatEk * E
  have hx_eq : pauliXVec P₁ = pauliXVec P₂ := by
    funext q
    simp only [P₁, P₂, pauliXVec_mul]
    cases pauliXVec hatE₀ q <;> cases pauliXVec hatEk q <;> cases pauliXVec E q <;> decide
  have hz_eq : pauliZVec P₁ = pauliZVec P₂ := by
    funext q
    simp only [P₁, P₂, pauliZVec_mul]
    cases pauliZVec hatE₀ q <;> cases pauliZVec hatEk q <;> cases pauliZVec E q <;> decide
  have hcomm : Commute (hatE₀ * hatEk) (mkPauli k₂ (fun _ : Fin n ↦ false) (fun _ ↦ false)) := by
    conv_lhs => rw [← mkPauli_coords (hatE₀ * hatEk)]
    rw [commute_mkPauli_iff]
    simp [symplecticInner_def, binaryDot_def]
  have hphase_mul :
      mkPauli (k₁ + k₂) (fun _ : Fin n ↦ false) (fun _ ↦ false) =
        mkPauli k₁ (fun _ : Fin n ↦ false) (fun _ ↦ false) *
          mkPauli k₂ (fun _ : Fin n ↦ false) (fun _ ↦ false) := by
    rw [mkPauli_mul]
    simp
  have hP1_mem :
      mkPauli (k₁ + k₂) (fun _ : Fin n ↦ false) (fun _ ↦ false) * P₁ ∈ C.stabilizerGroup := by
    have heq :
        mkPauli (k₁ + k₂) (fun _ : Fin n ↦ false) (fun _ ↦ false) * P₁ =
          (mkPauli k₁ (fun _ : Fin n ↦ false) (fun _ ↦ false) * (hatE₀ * hatEk)) *
            (mkPauli k₂ (fun _ : Fin n ↦ false) (fun _ ↦ false) * (hatE₀ * E)) := by
      dsimp only [P₁]
      rw [hphase_mul, mul_assoc (mkPauli k₁ _ _), ← mul_assoc (mkPauli k₂ _ _), ← hcomm.eq,
        mul_assoc (mkPauli k₁ _ _), ← mul_assoc (hatE₀ * hatEk)]
    rwa [heq]
  let kΔ : ZMod 4 := pauliPhaseCoord P₁ - pauliPhaseCoord P₂
  have hP1_P2 : P₁ = mkPauli kΔ (fun _ ↦ false) (fun _ ↦ false) * P₂ := by
    conv_lhs => rw [← mkPauli_coords P₁]
    conv_rhs => rw [← mkPauli_coords P₂]
    rw [mkPauli_mul]
    simp only [pauliMulPhase_false_false_left, Finset.sum_const_zero, add_zero, Bool.false_xor,
      hx_eq, hz_eq, kΔ, sub_add_cancel]
  refine ⟨k₁ + k₂ + kΔ, ?_⟩
  have hfinal :
      mkPauli (k₁ + k₂ + kΔ) (fun _ : Fin n ↦ false) (fun _ ↦ false) * P₂ =
        mkPauli (k₁ + k₂) (fun _ : Fin n ↦ false) (fun _ ↦ false) * P₁ := by
    rw [hP1_P2, ← mul_assoc (mkPauli (k₁ + k₂) _ _), mkPauli_mul]
    simp
  change mkPauli (k₁ + k₂ + kΔ) (fun _ : Fin n ↦ false) (fun _ ↦ false) * P₂ ∈ C.stabilizerGroup
  rwa [hfinal]

/-- Combined end-to-end decoding radius theorem specialized to the $[[L^2 + (L - 1)^2, 1, L]]$
planar surface code (`surfaceCSSCode L`): for any $L \ge 1$ and error $E$ with
$\mathrm{wt}(E_X), \mathrm{wt}(E_Z) \le \lfloor (L - 1)/2 \rfloor$, if the initial MWPM
estimate $\hat{E}^{(0)}$ has weight $\le \lfloor (L - 1)/2 \rfloor$ and component weights
bounded by those of $E$, then every $k$-th IRMWPM iterate $\hat{E}^{(k)}$ of non-increasing
Pauli weight recovers the exact logical state. -/
theorem surfaceCode_irmwpm_decoding_radius {L : ℕ} (hL : 1 ≤ L)
    {E hatE₀ hatEk : pauliQubitGroup (surfaceDataCount L)}
    (hSyn₀ : (surfaceCSSCode L).hasTrivialSyndrome (hatE₀ * E))
    (hSynK : (surfaceCSSCode L).hasTrivialSyndrome (hatEk * E))
    (hxE : pauliWeight (pauliXComponent E) ≤ (L - 1) / 2)
    (hzE : pauliWeight (pauliZComponent E) ≤ (L - 1) / 2)
    (hxHat₀ : pauliWeight (pauliXComponent hatE₀) ≤ pauliWeight (pauliXComponent E))
    (hzHat₀ : pauliWeight (pauliZComponent hatE₀) ≤ pauliWeight (pauliZComponent E))
    (hWt₀ : pauliWeight hatE₀ ≤ (L - 1) / 2)
    (hMono : pauliWeight hatEk ≤ pauliWeight hatE₀) :
    (surfaceCSSCode L).Corrects hatEk E :=
  irmwpm_preserves_mwpm_correctability (isCodeDistance_surfaceCSSCode hL)
    (mwpm_corrects_of_component_weight_le (isCodeDistance_surfaceCSSCode hL)
      hSyn₀ hxE hzE hxHat₀ hzHat₀)
    hSynK hWt₀ hMono

/-- End-to-end decoding radius theorem coupling `CodeCapacityModel` and `IRMWPMOrbit` on the
$[[L^2 + (L - 1)^2, 1, L]]$ planar surface code (`surfaceCSSCode L`): for any $L \ge 1$ and error
$E$ with $\mathrm{wt}(E) \le \lfloor (L - 1)/2 \rfloor$, if the initial MWPM correction
$\hat{E}^{(0)}$ matches $E$'s syndrome, satisfies $\mathrm{wt}(\hat{E}^{(0)}_X) \le
\mathrm{wt}(E_X)$, $\mathrm{wt}(\hat{E}^{(0)}_Z) \le \mathrm{wt}(E_Z)$, and
$\mathrm{wt}(\hat{E}^{(0)}) \le \lfloor (L - 1)/2 \rfloor$, and every IRMWPM iterate $\hat{E}^{(k)}$
matches $E$'s syndrome, then every iterate $\hat{E}^{(k)}$ and every bounded Algorithm 1 output
`irmwpmRunBounded orb T` recovers the exact logical state. -/
theorem surfaceCode_codeCapacity_irmwpm_corrects
    {VX VZ : Type*} [Fintype VX] [DecidableEq VX] [Fintype VZ] [DecidableEq VZ]
    {L : ℕ} (hL : 1 ≤ L)
    (M : CodeCapacityModel (surfaceDataCount L) VX VZ)
    (orb : IRMWPMOrbit M.toReweightingSystem)
    {E : pauliQubitGroup (surfaceDataCount L)}
    (hWtE : pauliWeight E ≤ (L - 1) / 2)
    (hSyn₀ : (surfaceCSSCode L).hasTrivialSyndrome
      (M.pauliCorrection (orb.matchX 0) (orb.matchZ 0) * E))
    (hxHat₀ : pauliWeight (pauliXComponent (M.pauliCorrection (orb.matchX 0) (orb.matchZ 0))) ≤
      pauliWeight (pauliXComponent E))
    (hzHat₀ : pauliWeight (pauliZComponent (M.pauliCorrection (orb.matchX 0) (orb.matchZ 0))) ≤
      pauliWeight (pauliZComponent E))
    (hWt₀ : pauliWeight (M.pauliCorrection (orb.matchX 0) (orb.matchZ 0)) ≤ (L - 1) / 2)
    (hSynK : ∀ k : ℕ, (surfaceCSSCode L).hasTrivialSyndrome
      (M.pauliCorrection (orb.matchX k) (orb.matchZ k) * E)) :
    (∀ k : ℕ, (surfaceCSSCode L).Corrects (M.pauliCorrection (orb.matchX k) (orb.matchZ k)) E) ∧
      (∀ T : ℕ, let res := irmwpmRunBounded orb T
        (surfaceCSSCode L).Corrects (M.pauliCorrection res.1 res.2) E) := by
  have hxE : pauliWeight (pauliXComponent E) ≤ (L - 1) / 2 :=
    (pauliWeight_pauliXComponent_le E).trans hWtE
  have hzE : pauliWeight (pauliZComponent E) ≤ (L - 1) / 2 :=
    (pauliWeight_pauliZComponent_le E).trans hWtE
  have hmono : ∀ k : ℕ,
      pauliWeight (M.pauliCorrection (orb.matchX k) (orb.matchZ k)) ≤
        pauliWeight (M.pauliCorrection (orb.matchX 0) (orb.matchZ 0)) := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      obtain ⟨hfull, hhalf⟩ := codeCapacity_pauliWeight_nonincreasing M orb k
      exact (hfull.trans hhalf).trans ih
  have hAll : ∀ k : ℕ,
      (surfaceCSSCode L).Corrects (M.pauliCorrection (orb.matchX k) (orb.matchZ k)) E :=
    fun k ↦ surfaceCode_irmwpm_decoding_radius hL hSyn₀ (hSynK k) hxE hzE hxHat₀ hzHat₀ hWt₀
      (hmono k)
  refine ⟨hAll, fun T ↦ ?_⟩
  obtain ⟨m, _, hm⟩ := irmwpmRunBounded_exists_index orb T
  dsimp only
  rw [hm]
  exact hAll m

end DecodingRadius

/-! ### 4. Worked 2D Reweighting Example (Fig. 4) and Source Counterexamples -/

section WorkedExampleAndCounterexamples

/-- **Worked 2D Reweighting Example (Fig. 4, `main_v1.4.tex`, lines 760–784)**:
On the $[[13, 1, 3]]$ planar surface code (`surfaceCSSCode 3`), let
$E = Y_{q_1} Y_{q_2}$ be a correlated two-qubit error on adjacent bottom-row horizontal qubits
$q_1 = \mathrm{hQubit}\,3\,2\,0$ and $q_2 = \mathrm{hQubit}\,3\,2\,1$.
- Independent uncoupled MWPM can select $\hat{E}_X^{(0)} = X_{q_3}$
  ($q_3 = \mathrm{hQubit}\,3\,2\,2$, weight `1`) and $\hat{E}_Z^{(0)} = Z_{q_1} Z_{q_2}$
  (weight `2`), matching the exact syndrome of $E$ with joint Pauli weight `3`, yet producing a
  logical $\overline{X}$ failure
  (`¬(surfaceCSSCode 3).Corrects (\hat{E}_X^{(0)} * \hat{E}_Z^{(0)}) E`).
- Under the 2D code-capacity reweighting rule (edges supported on $\hat{E}_Z^{(0)}$ are
  reweighted from `1` to `0`), the true $X$-error $\hat{E}_X^{(1)} = X_{q_1} X_{q_2}$ has
  reweighted $X$-cost `0 < 1`, strictly reduces the joint Pauli weight from `3` to `2`, and
  recovers the exact logical state
  (`(surfaceCSSCode 3).Corrects (\hat{E}_X^{(1)} * \hat{E}_Z^{(0)}) E`). -/
theorem fig4_twoD_reweighting_improvement :
    let q₁ := hQubit 3 ⟨2, by decide⟩ ⟨0, by decide⟩
    let q₂ := hQubit 3 ⟨2, by decide⟩ ⟨1, by decide⟩
    let q₃ := hQubit 3 ⟨2, by decide⟩ ⟨2, by decide⟩
    let E : pauliQubitGroup (surfaceDataCount 3) :=
      mkPauli 0 (fun q ↦ decide (q = q₁ ∨ q = q₂)) (fun q ↦ decide (q = q₁ ∨ q = q₂))
    let hatEX₀ : pauliQubitGroup (surfaceDataCount 3) :=
      mkPauli 0 (fun q ↦ decide (q = q₃)) (fun _ ↦ false)
    let hatEZ₀ : pauliQubitGroup (surfaceDataCount 3) :=
      mkPauli 0 (fun _ ↦ false) (fun q ↦ decide (q = q₁ ∨ q = q₂))
    let hatEX₁ : pauliQubitGroup (surfaceDataCount 3) :=
      mkPauli 0 (fun q ↦ decide (q = q₁ ∨ q = q₂)) (fun _ ↦ false)
    (surfaceCSSCode 3).hasTrivialSyndrome ((hatEX₀ * hatEZ₀) * E) ∧
      pauliWeight (hatEX₀ * hatEZ₀) = 3 ∧
      ¬(surfaceCSSCode 3).Corrects (hatEX₀ * hatEZ₀) E ∧
      (surfaceCSSCode 3).hasTrivialSyndrome ((hatEX₁ * hatEZ₀) * E) ∧
      pauliWeight (hatEX₁ * hatEZ₀) = 2 ∧
      (surfaceCSSCode 3).Corrects (hatEX₁ * hatEZ₀) E := by
  intro q₁ q₂ q₃ E hatEX₀ hatEZ₀ hatEX₁
  have hsyn₀ : (surfaceCSSCode 3).hasTrivialSyndrome ((hatEX₀ * hatEZ₀) * E) := by
    refine ⟨funext fun j ↦ ?_, funext fun i ↦ ?_⟩
    · simp only [hatEX₀, hatEZ₀, E, CSSCode.zSyndrome_apply, surfaceCSSCode_zChecks, mkPauli_mul,
        pauliXVec_mkPauli, Pi.zero_apply]
      fin_cases j <;> decide
    · simp only [hatEX₀, hatEZ₀, E, CSSCode.xSyndrome_apply, surfaceCSSCode_xChecks, mkPauli_mul,
        pauliZVec_mkPauli, Pi.zero_apply]
      fin_cases i <;> decide
  have hwt₀ : pauliWeight (hatEX₀ * hatEZ₀) = 3 := by
    simp only [hatEX₀, hatEZ₀, mkPauli_mul, pauliWeight_mkPauli]
    decide
  have hfail₀ : ¬(surfaceCSSCode 3).Corrects (hatEX₀ * hatEZ₀) E := by
    intro hcorr
    obtain ⟨k, hk⟩ := hcorr
    let P := (hatEX₀ * hatEZ₀) * E
    have hlog_eq :
        mkPauli (-(pauliPhaseCoord P)) (fun _ ↦ false) (fun _ ↦ false) * P =
          surfaceLogicalX 3 := by
      simp only [P, hatEX₀, hatEZ₀, E, surfaceLogicalX_def, mkPauli_mul, pauliPhaseCoord_mkPauli,
        pauliMulPhase_false_false_left, Finset.sum_const_zero, add_zero, Bool.false_xor]
      congr 1
      · ring
      · funext q
        fin_cases q <;> decide
      · funext q
        fin_cases q <;> decide
    refine not_inStabilizerModPhase_surfaceLogicalX (by decide : 1 ≤ 3)
      ⟨k + pauliPhaseCoord P, ?_⟩
    have hphase_shift :
        mkPauli (k + pauliPhaseCoord P) (fun _ ↦ false) (fun _ ↦ false) * surfaceLogicalX 3 =
          mkPauli k (fun _ ↦ false) (fun _ ↦ false) * P := by
      rw [← hlog_eq, ← mul_assoc, mkPauli_mul]
      simp
    rw [hphase_shift]
    exact hk
  have hsyn₁ : (surfaceCSSCode 3).hasTrivialSyndrome ((hatEX₁ * hatEZ₀) * E) := by
    refine ⟨funext fun j ↦ ?_, funext fun i ↦ ?_⟩
    · simp only [hatEX₁, hatEZ₀, E, CSSCode.zSyndrome_apply, surfaceCSSCode_zChecks, mkPauli_mul,
        pauliXVec_mkPauli, Pi.zero_apply]
      fin_cases j <;> decide
    · simp only [hatEX₁, hatEZ₀, E, CSSCode.xSyndrome_apply, surfaceCSSCode_xChecks, mkPauli_mul,
        pauliZVec_mkPauli, Pi.zero_apply]
      fin_cases i <;> decide
  have hwt₁ : pauliWeight (hatEX₁ * hatEZ₀) = 2 := by
    simp only [hatEX₁, hatEZ₀, mkPauli_mul, pauliWeight_mkPauli]
    decide
  have hsucc₁ : (surfaceCSSCode 3).Corrects (hatEX₁ * hatEZ₀) E := by
    refine ⟨-(pauliPhaseCoord ((hatEX₁ * hatEZ₀) * E)), ?_⟩
    have hid :
        mkPauli (-(pauliPhaseCoord ((hatEX₁ * hatEZ₀) * E))) (fun _ ↦ false) (fun _ ↦ false) *
          ((hatEX₁ * hatEZ₀) * E) = 1 := by
      have h1 : mkPauli (0 : ZMod 4) (fun _ : Fin (surfaceDataCount 3) ↦ false) (fun _ ↦ false) =
          1 := Subtype.ext pauliNUnitary_zero_false_false
      rw [← h1]
      simp only [hatEX₁, hatEZ₀, E, mkPauli_mul, pauliPhaseCoord_mkPauli,
        pauliMulPhase_false_false_left, Finset.sum_const_zero, add_zero, Bool.false_xor]
      congr 1
      · ring
      · funext q
        fin_cases q <;> decide
      · funext q
        fin_cases q <;> decide
    rw [hid]
    exact (surfaceCSSCode 3).stabilizerGroup.one_mem
  exact ⟨hsyn₀, hwt₀, hfail₀, hsyn₁, hwt₁, hsucc₁⟩

/-- **Source Counterexample 1 (`README.md` Formalization Notes, Item 1 — Lemma 1,
`main_v1.4.tex`, line 950)**:
Under circuit-level depolarizing noise (Table III) at physical error rate $p = 1/1000$, replacing a
single unconditioned primal edge of type `a` (standalone probability $P(\mathrm{a}) = 31p/15$,
Eq. (1)) by two correlated primal edges of type `e1` conditioned on a type-`c` dual edge
($P(\mathrm{e}_1 \mid \mathrm{c}) = 1/8$, Table III) strictly **decreases** the reweighted matching
weight ($-\ln P(\mathrm{a}) > 2(-\ln P(\mathrm{e}_1 \mid \mathrm{c}))$), yet strictly
**increases** the raw edge/Pauli count from `1` to `2`. -/
theorem erratum1_circuit_level_pauli_weight_increase :
    let p : ℝ := 1 / 1000
    let wBefore := -Real.log (standaloneProbA p)
    let wAfter := -Real.log (table3CondProb .c .e1) + -Real.log (table3CondProb .c .e1)
    wAfter < wBefore ∧ (1 : ℕ) < 2 := by
  intro p wBefore wAfter
  refine ⟨?_, by decide⟩
  have hA : standaloneProbA p = 31 / 15000 := by
    rw [standaloneProbA_eq]
    norm_num [p]
  have hce : table3CondProb .c .e1 = 1 / 8 := rfl
  have hlog : Real.log (31 / 15000 : ℝ) < Real.log ((1 / 8 : ℝ) * (1 / 8 : ℝ)) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hmul : Real.log ((1 / 8 : ℝ) * (1 / 8 : ℝ)) =
      Real.log (1 / 8 : ℝ) + Real.log (1 / 8 : ℝ) :=
    Real.log_mul (by norm_num) (by norm_num)
  dsimp only [wBefore, wAfter]
  rw [hA, hce]
  linarith

/-- **Source Counterexample 2 (`README.md` Formalization Notes, Item 2 — Proof of Theorem 2,
`main_v1.4.tex`, line 1017)**:
On the $[[41, 1, 5]]$ planar surface code (`surfaceCSSCode 5`, distance $d = 5$, guaranteed radius
$\lfloor (d - 1)/2 \rfloor = 2$), let $q_1, q_2, q_3, q_4$ be the four data qubits of the
interior $Z$-plaquette `(1, 1)` and consider $E = Y_{q_1} Y_{q_2}$ of Pauli weight `2 ≤ 2`.
- Both components $E_X = X_{q_1} X_{q_2}$ and $E_Z = Z_{q_1} Z_{q_2}$ have weight `2 ≤ 2`, so $E$
  lies inside MWPM's guaranteed decoding radius.
- Because $Z_{q_1} Z_{q_2} Z_{q_3} Z_{q_4}$ is a $Z$-stabilizer generator, independent $Z$-lattice
  MWPM admits the tie-broken minimum-weight choice $\hat{E}_Z^{(0)} = Z_{q_3} Z_{q_4}$ of weight
  `2`, paired with $\hat{E}_X^{(0)} = X_{q_1} X_{q_2}$ of weight `2`.
- The resulting initial MWPM correction $\hat{E}^{(0)} = \hat{E}_X^{(0)} \hat{E}_Z^{(0)}$
  recovers the logical state (`(surfaceCSSCode 5).Corrects hatE₀ E`), yet has joint Pauli weight
  $\mathrm{wt}(\hat{E}^{(0)}) = 4 > 2 = \mathrm{wt}(E)$. -/
theorem erratum2_surfaceCode5_tie_broken_mwpm_weight :
    let q₁ := hQubit 5 ⟨1, by decide⟩ ⟨1, by decide⟩
    let q₂ := hQubit 5 ⟨1, by decide⟩ ⟨2, by decide⟩
    let q₃ := vQubit 5 ⟨0, by decide⟩ ⟨1, by decide⟩
    let q₄ := vQubit 5 ⟨1, by decide⟩ ⟨1, by decide⟩
    let E : pauliQubitGroup (surfaceDataCount 5) :=
      mkPauli 0 (fun q ↦ decide (q = q₁ ∨ q = q₂)) (fun q ↦ decide (q = q₁ ∨ q = q₂))
    let hatEX₀ : pauliQubitGroup (surfaceDataCount 5) :=
      mkPauli 0 (fun q ↦ decide (q = q₁ ∨ q = q₂)) (fun _ ↦ false)
    let hatEZ₀ : pauliQubitGroup (surfaceDataCount 5) :=
      mkPauli 0 (fun _ ↦ false) (fun q ↦ decide (q = q₃ ∨ q = q₄))
    let hatE₀ := hatEX₀ * hatEZ₀
    pauliWeight E = 2 ∧
      pauliWeight (pauliXComponent E) ≤ (5 - 1) / 2 ∧
      pauliWeight (pauliZComponent E) ≤ (5 - 1) / 2 ∧
      pauliWeight (pauliXComponent hatE₀) ≤ pauliWeight (pauliXComponent E) ∧
      pauliWeight (pauliZComponent hatE₀) ≤ pauliWeight (pauliZComponent E) ∧
      (surfaceCSSCode 5).Corrects hatE₀ E ∧
      pauliWeight hatE₀ = 4 ∧
      pauliWeight E < pauliWeight hatE₀ := by
  intro q₁ q₂ q₃ q₄ E hatEX₀ hatEZ₀ hatE₀
  have hwtE : pauliWeight E = 2 := by
    simp only [E, pauliWeight_mkPauli]
    decide
  have hxE : pauliWeight (pauliXComponent E) ≤ (5 - 1) / 2 := by
    simp only [E, pauliXComponent_def, pauliWeight_mkPauli, pauliXVec_mkPauli]
    decide
  have hzE : pauliWeight (pauliZComponent E) ≤ (5 - 1) / 2 := by
    simp only [E, pauliZComponent_def, pauliWeight_mkPauli, pauliZVec_mkPauli]
    decide
  have hxHat : pauliWeight (pauliXComponent hatE₀) ≤ pauliWeight (pauliXComponent E) := by
    simp only [hatE₀, hatEX₀, hatEZ₀, E, pauliXComponent_def, mkPauli_mul, pauliWeight_mkPauli,
      pauliXVec_mkPauli]
    decide
  have hzHat : pauliWeight (pauliZComponent hatE₀) ≤ pauliWeight (pauliZComponent E) := by
    simp only [hatE₀, hatEX₀, hatEZ₀, E, pauliZComponent_def, mkPauli_mul, pauliWeight_mkPauli,
      pauliZVec_mkPauli]
    decide
  have hwtHat : pauliWeight hatE₀ = 4 := by
    simp only [hatE₀, hatEX₀, hatEZ₀, mkPauli_mul, pauliWeight_mkPauli]
    decide
  have hcorr : (surfaceCSSCode 5).Corrects hatE₀ E := by
    refine ⟨-(pauliPhaseCoord (hatE₀ * E)), ?_⟩
    have hgen_eq :
        mkPauli (-(pauliPhaseCoord (hatE₀ * E))) (fun _ ↦ false) (fun _ ↦ false) * (hatE₀ * E) =
          (surfaceCSSCode 5).zGenerator (finProdFinEquiv (⟨1, by decide⟩, ⟨1, by decide⟩)) := by
      rw [surfaceCSSCode_zGenerator]
      simp only [hatE₀, hatEX₀, hatEZ₀, E, mkPauli_mul, pauliPhaseCoord_mkPauli,
        pauliMulPhase_false_false_left, Finset.sum_const_zero, add_zero, Bool.false_xor]
      congr 1
      · ring
      · funext i
        fin_cases i <;> decide
      · funext i
        fin_cases i <;> decide
    rw [hgen_eq]
    exact (surfaceCSSCode 5).zStabilizerSubgroup_le (Subgroup.subset_closure ⟨_, rfl⟩)
  exact ⟨hwtE, hxE, hzE, hxHat, hzHat, hcorr, hwtHat, by omega⟩

private structure FPFInvol (V : Type*) where
  f : V → V
  inv : ∀ v, f (f v) = v
  ne : ∀ v, f v ≠ v

private def mkFPF {V : Type*} (f : V → V) (inv : ∀ v, f (f v) = v)
    (ne : ∀ v, f v ≠ v) : FPFInvol V := ⟨f, inv, ne⟩

private def FPFInvol.edgePred {V : Type*} [DecidableEq V] (σ : FPFInvol V) : Sym2 V → Bool :=
  Sym2.lift ⟨fun u v ↦ decide (σ.f u = v), fun u v ↦ by
    simp only [decide_eq_decide]
    exact ⟨fun h ↦ by rw [← h, σ.inv], fun h ↦ by rw [← h, σ.inv]⟩⟩

private def FPFInvol.subgraph {V : Type*} (σ : FPFInvol V) : Subgraph (⊤ : SimpleGraph V) where
  verts := Set.univ
  Adj u v := σ.f u = v
  adj_sub {u v} h := by simp [← h, (σ.ne u).symm]
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ h ↦ by rw [← h, σ.inv]⟩

private lemma FPFInvol.isMatching {V : Type*} (σ : FPFInvol V) : σ.subgraph.IsMatching :=
  fun v _ ↦ ⟨σ.f v, rfl, fun _ hw ↦ Eq.symm hw⟩

private lemma FPFInvol.subgraphEdgeFinset_eq {V : Type*} [Fintype V] [DecidableEq V]
    (σ : FPFInvol V) :
    subgraphEdgeFinset σ.subgraph =
      Finset.univ.filter (fun e : Sym2 V ↦ σ.edgePred e = true) := by
  ext e
  rw [mem_subgraphEdgeFinset, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  induction e using Sym2.ind with
  | _ u v => simp [FPFInvol.subgraph, FPFInvol.edgePred]

private lemma matchingWeight_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (L : DecodingLattice V) (M : Subgraph L.graph) :
    L.matchingWeight M = ∑ e ∈ subgraphEdgeFinset M, L.weight e := rfl

private lemma sum_three {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ∉ ({b, c} : Finset α)) (hbc : b ∉ ({c} : Finset α)) (g : α → ℝ) :
    (∑ x ∈ ({a, b, c} : Finset α), g x) = g a + g b + g c := by
  rw [Finset.sum_insert hab, Finset.sum_insert hbc, Finset.sum_singleton, add_assoc]

private lemma sum_two {α : Type*} [DecidableEq α] {a b : α}
    (hab : a ∉ ({b} : Finset α)) (g : α → ℝ) :
    (∑ x ∈ ({a, b} : Finset α), g x) = g a + g b := by
  rw [Finset.sum_insert hab, Finset.sum_singleton]

/-- **Exact Fig. 4(a)–(d) 2D Grid Reweighting Trace (`main_v1.4.tex`, lines 760–784)**:
Constructs an explicit `SymmetricReweightingSystem (Fin 6) (Fin 6)` and `IRMWPMOrbit` realizing the
exact two-lattice 2D grid trace of Fig. 4(a)–(d):
- Initially (`j = 0`), primal and dual MWPM each select 3 unit-weight edges of weight `3`, giving
  joint potential $W_0 = 6$.
- Reweighting the primal lattice from the initial dual matching discounts one matched primal edge
  from `1` to `0`, reducing the primal MWPM weight to `2` and the joint potential to
  $W_{0.5} = 5 < 6$.
- Reweighting the dual lattice from the updated primal matching discounts two matched dual edges
  from `1` to `0`, reducing the dual MWPM weight to `1` and the joint potential to
  $W_1 = 4 < 5$. -/
theorem fig4_exact_grid_reweighting_trace :
    ∃ (sys : SymmetricReweightingSystem (Fin 6) (Fin 6)) (orb : IRMWPMOrbit sys),
      sys.latticeX0.matchingWeight (orb.matchX 0) = 3 ∧
      sys.latticeZ0.matchingWeight (orb.matchZ 0) = 3 ∧
      (sys.reweightZ (orb.matchX 0) (orb.matchX_mem 0)).matchingWeight (orb.matchZ 1) = 2 ∧
      (sys.reweightX (orb.matchZ 1) (orb.matchZ_mem 1)).matchingWeight (orb.matchX 1) = 1 ∧
      orb.weightFull 0 = 6 ∧
      orb.weightHalf 0 = 5 ∧
      orb.weightFull 1 = 4 ∧
      orb.weightFull 1 < orb.weightHalf 0 ∧
      orb.weightHalf 0 < orb.weightFull 0 := by
  classical
  let M0 := (mkFPF (![1, 0, 3, 2, 5, 4] : Fin 6 → Fin 6)
    (by intro v; fin_cases v <;> decide) (by intro v; fin_cases v <;> decide)).subgraph
  let M1 := (mkFPF (![2, 3, 0, 1, 5, 4] : Fin 6 → Fin 6)
    (by intro v; fin_cases v <;> decide) (by intro v; fin_cases v <;> decide)).subgraph
  have hE0 : subgraphEdgeFinset M0 = {s(0, 1), s(2, 3), s(4, 5)} := by
    rw [FPFInvol.subgraphEdgeFinset_eq]; decide
  have hE1 : subgraphEdgeFinset M1 = {s(0, 2), s(1, 3), s(4, 5)} := by
    rw [FPFInvol.subgraphEdgeFinset_eq]; decide
  let coup : Sym2 (Fin 6) → Sym2 (Fin 6) → ℝ := fun eX eZ ↦
    if (eX = s(0, 1) ∧ eZ = s(0, 2)) ∨
        (eX = s(0, 2) ∧ eZ = s(1, 3)) ∨
        (eX = s(1, 3) ∧ eZ = s(4, 5)) then 1 else 0
  have hsumX0 : ∀ eZ : Sym2 (Fin 6),
      (∑ eX ∈ subgraphEdgeFinset M0, coup eX eZ) = if eZ = s(0, 2) then 1 else 0 := by
    intro eZ; rw [hE0, sum_three (by decide) (by decide)]
    have h1 : coup s(0, 1) eZ = if eZ = s(0, 2) then 1 else 0 := by
      dsimp only [coup]
      have hne1 : (s(0, 1) : Sym2 (Fin 6)) ≠ s(0, 2) := by decide
      have hne2 : (s(0, 1) : Sym2 (Fin 6)) ≠ s(1, 3) := by decide
      simp [hne1, hne2]
    have h2 : coup s(2, 3) eZ = 0 := by
      dsimp only [coup]
      have hne1 : (s(2, 3) : Sym2 (Fin 6)) ≠ s(0, 1) := by decide
      have hne2 : (s(2, 3) : Sym2 (Fin 6)) ≠ s(0, 2) := by decide
      have hne3 : (s(2, 3) : Sym2 (Fin 6)) ≠ s(1, 3) := by decide
      simp [hne1, hne2, hne3]
    have h3 : coup s(4, 5) eZ = 0 := by
      dsimp only [coup]
      have hne1 : (s(4, 5) : Sym2 (Fin 6)) ≠ s(0, 1) := by decide
      have hne2 : (s(4, 5) : Sym2 (Fin 6)) ≠ s(0, 2) := by decide
      have hne3 : (s(4, 5) : Sym2 (Fin 6)) ≠ s(1, 3) := by decide
      simp [hne1, hne2, hne3]
    rw [h1, h2, h3]; ring
  have hsumX1 : ∀ eZ : Sym2 (Fin 6),
      (∑ eX ∈ subgraphEdgeFinset M1, coup eX eZ) =
        if eZ = s(1, 3) ∨ eZ = s(4, 5) then 1 else 0 := by
    intro eZ; rw [hE1, sum_three (by decide) (by decide)]
    have h1 : coup s(0, 2) eZ = if eZ = s(1, 3) then 1 else 0 := by
      dsimp only [coup]
      have hne1 : (s(0, 2) : Sym2 (Fin 6)) ≠ s(0, 1) := by decide
      have hne2 : (s(0, 2) : Sym2 (Fin 6)) ≠ s(1, 3) := by decide
      simp [hne1, hne2]
    have h2 : coup s(1, 3) eZ = if eZ = s(4, 5) then 1 else 0 := by
      dsimp only [coup]
      have hne1 : (s(1, 3) : Sym2 (Fin 6)) ≠ s(0, 1) := by decide
      have hne2 : (s(1, 3) : Sym2 (Fin 6)) ≠ s(0, 2) := by decide
      simp [hne1, hne2]
    have h3 : coup s(4, 5) eZ = 0 := by
      dsimp only [coup]
      have hne1 : (s(4, 5) : Sym2 (Fin 6)) ≠ s(0, 1) := by decide
      have hne2 : (s(4, 5) : Sym2 (Fin 6)) ≠ s(0, 2) := by decide
      have hne3 : (s(4, 5) : Sym2 (Fin 6)) ≠ s(1, 3) := by decide
      simp [hne1, hne2, hne3]
    rw [h1, h2, h3]
    by_cases he1 : eZ = s(1, 3)
    · subst he1
      have hne : (s(1, 3) : Sym2 (Fin 6)) ≠ s(4, 5) := by decide
      simp [hne]
    · by_cases he2 : eZ = s(4, 5) <;> simp [he1, he2]
  have hsumZ0 : ∀ eX : Sym2 (Fin 6),
      (∑ eZ ∈ subgraphEdgeFinset M0, coup eX eZ) = if eX = s(1, 3) then 1 else 0 := by
    intro eX; rw [hE0, sum_three (by decide) (by decide)]
    have h1 : coup eX s(0, 1) = 0 := by
      dsimp only [coup]
      have hne1 : (s(0, 1) : Sym2 (Fin 6)) ≠ s(0, 2) := by decide
      have hne2 : (s(0, 1) : Sym2 (Fin 6)) ≠ s(1, 3) := by decide
      have hne3 : (s(0, 1) : Sym2 (Fin 6)) ≠ s(4, 5) := by decide
      simp [hne1, hne2, hne3]
    have h2 : coup eX s(2, 3) = 0 := by
      dsimp only [coup]
      have hne1 : (s(2, 3) : Sym2 (Fin 6)) ≠ s(0, 2) := by decide
      have hne2 : (s(2, 3) : Sym2 (Fin 6)) ≠ s(1, 3) := by decide
      have hne3 : (s(2, 3) : Sym2 (Fin 6)) ≠ s(4, 5) := by decide
      simp [hne1, hne2, hne3]
    have h3 : coup eX s(4, 5) = if eX = s(1, 3) then 1 else 0 := by
      dsimp only [coup]
      have hne1 : (s(4, 5) : Sym2 (Fin 6)) ≠ s(0, 2) := by decide
      have hne2 : (s(4, 5) : Sym2 (Fin 6)) ≠ s(1, 3) := by decide
      simp [hne1, hne2]
    rw [h1, h2, h3]; ring
  have hsumZ1 : ∀ eX : Sym2 (Fin 6),
      (∑ eZ ∈ subgraphEdgeFinset M1, coup eX eZ) =
        if eX = s(0, 1) ∨ eX = s(0, 2) ∨ eX = s(1, 3) then 1 else 0 := by
    intro eX; rw [hE1, sum_three (by decide) (by decide)]
    have h1 : coup eX s(0, 2) = if eX = s(0, 1) then 1 else 0 := by
      dsimp only [coup]
      have hne1 : (s(0, 2) : Sym2 (Fin 6)) ≠ s(1, 3) := by decide
      have hne2 : (s(0, 2) : Sym2 (Fin 6)) ≠ s(4, 5) := by decide
      simp [hne1, hne2]
    have h2 : coup eX s(1, 3) = if eX = s(0, 2) then 1 else 0 := by
      dsimp only [coup]
      have hne1 : (s(1, 3) : Sym2 (Fin 6)) ≠ s(0, 2) := by decide
      have hne2 : (s(1, 3) : Sym2 (Fin 6)) ≠ s(4, 5) := by decide
      simp [hne1, hne2]
    have h3 : coup eX s(4, 5) = if eX = s(1, 3) then 1 else 0 := by
      dsimp only [coup]
      have hne1 : (s(4, 5) : Sym2 (Fin 6)) ≠ s(0, 2) := by decide
      have hne2 : (s(4, 5) : Sym2 (Fin 6)) ≠ s(1, 3) := by decide
      simp [hne1, hne2]
    rw [h1, h2, h3]
    by_cases he1 : eX = s(0, 1)
    · subst he1
      have h12 : (s(0, 1) : Sym2 (Fin 6)) ≠ s(0, 2) := by decide
      have h13 : (s(0, 1) : Sym2 (Fin 6)) ≠ s(1, 3) := by decide
      simp [h12, h13]
    · by_cases he2 : eX = s(0, 2)
      · subst he2
        have h23 : (s(0, 2) : Sym2 (Fin 6)) ≠ s(1, 3) := by decide
        simp [he1, h23]
      · by_cases he3 : eX = s(1, 3) <;> simp [he1, he2, he3]
  let lat : DecodingLattice (Fin 6) :=
    { graph := ⊤, decAdj := inferInstance, weight := fun _ ↦ 1,
      weight_nonneg := fun _ ↦ zero_le_one }
  let sys : SymmetricReweightingSystem (Fin 6) (Fin 6) :=
    { latticeX0 := lat, latticeZ0 := lat, admX := {M0, M1}, admZ := {M0, M1}
      admX_isMatching := by rintro M (rfl | rfl) <;> exact FPFInvol.isMatching _
      admZ_isMatching := by rintro M (rfl | rfl) <;> exact FPFInvol.isMatching _
      admX_nonempty := ⟨M0, by simp⟩, admZ_nonempty := ⟨M0, by simp⟩
      coupling := coup
      coupling_nonneg := fun eX eZ ↦ by dsimp only [coup]; split_ifs <;> norm_num
      reweightX_nonneg := by
        rintro MZ (rfl | rfl) eX <;> dsimp only [lat] <;> simp only [hsumZ0, hsumZ1] <;>
          split_ifs <;> norm_num
      reweightZ_nonneg := by
        rintro MX (rfl | rfl) eZ <;> dsimp only [lat] <;> simp only [hsumX0, hsumX1] <;>
          split_ifs <;> norm_num }
  have hrwZ : ∀ (MX : Subgraph lat.graph) (hMX : MX ∈ sys.admX) (MZ : Subgraph lat.graph),
      (sys.reweightZ MX hMX).matchingWeight MZ =
        ∑ eZ ∈ subgraphEdgeFinset MZ, (1 - ∑ eX ∈ subgraphEdgeFinset MX, coup eX eZ) :=
    fun _ _ _ ↦ rfl
  have hrwX : ∀ (MZ : Subgraph lat.graph) (hMZ : MZ ∈ sys.admZ) (MX : Subgraph lat.graph),
      (sys.reweightX MZ hMZ).matchingWeight MX =
        ∑ eX ∈ subgraphEdgeFinset MX, (1 - ∑ eZ ∈ subgraphEdgeFinset MZ, coup eX eZ) :=
    fun _ _ _ ↦ rfl
  have hw0 : lat.matchingWeight M0 = 3 := by
    rw [matchingWeight_eq_sum, hE0, sum_three (by decide) (by decide)]; norm_num [lat]
  have hw1 : lat.matchingWeight M1 = 3 := by
    rw [matchingWeight_eq_sum, hE1, sum_three (by decide) (by decide)]; norm_num [lat]
  have hZ_X0_M0 : (sys.reweightZ M0 (by simp [sys])).matchingWeight M0 = 3 := by
    rw [hrwZ]; simp_rw [hsumX0]; rw [hE0, sum_three (by decide) (by decide)]
    have h1 : (s(0, 1) : Sym2 (Fin 6)) ≠ s(0, 2) := by decide
    have h2 : (s(2, 3) : Sym2 (Fin 6)) ≠ s(0, 2) := by decide
    have h3 : (s(4, 5) : Sym2 (Fin 6)) ≠ s(0, 2) := by decide
    simp only [h1, h2, h3, ↓reduceIte]; norm_num
  have hZ_X0_M1 : (sys.reweightZ M0 (by simp [sys])).matchingWeight M1 = 2 := by
    rw [hrwZ]; simp_rw [hsumX0]; rw [hE1, sum_three (by decide) (by decide)]
    have h1 : (s(1, 3) : Sym2 (Fin 6)) ≠ s(0, 2) := by decide
    have h2 : (s(4, 5) : Sym2 (Fin 6)) ≠ s(0, 2) := by decide
    simp only [h1, h2, ↓reduceIte]; norm_num
  have hZ_X1_M0 : (sys.reweightZ M1 (by simp [sys])).matchingWeight M0 = 2 := by
    rw [hrwZ]; simp_rw [hsumX1]; rw [hE0, sum_three (by decide) (by decide)]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (Or.inr rfl)]; norm_num
  have hZ_X1_M1 : (sys.reweightZ M1 (by simp [sys])).matchingWeight M1 = 1 := by
    rw [hrwZ]; simp_rw [hsumX1]; rw [hE1, sum_three (by decide) (by decide)]
    rw [ite_eq_right (by decide), ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl)]; norm_num
  have hX_Z1_M0 : (sys.reweightX M1 (by simp [sys])).matchingWeight M0 = 2 := by
    rw [hrwX]; simp_rw [hsumZ1]; rw [hE0, sum_three (by decide) (by decide)]
    rw [ite_eq_left (Or.inl rfl), ite_eq_right (by decide), ite_eq_right (by decide)]; norm_num
  have hX_Z1_M1 : (sys.reweightX M1 (by simp [sys])).matchingWeight M1 = 1 := by
    rw [hrwX]; simp_rw [hsumZ1]; rw [hE1, sum_three (by decide) (by decide)]
    rw [ite_eq_left (Or.inr (Or.inl rfl)), ite_eq_left (Or.inr (Or.inr rfl)),
      ite_eq_right (by decide)]
    norm_num
  let orb : IRMWPMOrbit sys :=
    { matchX := fun | 0 => M0 | _ + 1 => M1
      matchZ := fun | 0 => M0 | _ + 1 => M1
      matchX_mem := fun | 0 => Or.inl rfl | _ + 1 => Or.inr rfl
      matchZ_mem := fun | 0 => Or.inl rfl | _ + 1 => Or.inr rfl
      initX_min := ⟨Or.inl rfl, by rintro M' (rfl | rfl) <;> dsimp only [sys] <;> linarith⟩
      initZ_min := ⟨Or.inl rfl, by rintro M' (rfl | rfl) <;> dsimp only [sys] <;> linarith⟩
      stepZ_min := fun
        | 0 => ⟨Or.inr rfl, by rintro M' (rfl | rfl) <;> linarith⟩
        | _ + 1 => ⟨Or.inr rfl, by rintro M' (rfl | rfl) <;> linarith⟩
      stepX_min := fun _ ↦ ⟨Or.inr rfl, by rintro M' (rfl | rfl) <;> linarith⟩ }
  have hW0 : orb.weightFull 0 = 6 := by
    rw [IRMWPMOrbit.weightFull_def, SymmetricReweightingSystem.jointWeight_def]
    change lat.matchingWeight M0 + (sys.reweightZ M0 (by simp [sys])).matchingWeight M0 = 6
    linarith
  have hW05 : orb.weightHalf 0 = 5 := by
    rw [IRMWPMOrbit.weightHalf_def, SymmetricReweightingSystem.jointWeight_def]
    change lat.matchingWeight M0 + (sys.reweightZ M0 (by simp [sys])).matchingWeight M1 = 5
    linarith
  have hW1 : orb.weightFull 1 = 4 := by
    rw [IRMWPMOrbit.weightFull_def,
      sys.jointWeight_symm (orb.matchX 1) (orb.matchX_mem 1) (orb.matchZ 1) (orb.matchZ_mem 1)]
    change lat.matchingWeight M1 + (sys.reweightX M1 (by simp [sys])).matchingWeight M1 = 4
    linarith
  exact ⟨sys, orb, hw0, hw0, hZ_X0_M1, hX_Z1_M1, hW0, hW05, hW1, by linarith, by linarith⟩

/-- **Full-Orbit Circuit-Level Counterexample to Lemma 1 (`README.md` Formalization Notes,
Item 1)**:
Constructs an explicit `SymmetricReweightingSystem` and `IRMWPMOrbit` on the $[[13, 1, 3]]$ planar
surface code (`surfaceCSSCode 3`) using the exact Table III circuit-level log-likelihood weights at
physical error rate $p = 1/1000$ (`-Real.log (standaloneProbA p)` vs
`2 * (-Real.log (table3CondProb .c .e1))`) and a fixed edge-additive Pauli fault map (each decoding
edge inducing at most one data-qubit fault, with virtual edge `s(2, 3)` inducing none). Every
admissible matching pair matches the exact syndrome of $E = X_{q_0} Z_{q_3}$ (with
$q_0, q_1, q_2$ forming the weight-3 $X$-stabilizer `(0, 0)` of `surfaceCSSCode 3`), both
$\hat{E}^{(0)}$ and $\hat{E}^{(1)}$ share the same syndrome and correct $E$, and the joint
reweighted potential strictly decreases (`orb.weightFull 1 < orb.weightFull 0`) while the raw
Pauli weight strictly increases from `2` to `3` (`pauliWeight hatE₀ < pauliWeight hatE₁`). -/
theorem erratum1_orbit_pauli_weight_increase :
    let q₀ := hQubit 3 ⟨0, by decide⟩ ⟨0, by decide⟩
    let q₁ := vQubit 3 ⟨0, by decide⟩ ⟨0, by decide⟩
    let q₂ := hQubit 3 ⟨1, by decide⟩ ⟨0, by decide⟩
    let q₃ := hQubit 3 ⟨2, by decide⟩ ⟨2, by decide⟩
    let E : pauliQubitGroup (surfaceDataCount 3) :=
      mkPauli 0 (fun q ↦ decide (q = q₀)) (fun q ↦ decide (q = q₃))
    let qubitOfX : Sym2 (Fin 4) → Option (Fin (surfaceDataCount 3)) := fun e ↦
      if e = s(0, 1) then some q₀ else if e = s(0, 2) then some q₁
      else if e = s(1, 3) then some q₂ else none
    let qubitOfZ : Sym2 (Fin 2) → Option (Fin (surfaceDataCount 3)) := fun e ↦
      if e = s(0, 1) then some q₃ else none
    ∃ (sys : SymmetricReweightingSystem (Fin 4) (Fin 2)) (orb : IRMWPMOrbit sys),
      let p : ℝ := 1 / 1000
      let pauliOf : Subgraph sys.latticeX0.graph → Subgraph sys.latticeZ0.graph →
          pauliQubitGroup (surfaceDataCount 3) := fun MX MZ ↦
        mkPauli 0
          (fun q ↦ decide (q ∈ (subgraphEdgeFinset MX).biUnion fun e ↦ (qubitOfX e).toFinset))
          (fun q ↦ decide (q ∈ (subgraphEdgeFinset MZ).biUnion fun e ↦ (qubitOfZ e).toFinset))
      let hatE₀ := pauliOf (orb.matchX 0) (orb.matchZ 0)
      let hatE₁ := pauliOf (orb.matchX 1) (orb.matchZ 1)
      (∀ MX ∈ sys.admX, ∀ MZ ∈ sys.admZ,
        (surfaceCSSCode 3).hasTrivialSyndrome (pauliOf MX MZ * E)) ∧
      (surfaceCSSCode 3).hasTrivialSyndrome (hatE₀ * hatE₁) ∧
      (surfaceCSSCode 3).Corrects hatE₀ E ∧
      (surfaceCSSCode 3).Corrects hatE₁ E ∧
      orb.weightFull 0 =
        -Real.log (standaloneProbA p) + 2 * (-Real.log (standaloneProbA p)) ∧
      orb.weightFull 1 =
        2 * (-Real.log (table3CondProb .c .e1)) + 2 * (-Real.log (standaloneProbA p)) ∧
      orb.weightFull 1 < orb.weightFull 0 ∧
      pauliWeight hatE₀ = 2 ∧
      pauliWeight hatE₁ = 3 ∧
      pauliWeight hatE₀ < pauliWeight hatE₁ := by
  classical
  intro q₀ q₁ q₂ q₃ E qubitOfX qubitOfZ
  let p : ℝ := 1 / 1000
  let wA : ℝ := -Real.log (standaloneProbA p)
  let wCE : ℝ := -Real.log (table3CondProb .c .e1)
  have hA : standaloneProbA p = 31 / 15000 := by rw [standaloneProbA_eq]; norm_num [p]
  have hce : table3CondProb .c .e1 = 1 / 8 := rfl
  have h2wCE_lt_wA : 2 * wCE < wA := by
    have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < 31 / 15000)
      (by norm_num : (31 / 15000 : ℝ) < (1 / 8) * (1 / 8))
    have hmul : Real.log ((1 / 8 : ℝ) * (1 / 8)) = Real.log (1 / 8) + Real.log (1 / 8) :=
      Real.log_mul (by norm_num) (by norm_num)
    dsimp only [wCE, wA]; rw [hce, hA]; linarith
  have hwA_pos : 0 < wA := by
    dsimp only [wA]; rw [hA]
    exact Right.neg_pos_iff.mpr (Real.log_neg (by norm_num) (by norm_num))
  have hwCE_pos : 0 < wCE := reweightedLogWeight_pos .c .e1 rfl
  let MX0 := (mkFPF (![1, 0, 3, 2] : Fin 4 → Fin 4)
    (by intro v; fin_cases v <;> decide) (by intro v; fin_cases v <;> decide)).subgraph
  let MX1 := (mkFPF (![2, 3, 0, 1] : Fin 4 → Fin 4)
    (by intro v; fin_cases v <;> decide) (by intro v; fin_cases v <;> decide)).subgraph
  let MZ0 := (mkFPF (![1, 0] : Fin 2 → Fin 2)
    (by intro v; fin_cases v <;> decide) (by intro v; fin_cases v <;> decide)).subgraph
  have hEX0 : subgraphEdgeFinset MX0 = {s(0, 1), s(2, 3)} := by
    rw [FPFInvol.subgraphEdgeFinset_eq]; decide
  have hEX1 : subgraphEdgeFinset MX1 = {s(0, 2), s(1, 3)} := by
    rw [FPFInvol.subgraphEdgeFinset_eq]; decide
  have hEZ0 : subgraphEdgeFinset MZ0 = {s(0, 1)} := by
    rw [FPFInvol.subgraphEdgeFinset_eq]; decide
  let coup : Sym2 (Fin 4) → Sym2 (Fin 2) → ℝ := fun eX eZ ↦
    if (eX = s(0, 2) ∨ eX = s(1, 3)) ∧ eZ = s(0, 1) then wA - wCE else 0
  have hsumZ0 : ∀ eX : Sym2 (Fin 4),
      (∑ eZ ∈ subgraphEdgeFinset MZ0, coup eX eZ) =
        if eX = s(0, 2) ∨ eX = s(1, 3) then wA - wCE else 0 := by
    intro eX; rw [hEZ0, Finset.sum_singleton]; simp [coup]
  have hsumX0 : ∀ eZ : Sym2 (Fin 2), (∑ eX ∈ subgraphEdgeFinset MX0, coup eX eZ) = 0 := by
    intro eZ; rw [hEX0, sum_two (by decide)]
    have h1 : (s(0, 1) : Sym2 (Fin 4)) ≠ s(0, 2) := by decide
    have h2 : (s(0, 1) : Sym2 (Fin 4)) ≠ s(1, 3) := by decide
    have h3 : (s(2, 3) : Sym2 (Fin 4)) ≠ s(0, 2) := by decide
    have h4 : (s(2, 3) : Sym2 (Fin 4)) ≠ s(1, 3) := by decide
    simp [coup, h1, h2, h3, h4]
  have hsumX1 : ∀ eZ : Sym2 (Fin 2),
      (∑ eX ∈ subgraphEdgeFinset MX1, coup eX eZ) =
        if eZ = s(0, 1) then 2 * (wA - wCE) else 0 := by
    intro eZ; rw [hEX1, sum_two (by decide)]
    dsimp only [coup]
    by_cases h : eZ = s(0, 1) <;> simp [h]; ring
  let latX : DecodingLattice (Fin 4) :=
    { graph := ⊤, decAdj := inferInstance,
      weight := fun eX ↦ if eX = s(2, 3) then 0 else wA,
      weight_nonneg := fun eX ↦ by split_ifs <;> linarith }
  let latZ : DecodingLattice (Fin 2) :=
    { graph := ⊤, decAdj := inferInstance, weight := fun _ ↦ 2 * wA,
      weight_nonneg := fun _ ↦ by linarith }
  let sys : SymmetricReweightingSystem (Fin 4) (Fin 2) :=
    { latticeX0 := latX, latticeZ0 := latZ, admX := {MX0, MX1}, admZ := {MZ0}
      admX_isMatching := by rintro M (rfl | rfl) <;> exact FPFInvol.isMatching _
      admZ_isMatching := by rintro M rfl; exact FPFInvol.isMatching _
      admX_nonempty := ⟨MX0, by simp⟩, admZ_nonempty := ⟨MZ0, by simp⟩
      coupling := coup
      coupling_nonneg := fun eX eZ ↦ by dsimp only [coup]; split_ifs <;> linarith
      reweightX_nonneg := by
        rintro MZ rfl eX; dsimp only [latX]; rw [hsumZ0 eX]
        by_cases h23 : eX = s(2, 3)
        · subst h23
          have h1 : (s(2, 3) : Sym2 (Fin 4)) ≠ s(0, 2) := by decide
          have h2 : (s(2, 3) : Sym2 (Fin 4)) ≠ s(1, 3) := by decide
          simp [h1, h2]
        · split_ifs <;> linarith
      reweightZ_nonneg := by
        rintro MX (rfl | rfl) eZ
        · dsimp only [latZ]; rw [hsumX0 eZ]; linarith
        · dsimp only [latZ]; rw [hsumX1 eZ]; split_ifs <;> linarith }
  have hrwX : ∀ (MZ : Subgraph latZ.graph) (hMZ : MZ ∈ sys.admZ) (MX : Subgraph latX.graph),
      (sys.reweightX MZ hMZ).matchingWeight MX =
        ∑ eX ∈ subgraphEdgeFinset MX,
          (latX.weight eX - ∑ eZ ∈ subgraphEdgeFinset MZ, coup eX eZ) :=
    fun _ _ _ ↦ rfl
  have hwX0 : latX.matchingWeight MX0 = wA := by
    rw [matchingWeight_eq_sum, hEX0, sum_two (by decide)]
    have hne : (s(0, 1) : Sym2 (Fin 4)) ≠ s(2, 3) := by decide
    simp [latX, hne]
  have hwX1 : latX.matchingWeight MX1 = 2 * wA := by
    rw [matchingWeight_eq_sum, hEX1, sum_two (by decide)]
    have h1 : (s(0, 2) : Sym2 (Fin 4)) ≠ s(2, 3) := by decide
    have h2 : (s(1, 3) : Sym2 (Fin 4)) ≠ s(2, 3) := by decide
    simp [latX, h1, h2]; ring
  have hwZ0 : latZ.matchingWeight MZ0 = 2 * wA := by
    rw [matchingWeight_eq_sum, hEZ0, Finset.sum_singleton]
  have hX_Z0_MX0 : (sys.reweightX MZ0 (by simp [sys])).matchingWeight MX0 = wA := by
    rw [hrwX, hEX0, sum_two (by decide)]
    have h1 : (s(0, 1) : Sym2 (Fin 4)) ≠ s(2, 3) := by decide
    have h2 : (s(0, 1) : Sym2 (Fin 4)) ≠ s(0, 2) := by decide
    have h3 : (s(0, 1) : Sym2 (Fin 4)) ≠ s(1, 3) := by decide
    have h4 : (s(2, 3) : Sym2 (Fin 4)) ≠ s(0, 2) := by decide
    have h5 : (s(2, 3) : Sym2 (Fin 4)) ≠ s(1, 3) := by decide
    simp [latX, hsumZ0, h1, h2, h3, h4, h5]
  have hX_Z0_MX1 : (sys.reweightX MZ0 (by simp [sys])).matchingWeight MX1 = 2 * wCE := by
    rw [hrwX, hEX1, sum_two (by decide)]
    have h1 : (s(0, 2) : Sym2 (Fin 4)) ≠ s(2, 3) := by decide
    have h2 : (s(1, 3) : Sym2 (Fin 4)) ≠ s(2, 3) := by decide
    simp [latX, hsumZ0, h1, h2]; ring
  let orb : IRMWPMOrbit sys :=
    { matchX := fun | 0 => MX0 | _ + 1 => MX1
      matchZ := fun _ ↦ MZ0
      matchX_mem := fun | 0 => Or.inl rfl | _ + 1 => Or.inr rfl
      matchZ_mem := fun _ ↦ rfl
      initX_min := ⟨Or.inl rfl, by rintro M' (rfl | rfl) <;> dsimp only [sys] <;> linarith⟩
      initZ_min := ⟨rfl, by rintro M' rfl; exact le_rfl⟩
      stepZ_min := fun _ ↦ ⟨rfl, by rintro M' rfl; exact le_rfl⟩
      stepX_min := fun _ ↦ ⟨Or.inr rfl, by rintro M' (rfl | rfl) <;> linarith⟩ }
  let pauliOf : Subgraph sys.latticeX0.graph → Subgraph sys.latticeZ0.graph →
      pauliQubitGroup (surfaceDataCount 3) := fun MX MZ ↦
    mkPauli 0
      (fun q ↦ decide (q ∈ (subgraphEdgeFinset MX).biUnion fun e ↦ (qubitOfX e).toFinset))
      (fun q ↦ decide (q ∈ (subgraphEdgeFinset MZ).biUnion fun e ↦ (qubitOfZ e).toFinset))
  have hP0 : pauliOf MX0 MZ0 = E := by
    simp only [pauliOf, E, hEX0, hEZ0, qubitOfX, qubitOfZ, Finset.biUnion_insert,
      Finset.singleton_biUnion]
    have hne : (s(2, 3) : Sym2 (Fin 4)) ≠ s(0, 1) := by decide
    have hne2 : (s(2, 3) : Sym2 (Fin 4)) ≠ s(0, 2) := by decide
    have hne3 : (s(2, 3) : Sym2 (Fin 4)) ≠ s(1, 3) := by decide
    simp [hne, hne2, hne3]
  have hP1 : pauliOf MX1 MZ0 =
      mkPauli 0 (fun q ↦ decide (q = q₁ ∨ q = q₂)) (fun q ↦ decide (q = q₃)) := by
    simp only [pauliOf, hEX1, hEZ0, qubitOfX, qubitOfZ, Finset.biUnion_insert,
      Finset.singleton_biUnion]
    have h1 : (s(0, 2) : Sym2 (Fin 4)) ≠ s(0, 1) := by decide
    have h2 : (s(1, 3) : Sym2 (Fin 4)) ≠ s(0, 1) := by decide
    have h3 : (s(1, 3) : Sym2 (Fin 4)) ≠ s(0, 2) := by decide
    simp [h1, h2, h3]
  have hCorr0 : (surfaceCSSCode 3).Corrects (pauliOf MX0 MZ0) E := by
    rw [hP0]
    refine ⟨-(pauliPhaseCoord (E * E)), ?_⟩
    have hid :
        mkPauli (-(pauliPhaseCoord (E * E))) (fun _ ↦ false) (fun _ ↦ false) * (E * E) = 1 := by
      have h1 : mkPauli (0 : ZMod 4) (fun _ : Fin (surfaceDataCount 3) ↦ false) (fun _ ↦ false) =
          1 := Subtype.ext pauliNUnitary_zero_false_false
      rw [← h1]
      simp only [E, mkPauli_mul, pauliPhaseCoord_mkPauli, pauliMulPhase_false_false_left,
        Finset.sum_const_zero, add_zero, Bool.false_xor]
      congr 1
      · ring
      · funext q; simp
      · funext q; simp
    rw [hid]
    exact (surfaceCSSCode 3).stabilizerGroup.one_mem
  have hCorr1 : (surfaceCSSCode 3).Corrects (pauliOf MX1 MZ0) E := by
    rw [hP1]
    let P1 := mkPauli 0 (fun q ↦ decide (q = q₁ ∨ q = q₂)) (fun q ↦ decide (q = q₃))
    refine ⟨-(pauliPhaseCoord (P1 * E)), ?_⟩
    have hgen :
        mkPauli (-(pauliPhaseCoord (P1 * E))) (fun _ ↦ false) (fun _ ↦ false) * (P1 * E) =
          (surfaceCSSCode 3).xGenerator (finProdFinEquiv (⟨0, by decide⟩, ⟨0, by decide⟩)) := by
      rw [surfaceCSSCode_xGenerator]
      simp only [P1, E, mkPauli_mul, pauliPhaseCoord_mkPauli, pauliMulPhase_false_false_left,
        Finset.sum_const_zero, add_zero, Bool.false_xor]
      congr 1
      · ring
      · funext q
        rcases hq : (surfaceQubitEquiv 3).symm q with ⟨r, c⟩ | ⟨r, c⟩
        · have hq' : q = hQubit 3 r c := by
            rw [hQubit_def, ← hq, (surfaceQubitEquiv 3).apply_symm_apply]
          subst hq'
          rw [surfaceXCheck_hQubit]
          fin_cases r <;> fin_cases c <;> decide
        · have hq' : q = vQubit 3 r c := by
            rw [vQubit_def, ← hq, (surfaceQubitEquiv 3).apply_symm_apply]
          subst hq'
          rw [surfaceXCheck_vQubit]
          fin_cases r <;> fin_cases c <;> decide
      · funext q; simp
    rw [hgen]
    exact (surfaceCSSCode 3).xStabilizerSubgroup_le (Subgroup.subset_closure ⟨_, rfl⟩)
  have hSyn0 : (surfaceCSSCode 3).hasTrivialSyndrome (pauliOf MX0 MZ0 * E) :=
    (surfaceCSSCode 3).hasTrivialSyndrome_of_inStabilizerModPhase hCorr0
  have hSyn1 : (surfaceCSSCode 3).hasTrivialSyndrome (pauliOf MX1 MZ0 * E) :=
    (surfaceCSSCode 3).hasTrivialSyndrome_of_inStabilizerModPhase hCorr1
  have hSyn01 : (surfaceCSSCode 3).hasTrivialSyndrome (pauliOf MX0 MZ0 * pauliOf MX1 MZ0) := by
    have h0 := ((surfaceCSSCode 3).hasTrivialSyndrome_mul_iff_eq_syndrome _ _).mp hSyn0
    have h1 := ((surfaceCSSCode 3).hasTrivialSyndrome_mul_iff_eq_syndrome _ _).mp hSyn1
    exact ((surfaceCSSCode 3).hasTrivialSyndrome_mul_iff_eq_syndrome _ _).mpr
      ⟨h0.1.trans h1.1.symm, h0.2.trans h1.2.symm⟩
  have hAllSyn : ∀ MX ∈ sys.admX, ∀ MZ ∈ sys.admZ,
      (surfaceCSSCode 3).hasTrivialSyndrome (pauliOf MX MZ * E) := by
    rintro MX (rfl | rfl) MZ rfl
    · exact hSyn0
    · exact hSyn1
  have hfull0 : orb.weightFull 0 = wA + 2 * wA := by
    rw [IRMWPMOrbit.weightFull_def,
      sys.jointWeight_symm (orb.matchX 0) (orb.matchX_mem 0) (orb.matchZ 0) (orb.matchZ_mem 0)]
    change latZ.matchingWeight MZ0 + (sys.reweightX MZ0 rfl).matchingWeight MX0 = wA + 2 * wA
    linarith
  have hfull1 : orb.weightFull 1 = 2 * wCE + 2 * wA := by
    rw [IRMWPMOrbit.weightFull_def,
      sys.jointWeight_symm (orb.matchX 1) (orb.matchX_mem 1) (orb.matchZ 1) (orb.matchZ_mem 1)]
    change latZ.matchingWeight MZ0 + (sys.reweightX MZ0 rfl).matchingWeight MX1 = 2 * wCE + 2 * wA
    linarith
  have hwt0 : pauliWeight (pauliOf MX0 MZ0) = 2 := by
    rw [hP0]; simp only [E, pauliWeight_mkPauli]; decide
  have hwt1 : pauliWeight (pauliOf MX1 MZ0) = 3 := by
    rw [hP1]; simp only [pauliWeight_mkPauli]; decide
  refine ⟨sys, orb, ?_⟩
  exact ⟨hAllSyn, hSyn01, hCorr0, hCorr1, hfull0, hfull1, by linarith,
    hwt0, hwt1, by change pauliWeight (pauliOf MX0 MZ0) < pauliWeight (pauliOf MX1 MZ0); omega⟩

/-- **Unconditional Non-Degenerate Joint-Hypothesis Witness**:
Instantiates `CodeCapacityModel (surfaceDataCount 3) (Fin 2) (Fin 2)` and `IRMWPMOrbit` on the
$[[13, 1, 3]]$ planar surface code (`surfaceCSSCode 3`) with a nontrivial single-qubit error
$E \neq 1$ ($\mathrm{wt}(E) = 1 \le \lfloor (3 - 1)/2 \rfloor$), verifying that all hypotheses and
conclusions of `mwpm_corrects_of_component_weight_le`, `irmwpm_preserves_mwpm_correctability`,
`surfaceCode_irmwpm_decoding_radius`, and `surfaceCode_codeCapacity_irmwpm_corrects` are jointly
satisfiable. -/
theorem witness_codeCapacity_and_decodingRadius :
    ∃ (M : CodeCapacityModel (surfaceDataCount 3) (Fin 2) (Fin 2))
      (orb : IRMWPMOrbit M.toReweightingSystem)
      (E : pauliQubitGroup (surfaceDataCount 3)),
      let hatE₀ := M.pauliCorrection (orb.matchX 0) (orb.matchZ 0)
      E ≠ 1 ∧
      pauliWeight E = 1 ∧
      pauliWeight E ≤ (3 - 1) / 2 ∧
      (surfaceCSSCode 3).IsCodeDistance 3 ∧
      (surfaceCSSCode 3).hasTrivialSyndrome (hatE₀ * E) ∧
      (∀ k : ℕ, (surfaceCSSCode 3).hasTrivialSyndrome
        (M.pauliCorrection (orb.matchX k) (orb.matchZ k) * E)) ∧
      pauliWeight (pauliXComponent E) ≤ (3 - 1) / 2 ∧
      pauliWeight (pauliZComponent E) ≤ (3 - 1) / 2 ∧
      pauliWeight (pauliXComponent hatE₀) ≤ pauliWeight (pauliXComponent E) ∧
      pauliWeight (pauliZComponent hatE₀) ≤ pauliWeight (pauliZComponent E) ∧
      pauliWeight hatE₀ ≤ (3 - 1) / 2 ∧
      (∀ k : ℕ, pauliWeight (M.pauliCorrection (orb.matchX k) (orb.matchZ k)) ≤
        pauliWeight hatE₀) ∧
      (∀ k : ℕ, (surfaceCSSCode 3).Corrects
        (M.pauliCorrection (orb.matchX k) (orb.matchZ k)) E) ∧
      (∀ T : ℕ, let res := irmwpmRunBounded orb T
        (surfaceCSSCode 3).Corrects (M.pauliCorrection res.1 res.2) E) := by
  classical
  let q₀ : Fin (surfaceDataCount 3) := hQubit 3 ⟨0, by decide⟩ ⟨0, by decide⟩
  let E : pauliQubitGroup (surfaceDataCount 3) :=
    mkPauli 0 (fun q ↦ decide (q = q₀)) (fun _ ↦ false)
  have hwtE : pauliWeight E = 1 := by
    simp only [E, pauliWeight_mkPauli]; decide
  let M2 := (mkFPF (![1, 0] : Fin 2 → Fin 2)
    (by intro v; fin_cases v <;> decide) (by intro v; fin_cases v <;> decide)).subgraph
  have hEM2 : subgraphEdgeFinset M2 = {s(0, 1)} := by
    rw [FPFInvol.subgraphEdgeFinset_eq]; decide
  let M : CodeCapacityModel (surfaceDataCount 3) (Fin 2) (Fin 2) :=
    { graphX := ⊤, decAdjX := inferInstance, graphZ := ⊤, decAdjZ := inferInstance
      qubitOfX := fun _ ↦ some q₀, qubitOfZ := fun _ ↦ none
      admX := {M2}, admZ := {M2}
      admX_isMatching := by rintro M' rfl; exact FPFInvol.isMatching _
      admZ_isMatching := by rintro M' rfl; exact FPFInvol.isMatching _
      admX_nonempty := ⟨M2, rfl⟩, admZ_nonempty := ⟨M2, rfl⟩
      admX_qubit_inj := by
        rintro M' rfl e₁ he₁ e₂ he₂ _ _ _
        simp only [← mem_subgraphEdgeFinset, hEM2, Finset.mem_singleton] at he₁ he₂
        exact he₁.trans he₂.symm
      admZ_qubit_inj := by rintro M' rfl e₁ _ e₂ _ q hq _; simp at hq }
  let orb : IRMWPMOrbit M.toReweightingSystem :=
    { matchX := fun _ ↦ M2, matchZ := fun _ ↦ M2, matchX_mem := fun _ ↦ rfl,
      matchZ_mem := fun _ ↦ rfl, initX_min := ⟨rfl, by rintro M' rfl; exact le_rfl⟩,
      initZ_min := ⟨rfl, by rintro M' rfl; exact le_rfl⟩,
      stepZ_min := fun _ ↦ ⟨rfl, by rintro M' rfl; exact le_rfl⟩,
      stepX_min := fun _ ↦ ⟨rfl, by rintro M' rfl; exact le_rfl⟩ }
  have hcorr_eq : ∀ k : ℕ, M.pauliCorrection (orb.matchX k) (orb.matchZ k) = E := fun k ↦ by
    change M.pauliCorrection M2 M2 = E
    rw [CodeCapacityModel.pauliCorrection_def, CodeCapacityModel.supportX_def,
      CodeCapacityModel.supportZ_def, hEM2]
    simp only [M, E, Finset.singleton_biUnion, Option.toFinset_some,
      Option.toFinset_none, Finset.mem_singleton, Finset.notMem_empty, decide_false]
  have hSynK : ∀ k : ℕ, (surfaceCSSCode 3).hasTrivialSyndrome
      (M.pauliCorrection (orb.matchX k) (orb.matchZ k) * E) := fun k ↦ by
    rw [hcorr_eq k]
    refine ⟨funext fun j ↦ ?_, funext fun i ↦ ?_⟩
    · simp only [E, CSSCode.zSyndrome_apply, surfaceCSSCode_zChecks, mkPauli_mul,
        pauliXVec_mkPauli, Pi.zero_apply]; fin_cases j <;> decide
    · simp only [E, CSSCode.xSyndrome_apply, surfaceCSSCode_xChecks, mkPauli_mul,
        pauliZVec_mkPauli, Pi.zero_apply]; fin_cases i <;> decide
  obtain ⟨hAllCorr, hBoundedCorr⟩ :=
    surfaceCode_codeCapacity_irmwpm_corrects (by decide : 1 ≤ 3) M orb (by omega)
      (hSynK 0) (by rw [hcorr_eq 0]) (by rw [hcorr_eq 0]) (by rw [hcorr_eq 0]; omega) hSynK
  refine ⟨M, orb, E,
    fun h ↦ by have hx := congrFun (congrArg pauliXVec h) q₀; simp [E] at hx,
    hwtE, by omega, isCodeDistance_surfaceCSSCode_three, hSynK 0, hSynK,
    (pauliWeight_pauliXComponent_le E).trans (by omega),
    (pauliWeight_pauliZComponent_le E).trans (by omega),
    by rw [hcorr_eq 0], by rw [hcorr_eq 0], by rw [hcorr_eq 0]; omega,
    fun k ↦ by simp only [hcorr_eq]; exact le_rfl, hAllCorr, hBoundedCorr⟩

end WorkedExampleAndCounterexamples

end Papers.arxiv_2509_06756
