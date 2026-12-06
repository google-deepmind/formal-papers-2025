module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hélène Hivert and Tino Laidin,
   "Numerical analysis of the large deviation regime of a kinetic equation with a nonlocal
   Hamilton-Jacobi limit", arXiv:2509.10323 (v1), https://arxiv.org/abs/2509.10323.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2509_10323.Schemes

/-!
# Stability Properties and PDE Reformulation of the Limit Schemes

Formalizes Section 4.1 of `arXiv:2509.10323v1` for `limitSemiTVPhi`,
`limitSemiTVMu`, `limitFullPhi`, and `limitFullMu`:

- **Equilibrium (`lem:WBLim`)**: `limitSemiTV_eq_equilibrium`, `limitSemiTVMu_eq_equilibrium`,
  `limitFull_eq_equilibrium`, `limitFullMu_eq_equilibrium`.
- **Monotonicity, translation, constants (`lem:MonoTransConstLim`)**: `limitSemiTV_mono`,
  `limitSemiTV_translate`, `limitSemiTV_add_const`, `limitFull_mono`, `limitFull_translate`,
  `limitFull_add_const`.
- **Regularity (`cor:LipBoundLim`)**: `limitSemiTV_isKineticInitData`, `limitFull_bounds`.
- **Variational link & minimizers (`lem:VariLink`, `eq:LinkMu`)**: `limitSemiTVMu_succ_eq_iInf`,
  `limitFullMu_succ_eq_iInf`, `exists_ciInf_eq_limitSemiTVPhi`, `exists_limitSemiTVMu_eq`,
  `exists_ciInf_eq_limitFullPhi`, `exists_limitFullMu_eq`.
- **Macroscopic decay (`lem:DiscDTmuneg`, `eq:DiscDTmuneg`)**: `limitSemiTVMu_antitone_step`,
  `limitSemiTVMu_antitone`, `limitSemiTVPhi_zero_eq_mu`.
- **Section 4.1 auxiliary structural properties of $\mathcal{S}^0_{\Delta t, \Delta v}$**:
  `limitSemiTVMu_lt_phi_of_ne_zero`, `limitSemiTVPhi_eq_mu_iff_eq_zero`,
  `limitSemiTVPhi_strictDecrease_jump`.
- **PDE reformulation & sign counterexample** (unlabelled lemma, lines 1084–1092):
  `limitSemiTVStepPhi_eq_iff_max_eq_zero`, `limitSemiTVPhi_pde_form`,
  `isKineticInitData_equilibrium`, `limitSemiTVPhi_pde_plus_one_counterexample` (refuting the
  printed `+ 1` sign on equilibrium data `v^2 / 2`; repaired to `- 1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_10323

open NumericalAnalysis

section Helpers

private lemma iInf_half_velNode_sq (dv : ℝ) : (⨅ j : ℤ, (velNode dv j) ^ 2 / 2) = 0 := by
  have hbdd : BddBelow (Set.range fun j : ℤ ↦ (velNode dv j) ^ 2 / 2) :=
    ⟨0, by rintro _ ⟨j, rfl⟩; positivity⟩
  refine le_antisymm ?_ (le_ciInf fun j ↦ by positivity)
  simpa [velNode_zero] using ciInf_le hbdd 0

private lemma ciInf_add_const {ι : Type*} [Nonempty ι] {f : ι → ℝ}
    (hf : BddBelow (Set.range f)) (K : ℝ) : (⨅ j, (f j + K)) = (⨅ j, f j) + K := by
  obtain ⟨c, hc⟩ := hf
  have hfK : BddBelow (Set.range fun j ↦ f j + K) :=
    ⟨c + K, by rintro _ ⟨j, rfl⟩; linarith [hc ⟨j, rfl⟩]⟩
  refine le_antisymm ?_ (le_ciInf fun j ↦ by linarith [ciInf_le ⟨c, hc⟩ j])
  linarith [le_ciInf (α := ℝ) fun j ↦ sub_le_iff_le_add.mpr (ciInf_le hfK j)]

private lemma iInf_min_add_dt {dv dt : ℝ} (hdt : 0 ≤ dt) {f : ℤ → ℝ}
    (hf : BddBelow (Set.range f)) :
    (⨅ j : ℤ, min (f j + dt) ((velNode dv j) ^ 2 / 2 + ⨅ k : ℤ, f k)) = ⨅ k : ℤ, f k := by
  obtain ⟨c, hc⟩ := hf
  have hmin : BddBelow
      (Set.range fun j : ℤ ↦ min (f j + dt) ((velNode dv j) ^ 2 / 2 + ⨅ k : ℤ, f k)) := by
    refine ⟨min (c + dt) (⨅ k : ℤ, f k), ?_⟩
    rintro _ ⟨j, rfl⟩
    exact le_min ((min_le_left _ _).trans (by linarith [hc ⟨j, rfl⟩]))
      ((min_le_right _ _).trans (le_add_of_nonneg_left (by positivity)))
  refine le_antisymm ?_ (le_ciInf fun j ↦ le_min ((ciInf_le ⟨c, hc⟩ j).trans
    (le_add_of_nonneg_right hdt)) (le_add_of_nonneg_left (by positivity)))
  refine le_min (le_ciInf fun j ↦ (ciInf_le hmin j).trans (min_le_left _ _))
    (le_ciInf fun j ↦ (ciInf_le hmin j).trans (min_le_right _ _)) |>.trans ?_
  rw [ciInf_add_const ⟨c, hc⟩ dt,
    ciInf_add_const ⟨0, by rintro _ ⟨j, rfl⟩; positivity⟩, iInf_half_velNode_sq, zero_add]
  exact min_le_right _ _

private lemma limitSemiTV_lower_bound (dt dv : ℝ) {φ_in : ℝ → ℝ → ℝ} {C : ℝ}
    (hC : ∀ x v : ℝ, C ≤ φ_in x v) :
    ∀ n : ℕ, (∀ x : ℝ, C + (n : ℝ) * min 0 dt ≤ limitSemiTVMu dt dv φ_in n x) ∧
      (∀ j : ℤ, ∀ x : ℝ, C + (n : ℝ) * min 0 dt ≤ limitSemiTVPhi dt dv φ_in n j x)
  | 0 => ⟨fun x ↦ by simp only [Nat.cast_zero, zero_mul, add_zero, limitSemiTVMu_zero,
      semiTVInitMu_apply]; exact le_ciInf fun j ↦ hC _ _,
      fun j x ↦ by simp only [Nat.cast_zero, zero_mul, add_zero, limitSemiTVPhi_zero,
        semiTVInitPhi_apply]; exact hC _ _⟩
  | n + 1 => by
    have ih := limitSemiTV_lower_bound dt dv hC n
    have hm0 := min_le_left (0 : ℝ) dt; have hmdt := min_le_right (0 : ℝ) dt
    have hmu : ∀ x, C + ((n + 1 : ℕ) : ℝ) * min 0 dt ≤ limitSemiTVMu dt dv φ_in (n + 1) x := by
      intro x; simp only [limitSemiTVMu_succ, limitSemiTVStepMu_apply, semiTVMin_apply]
      exact le_ciInf fun j ↦ by push_cast; linarith [ih.2 j (x - dt * velNode dv j)]
    refine ⟨hmu, fun j x ↦ ?_⟩
    simp only [limitSemiTVPhi_succ, limitSemiTVStepPhi_apply, semiTVCapM_apply]
    exact le_min (by have := ih.2 j (x - dt * velNode dv j); push_cast; linarith)
      ((hmu x).trans (le_add_of_nonneg_left (by positivity)))

private lemma limitFull_lower_bound (dt dx dv : ℝ) {φ_in : ℝ → ℝ → ℝ} {C : ℝ}
    (hC : ∀ x v : ℝ, C ≤ φ_in x v) :
    ∀ n : ℕ, (∀ i : ℤ, C + (n : ℝ) * min 0 dt ≤ limitFullMu dt dx dv φ_in n i) ∧
      (∀ i j : ℤ, C + (n : ℝ) * min 0 dt ≤ limitFullPhi dt dx dv φ_in n i j)
  | 0 => ⟨fun i ↦ by
      simp only [Nat.cast_zero, zero_mul, add_zero, limitFullMu_zero, fullInitMu_apply,
        fullMin_apply]
      refine le_ciInf fun j ↦ ?_
      have hm := min_le_transportInterp dt dx dv (fullInitPhi dx dv φ_in) i j
      simp only [fullInitPhi_apply] at hm; exact (le_min (hC _ _) (hC _ _)).trans hm,
      fun i j ↦ by simp only [Nat.cast_zero, zero_mul, add_zero, limitFullPhi_zero,
        fullInitPhi_apply]; exact hC _ _⟩
  | n + 1 => by
    have ih := limitFull_lower_bound dt dx dv hC n
    have hm0 := min_le_left (0 : ℝ) dt; have hmdt := min_le_right (0 : ℝ) dt
    have hti : ∀ i j, C + (n : ℝ) * min 0 dt ≤
        transportInterp dt dx dv (limitFullPhi dt dx dv φ_in n) i j := fun i j ↦
      (le_min (ih.2 (footIndex dt dx dv i j) j) (ih.2 (footIndex dt dx dv i j - 1) j)).trans
        (min_le_transportInterp dt dx dv (limitFullPhi dt dx dv φ_in n) i j)
    have hmu : ∀ i, C + ((n + 1 : ℕ) : ℝ) * min 0 dt ≤ limitFullMu dt dx dv φ_in (n + 1) i := by
      intro i; simp only [limitFullMu_succ, limitFullStepMu_apply, fullMin_apply]
      exact le_ciInf fun j ↦ by push_cast; linarith [hti i j]
    refine ⟨hmu, fun i j ↦ ?_⟩
    simp only [limitFullPhi_succ, limitFullStepPhi_apply, fullCapM_apply]
    exact le_min (by have := hti i j; push_cast; linarith)
      ((hmu i).trans (le_add_of_nonneg_left (by positivity)))

private lemma limitSemiTVPhi_bddBelow_transport (dt dv : ℝ) {φ_in : ℝ → ℝ → ℝ}
    (h_lb : ∃ C : ℝ, ∀ x v : ℝ, C ≤ φ_in x v) (n : ℕ) (x : ℝ) :
    BddBelow
      (Set.range fun j : ℤ ↦ limitSemiTVPhi dt dv φ_in n j (x - dt * velNode dv j)) := by
  obtain ⟨C, hC⟩ := h_lb
  exact ⟨C + (n : ℝ) * min 0 dt,
    by rintro _ ⟨j, rfl⟩; exact (limitSemiTV_lower_bound dt dv hC n).2 j _⟩

private lemma limitSemiTVPhi_bddBelow (dt dv : ℝ) {φ_in : ℝ → ℝ → ℝ}
    (h_lb : ∃ C : ℝ, ∀ x v : ℝ, C ≤ φ_in x v) (n : ℕ) (x : ℝ) :
    BddBelow (Set.range fun j : ℤ ↦ limitSemiTVPhi dt dv φ_in n j x) := by
  obtain ⟨C, hC⟩ := h_lb
  exact ⟨C + (n : ℝ) * min 0 dt,
    by rintro _ ⟨j, rfl⟩; exact (limitSemiTV_lower_bound dt dv hC n).2 j x⟩

private lemma fullInitPhi_bddBelow_interp (dt dx dv : ℝ) {φ_in : ℝ → ℝ → ℝ}
    (h_lb : ∃ C : ℝ, ∀ x v : ℝ, C ≤ φ_in x v) (i : ℤ) :
    BddBelow (Set.range fun j : ℤ ↦ transportInterp dt dx dv (fullInitPhi dx dv φ_in) i j) := by
  obtain ⟨C, hC⟩ := h_lb
  refine ⟨C, ?_⟩; rintro _ ⟨j, rfl⟩
  have hm := min_le_transportInterp dt dx dv (fullInitPhi dx dv φ_in) i j
  simp only [fullInitPhi_apply] at hm; exact (le_min (hC _ _) (hC _ _)).trans hm

private lemma limitFullPhi_bddBelow_interp (dt dx dv : ℝ) {φ_in : ℝ → ℝ → ℝ}
    (h_lb : ∃ C : ℝ, ∀ x v : ℝ, C ≤ φ_in x v) (n : ℕ) (i : ℤ) :
    BddBelow
      (Set.range fun j : ℤ ↦ transportInterp dt dx dv (limitFullPhi dt dx dv φ_in n) i j) := by
  obtain ⟨C, hC⟩ := h_lb
  refine ⟨C + (n : ℝ) * min 0 dt, ?_⟩; rintro _ ⟨j, rfl⟩
  exact (le_min ((limitFull_lower_bound dt dx dv hC n).2 (footIndex dt dx dv i j) j)
    ((limitFull_lower_bound dt dx dv hC n).2 (footIndex dt dx dv i j - 1) j)).trans
    (min_le_transportInterp dt dx dv (limitFullPhi dt dx dv φ_in n) i j)

end Helpers

section EquilibriumPreservation

/-- Equilibrium preservation for `limitSemiTVPhi` (`lem:WBLim`). -/
theorem limitSemiTV_eq_equilibrium {dt dv : ℝ} (hdt : 0 ≤ dt) {φ_in : ℝ → ℝ → ℝ}
    (hφ : ∀ x v : ℝ, φ_in x v = v ^ 2 / 2) (n : ℕ) (j : ℤ) (x : ℝ) :
    limitSemiTVPhi dt dv φ_in n j x = (velNode dv j) ^ 2 / 2 := by
  induction n generalizing j x with
  | zero => simp [limitSemiTVPhi_zero, semiTVInitPhi_apply, hφ]
  | succ n ih =>
    have hmu : limitSemiTVMu dt dv φ_in (n + 1) x = 0 := by
      simp only [limitSemiTVMu_succ, limitSemiTVStepMu_apply, semiTVMin_apply, ih]
      exact iInf_half_velNode_sq dv
    simp only [limitSemiTVPhi_succ, limitSemiTVStepPhi_apply, semiTVCapM_apply, ih, hmu, add_zero]
    exact min_eq_right (le_add_of_nonneg_right hdt)

/-- Macroscopic equilibrium preservation for `limitSemiTVMu`. -/
theorem limitSemiTVMu_eq_equilibrium {dt dv : ℝ} (hdt : 0 ≤ dt) {φ_in : ℝ → ℝ → ℝ}
    (hφ : ∀ x v : ℝ, φ_in x v = v ^ 2 / 2) (n : ℕ) (x : ℝ) :
    limitSemiTVMu dt dv φ_in n x = 0 := by
  cases n with
  | zero => simp only [limitSemiTVMu_zero, semiTVInitMu_apply, hφ]; exact iInf_half_velNode_sq dv
  | succ n =>
    simp only [limitSemiTVMu_succ, limitSemiTVStepMu_apply, semiTVMin_apply,
      limitSemiTV_eq_equilibrium hdt hφ n]; exact iInf_half_velNode_sq dv

/-- Equilibrium preservation for `limitFullPhi`. -/
theorem limitFull_eq_equilibrium {dt dx dv : ℝ} (hdt : 0 ≤ dt) {φ_in : ℝ → ℝ → ℝ}
    (hφ : ∀ x v : ℝ, φ_in x v = v ^ 2 / 2) (n : ℕ) (i j : ℤ) :
    limitFullPhi dt dx dv φ_in n i j = (velNode dv j) ^ 2 / 2 := by
  induction n generalizing i j with
  | zero => simp [limitFullPhi_zero, fullInitPhi_apply, hφ]
  | succ n ih =>
    have hfn : limitFullPhi dt dx dv φ_in n = fun _ k ↦ (velNode dv k) ^ 2 / 2 := funext₂ ih
    have hmu : limitFullMu dt dx dv φ_in (n + 1) i = 0 := by
      simp only [limitFullMu_succ, limitFullStepMu_apply, fullMin_apply, hfn,
        transportInterp_const_pos]; exact iInf_half_velNode_sq dv
    simp only [limitFullPhi_succ, limitFullStepPhi_apply, fullCapM_apply, hfn,
      transportInterp_const_pos, hmu, add_zero]
    exact min_eq_right (le_add_of_nonneg_right hdt)

/-- Macroscopic equilibrium preservation for `limitFullMu`. -/
theorem limitFullMu_eq_equilibrium {dt dx dv : ℝ} (hdt : 0 ≤ dt) {φ_in : ℝ → ℝ → ℝ}
    (hφ : ∀ x v : ℝ, φ_in x v = v ^ 2 / 2) (n : ℕ) (i : ℤ) :
    limitFullMu dt dx dv φ_in n i = 0 := by
  cases n with
  | zero =>
    have hfn : fullInitPhi dx dv φ_in = fun _ k ↦ (velNode dv k) ^ 2 / 2 := by
      ext a b; simp [fullInitPhi_apply, hφ]
    simp only [limitFullMu_zero, fullInitMu_apply, fullMin_apply, hfn, transportInterp_const_pos]
    exact iInf_half_velNode_sq dv
  | succ n =>
    have hfn : limitFullPhi dt dx dv φ_in n = fun _ k ↦ (velNode dv k) ^ 2 / 2 :=
      funext₂ (limitFull_eq_equilibrium hdt hφ n)
    simp only [limitFullMu_succ, limitFullStepMu_apply, fullMin_apply, hfn,
      transportInterp_const_pos]; exact iInf_half_velNode_sq dv

end EquilibriumPreservation

section MonotonicityTranslationConstants

/-- Monotonicity of `limitSemiTV` (`lem:MonoTransConstLim` (i)). -/
theorem limitSemiTV_mono {dt dv : ℝ} {φ_in ψ_in : ℝ → ℝ → ℝ}
    (h_lb : ∃ C : ℝ, ∀ x v : ℝ, C ≤ φ_in x v)
    (hle : ∀ x v : ℝ, φ_in x v ≤ ψ_in x v) (n : ℕ) :
    (∀ x : ℝ, limitSemiTVMu dt dv φ_in n x ≤ limitSemiTVMu dt dv ψ_in n x) ∧
      (∀ j : ℤ, ∀ x : ℝ,
        limitSemiTVPhi dt dv φ_in n j x ≤ limitSemiTVPhi dt dv ψ_in n j x) := by
  induction n with
  | zero =>
    obtain ⟨C, hC⟩ := h_lb
    refine ⟨fun x ↦ ?_, fun j x ↦ by simp [limitSemiTVPhi_zero, semiTVInitPhi_apply, hle]⟩
    simp only [limitSemiTVMu_zero, semiTVInitMu_apply]
    exact le_ciInf fun j ↦ (ciInf_le ⟨C, by rintro _ ⟨k, rfl⟩; exact hC _ _⟩ j).trans (hle _ _)
  | succ n ih =>
    have hmu : ∀ x, limitSemiTVMu dt dv φ_in (n + 1) x ≤ limitSemiTVMu dt dv ψ_in (n + 1) x := by
      intro x; simp only [limitSemiTVMu_succ, limitSemiTVStepMu_apply, semiTVMin_apply]
      exact le_ciInf fun j ↦
        (ciInf_le (limitSemiTVPhi_bddBelow_transport dt dv h_lb n x) j).trans (ih.2 j _)
    refine ⟨hmu, fun j x ↦ ?_⟩
    simp only [limitSemiTVPhi_succ, limitSemiTVStepPhi_apply, semiTVCapM_apply]
    exact min_le_min (by linarith [ih.2 j (x - dt * velNode dv j)]) (by linarith [hmu x])

/-- Spatial translation invariance of `limitSemiTV` (`lem:MonoTransConstLim` (ii)). -/
theorem limitSemiTV_translate {dt dv y : ℝ} {φ_in ψ_in : ℝ → ℝ → ℝ}
    (hψ : ∀ x v : ℝ, ψ_in x v = φ_in (x + y) v) (n : ℕ) :
    (∀ x : ℝ, limitSemiTVMu dt dv ψ_in n x = limitSemiTVMu dt dv φ_in n (x + y)) ∧
      (∀ j : ℤ, ∀ x : ℝ,
        limitSemiTVPhi dt dv ψ_in n j x = limitSemiTVPhi dt dv φ_in n j (x + y)) := by
  induction n with
  | zero =>
    refine ⟨fun x ↦ ?_, fun j x ↦ by simp [limitSemiTVPhi_zero, semiTVInitPhi_apply, hψ]⟩
    simp only [limitSemiTVMu_zero, semiTVInitMu_apply]; congr 1; ext j; rw [hψ]; ring_nf
  | succ n ih =>
    have hmu : ∀ x, limitSemiTVMu dt dv ψ_in (n + 1) x =
        limitSemiTVMu dt dv φ_in (n + 1) (x + y) := fun x ↦ by
      simp only [limitSemiTVMu_succ, limitSemiTVStepMu_apply, semiTVMin_apply]
      congr 1; ext j; rw [ih.2 j]; ring_nf
    refine ⟨hmu, fun j x ↦ ?_⟩
    simp only [limitSemiTVPhi_succ, limitSemiTVStepPhi_apply, semiTVCapM_apply, ih.2 j, hmu x]
    ring_nf

/-- Commutation with additive constants for `limitSemiTV` (`lem:MonoTransConstLim` (iii)). -/
theorem limitSemiTV_add_const {dt dv K : ℝ} {φ_in ψ_in : ℝ → ℝ → ℝ}
    (h_lb : ∃ C : ℝ, ∀ x v : ℝ, C ≤ φ_in x v)
    (hψ : ∀ x v : ℝ, ψ_in x v = φ_in x v + K) (n : ℕ) :
    (∀ x : ℝ, limitSemiTVMu dt dv ψ_in n x = limitSemiTVMu dt dv φ_in n x + K) ∧
      (∀ j : ℤ, ∀ x : ℝ,
        limitSemiTVPhi dt dv ψ_in n j x = limitSemiTVPhi dt dv φ_in n j x + K) := by
  induction n with
  | zero =>
    obtain ⟨C, hC⟩ := h_lb
    refine ⟨fun x ↦ ?_, fun j x ↦ by simp [limitSemiTVPhi_zero, semiTVInitPhi_apply, hψ]⟩
    simp only [limitSemiTVMu_zero, semiTVInitMu_apply]; simp_rw [hψ]
    exact ciInf_add_const ⟨C, by rintro _ ⟨j, rfl⟩; exact hC _ _⟩ K
  | succ n ih =>
    have hmu : ∀ x, limitSemiTVMu dt dv ψ_in (n + 1) x =
        limitSemiTVMu dt dv φ_in (n + 1) x + K := fun x ↦ by
      simp only [limitSemiTVMu_succ, limitSemiTVStepMu_apply, semiTVMin_apply]; simp_rw [ih.2]
      exact ciInf_add_const (limitSemiTVPhi_bddBelow_transport dt dv h_lb n x) K
    refine ⟨hmu, fun j x ↦ ?_⟩
    simp only [limitSemiTVPhi_succ, limitSemiTVStepPhi_apply, semiTVCapM_apply, ih.2 j, hmu x]
    rw [add_right_comm _ K dt, ← add_assoc ((velNode dv j) ^ 2 / 2) _ K, min_add_add_right]

/-- Monotonicity of `limitFull`. -/
theorem limitFull_mono {dt dx dv : ℝ} {φ_in ψ_in : ℝ → ℝ → ℝ}
    (h_lb : ∃ C : ℝ, ∀ x v : ℝ, C ≤ φ_in x v)
    (hle : ∀ x v : ℝ, φ_in x v ≤ ψ_in x v) (n : ℕ) :
    (∀ i : ℤ, limitFullMu dt dx dv φ_in n i ≤ limitFullMu dt dx dv ψ_in n i) ∧
      (∀ i j : ℤ, limitFullPhi dt dx dv φ_in n i j ≤ limitFullPhi dt dx dv ψ_in n i j) := by
  induction n with
  | zero =>
    refine ⟨fun i ↦ ?_, fun i j ↦ by simp [limitFullPhi_zero, fullInitPhi_apply, hle]⟩
    simp only [limitFullMu_zero, fullInitMu_apply, fullMin_apply]
    exact le_ciInf fun j ↦ (ciInf_le (fullInitPhi_bddBelow_interp dt dx dv h_lb i) j).trans
      (transportInterp_mono dt dx dv (fun _ _ ↦ by simp [fullInitPhi_apply, hle]) i j)
  | succ n ih =>
    have hmu : ∀ i, limitFullMu dt dx dv φ_in (n + 1) i ≤
        limitFullMu dt dx dv ψ_in (n + 1) i := fun i ↦ by
      simp only [limitFullMu_succ, limitFullStepMu_apply, fullMin_apply]
      exact le_ciInf fun j ↦ (ciInf_le (limitFullPhi_bddBelow_interp dt dx dv h_lb n i) j).trans
        (transportInterp_mono dt dx dv ih.2 i j)
    refine ⟨hmu, fun i j ↦ ?_⟩
    simp only [limitFullPhi_succ, limitFullStepPhi_apply, fullCapM_apply]
    exact min_le_min (by linarith [transportInterp_mono dt dx dv ih.2 i j]) (by linarith [hmu i])

/-- Grid-shift invariance of `limitFull` by `i + k`. -/
theorem limitFull_translate {dt dx dv : ℝ} (k : ℤ) {φ_in ψ_in : ℝ → ℝ → ℝ}
    (hψ : ∀ x v : ℝ, ψ_in x v = φ_in (x + posNode dx k) v) (n : ℕ) :
    (∀ i : ℤ, limitFullMu dt dx dv ψ_in n i = limitFullMu dt dx dv φ_in n (i + k)) ∧
      (∀ i j : ℤ,
        limitFullPhi dt dx dv ψ_in n i j = limitFullPhi dt dx dv φ_in n (i + k) j) := by
  induction n with
  | zero =>
    have hinit : fullInitPhi dx dv ψ_in = fun i' j' ↦ fullInitPhi dx dv φ_in (i' + k) j' := by
      ext i' j'; simp [fullInitPhi_apply, hψ, posNode_apply, uniformGridNode_apply]; ring_nf
    refine ⟨fun i ↦ ?_, fun i j ↦ by
      simp only [limitFullPhi_zero]; exact congrFun (congrFun hinit i) j⟩
    simp only [limitFullMu_zero, fullInitMu_apply, fullMin_apply, hinit]
    congr 1; ext j; exact transportInterp_shift dt dx dv (fullInitPhi dx dv φ_in) k i j
  | succ n ih =>
    have hfn : limitFullPhi dt dx dv ψ_in n =
        fun i' j' ↦ limitFullPhi dt dx dv φ_in n (i' + k) j' := funext₂ ih.2
    have hmu : ∀ i, limitFullMu dt dx dv ψ_in (n + 1) i =
        limitFullMu dt dx dv φ_in (n + 1) (i + k) := fun i ↦ by
      simp only [limitFullMu_succ, limitFullStepMu_apply, fullMin_apply, hfn]
      congr 1; ext j; exact transportInterp_shift dt dx dv (limitFullPhi dt dx dv φ_in n) k i j
    refine ⟨hmu, fun i j ↦ ?_⟩
    simp only [limitFullPhi_succ, limitFullStepPhi_apply, fullCapM_apply, hfn,
      transportInterp_shift, hmu i]

/-- Commutation with additive constants for `limitFull`. -/
theorem limitFull_add_const {dt dx dv K : ℝ} {φ_in ψ_in : ℝ → ℝ → ℝ}
    (h_lb : ∃ C : ℝ, ∀ x v : ℝ, C ≤ φ_in x v)
    (hψ : ∀ x v : ℝ, ψ_in x v = φ_in x v + K) (n : ℕ) :
    (∀ i : ℤ, limitFullMu dt dx dv ψ_in n i = limitFullMu dt dx dv φ_in n i + K) ∧
      (∀ i j : ℤ, limitFullPhi dt dx dv ψ_in n i j = limitFullPhi dt dx dv φ_in n i j + K) := by
  induction n with
  | zero =>
    have hinit : fullInitPhi dx dv ψ_in = fun i' j' ↦ fullInitPhi dx dv φ_in i' j' + K := by
      ext i' j'; simp [fullInitPhi_apply, hψ]
    refine ⟨fun i ↦ ?_, fun i j ↦ by
      simp only [limitFullPhi_zero]; exact congrFun (congrFun hinit i) j⟩
    simp only [limitFullMu_zero, fullInitMu_apply, fullMin_apply, hinit, transportInterp_add_const]
    exact ciInf_add_const (fullInitPhi_bddBelow_interp dt dx dv h_lb i) K
  | succ n ih =>
    have hfn : limitFullPhi dt dx dv ψ_in n =
        fun i' j' ↦ limitFullPhi dt dx dv φ_in n i' j' + K := funext₂ ih.2
    have hmu : ∀ i,
        limitFullMu dt dx dv ψ_in (n + 1) i = limitFullMu dt dx dv φ_in (n + 1) i + K := fun i ↦ by
      simp only [limitFullMu_succ, limitFullStepMu_apply, fullMin_apply, hfn,
        transportInterp_add_const]
      exact ciInf_add_const (limitFullPhi_bddBelow_interp dt dx dv h_lb n i) K
    refine ⟨hmu, fun i j ↦ ?_⟩
    simp only [limitFullPhi_succ, limitFullStepPhi_apply, fullCapM_apply, hfn,
      transportInterp_add_const, hmu i]
    rw [add_right_comm _ K dt, ← add_assoc ((velNode dv j) ^ 2 / 2) _ K, min_add_add_right]

end MonotonicityTranslationConstants

section RegularityPropagation

/-- Propagation of `L^∞` and spatial `L`-Lipschitz regularity under `limitSemiTV`
(`cor:LipBoundLim`) for all `n : ℕ`. -/
theorem limitSemiTV_isKineticInitData {dt dv M : ℝ} {L : NNReal} {φ_in : ℝ → ℝ → ℝ}
    (hdt : 0 ≤ dt) (hφ : IsKineticInitData φ_in M L) (n : ℕ) :
    (∀ j : ℤ, ∀ x : ℝ, |limitSemiTVPhi dt dv φ_in n j x - (velNode dv j) ^ 2 / 2| ≤ M) ∧
      (∀ x : ℝ, |limitSemiTVMu dt dv φ_in n x| ≤ M) ∧
      (∀ j : ℤ, LipschitzWith L
        (fun x ↦ limitSemiTVPhi dt dv φ_in n j x - (velNode dv j) ^ 2 / 2)) := by
  obtain ⟨_, hφ_bdd, hφ_lip⟩ := (isKineticInitData_iff ..).mp hφ
  have h_eq_lb : ∃ C : ℝ, ∀ _ v : ℝ, C ≤ v ^ 2 / 2 := ⟨0, fun _ v ↦ by positivity⟩
  have h_phi_lb : ∃ C : ℝ, ∀ x v : ℝ, C ≤ φ_in x v :=
    ⟨-M, fun x v ↦ by linarith [(abs_le.mp (hφ_bdd x v)).1, sq_nonneg v]⟩
  have hmono_lo := limitSemiTV_mono (dt := dt) (dv := dv)
    (φ_in := fun _ v ↦ v ^ 2 / 2 + (-M)) (ψ_in := φ_in)
    ⟨-M, fun _ v ↦ by linarith [sq_nonneg v]⟩
    (fun x v ↦ by linarith [(abs_le.mp (hφ_bdd x v)).1]) n
  have hmono_hi := limitSemiTV_mono (dt := dt) (dv := dv)
    (φ_in := φ_in) (ψ_in := fun _ v ↦ v ^ 2 / 2 + M) h_phi_lb
    (fun x v ↦ by linarith [(abs_le.mp (hφ_bdd x v)).2]) n
  have hadd_lo := limitSemiTV_add_const (dt := dt) (dv := dv) (K := -M) h_eq_lb
    (φ_in := fun _ v ↦ v ^ 2 / 2) (fun _ _ ↦ rfl) n
  have hadd_hi := limitSemiTV_add_const (dt := dt) (dv := dv) (K := M) h_eq_lb
    (φ_in := fun _ v ↦ v ^ 2 / 2) (fun _ _ ↦ rfl) n
  have heq_phi := limitSemiTV_eq_equilibrium (dt := dt) (dv := dv) hdt (fun _ _ ↦ rfl) n
  have heq_mu := limitSemiTVMu_eq_equilibrium (dt := dt) (dv := dv) hdt (fun _ _ ↦ rfl) n
  refine ⟨fun j x ↦ abs_le.mpr
      ⟨by linarith [hmono_lo.2 j x, hadd_lo.2 j x, heq_phi j x],
       by linarith [hmono_hi.2 j x, hadd_hi.2 j x, heq_phi j x]⟩,
    fun x ↦ abs_le.mpr
      ⟨by linarith [hmono_lo.1 x, hadd_lo.1 x, heq_mu x],
       by linarith [hmono_hi.1 x, hadd_hi.1 x, heq_mu x]⟩,
    fun j ↦ ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]; intro x₁ x₂
  have hstep : ∀ a b : ℝ,
      limitSemiTVPhi dt dv φ_in n j a - limitSemiTVPhi dt dv φ_in n j b ≤ (L : ℝ) * |a - b| := by
    intro a b; let y := b - a; let K := (L : ℝ) * |a - b|
    have hle_b : ∀ x v : ℝ, φ_in x v ≤ φ_in (x + y) v + K := fun x v ↦ by
      have hd := (lipschitzWith_iff_dist_le_mul.mp (hφ_lip v)) x (x + y)
      rw [Real.dist_eq, Real.dist_eq, show x - (x + y) = a - b by simp only [y]; ring] at hd
      linarith [(le_abs_self _).trans hd]
    have hmono := (limitSemiTV_mono (dt := dt) (dv := dv) h_phi_lb hle_b n).2 j a
    have hadd := (limitSemiTV_add_const (dt := dt) (dv := dv) (K := K)
      ⟨-M, fun x v ↦ by linarith [(abs_le.mp (hφ_bdd (x + y) v)).1, sq_nonneg v]⟩
      (φ_in := fun x v ↦ φ_in (x + y) v) (fun _ _ ↦ rfl) n).2 j a
    have htr := (limitSemiTV_translate (dt := dt) (dv := dv) (y := y)
      (φ_in := φ_in) (ψ_in := fun x v ↦ φ_in (x + y) v) (fun _ _ ↦ rfl) n).2 j a
    rw [show a + y = b by simp only [y]; ring] at htr; linarith
  simp only [Real.dist_eq]
  rw [show (limitSemiTVPhi dt dv φ_in n j x₁ - (velNode dv j) ^ 2 / 2) -
      (limitSemiTVPhi dt dv φ_in n j x₂ - (velNode dv j) ^ 2 / 2) =
      limitSemiTVPhi dt dv φ_in n j x₁ - limitSemiTVPhi dt dv φ_in n j x₂ by ring, abs_le]
  exact ⟨by have h2 := hstep x₂ x₁; rw [abs_sub_comm] at h2; linarith, hstep x₁ x₂⟩

/-- Propagation of `L^∞` bounds and discrete spatial `L`-Lipschitz regularity under
`limitFull` for all `n : ℕ`. -/
theorem limitFull_bounds {dt dx dv M : ℝ} {L : NNReal} {φ_in : ℝ → ℝ → ℝ}
    (hdt : 0 ≤ dt) (hφ : IsKineticInitData φ_in M L) (n : ℕ) :
    (∀ i j : ℤ, |limitFullPhi dt dx dv φ_in n i j - (velNode dv j) ^ 2 / 2| ≤ M) ∧
      (∀ i : ℤ, |limitFullMu dt dx dv φ_in n i| ≤ M) ∧
      (∀ i₁ i₂ j : ℤ,
        |limitFullPhi dt dx dv φ_in n i₁ j - limitFullPhi dt dx dv φ_in n i₂ j| ≤
          (L : ℝ) * |posNode dx i₁ - posNode dx i₂|) := by
  obtain ⟨_, hφ_bdd, hφ_lip⟩ := (isKineticInitData_iff ..).mp hφ
  have h_eq_lb : ∃ C : ℝ, ∀ _ v : ℝ, C ≤ v ^ 2 / 2 := ⟨0, fun _ v ↦ by positivity⟩
  have h_phi_lb : ∃ C : ℝ, ∀ x v : ℝ, C ≤ φ_in x v :=
    ⟨-M, fun x v ↦ by linarith [(abs_le.mp (hφ_bdd x v)).1, sq_nonneg v]⟩
  have hmono_lo := limitFull_mono (dt := dt) (dx := dx) (dv := dv)
    (φ_in := fun _ v ↦ v ^ 2 / 2 + (-M)) (ψ_in := φ_in)
    ⟨-M, fun _ v ↦ by linarith [sq_nonneg v]⟩
    (fun x v ↦ by linarith [(abs_le.mp (hφ_bdd x v)).1]) n
  have hmono_hi := limitFull_mono (dt := dt) (dx := dx) (dv := dv)
    (φ_in := φ_in) (ψ_in := fun _ v ↦ v ^ 2 / 2 + M) h_phi_lb
    (fun x v ↦ by linarith [(abs_le.mp (hφ_bdd x v)).2]) n
  have hadd_lo := limitFull_add_const (dt := dt) (dx := dx) (dv := dv) (K := -M) h_eq_lb
    (φ_in := fun _ v ↦ v ^ 2 / 2) (fun _ _ ↦ rfl) n
  have hadd_hi := limitFull_add_const (dt := dt) (dx := dx) (dv := dv) (K := M) h_eq_lb
    (φ_in := fun _ v ↦ v ^ 2 / 2) (fun _ _ ↦ rfl) n
  have heq_phi := limitFull_eq_equilibrium (dt := dt) (dx := dx) (dv := dv) hdt (fun _ _ ↦ rfl) n
  have heq_mu := limitFullMu_eq_equilibrium (dt := dt) (dx := dx) (dv := dv) hdt (fun _ _ ↦ rfl) n
  refine ⟨fun i j ↦ abs_le.mpr
      ⟨by linarith [hmono_lo.2 i j, hadd_lo.2 i j, heq_phi i j],
       by linarith [hmono_hi.2 i j, hadd_hi.2 i j, heq_phi i j]⟩,
    fun i ↦ abs_le.mpr
      ⟨by linarith [hmono_lo.1 i, hadd_lo.1 i, heq_mu i],
       by linarith [hmono_hi.1 i, hadd_hi.1 i, heq_mu i]⟩,
    fun i₁ i₂ j ↦ ?_⟩
  have hstep : ∀ a b : ℤ,
      limitFullPhi dt dx dv φ_in n a j - limitFullPhi dt dx dv φ_in n b j ≤
        (L : ℝ) * |posNode dx a - posNode dx b| := by
    intro a b; let k := b - a; let K := (L : ℝ) * |posNode dx a - posNode dx b|
    have hle_b : ∀ x v : ℝ, φ_in x v ≤ φ_in (x + posNode dx k) v + K := fun x v ↦ by
      have hd := (lipschitzWith_iff_dist_le_mul.mp (hφ_lip v)) x (x + posNode dx k)
      rw [Real.dist_eq, Real.dist_eq, show x - (x + posNode dx k) = posNode dx a - posNode dx b by
        simp only [k, posNode_apply, uniformGridNode_apply, Int.cast_sub]; ring] at hd
      linarith [(le_abs_self _).trans hd]
    have hmono := (limitFull_mono (dt := dt) (dx := dx) (dv := dv) h_phi_lb hle_b n).2 a j
    have hadd := (limitFull_add_const (dt := dt) (dx := dx) (dv := dv) (K := K)
      ⟨-M, fun x v ↦ by linarith [(abs_le.mp (hφ_bdd (x + posNode dx k) v)).1, sq_nonneg v]⟩
      (φ_in := fun x v ↦ φ_in (x + posNode dx k) v) (fun _ _ ↦ rfl) n).2 a j
    have htr := (limitFull_translate (dt := dt) (dx := dx) (dv := dv) k
      (φ_in := φ_in) (ψ_in := fun x v ↦ φ_in (x + posNode dx k) v) (fun _ _ ↦ rfl) n).2 a j
    rw [show a + k = b by simp only [k]; ring] at htr; linarith
  rw [abs_le]
  exact ⟨by have h2 := hstep i₂ i₁; rw [abs_sub_comm] at h2; linarith, hstep i₁ i₂⟩

end RegularityPropagation

section VariationalLinkAndMinimizer

/-- Variational link (`lem:VariLink`, `eq:LinkMu`) for `limitSemiTV`. -/
theorem limitSemiTVMu_succ_eq_iInf {dt dv : ℝ} (hdt : 0 ≤ dt) {φ_in : ℝ → ℝ → ℝ}
    (h_lb : ∃ C : ℝ, ∀ x v : ℝ, C ≤ φ_in x v) (n : ℕ) (x : ℝ) :
    limitSemiTVMu dt dv φ_in (n + 1) x = ⨅ j : ℤ, limitSemiTVPhi dt dv φ_in (n + 1) j x := by
  symm; simp only [limitSemiTVPhi_succ, limitSemiTVStepPhi_apply, semiTVCapM_apply,
    limitSemiTVMu_succ, limitSemiTVStepMu_apply, semiTVMin_apply]
  exact iInf_min_add_dt hdt (limitSemiTVPhi_bddBelow_transport dt dv h_lb n x)

/-- Variational link for `limitFull`. -/
theorem limitFullMu_succ_eq_iInf {dt dx dv : ℝ} (hdt : 0 ≤ dt) {φ_in : ℝ → ℝ → ℝ}
    (h_lb : ∃ C : ℝ, ∀ x v : ℝ, C ≤ φ_in x v) (n : ℕ) (i : ℤ) :
    limitFullMu dt dx dv φ_in (n + 1) i = ⨅ j : ℤ, limitFullPhi dt dx dv φ_in (n + 1) i j := by
  symm; simp only [limitFullPhi_succ, limitFullStepPhi_apply, fullCapM_apply,
    limitFullMu_succ, limitFullStepMu_apply, fullMin_apply]
  exact iInf_min_add_dt hdt (limitFullPhi_bddBelow_interp dt dx dv h_lb n i)

private lemma limitSemiTVPhi_quad_lower {dt dv : ℝ} (hdt : 0 ≤ dt) {φ_in : ℝ → ℝ → ℝ}
    {C : ℝ} (hC : ∀ x v : ℝ, C + v ^ 2 / 2 ≤ φ_in x v) (n : ℕ) (j : ℤ) (x : ℝ) :
    C + (velNode dv j) ^ 2 / 2 ≤ limitSemiTVPhi dt dv φ_in n j x := by
  have hmono := (limitSemiTV_mono (dt := dt) (dv := dv)
    (φ_in := fun _ v ↦ v ^ 2 / 2 + C) (ψ_in := φ_in)
    ⟨C, fun _ v ↦ le_add_of_nonneg_left (by positivity)⟩
    (fun x' v ↦ by linarith [hC x' v]) n).2 j x
  have hadd := (limitSemiTV_add_const (dt := dt) (dv := dv) (K := C)
    ⟨0, fun _ v ↦ by positivity⟩ (φ_in := fun _ v ↦ v ^ 2 / 2) (fun _ _ ↦ rfl) n).2 j x
  linarith [limitSemiTV_eq_equilibrium (dt := dt) (dv := dv) hdt (fun _ _ ↦ rfl) n j x]

private lemma limitFullPhi_quad_lower {dt dx dv : ℝ} (hdt : 0 ≤ dt) {φ_in : ℝ → ℝ → ℝ}
    {C : ℝ} (hC : ∀ x v : ℝ, C + v ^ 2 / 2 ≤ φ_in x v) (n : ℕ) (i j : ℤ) :
    C + (velNode dv j) ^ 2 / 2 ≤ limitFullPhi dt dx dv φ_in n i j := by
  have hmono := (limitFull_mono (dt := dt) (dx := dx) (dv := dv)
    (φ_in := fun _ v ↦ v ^ 2 / 2 + C) (ψ_in := φ_in)
    ⟨C, fun _ v ↦ le_add_of_nonneg_left (by positivity)⟩
    (fun x' v ↦ by linarith [hC x' v]) n).2 i j
  have hadd := (limitFull_add_const (dt := dt) (dx := dx) (dv := dv) (K := C)
    ⟨0, fun _ v ↦ by positivity⟩ (φ_in := fun _ v ↦ v ^ 2 / 2) (fun _ _ ↦ rfl) n).2 i j
  linarith [limitFull_eq_equilibrium (dt := dt) (dx := dx) (dv := dv) hdt (fun _ _ ↦ rfl) n i j]

/-- Minimizer attainment for `limitSemiTVPhi` under a quadratic lower bound on `φ_in`. -/
theorem exists_ciInf_eq_limitSemiTVPhi {dt dv : ℝ} (hdt : 0 ≤ dt) (hdv : dv ≠ 0)
    {φ_in : ℝ → ℝ → ℝ} (h_quad : ∃ C : ℝ, ∀ x v : ℝ, C + v ^ 2 / 2 ≤ φ_in x v)
    (n : ℕ) (x : ℝ) :
    ∃ j₀ : ℤ, (⨅ j : ℤ, limitSemiTVPhi dt dv φ_in n j x) =
      limitSemiTVPhi dt dv φ_in n j₀ x := by
  obtain ⟨C, hC⟩ := h_quad
  exact exists_ciInf_eq_of_quadratic_lower_bound hdv
    (fun j ↦ limitSemiTVPhi_quad_lower hdt hC n j x)

/-- Minimizer attainment for `limitSemiTVMu` under a quadratic lower bound on `φ_in`. -/
theorem exists_limitSemiTVMu_eq {dt dv : ℝ} (hdt : 0 ≤ dt) (hdv : dv ≠ 0)
    {φ_in : ℝ → ℝ → ℝ} (h_quad : ∃ C : ℝ, ∀ x v : ℝ, C + v ^ 2 / 2 ≤ φ_in x v)
    (n : ℕ) (x : ℝ) :
    ∃ j₀ : ℤ, limitSemiTVMu dt dv φ_in (n + 1) x =
      limitSemiTVPhi dt dv φ_in n j₀ (x - dt * velNode dv j₀) := by
  obtain ⟨C, hC⟩ := h_quad
  simp only [limitSemiTVMu_succ, limitSemiTVStepMu_apply, semiTVMin_apply]
  exact exists_ciInf_eq_of_quadratic_lower_bound hdv
    (fun j ↦ limitSemiTVPhi_quad_lower hdt hC n j (x - dt * velNode dv j))

/-- Minimizer attainment for `limitFullPhi` under a quadratic lower bound on `φ_in`. -/
theorem exists_ciInf_eq_limitFullPhi {dt dx dv : ℝ} (hdt : 0 ≤ dt) (hdv : dv ≠ 0)
    {φ_in : ℝ → ℝ → ℝ} (h_quad : ∃ C : ℝ, ∀ x v : ℝ, C + v ^ 2 / 2 ≤ φ_in x v)
    (n : ℕ) (i : ℤ) :
    ∃ j₀ : ℤ, (⨅ j : ℤ, limitFullPhi dt dx dv φ_in n i j) = limitFullPhi dt dx dv φ_in n i j₀ := by
  obtain ⟨C, hC⟩ := h_quad
  exact exists_ciInf_eq_of_quadratic_lower_bound hdv (fun j ↦ limitFullPhi_quad_lower hdt hC n i j)

/-- Minimizer attainment for `limitFullMu` under a quadratic lower bound on `φ_in`. -/
theorem exists_limitFullMu_eq {dt dx dv : ℝ} (hdt : 0 ≤ dt) (hdv : dv ≠ 0)
    {φ_in : ℝ → ℝ → ℝ} (h_quad : ∃ C : ℝ, ∀ x v : ℝ, C + v ^ 2 / 2 ≤ φ_in x v)
    (n : ℕ) (i : ℤ) :
    ∃ j₀ : ℤ, limitFullMu dt dx dv φ_in (n + 1) i =
      transportInterp dt dx dv (limitFullPhi dt dx dv φ_in n) i j₀ := by
  obtain ⟨C, hC⟩ := h_quad
  simp only [limitFullMu_succ, limitFullStepMu_apply, fullMin_apply]
  refine exists_ciInf_eq_of_quadratic_lower_bound (C := C) hdv fun j ↦ ?_
  exact (le_min (limitFullPhi_quad_lower (dt := dt) (dx := dx) (dv := dv) hdt hC n
      (footIndex dt dx dv i j) j)
    (limitFullPhi_quad_lower (dt := dt) (dx := dx) (dv := dv) hdt hC n
      (footIndex dt dx dv i j - 1) j)).trans
    (min_le_transportInterp dt dx dv (limitFullPhi dt dx dv φ_in n) i j)

end VariationalLinkAndMinimizer

section MacroscopicDecay

/-- Non-positivity of `μ^{n+1}(x) - μ^n(x)` (`lem:DiscDTmuneg`, `eq:DiscDTmuneg`). -/
theorem limitSemiTVMu_antitone_step {dt dv : ℝ} {φ_in : ℝ → ℝ → ℝ}
    (h_lb : ∃ C : ℝ, ∀ x v : ℝ, C ≤ φ_in x v) (n : ℕ) (x : ℝ) :
    limitSemiTVMu dt dv φ_in (n + 1) x ≤ limitSemiTVMu dt dv φ_in n x := by
  cases n with
  | zero =>
    simp [limitSemiTVMu_succ, limitSemiTVStepMu_apply, semiTVMin_apply, limitSemiTVPhi_zero,
      semiTVInitPhi_apply, limitSemiTVMu_zero, semiTVInitMu_apply]
  | succ n =>
    simp only [limitSemiTVMu_succ, limitSemiTVStepMu_apply, semiTVMin_apply]
    have h0 := ciInf_le (limitSemiTVPhi_bddBelow_transport dt dv h_lb (n + 1) x) 0
    rw [show x - dt * velNode dv 0 = x by simp] at h0
    refine h0.trans ?_
    simp only [limitSemiTVPhi_succ, limitSemiTVStepPhi_apply, semiTVCapM_apply,
      velNode_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_add]
    exact (min_le_right _ _).trans_eq
      (by simp [limitSemiTVMu_succ, limitSemiTVStepMu_apply, semiTVMin_apply])

/-- Global antitone decay of `n ↦ limitSemiTVMu dt dv φ_in n x`. -/
theorem limitSemiTVMu_antitone {dt dv : ℝ} {φ_in : ℝ → ℝ → ℝ}
    (h_lb : ∃ C : ℝ, ∀ x v : ℝ, C ≤ φ_in x v) (x : ℝ) :
    Antitone (fun n : ℕ ↦ limitSemiTVMu dt dv φ_in n x) :=
  antitone_nat_of_succ_le fun n ↦ limitSemiTVMu_antitone_step h_lb n x

/-- For `n + 1 ≥ 1`, velocity index `j = 0` achieves `limitSemiTVMu dt dv φ_in (n + 1) x`. -/
theorem limitSemiTVPhi_zero_eq_mu {dt dv : ℝ} (hdt : 0 ≤ dt) {φ_in : ℝ → ℝ → ℝ}
    (h_lb : ∃ C : ℝ, ∀ x v : ℝ, C ≤ φ_in x v) (n : ℕ) (x : ℝ) :
    limitSemiTVPhi dt dv φ_in (n + 1) 0 x = limitSemiTVMu dt dv φ_in (n + 1) x := by
  refine le_antisymm ?_ ?_
  · simp only [limitSemiTVPhi_succ, limitSemiTVStepPhi_apply, semiTVCapM_apply,
      velNode_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_add]
    exact min_le_right _ _
  · rw [limitSemiTVMu_succ_eq_iInf hdt h_lb n x]
    exact ciInf_le (limitSemiTVPhi_bddBelow dt dv h_lb (n + 1) x) 0

/-- Strict separation at non-zero velocities when `0 < dt` and `dv ≠ 0`. -/
theorem limitSemiTVMu_lt_phi_of_ne_zero {dt dv : ℝ} (hdt : 0 < dt) (hdv : dv ≠ 0)
    {φ_in : ℝ → ℝ → ℝ} (h_lb : ∃ C : ℝ, ∀ x v : ℝ, C ≤ φ_in x v)
    {n : ℕ} {j : ℤ} (hj : j ≠ 0) (x : ℝ) :
    limitSemiTVMu dt dv φ_in (n + 1) x < limitSemiTVPhi dt dv φ_in (n + 1) j x := by
  simp only [limitSemiTVPhi_succ, limitSemiTVStepPhi_apply, semiTVCapM_apply]
  refine lt_min ?_ ?_
  · have hle : limitSemiTVMu dt dv φ_in (n + 1) x ≤
        limitSemiTVPhi dt dv φ_in n j (x - dt * velNode dv j) := by
      simp only [limitSemiTVMu_succ, limitSemiTVStepMu_apply, semiTVMin_apply]
      exact ciInf_le (limitSemiTVPhi_bddBelow_transport dt dv h_lb n x) j
    linarith
  · have hv0 : velNode dv j ≠ 0 := by
      simp only [velNode_apply, uniformGridNode_apply, mul_ne_zero_iff]
      exact ⟨Int.cast_ne_zero.mpr hj, hdv⟩
    have hv : 0 < (velNode dv j) ^ 2 / 2 := by positivity
    linarith

/-- Unique velocity minimizer `{0}` for `n + 1 ≥ 1` under `0 < dt` and `dv ≠ 0`. -/
theorem limitSemiTVPhi_eq_mu_iff_eq_zero {dt dv : ℝ} (hdt : 0 < dt) (hdv : dv ≠ 0)
    {φ_in : ℝ → ℝ → ℝ} (h_lb : ∃ C : ℝ, ∀ x v : ℝ, C ≤ φ_in x v)
    (n : ℕ) (j : ℤ) (x : ℝ) :
    limitSemiTVPhi dt dv φ_in (n + 1) j x = limitSemiTVMu dt dv φ_in (n + 1) x ↔ j = 0 := by
  refine ⟨fun heq ↦ ?_, fun hj ↦ hj ▸ limitSemiTVPhi_zero_eq_mu hdt.le h_lb n x⟩
  by_contra hne
  exact (limitSemiTVMu_lt_phi_of_ne_zero hdt hdv h_lb hne x).ne' heq

/-- Jump-branch identity at a strict decrease `μ^{n+2}(x) < μ^{n+1}(x)` under `dt ≤ dv ^ 2 / 2`. -/
theorem limitSemiTVPhi_strictDecrease_jump {dt dv M : ℝ} {L : NNReal} {φ_in : ℝ → ℝ → ℝ}
    (hdt : 0 ≤ dt) (hdv : dv ≠ 0) (hstab : dt ≤ dv ^ 2 / 2) (hφ : IsKineticInitData φ_in M L)
    {n : ℕ} {x : ℝ}
    (hdec : limitSemiTVMu dt dv φ_in (n + 2) x < limitSemiTVMu dt dv φ_in (n + 1) x) :
    ∃ j₀ : ℤ, j₀ ≠ 0 ∧
      limitSemiTVMu dt dv φ_in (n + 2) x =
        limitSemiTVPhi dt dv φ_in (n + 1) j₀ (x - dt * velNode dv j₀) ∧
      limitSemiTVPhi dt dv φ_in (n + 2) j₀ x = limitSemiTVMu dt dv φ_in (n + 2) x + dt := by
  obtain ⟨_, hφ_bdd, _⟩ := (isKineticInitData_iff ..).mp hφ
  have h_lb : ∃ C : ℝ, ∀ x' v : ℝ, C ≤ φ_in x' v :=
    ⟨-M, fun x' v ↦ by linarith [(abs_le.mp (hφ_bdd x' v)).1, sq_nonneg v]⟩
  have h_quad : ∃ C : ℝ, ∀ x' v : ℝ, C + v ^ 2 / 2 ≤ φ_in x' v :=
    ⟨-M, fun x' v ↦ by linarith [(abs_le.mp (hφ_bdd x' v)).1]⟩
  obtain ⟨j₀, hj₀_eq⟩ := exists_limitSemiTVMu_eq hdt hdv h_quad (n + 1) x
  have hj₀_ne : j₀ ≠ 0 := fun h0 ↦ by
    rw [h0, velNode_zero, mul_zero, sub_zero, limitSemiTVPhi_zero_eq_mu hdt h_lb n x] at hj₀_eq
    linarith
  refine ⟨j₀, hj₀_ne, hj₀_eq, ?_⟩
  have hj_sq : (1 : ℝ) ≤ (j₀ : ℝ) ^ 2 := by
    have hr : (1 : ℝ) ≤ |(j₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hj₀_ne
    nlinarith [sq_abs (j₀ : ℝ)]
  have hv_sq : dt ≤ (velNode dv j₀) ^ 2 / 2 := by
    rw [show (velNode dv j₀) ^ 2 / 2 = (j₀ : ℝ) ^ 2 * (dv ^ 2 / 2) by
      simp only [velNode_apply, uniformGridNode_apply]; ring]
    exact hstab.trans (le_mul_of_one_le_left (by positivity) hj_sq)
  rw [limitSemiTVPhi_succ, limitSemiTVStepPhi_apply, semiTVCapM_apply, ← hj₀_eq]
  exact min_eq_left (by linarith)

end MacroscopicDecay

section PDEReformulation

/-- Pointwise equivalence between `limitSemiTVStepPhi` and the PDE-form obstacle equation (`- 1`
sign) for `0 < dt`. -/
theorem limitSemiTVStepPhi_eq_iff_max_eq_zero {dt dv : ℝ} (hdt : 0 < dt)
    (φ : ℤ → ℝ → ℝ) (μNext : ℝ → ℝ) (φNext : ℤ → ℝ → ℝ) (j : ℤ) (x : ℝ) :
    φNext j x = limitSemiTVStepPhi dt dv φ μNext j x ↔
      max ((φNext j x - φ j (x - dt * velNode dv j)) / dt - 1)
        (φNext j x - (velNode dv j) ^ 2 / 2 - μNext x) = 0 := by
  simp only [limitSemiTVStepPhi_apply, semiTVCapM_apply]
  have hiff : ∀ a b y : ℝ, y = min (a + dt) b ↔ max ((y - a) / dt - 1) (y - b) = 0 := by
    intro a b y; constructor
    · intro hy; rcases le_total (a + dt) b with h | h
      · have hy' := hy.trans (min_eq_left h)
        rw [show (y - a) / dt - 1 = 0 by rw [hy']; field_simp [hdt.ne']; ring,
          max_eq_left (by linarith)]
      · have hy' := hy.trans (min_eq_right h)
        have h1 : (y - a) / dt - 1 ≤ 0 := by
          rw [show (y - a) / dt - 1 = (y - a - dt) / dt by field_simp [hdt.ne']]
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) hdt.le
        rw [sub_eq_zero.mpr hy', max_eq_right h1]
    · intro hmax
      have h1 : (y - a) / dt ≤ 1 := sub_nonpos.mp ((le_max_left _ _).trans_eq hmax)
      have hy1 : y ≤ a + dt := by linarith [(div_le_iff₀ hdt).mp h1]
      have hy2 : y ≤ b := sub_nonpos.mp ((le_max_right _ _).trans_eq hmax)
      rcases eq_or_lt_of_le (le_min hy1 hy2) with hmin | hlt
      · exact hmin
      · have hdiv_lt : (y - a) / dt < 1 :=
          (div_lt_iff₀ hdt).mpr (by linarith [hlt.trans_le (min_le_left (a + dt) b)])
        have hs2 : y - b < 0 := sub_neg.mpr (hlt.trans_le (min_le_right (a + dt) b))
        linarith [max_lt (sub_neg.mpr hdiv_lt) hs2]
  simpa [sub_sub] using
    hiff (φ j (x - dt * velNode dv j)) ((velNode dv j) ^ 2 / 2 + μNext x) (φNext j x)

/-- Repaired PDE-form identity (`- 1` sign) satisfied by `limitSemiTVPhi` and `limitSemiTVMu`. -/
theorem limitSemiTVPhi_pde_form {dt dv : ℝ} (hdt : 0 < dt) (φ_in : ℝ → ℝ → ℝ)
    (n : ℕ) (j : ℤ) (x : ℝ) :
    max ((limitSemiTVPhi dt dv φ_in (n + 1) j x -
            limitSemiTVPhi dt dv φ_in n j (x - dt * velNode dv j)) / dt - 1)
        (limitSemiTVPhi dt dv φ_in (n + 1) j x - (velNode dv j) ^ 2 / 2 -
          limitSemiTVMu dt dv φ_in (n + 1) x) = 0 :=
  (limitSemiTVStepPhi_eq_iff_max_eq_zero hdt _ _ _ j x).mp
    (limitSemiTVPhi_succ dt dv φ_in n j x)

/-- The equilibrium initial datum `φ_in x v = v ^ 2 / 2` satisfies `IsKineticInitData _ 1 0`. -/
theorem isKineticInitData_equilibrium : IsKineticInitData (fun _ v : ℝ ↦ v ^ 2 / 2) 1 0 := by
  rw [isKineticInitData_iff]
  refine ⟨zero_lt_one, fun x v ↦ by norm_num, fun v ↦ ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]; intro x₁ x₂; simp

/-- Counterexample refuting the printed `+ 1` sign in the unlabelled PDE-form lemma on
equilibrium data `φ_in x v = v ^ 2 / 2` (`dt = 1`, `dv = 1`, `n = 0`, `j = 0`, `x = 0`). -/
theorem limitSemiTVPhi_pde_plus_one_counterexample :
    let φ_in : ℝ → ℝ → ℝ := fun _ v ↦ v ^ 2 / 2
    IsKineticInitData φ_in 1 0 ∧
      max ((limitSemiTVPhi 1 1 φ_in 1 0 0 -
              limitSemiTVPhi 1 1 φ_in 0 0 (0 - 1 * velNode 1 0)) / 1 + 1)
          (limitSemiTVPhi 1 1 φ_in 1 0 0 - (velNode 1 0) ^ 2 / 2 -
            limitSemiTVMu 1 1 φ_in 1 0) = 1 ∧
      max ((limitSemiTVPhi 1 1 φ_in 1 0 0 -
              limitSemiTVPhi 1 1 φ_in 0 0 (0 - 1 * velNode 1 0)) / 1 + 1)
          (limitSemiTVPhi 1 1 φ_in 1 0 0 - (velNode 1 0) ^ 2 / 2 -
            limitSemiTVMu 1 1 φ_in 1 0) ≠ 0 := by
  let φ_in : ℝ → ℝ → ℝ := fun _ v ↦ v ^ 2 / 2
  have h1 : limitSemiTVPhi 1 1 φ_in 1 0 0 = 0 := by
    rw [limitSemiTV_eq_equilibrium zero_le_one (fun _ _ ↦ rfl) 1 0 0, velNode_zero]; norm_num
  have h0 : limitSemiTVPhi 1 1 φ_in 0 0 (0 - 1 * velNode 1 0) = 0 := by
    rw [limitSemiTV_eq_equilibrium zero_le_one (fun _ _ ↦ rfl) 0 0 _, velNode_zero]; norm_num
  have hm : limitSemiTVMu 1 1 φ_in 1 0 = 0 :=
    limitSemiTVMu_eq_equilibrium zero_le_one (fun _ _ ↦ rfl) 1 0
  have heq : max ((limitSemiTVPhi 1 1 φ_in 1 0 0 -
          limitSemiTVPhi 1 1 φ_in 0 0 (0 - 1 * velNode 1 0)) / 1 + 1)
      (limitSemiTVPhi 1 1 φ_in 1 0 0 - (velNode 1 0) ^ 2 / 2 -
        limitSemiTVMu 1 1 φ_in 1 0) = 1 := by
    rw [h1, h0, hm, velNode_zero]; norm_num
  exact ⟨isKineticInitData_equilibrium, heq, by rw [heq]; exact one_ne_zero⟩

end PDEReformulation

end Papers.arxiv_2509_10323
