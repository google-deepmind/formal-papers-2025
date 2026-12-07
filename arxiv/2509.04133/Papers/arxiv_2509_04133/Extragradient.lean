module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Medyakov, Gleb Molodtsov, Grigoriy
   Evseev, Egor Petrov, Aleksandr Beznosikov, "Shuffling Heuristic in Variational Inequalities:
   Establishing New Convergence Guarantees", arXiv:2509.04133, https://arxiv.org/abs/2509.04133.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Papers.arxiv_2509_04133.Setup

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Shuffling Extragradient Algorithms and Convergence Guarantees

Random Reshuffling (`rrExtragradPMF`), Shuffle Once (`soExtragradPMF`), and deterministic cyclic
(`cyclicExtragradDet`) proximal Extragradient algorithms for finite-sum composite variational
inequalities, mid-epoch bias of without-replacement sampling, non-asymptotic convergence bounds,
Stich stepsize complexity, and Tikhonov-regularized monotone reductions in Lean with standard
axioms.

## Main declarations

* `egHalfStep`, `egStep`, `egEpochIter`, `egHalfEpochIter`, `egEpoch`: proximal Extragradient
  midpoint, full step, intra-epoch traces, and epoch map along `Equiv.Perm (Fin n)`.
* `rrExtragradDet`, `soExtragradDet`, `cyclicExtragradDet`, `rrSamplePMF`, `rrExtragradPMF`,
  `soExtragradPMF`, `rrExtragradExpect`, `soExtragradExpect`: multi-epoch trajectories, `PMF`s on
  `H`, and expectations bridged to `tsum` and Bochner integrals.
* `shuffling_unbiased_epoch_start`, `biasExampleOp`, `shuffling_biased_midpoint`: epoch-start
  unbiasedness vs explicit `n = 2` mid-epoch bias witness under all admissible stepsizes.
* `egStep_norm_sub_sq_le`, `egHalfEpochIter_drift_sq_le`, `egEpoch_norm_sub_sq_le`,
  `rrExtragradDet_norm_sq_le`, `soExtragradDet_norm_sq_le`, `cyclicExtragradDet_norm_sq_le`,
  `rrExtragrad_convergence`, `soExtragrad_convergence`: descent, drift, contraction, and
  multi-epoch convergence for all `n ≥ 1`.
* `stichExtragradStepsize`, `rrExtragrad_stich_rate`, `soExtragrad_stich_rate`,
  `rrExtragrad_stich_complexity`, `soExtragrad_stich_complexity`,
  `isBoundedAtSol_tikhonovOp`, `tikhonov_rrExtragrad_convergence`,
  `tikhonov_soExtragrad_convergence`, `tikhonov_extragrad_complexity`: Stich complexity and
  Tikhonov-regularized monotone reduction.

## Source correspondence

Read against `brainlab.tex` (`arXiv:2509.04133`):
* Section 1 (`brainlab.tex:102`) and Algorithms 1–2 (`brainlab.tex:203–240`):
  `egHalfStep`, `egStep`, `egEpochIter`, `egEpoch`, `rrExtragradPMF`, `soExtragradPMF`,
  `cyclicExtragradDet`.
* Section 3.1 (`brainlab.tex:242–248`): `shuffling_unbiased_epoch_start`, `biasExampleOp`,
  `shuffling_biased_midpoint`.
* Theorem 1 and Appendix C (`brainlab.tex:250–256, 512–690`, Eqs. (8)–(13)):
  `egStep_norm_sub_sq_le` through `soExtragrad_convergence`.
* Corollary 1 (`brainlab.tex:258–263, 691–698`) and Remark 1 (`brainlab.tex:265–267`):
  `stichExtragradStepsize` through `tikhonov_extragrad_complexity`.

## Formalization Notes

* In Corollary 1 (`brainlab.tex:258–263`), the Stich stepsize schedule
  `stichExtragradStepsize` divides by $\sigma_*^2$ and $T = S n$, so `rrExtragrad_stich_rate` and
  `soExtragrad_stich_rate` include explicit positivity guards `0 < σStar` and `0 < S`, and
  `rrExtragrad_stich_complexity` and `soExtragrad_stich_complexity` include `0 < σStar` (while
  deriving `0 < S` directly from the iteration budget). For $\sigma_* = 0$ (or $S = 0$), the
  underlying convergence bounds `rrExtragrad_convergence` and `soExtragrad_convergence` hold
  without positivity guards on $\sigma_*$ or $S$.
* In Appendix C (`brainlab.tex:668`), the final coefficient check assumes $n > 3$; our proof
  handles every $n \ge 1$ directly (`egEpoch_norm_sub_sq_le`).
-/

public section
noncomputable section
open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2509_04133

/-! ### Deterministic Extragradient steps, intra-epoch traces, and multi-epoch trajectories -/
section DeterministicPrimitives
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Extragradient midpoint update $\mathrm{prox}_{\gamma g}(z - \gamma G(z))$. -/
@[expose] def egHalfStep (G : H → H) (g : H → EReal) (γ : ℝ) (z : H) : H :=
  proxStep g γ (z - γ • G z)
/-- Defining formula for `egHalfStep`. -/
theorem egHalfStep_def (G : H → H) (g : H → EReal) (γ : ℝ) (z : H) :
    egHalfStep G g γ z = proxStep g γ (z - γ • G z) := rfl
/-- For the zero regularizer, `egHalfStep` reduces to `z - γ • G z`. -/
@[simp, grind =] theorem egHalfStep_zero_reg (G : H → H) (γ : ℝ) (z : H) :
    egHalfStep G 0 γ z = z - γ • G z := by simp [egHalfStep_def]
/-- Full proximal Extragradient step $\mathrm{prox}_{\gamma g}(z - \gamma G(z_{1/2}))$. -/
@[expose] def egStep (G : H → H) (g : H → EReal) (γ : ℝ) (z : H) : H :=
  proxStep g γ (z - γ • G (egHalfStep G g γ z))
/-- Defining formula for `egStep`. -/
theorem egStep_def (G : H → H) (g : H → EReal) (γ : ℝ) (z : H) :
    egStep G g γ z = proxStep g γ (z - γ • G (egHalfStep G g γ z)) := rfl
/-- For the zero regularizer, `egStep` reduces to `z - γ • G (z - γ • G z)`. -/
@[simp, grind =] theorem egStep_zero_reg (G : H → H) (γ : ℝ) (z : H) :
    egStep G 0 γ z = z - γ • G (z - γ • G z) := by simp [egStep_def]

section EpochTrace
variable {n : ℕ} (F : Fin n → H → H) (g : H → EReal) (γ : ℝ) (π : Equiv.Perm (Fin n)) (z₀ : H)
/-- Intra-epoch Extragradient iterate trace along `π : Equiv.Perm (Fin n)` starting at `z₀`. -/
@[expose] def egEpochIter : ℕ → H
  | 0 => z₀
  | t + 1 => if ht : t < n then egStep (F (π ⟨t, ht⟩)) g γ (egEpochIter t) else egEpochIter t
/-- Initial point of `egEpochIter` is `z₀`. -/
@[simp, grind =] theorem egEpochIter_zero : egEpochIter F g γ π z₀ 0 = z₀ := rfl
/-- Step recurrence of `egEpochIter` within the epoch `t < n`. -/
theorem egEpochIter_succ_of_lt {t : ℕ} (ht : t < n) :
    egEpochIter F g γ π z₀ (t + 1) = egStep (F (π ⟨t, ht⟩)) g γ (egEpochIter F g γ π z₀ t) := by
  simp [egEpochIter, ht]
/-- Stationarity of `egEpochIter` past the end of the epoch `n ≤ t`. -/
theorem egEpochIter_succ_of_ge {t : ℕ} (ht : n ≤ t) :
    egEpochIter F g γ π z₀ (t + 1) = egEpochIter F g γ π z₀ t := by
  simp [egEpochIter, Nat.not_lt.2 ht]
/-- Step recurrence of `egEpochIter` indexed by `t : Fin n`. -/
@[simp] theorem egEpochIter_fin_succ (t : Fin n) :
    egEpochIter F g γ π z₀ (t.val + 1) = egStep (F (π t)) g γ (egEpochIter F g γ π z₀ t.val) :=
  egEpochIter_succ_of_lt F g γ π z₀ t.isLt
/-- Extragradient midpoint $z_s^{t+1/2}$ at step `t : Fin n` of an epoch starting at `z₀`. -/
@[expose] def egHalfEpochIter (t : Fin n) : H :=
  egHalfStep (F (π t)) g γ (egEpochIter F g γ π z₀ t.val)
/-- Defining formula for `egHalfEpochIter`. -/
theorem egHalfEpochIter_def (t : Fin n) :
    egHalfEpochIter F g γ π z₀ t = egHalfStep (F (π t)) g γ (egEpochIter F g γ π z₀ t.val) := rfl
/-- Full single-epoch Extragradient map executing all `n` steps ordered by `π` from `z₀`. -/
@[expose] def egEpoch : H := egEpochIter F g γ π z₀ n
/-- Defining formula for `egEpoch`. -/
theorem egEpoch_def : egEpoch F g γ π z₀ = egEpochIter F g γ π z₀ n := rfl
end EpochTrace

/-- On an empty component family (`n = 0`), `egEpoch` is the identity. -/
@[simp, grind =] theorem egEpoch_zero_components (F : Fin 0 → H → H) (g : H → EReal) (γ : ℝ)
    (π : Equiv.Perm (Fin 0)) (z₀ : H) : egEpoch F g γ π z₀ = z₀ := rfl
/-- On a single-component family (`n = 1`), `egEpoch` performs one `egStep` on `F 0`. -/
theorem egEpoch_one (F : Fin 1 → H → H) (g : H → EReal) (γ : ℝ)
    (π : Equiv.Perm (Fin 1)) (z₀ : H) : egEpoch F g γ π z₀ = egStep (F 0) g γ z₀ := by
  rw [egEpoch_def, egEpochIter_succ_of_lt F g γ π z₀ zero_lt_one, egEpochIter_zero,
    Subsingleton.elim (π ⟨0, zero_lt_one⟩) 0]

section MultiEpochDet
variable {n : ℕ} (F : Fin n → H → H) (g : H → EReal) (γ : ℝ) (z₀ : H)
/-- Deterministic multi-epoch Random Reshuffling trajectory along `πs : Fin S → Equiv.Perm (Fin n)`.
-/
@[expose] def rrExtragradDet : (S : ℕ) → (Fin S → Equiv.Perm (Fin n)) → H
  | 0, _ => z₀
  | S + 1, πs => egEpoch F g γ (πs (Fin.last S)) (rrExtragradDet S (Fin.init πs))
/-- Zero-epoch `rrExtragradDet` output is `z₀`. -/
@[simp, grind =] theorem rrExtragradDet_zero (πs : Fin 0 → Equiv.Perm (Fin n)) :
    rrExtragradDet F g γ z₀ 0 πs = z₀ := rfl
/-- Epoch-step recurrence for `rrExtragradDet`. -/
@[simp, grind =] theorem rrExtragradDet_succ (S : ℕ) (πs : Fin (S + 1) → Equiv.Perm (Fin n)) :
    rrExtragradDet F g γ z₀ (S + 1) πs =
      egEpoch F g γ (πs (Fin.last S)) (rrExtragradDet F g γ z₀ S (Fin.init πs)) := rfl
/-- Deterministic Shuffle Once trajectory executing `S` epochs under a single fixed permutation `π`.
-/
@[expose] def soExtragradDet (π : Equiv.Perm (Fin n)) : ℕ → H
  | 0 => z₀
  | S + 1 => egEpoch F g γ π (soExtragradDet π S)
/-- Zero-epoch `soExtragradDet` output is `z₀`. -/
@[simp, grind =] theorem soExtragradDet_zero (π : Equiv.Perm (Fin n)) :
    soExtragradDet F g γ z₀ π 0 = z₀ := rfl
/-- Epoch-step recurrence for `soExtragradDet`. -/
@[simp, grind =] theorem soExtragradDet_succ (π : Equiv.Perm (Fin n)) (S : ℕ) :
    soExtragradDet F g γ z₀ π (S + 1) = egEpoch F g γ π (soExtragradDet F g γ z₀ π S) := rfl
/-- `soExtragradDet` coincides with iterating `egEpoch F g γ π` `S` times on `z₀`. -/
theorem soExtragradDet_eq_iterate (π : Equiv.Perm (Fin n)) (S : ℕ) :
    soExtragradDet F g γ z₀ π S = (egEpoch F g γ π)^[S] z₀ := by
  induction S with
  | zero => rfl
  | succ S ih => rw [soExtragradDet_succ, ih, Function.iterate_succ_apply']
/-- `soExtragradDet` is `rrExtragradDet` specialized to the constant schedule `fun _ ↦ π`. -/
theorem soExtragradDet_eq_rrExtragradDet (π : Equiv.Perm (Fin n)) (S : ℕ) :
    soExtragradDet F g γ z₀ π S = rrExtragradDet F g γ z₀ S (fun _ ↦ π) := by
  induction S with
  | zero => rfl
  | succ S ih => exact congrArg (egEpoch F g γ π) ih
/-- Deterministic cyclic Extragradient trajectory using `Equiv.refl (Fin n)` across `S` epochs. -/
@[expose] def cyclicExtragradDet (S : ℕ) : H :=
  soExtragradDet F g γ z₀ (Equiv.refl (Fin n)) S
/-- Defining formula for `cyclicExtragradDet`. -/
theorem cyclicExtragradDet_def (S : ℕ) :
    cyclicExtragradDet F g γ z₀ S = soExtragradDet F g γ z₀ (Equiv.refl (Fin n)) S := rfl
/-- Zero-epoch `cyclicExtragradDet` output is `z₀`. -/
@[simp, grind =] theorem cyclicExtragradDet_zero : cyclicExtragradDet F g γ z₀ 0 = z₀ := rfl
/-- Epoch-step recurrence for `cyclicExtragradDet`. -/
@[simp, grind =] theorem cyclicExtragradDet_succ (S : ℕ) :
    cyclicExtragradDet F g γ z₀ (S + 1) =
      egEpoch F g γ (Equiv.refl (Fin n)) (cyclicExtragradDet F g γ z₀ S) := rfl
end MultiEpochDet

/-- Total number of component operator evaluations across `S` epochs of length `n` (`2` per step).
-/
@[expose] def egOracleCalls (S n : ℕ) : ℕ := 2 * (S * n)
/-- Defining formula for `egOracleCalls`. -/
theorem egOracleCalls_def (S n : ℕ) : egOracleCalls S n = 2 * (S * n) := rfl
/-- Zero epochs require zero component operator evaluations. -/
@[simp, grind =] theorem egOracleCalls_zero_left (n : ℕ) : egOracleCalls 0 n = 0 := by
  simp [egOracleCalls_def]
end DeterministicPrimitives

/-! ### Shuffling probability mass functions and finite-support expectations -/

section ShufflingPMF
/-- Joint `PMF` of `S` independent uniformly random permutations in `Equiv.Perm (Fin n)`. -/
@[expose] def rrSamplePMF (n : ℕ) : (S : ℕ) → PMF (Fin S → Equiv.Perm (Fin n))
  | 0 => PMF.pure Fin.elim0
  | S + 1 => (rrSamplePMF n S).bind fun πs ↦ (uniformPermPMF n).map fun π ↦ Fin.snoc πs π
/-- Zero-epoch sample distribution is `PMF.pure Fin.elim0`. -/
@[simp, grind =] theorem rrSamplePMF_zero (n : ℕ) : rrSamplePMF n 0 = PMF.pure Fin.elim0 := rfl
/-- Epoch-step bind recurrence for `rrSamplePMF`. -/
theorem rrSamplePMF_succ (n S : ℕ) : rrSamplePMF n (S + 1) =
    (rrSamplePMF n S).bind fun πs ↦ (uniformPermPMF n).map fun π ↦ Fin.snoc πs π := rfl
/-- `rrSamplePMF n S` assigns uniform mass `(Fintype.card (Fin S → Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹`.
-/
@[simp, grind =] theorem rrSamplePMF_apply (n S : ℕ) (πs : Fin S → Equiv.Perm (Fin n)) :
    rrSamplePMF n S πs = (Fintype.card (Fin S → Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹ := by
  classical
  induction S with
  | zero => simp [rrSamplePMF_zero, Subsingleton.elim πs Fin.elim0]
  | succ S ih =>
      rw [rrSamplePMF_succ, PMF.bind_apply, tsum_fintype]
      have hsnoc : ∀ (πs' : Fin S → Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin n)),
          πs = Fin.snoc πs' π ↔ πs' = Fin.init πs ∧ π = πs (Fin.last S) := fun πs' π ↦
        ⟨fun h ↦ by rw [h, Fin.init_snoc, Fin.snoc_last]; exact ⟨rfl, rfl⟩,
          fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂, Fin.snoc_init_self]⟩
      have hmap : ∀ πs' : Fin S → Equiv.Perm (Fin n),
          ((uniformPermPMF n).map (fun π ↦ Fin.snoc πs' π)) πs =
            if πs' = Fin.init πs then (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹ else 0 := by
        intro πs'; rw [PMF.map_apply, tsum_fintype]; simp only [uniformPermPMF_apply, hsnoc]
        split_ifs with h₁ <;> simp [h₁]
      simp only [hmap, ih, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [show Fintype.card (Fin (S + 1) → Equiv.Perm (Fin n)) =
          Fintype.card (Fin S → Equiv.Perm (Fin n)) * Fintype.card (Equiv.Perm (Fin n)) by
        rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_succ],
        Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
          (Or.inl (ENNReal.natCast_ne_top _))]

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {n : ℕ} (F : Fin n → H → H) (g : H → EReal) (γ : ℝ) (z₀ : H)
/-- Random Reshuffling Extragradient distribution on `H` after `S` epochs from `z₀`. -/
@[expose] def rrExtragradPMF : ℕ → PMF H
  | 0 => PMF.pure z₀
  | S + 1 => (rrExtragradPMF S).bind fun z ↦ (uniformPermPMF n).map fun π ↦ egEpoch F g γ π z
/-- Zero-epoch `rrExtragradPMF` is `PMF.pure z₀`. -/
@[simp, grind =] theorem rrExtragradPMF_zero : rrExtragradPMF F g γ z₀ 0 = PMF.pure z₀ := rfl
/-- One-epoch transition recurrence for `rrExtragradPMF`. -/
theorem rrExtragradPMF_succ (S : ℕ) : rrExtragradPMF F g γ z₀ (S + 1) =
    (rrExtragradPMF F g γ z₀ S).bind fun z ↦ (uniformPermPMF n).map fun π ↦ egEpoch F g γ π z := rfl
/-- `rrExtragradPMF` is the pushforward of `rrSamplePMF n S` under `rrExtragradDet`. -/
theorem rrExtragradPMF_eq_map_rrSamplePMF (S : ℕ) :
    rrExtragradPMF F g γ z₀ S = (rrSamplePMF n S).map (rrExtragradDet F g γ z₀ S) := by
  induction S with
  | zero => rw [rrExtragradPMF_zero, rrSamplePMF_zero, ← PMF.bind_pure_comp, PMF.pure_bind]; rfl
  | succ S ih =>
      rw [rrExtragradPMF_succ, ih, rrSamplePMF_succ, PMF.bind_map, PMF.map_bind]
      refine congrArg ((rrSamplePMF n S).bind ·) (funext fun πs ↦ ?_)
      rw [PMF.map_comp]
      exact congrArg ((uniformPermPMF n).map ·) (funext fun π ↦ by simp [rrExtragradDet_succ])
/-- The support of `rrExtragradPMF F g γ z₀ S` in `H` is always finite. -/
theorem rrExtragradPMF_support_finite (S : ℕ) : (rrExtragradPMF F g γ z₀ S).support.Finite := by
  rw [rrExtragradPMF_eq_map_rrSamplePMF, PMF.support_map]; exact (Set.toFinite _).image _

/-- Shuffle Once Extragradient distribution on `H` after `S` epochs from `z₀`. -/
@[expose] def soExtragradPMF (S : ℕ) : PMF H :=
  (uniformPermPMF n).map fun π ↦ soExtragradDet F g γ z₀ π S
/-- Defining formula for `soExtragradPMF`. -/
theorem soExtragradPMF_def (S : ℕ) :
    soExtragradPMF F g γ z₀ S = (uniformPermPMF n).map fun π ↦ soExtragradDet F g γ z₀ π S := rfl
/-- Zero-epoch `soExtragradPMF` is `PMF.pure z₀`. -/
@[simp, grind =] theorem soExtragradPMF_zero : soExtragradPMF F g γ z₀ 0 = PMF.pure z₀ := by
  ext z; rw [soExtragradPMF_def, PMF.map_apply, PMF.pure_apply]
  by_cases hz : z = z₀
  · subst hz; simp only [soExtragradDet_zero, ↓reduceIte]; exact (uniformPermPMF n).tsum_coe
  · simp [hz]
/-- The support of `soExtragradPMF F g γ z₀ S` in `H` is always finite. -/
theorem soExtragradPMF_support_finite (S : ℕ) : (soExtragradPMF F g γ z₀ S).support.Finite := by
  rw [soExtragradPMF_def, PMF.support_map]; exact (Set.toFinite _).image _

/-- Expected value of `φ : H → ℝ` on the Random Reshuffling Extragradient output after `S` epochs.
-/
@[expose] def rrExtragradExpect (S : ℕ) (φ : H → ℝ) : ℝ :=
  pmfExpect (rrSamplePMF n S) (fun πs ↦ φ (rrExtragradDet F g γ z₀ S πs))
/-- Defining formula for `rrExtragradExpect`. -/
theorem rrExtragradExpect_def (S : ℕ) (φ : H → ℝ) : rrExtragradExpect F g γ z₀ S φ =
    pmfExpect (rrSamplePMF n S) (fun πs ↦ φ (rrExtragradDet F g γ z₀ S πs)) := rfl
/-- At epoch `0`, `rrExtragradExpect` evaluates `φ` at `z₀`. -/
@[simp, grind =] theorem rrExtragradExpect_zero (φ : H → ℝ) :
    rrExtragradExpect F g γ z₀ 0 φ = φ z₀ := by simp [rrExtragradExpect_def]
/-- Tower-property epoch recurrence for `rrExtragradExpect`. -/
theorem rrExtragradExpect_succ (S : ℕ) (φ : H → ℝ) :
    rrExtragradExpect F g γ z₀ (S + 1) φ = rrExtragradExpect F g γ z₀ S
      (fun z ↦ pmfExpect (uniformPermPMF n) (fun π ↦ φ (egEpoch F g γ π z))) := by
  rw [rrExtragradExpect_def, rrSamplePMF_succ, pmfExpect_bind]
  refine congrArg (pmfExpect (rrSamplePMF n S)) (funext fun πs ↦ ?_)
  rw [pmfExpect_map]; simp [Function.comp_def, rrExtragradDet_succ]
/-- `rrExtragradExpect` equals the countable `PMF` expectation sum of `rrExtragradPMF`. -/
theorem rrExtragradExpect_eq_tsum (S : ℕ) (φ : H → ℝ) :
    rrExtragradExpect F g γ z₀ S φ = ∑' z : H, (rrExtragradPMF F g γ z₀ S z).toReal * φ z := by
  rw [rrExtragradExpect_def, rrExtragradPMF_eq_map_rrSamplePMF]
  exact pmfExpect_eq_tsum_map (rrSamplePMF n S) (rrExtragradDet F g γ z₀ S) φ
/-- `rrExtragradExpect` equals the Bochner integral over `(rrSamplePMF n S).toMeasure`. -/
theorem rrExtragradExpect_eq_integral (S : ℕ) [MeasurableSpace (Fin S → Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Fin S → Equiv.Perm (Fin n))] (φ : H → ℝ) :
    rrExtragradExpect F g γ z₀ S φ =
      ∫ πs, φ (rrExtragradDet F g γ z₀ S πs) ∂(rrSamplePMF n S).toMeasure :=
  pmfExpect_eq_integral (rrSamplePMF n S) _

/-- Expected value of `φ : H → ℝ` on the Shuffle Once Extragradient output after `S` epochs. -/
@[expose] def soExtragradExpect (S : ℕ) (φ : H → ℝ) : ℝ :=
  pmfExpect (uniformPermPMF n) (fun π ↦ φ (soExtragradDet F g γ z₀ π S))
/-- Defining formula for `soExtragradExpect`. -/
theorem soExtragradExpect_def (S : ℕ) (φ : H → ℝ) : soExtragradExpect F g γ z₀ S φ =
    pmfExpect (uniformPermPMF n) (fun π ↦ φ (soExtragradDet F g γ z₀ π S)) := rfl
/-- At epoch `0`, `soExtragradExpect` evaluates `φ` at `z₀`. -/
@[simp, grind =] theorem soExtragradExpect_zero (φ : H → ℝ) :
    soExtragradExpect F g γ z₀ 0 φ = φ z₀ := by simp [soExtragradExpect_def]
/-- `soExtragradExpect` equals the countable `PMF` expectation sum of `soExtragradPMF`. -/
theorem soExtragradExpect_eq_tsum (S : ℕ) (φ : H → ℝ) :
    soExtragradExpect F g γ z₀ S φ = ∑' z : H, (soExtragradPMF F g γ z₀ S z).toReal * φ z := by
  rw [soExtragradExpect_def, soExtragradPMF_def]
  exact pmfExpect_eq_tsum_map (uniformPermPMF n) (fun π ↦ soExtragradDet F g γ z₀ π S) φ
/-- `soExtragradExpect` equals the Bochner integral over `(uniformPermPMF n).toMeasure`. -/
theorem soExtragradExpect_eq_integral (S : ℕ) [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] (φ : H → ℝ) :
    soExtragradExpect F g γ z₀ S φ =
      ∫ π, φ (soExtragradDet F g γ z₀ π S) ∂(uniformPermPMF n).toMeasure :=
  pmfExpect_eq_integral (uniformPermPMF n) _
end ShufflingPMF

/-! ### Epoch-start unbiasedness versus mid-epoch bias of shuffling operators -/

section ShufflingBias
/-- At `t = 0`, the shuffled operator evaluation is an unbiased estimator of `finiteSumOp F z₀`. -/
theorem shuffling_unbiased_epoch_start {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {n : ℕ} (hn : 0 < n) (F : Fin n → H → H) (g : H → EReal) (γ : ℝ) (z₀ : H) :
    pmfVecExpect (uniformPermPMF n)
      (fun π ↦ F (π ⟨0, hn⟩) (egEpochIter F g γ π z₀ 0)) = finiteSumOp F z₀ := by simp
/-- Two-component strongly monotone, Lipschitz scalar operator family `0 ↦ (z + 1)`,
`1 ↦ (2 * z - 1)` whose empirical average `(3 / 2) * z` vanishes uniquely at `zStar = 0`. -/
@[expose] def biasExampleOp : Fin 2 → ℝ → ℝ
  | ⟨0, _⟩ => fun z ↦ z + 1
  | ⟨1, _⟩ => fun z ↦ 2 * z - 1
/-- Evaluation of `biasExampleOp` on index `0`. -/
@[simp, grind =] theorem biasExampleOp_zero (z : ℝ) : biasExampleOp 0 z = z + 1 := rfl
/-- Evaluation of `biasExampleOp` on index `1`. -/
@[simp, grind =] theorem biasExampleOp_one (z : ℝ) : biasExampleOp 1 z = 2 * z - 1 := rfl
/-- `biasExampleOp` is componentwise `2`-Lipschitz, `1`-strongly monotone, and `1`-bounded at `0`.
-/
theorem biasExampleOp_assumptions :
    IsComponentLipschitz biasExampleOp 2 ∧ IsComponentStronglyMonotone biasExampleOp 1 ∧
      IsCompositeVISol (finiteSumOp biasExampleOp) 0 0 ∧ IsBoundedAtSol biasExampleOp 0 1 := by
  refine ⟨fun i z₁ z₂ ↦ ?_, fun i z₁ z₂ ↦ ?_, ⟨by simp, by simp, fun z _ _ ↦ ?_⟩,
    isBoundedAtSol_of_mean_norm_sq_le ?_⟩
  · fin_cases i
    · simp only [Fin.zero_eta, biasExampleOp_zero, add_sub_add_right_eq_sub, Real.norm_eq_abs]
      linarith [abs_nonneg (z₁ - z₂)]
    · simp only [Fin.mk_one, biasExampleOp_one, sub_sub_sub_cancel_right, Real.norm_eq_abs]
      rw [show 2 * z₁ - 2 * z₂ = 2 * (z₁ - z₂) by ring, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  · fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, biasExampleOp_zero, biasExampleOp_one,
        add_sub_add_right_eq_sub, sub_sub_sub_cancel_right, RCLike.inner_apply, conj_trivial,
        Real.norm_eq_abs, sq_abs] <;> nlinarith [sq_nonneg (z₁ - z₂)]
  · simp [Fin.sum_univ_two]
  · norm_num [Fin.sum_univ_two, biasExampleOp_zero, biasExampleOp_one]
/-- Without-replacement shuffling lacks mid-epoch unbiasedness for `biasExampleOp` and every
stepsize `0 < γ < 2 / 3` (including every admissible stepsize) at step `t = 1` from `z₀ = 0`. -/
theorem shuffling_biased_midpoint {γ : ℝ} (hγ_pos : 0 < γ) (hγ_lt : γ < 2 / 3) :
    pmfVecExpect (uniformPermPMF 2)
        (fun π ↦ biasExampleOp (π 1) (egEpochIter biasExampleOp 0 γ π 0 1)) ≠
      pmfVecExpect (uniformPermPMF 2)
        (fun π ↦ finiteSumOp biasExampleOp (egEpochIter biasExampleOp 0 γ π 0 1)) := by
  have hcard : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by
    rw [Fintype.card_perm, Fintype.card_fin]; rfl
  have hne_perm : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} :=
    (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_univ, hcard, Finset.card_pair hne_perm])).symm
  have hiter_id : egEpochIter biasExampleOp 0 γ 1 0 1 = γ ^ 2 - γ := by
    rw [egEpochIter_succ_of_lt _ _ _ _ _ (by decide : 0 < 2), egEpochIter_zero]
    change egStep (biasExampleOp ((1 : Equiv.Perm (Fin 2)) 0)) 0 γ 0 = γ ^ 2 - γ
    simp only [Equiv.Perm.one_apply, egStep_zero_reg, biasExampleOp_zero, smul_eq_mul]; ring
  have hiter_swap : egEpochIter biasExampleOp 0 γ (Equiv.swap 0 1) 0 1 = γ - 2 * γ ^ 2 := by
    rw [egEpochIter_succ_of_lt _ _ _ _ _ (by decide : 0 < 2), egEpochIter_zero]
    change egStep (biasExampleOp (Equiv.swap (0 : Fin 2) 1 0)) 0 γ 0 = γ - 2 * γ ^ 2
    simp only [Equiv.swap_apply_left, egStep_zero_reg, biasExampleOp_one, smul_eq_mul]; ring
  have hf_full : ∀ z : ℝ, finiteSumOp biasExampleOp z = (3 / 2 : ℝ) * z := fun z ↦ by
    simp only [finiteSumOp_def, Fin.sum_univ_two, biasExampleOp_zero, biasExampleOp_one,
      Nat.cast_ofNat, smul_eq_mul]; ring
  rw [pmfVecExpect_def, pmfVecExpect_def, huniv, Finset.sum_pair hne_perm, Finset.sum_pair hne_perm]
  simp only [toReal_uniformPermPMF_apply, hcard, Nat.cast_ofNat, smul_eq_mul, hiter_id, hiter_swap,
    Equiv.Perm.one_apply, Equiv.swap_apply_right, biasExampleOp_one, biasExampleOp_zero, hf_full]
  intro heq; nlinarith
end ShufflingBias

/-! ### Convergence analysis of shuffling Extragradient for all `n ≥ 1` -/
section ConvergenceProof
private lemma bernoulli_sub_pow {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * x ≤ (1 - x) ^ k ∧ (1 - x) ^ k ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
      have h1x : 0 ≤ 1 - x := sub_nonneg.2 hx₁
      refine ⟨?_, pow_le_one₀ h1x (by linarith)⟩
      exact (show 1 - ((k + 1 : ℕ) : ℝ) * x ≤ (1 - (k : ℝ) * x) * (1 - x) by
        push_cast; nlinarith [sq_nonneg x, Nat.cast_nonneg (α := ℝ) k]).trans
        ((mul_le_mul_of_nonneg_right ih.1 h1x).trans_eq (pow_succ _ _).symm)

private lemma one_sub_pow_ge_mul_pow {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (n : ℕ) :
    (n : ℝ) * x * (1 - x) ^ n ≤ 1 - (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hpow_le : (1 - x) ^ (n + 1) ≤ (1 - x) ^ n :=
        pow_succ (1 - x) n ▸ mul_le_of_le_one_right (pow_nonneg (sub_nonneg.2 hx₁) n) (by linarith)
      push_cast
      have hmul : ((n : ℝ) + 1) * x * (1 - x) ^ (n + 1) ≤ ((n : ℝ) + 1) * x * (1 - x) ^ n := by
        gcongr
      linarith [show 1 - (1 - x) ^ (n + 1) = (1 - (1 - x) ^ n) + x * (1 - x) ^ n by
        rw [pow_succ]; ring]

private lemma stepsize_mul_bounds {n : ℕ} (hn : 0 < n) {μ L γ : ℝ} (hμ : 0 < μ)
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ min (1 / (2 * μ * (n : ℝ))) (1 / (6 * L))) :
    γ * μ * (n : ℝ) ≤ 1 / 2 ∧ γ * μ / 2 ≤ 1 / 4 ∧ 3 / 4 ≤ (1 - γ * μ / 2) ^ n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hγμn : γ * μ * (n : ℝ) ≤ 1 / 2 := by
    have hm := mul_le_mul_of_nonneg_right (hγ_le.trans (min_le_left _ _))
      (by positivity : 0 ≤ 2 * μ * (n : ℝ))
    linarith [show 1 / (2 * μ * (n : ℝ)) * (2 * μ * (n : ℝ)) = 1 by field_simp [hμ.ne', hn_pos.ne']]
  have hx_le : γ * μ / 2 ≤ 1 / 4 := by
    linarith [mul_le_mul_of_nonneg_left (by exact_mod_cast hn : (1 : ℝ) ≤ n)
      (by positivity : 0 ≤ γ * μ)]
  exact ⟨hγμn, hx_le, by
    linarith [(bernoulli_sub_pow (show 0 ≤ γ * μ / 2 by positivity) (by linarith) n).1]⟩

private lemma weighted_telescope {p c : ℝ} (hp : 0 ≤ p) (hpc : p * c ≤ 1)
    {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (m : ℕ) :
    p ^ m * a (m + 1) - c * a 0 ≤
      ∑ k ∈ Finset.range (m + 1), p ^ k * a (k + 1) -
        ∑ k ∈ Finset.range (m + 1), p ^ k * c * a k := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ (fun k ↦ p ^ k * a (k + 1)) (m + 1),
        Finset.sum_range_succ (fun k ↦ p ^ k * c * a k) (m + 1)]
      have hmid : p ^ (m + 1) * c * a (m + 1) ≤ p ^ m * a (m + 1) := by
        rw [pow_succ, mul_assoc (p ^ m) p c]
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpc (pow_nonneg hp m)) (ha (m + 1))).trans_eq (by ring)
      linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma sum_centered_op_eq_zero {n : ℕ} (hn : 0 < n) (F : Fin n → H → H)
    (π : Equiv.Perm (Fin n)) (z : H) : ∑ t : Fin n, (F (π t) z - finiteSumOp F z) = 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [Finset.sum_sub_distrib, Equiv.sum_comp π (fun i ↦ F i z), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, finiteSumOp_def,
    smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul, sub_self]

private lemma sum_centered_op_norm_sq_le {n : ℕ} (hn : 0 < n) {F : Fin n → H → H}
    {zStar : H} {σStar : ℝ} (hσ : IsBoundedAtSol F zStar σStar) (π : Equiv.Perm (Fin n)) :
    ∑ t : Fin n, ‖F (π t) zStar - finiteSumOp F zStar‖ ^ 2 ≤ (n : ℝ) * σStar ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [Equiv.sum_comp π (fun i ↦ ‖F i zStar - finiteSumOp F zStar‖ ^ 2)]
  set uBar : H := finiteSumOp F zStar
  have hexp : ∑ i : Fin n, ‖F i zStar - uBar‖ ^ 2 =
      (∑ i : Fin n, ‖F i zStar‖ ^ 2) - (n : ℝ) * ‖uBar‖ ^ 2 := by
    rw [Finset.sum_congr rfl fun i _ ↦ norm_sub_sq_real (F i zStar) uBar,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_inner,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      show ∑ i : Fin n, F i zStar = (n : ℝ) • uBar by
        simp only [uBar, finiteSumOp_def, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul],
      real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
  have hmean := mul_le_mul_of_nonneg_left hσ.mean_norm_sq_le hn_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmean
  nlinarith [sq_nonneg ‖uBar‖, hn_pos]

variable [CompleteSpace H]

/-- Deterministic one-step proximal Extragradient inequality relative to `zStar` (`g zStar ≠ ⊤`). -/
theorem egStep_norm_sub_sq_le {G : H → H} {g : H → EReal} {L γ : ℝ}
    (hL : ∀ z₁ z₂ : H, ‖G z₁ - G z₂‖ ≤ L * ‖z₁ - z₂‖) (hproper : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hlsc : LowerSemicontinuous g)
    (hγ : 0 < γ) (z : H) {zStar : H} (hzStar_top : g zStar ≠ ⊤) :
    ‖egStep G g γ z - zStar‖ ^ 2 ≤
      ‖z - zStar‖ ^ 2 + (γ ^ 2 * L ^ 2 - 1) * ‖egHalfStep G g γ z - z‖ ^ 2 -
        2 * γ * (⟪G (egHalfStep G g γ z), egHalfStep G g γ z - zStar⟫_ℝ +
          (g (egHalfStep G g γ z)).toReal - (g zStar).toReal) := by
  set zh : H := egHalfStep G g γ z; set zn : H := egStep G g γ z
  have hzn_top : g zn ≠ ⊤ := apply_proxStep_ne_top hproper hconv hlsc hγ (z - γ • G zh)
  have hprox₁ := proxStep_sub_smul_variational_ineq hproper hconv hlsc hγ z (G zh) hzStar_top
  have hprox₂ := proxStep_sub_smul_variational_ineq hproper hconv hlsc hγ z (G z) hzn_top
  change γ * ((g zn).toReal - (g zStar).toReal) ≤ ⟪zn - z + γ • G zh, zStar - zn⟫_ℝ at hprox₁
  change γ * ((g zh).toReal - (g zn).toReal) ≤ ⟪zh - z + γ • G z, zn - zh⟫_ℝ at hprox₂
  rw [inner_add_left, real_inner_smul_left] at hprox₁ hprox₂
  have hsplit : ⟪G zh, zStar - zn⟫_ℝ + ⟪G z, zn - zh⟫_ℝ =
      -⟪G zh, zh - zStar⟫_ℝ + ⟪G zh - G z, zh - zn⟫_ℝ := by
    rw [show zStar - zn = -(zh - zStar) + (zh - zn) by abel, show zn - zh = -(zh - zn) by abel,
      inner_add_right, inner_neg_right, inner_neg_right, inner_sub_left]; ring
  have hpol₁ := two_mul_inner_sub_eq_norm_sub_sq zn z zStar; rw [norm_sub_rev zStar zn] at hpol₁
  have hpol₂ := two_mul_inner_sub_eq_norm_sub_sq zh z zn; rw [norm_sub_rev z zn] at hpol₂
  have hyoung := two_mul_inner_le_div_add_mul_norm_sq
    (x := γ • (G zh - G z)) (y := zh - zn) zero_lt_one
  rw [real_inner_smul_left, div_one, one_mul, norm_smul, Real.norm_of_nonneg hγ.le, mul_pow,
    norm_sub_rev zh zn] at hyoung
  have hlip_sq : ‖G zh - G z‖ ^ 2 ≤ L ^ 2 * ‖zh - z‖ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hL zh z) 2
  nlinarith [hprox₁, hprox₂, hsplit, hpol₁, hpol₂, hyoung, hlip_sq, sq_nonneg γ]

private lemma egEpochIter_step_ineq {n : ℕ} {F : Fin n → H → H} {g : H → EReal}
    {L μ γ β₁ : ℝ} {zStar : H} (hL : IsComponentLipschitz F L)
    (hμ_pos : 0 < μ) (hμ : IsComponentStronglyMonotone F μ)
    (hzStar : IsCompositeVISol (finiteSumOp F) g zStar) (hproper : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hlsc : LowerSemicontinuous g)
    (hγ : 0 < γ) (hβ₁ : 0 < β₁) (π : Equiv.Perm (Fin n)) (z₀ : H) (t : Fin n) :
    ‖egEpochIter F g γ π z₀ (t.val + 1) - zStar‖ ^ 2 ≤
      (1 - γ * μ) * ‖egEpochIter F g γ π z₀ t.val - zStar‖ ^ 2 +
        (γ ^ 2 * L ^ 2 + 2 * γ * μ - 1) *
          ‖egHalfEpochIter F g γ π z₀ t - egEpochIter F g γ π z₀ t.val‖ ^ 2 -
        2 * γ * ⟪F (π t) zStar - finiteSumOp F zStar, z₀ - zStar⟫_ℝ +
        (γ ^ 2 / β₁) * ‖F (π t) zStar - finiteSumOp F zStar‖ ^ 2 +
        β₁ * ‖egHalfEpochIter F g γ π z₀ t - z₀‖ ^ 2 := by
  set zt := egEpochIter F g γ π z₀ t.val; set zh := egHalfEpochIter F g γ π z₀ t
  set vt := F (π t) zStar - finiteSumOp F zStar
  rw [egEpochIter_fin_succ]
  have hA := egStep_norm_sub_sq_le (hL (π t)) hproper hconv hlsc hγ zt hzStar.ne_top
  change ‖egStep (F (π t)) g γ zt - zStar‖ ^ 2 ≤
    ‖zt - zStar‖ ^ 2 + (γ ^ 2 * L ^ 2 - 1) * ‖zh - zt‖ ^ 2 -
      2 * γ * (⟪F (π t) zh, zh - zStar⟫_ℝ + (g zh).toReal - (g zStar).toReal) at hA
  have hvi := hzStar.inner_add_sub_nonneg_of_isProper hproper
    (apply_proxStep_ne_top hproper hconv hlsc hγ (zt - γ • F (π t) zt))
  change 0 ≤ ⟪finiteSumOp F zStar, zh - zStar⟫_ℝ + (g zh).toReal - (g zStar).toReal at hvi
  have hdecomp : ⟪F (π t) zh, zh - zStar⟫_ℝ =
      ⟪F (π t) zh - F (π t) zStar, zh - zStar⟫_ℝ + ⟪vt, zh - z₀⟫_ℝ + ⟪vt, z₀ - zStar⟫_ℝ +
        ⟪finiteSumOp F zStar, zh - zStar⟫_ℝ := by
    conv_lhs => rw [show F (π t) zh = (F (π t) zh - F (π t) zStar) + vt + finiteSumOp F zStar by
      simp only [vt]; abel]
    rw [inner_add_left, inner_add_left]
    conv_lhs => enter [1, 2]; rw [show zh - zStar = (zh - z₀) + (z₀ - zStar) by abel,
      inner_add_right]
    ring
  have hyoung := two_mul_inner_le_div_add_mul_norm_sq (x := -vt) (y := zh - z₀) (div_pos hβ₁ hγ)
  rw [inner_neg_left, norm_neg, div_div_eq_mul_div] at hyoung
  have hyoung_mul : -2 * γ * ⟪vt, zh - z₀⟫_ℝ ≤ (γ ^ 2 / β₁) * ‖vt‖ ^ 2 + β₁ * ‖zh - z₀‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hyoung hγ.le
    linarith [show γ * (‖vt‖ ^ 2 * γ / β₁ + β₁ / γ * ‖zh - z₀‖ ^ 2) =
      (γ ^ 2 / β₁) * ‖vt‖ ^ 2 + β₁ * ‖zh - z₀‖ ^ 2 by field_simp [hγ.ne', hβ₁.ne']]
  nlinarith [hA, hvi, hμ (π t) zh zStar, hdecomp, hyoung_mul,
    mul_le_mul_of_nonneg_left (neg_norm_sub_sq_le zh zt zStar) (by positivity : 0 ≤ 2 * γ * μ)]

/-- Intra-epoch midpoint drift bound: for every step `t < n` of an epoch starting at `z₀`,
`‖z_{t+1/2} - z₀‖ ^ 2 ≤ 8 * (1 + n + n * γ ^ 2 * L ^ 2) * ∑ i ≤ t, ‖z_{i+1/2} - z_i‖ ^ 2`. -/
theorem egHalfEpochIter_drift_sq_le {n : ℕ} {F : Fin n → H → H} {g : H → EReal} {L γ : ℝ}
    (hL : IsComponentLipschitz F L) (hproper : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hlsc : LowerSemicontinuous g)
    (hγ : 0 < γ) (π : Equiv.Perm (Fin n)) (z₀ : H) (t : Fin n) :
    ‖egHalfEpochIter F g γ π z₀ t - z₀‖ ^ 2 ≤
      8 * (1 + (n : ℝ) + (n : ℝ) * γ ^ 2 * L ^ 2) *
        ∑ i ∈ Finset.univ.filter (· ≤ t),
          ‖egHalfEpochIter F g γ π z₀ i - egEpochIter F g γ π z₀ i.val‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 t.pos
  set a : ℝ := (n : ℝ)⁻¹; have ha : 0 < a := inv_pos.2 hn_pos
  set r : ℝ := (1 + a) ^ 2; have hr_pos : 0 < r := by positivity
  set C : ℝ := 1 + (n : ℝ) + (n : ℝ) * γ ^ 2 * L ^ 2
  let Δ : ℕ → ℝ := fun k ↦
    if hk : k < n then ‖egHalfEpochIter F g γ π z₀ ⟨k, hk⟩ - egEpochIter F g γ π z₀ k‖ ^ 2 else 0
  have hΔ_nonneg : ∀ k, 0 ≤ Δ k := fun k ↦ by simp only [Δ]; split_ifs <;> positivity
  have hrec : ∀ k (hk : k < n), ‖egHalfEpochIter F g γ π z₀ ⟨k, hk⟩ - z₀‖ ^ 2 ≤
      (1 + (n : ℝ)) * Δ k + C * ∑ i ∈ Finset.range k, r ^ (k - i) * Δ i := by
    intro k; induction k with
    | zero =>
        intro hk; simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, Δ, hk,
          ↓reduceDIte, egEpochIter_zero]
        nlinarith [sq_nonneg ‖egHalfEpochIter F g γ π z₀ ⟨0, hk⟩ - z₀‖, hn_pos]
    | succ k ih =>
        intro hk; have hk' : k < n := Nat.lt_of_succ_lt hk
        set zk1 := egEpochIter F g γ π z₀ (k + 1)
        set zhk1 := egHalfEpochIter F g γ π z₀ ⟨k + 1, hk⟩
        set zk := egEpochIter F g γ π z₀ k; set zhk := egHalfEpochIter F g γ π z₀ ⟨k, hk'⟩
        have h1 := norm_sub_sq_le_one_add_inv_mul zhk1 zk1 z₀ ha
        have h2 := norm_sub_sq_le_one_add_inv_mul zk1 zhk z₀ ha
        rw [show 1 + 1 / a = 1 + (n : ℝ) by simp [a]] at h1 h2
        have hstep_diff : ‖zk1 - zhk‖ ^ 2 ≤ γ ^ 2 * L ^ 2 * Δ k := by
          have hzk1 : zk1 = proxStep g γ (zk - γ • F (π ⟨k, hk'⟩) zhk) :=
            egEpochIter_succ_of_lt F g γ π z₀ hk'
          have hprox := norm_proxStep_sub_sq_le hproper hconv hlsc hγ
            (zk - γ • F (π ⟨k, hk'⟩) zhk) (zk - γ • F (π ⟨k, hk'⟩) zk)
          change ‖proxStep g γ _ - zhk‖ ^ 2 ≤ _ at hprox
          rw [← hzk1, show (zk - γ • F (π ⟨k, hk'⟩) zhk) - (zk - γ • F (π ⟨k, hk'⟩) zk) =
            -(γ • (F (π ⟨k, hk'⟩) zhk - F (π ⟨k, hk'⟩) zk)) by module,
            norm_neg, norm_smul, Real.norm_of_nonneg hγ.le, mul_pow] at hprox
          have hlip := hL.norm_sub_sq_le (π ⟨k, hk'⟩) zhk zk
          rw [show Δ k = ‖zhk - zk‖ ^ 2 by simp [Δ, hk', zhk, zk]]; nlinarith [sq_nonneg γ]
        have hr_id : (1 + a) * (1 + (n : ℝ)) = r * (n : ℝ) := by
          simp only [r, a]; field_simp [hn_pos.ne']; ring
        have hm2 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 + a)
        have hm2_eq : (1 + a) * ((1 + (n : ℝ)) * ‖zk1 - zhk‖ ^ 2 + (1 + a) * ‖zhk - z₀‖ ^ 2) =
            r * (n : ℝ) * ‖zk1 - zhk‖ ^ 2 + r * ‖zhk - z₀‖ ^ 2 := by
          rw [mul_add, ← mul_assoc, hr_id, ← mul_assoc]; simp only [r]; ring
        have hm3 := mul_le_mul_of_nonneg_left hstep_diff (by positivity : 0 ≤ r * (n : ℝ))
        have hΔk1 : Δ (k + 1) = ‖zhk1 - zk1‖ ^ 2 := by simp [Δ, hk, zhk1, zk1]
        rw [← hΔk1] at h1
        have hmul_ih := mul_le_mul_of_nonneg_left (ih hk') hr_pos.le
        change r * ‖zhk - z₀‖ ^ 2 ≤
          r * ((1 + (n : ℝ)) * Δ k + C * ∑ i ∈ Finset.range k, r ^ (k - i) * Δ i) at hmul_ih
        have hsum_shift : r * (∑ i ∈ Finset.range k, r ^ (k - i) * Δ i) =
            ∑ i ∈ Finset.range k, r ^ (k + 1 - i) * Δ i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Nat.succ_sub (Nat.le_of_lt (Finset.mem_range.1 hi)), pow_succ']; ring
        have hih_exp : r * ((1 + (n : ℝ)) * Δ k + C * ∑ i ∈ Finset.range k, r ^ (k - i) * Δ i) =
            r * (1 + (n : ℝ)) * Δ k + C * ∑ i ∈ Finset.range k, r ^ (k + 1 - i) * Δ i := by
          rw [mul_add, ← hsum_shift]; ring
        have hC_split : r * (n : ℝ) * (γ ^ 2 * L ^ 2 * Δ k) + r * (1 + (n : ℝ)) * Δ k =
            C * (r * Δ k) := by simp only [C]; ring
        rw [Finset.sum_range_succ, Nat.add_sub_cancel_left, pow_one, mul_add]; linarith
  have hconsolidated : ‖egHalfEpochIter F g γ π z₀ t - z₀‖ ^ 2 ≤
      C * ∑ i ∈ Finset.range (t.val + 1), r ^ (t.val - i) * Δ i := by
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, mul_add]
    linarith [hrec t.val t.isLt, mul_le_mul_of_nonneg_right
      (by simp only [C]; nlinarith [sq_nonneg (γ * L), hn_pos] : 1 + (n : ℝ) ≤ C) (hΔ_nonneg t.val)]
  have hr_le_8 : ∀ i ∈ Finset.range (t.val + 1), r ^ (t.val - i) ≤ 8 := fun i _ ↦ by
    have h1a : 1 + a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
    have hexp_pow : r ^ (t.val - i) ≤ Real.exp (((2 * (t.val - i) : ℕ) : ℝ) * a) := by
      rw [show r ^ (t.val - i) = (1 + a) ^ (2 * (t.val - i)) by simp only [r, ← pow_mul]]
      exact (pow_le_pow_left₀ (by positivity) h1a _).trans_eq (Real.exp_nat_mul a _).symm
    have h2ti : ((2 * (t.val - i) : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left 2 ((Nat.sub_le _ _).trans t.isLt.le)
    have hexp_arg : ((2 * (t.val - i) : ℕ) : ℝ) * a ≤ 2 :=
      (mul_le_mul_of_nonneg_right h2ti ha.le).trans_eq (by simp only [a]; field_simp [hn_pos.ne'])
    have hexp2 : Real.exp 2 ≤ 8 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 1, Real.exp_one_lt_d9]
    exact hexp_pow.trans ((Real.exp_le_exp.2 hexp_arg).trans hexp2)
  have hsum_le : ∑ i ∈ Finset.range (t.val + 1), r ^ (t.val - i) * Δ i ≤
      8 * ∑ i ∈ Finset.range (t.val + 1), Δ i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right (hr_le_8 i hi) (hΔ_nonneg i)
  have hfin_eq : ∑ i ∈ Finset.range (t.val + 1), Δ i =
      ∑ i ∈ Finset.univ.filter (· ≤ t),
        ‖egHalfEpochIter F g γ π z₀ i - egEpochIter F g γ π z₀ i.val‖ ^ 2 :=
    Finset.sum_bij
      (fun k hk ↦ ⟨k, (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)).trans_lt t.isLt⟩)
      (fun k hk ↦ Finset.mem_filter.2
        ⟨Finset.mem_univ _, Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)⟩)
      (fun _ _ _ _ h ↦ Fin.mk.inj_iff.1 h)
      (fun i hi ↦ ⟨i.val, Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hi).2), rfl⟩)
      (fun k hk ↦ by simp [Δ, (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)).trans_lt t.isLt])
  have hmul := mul_le_mul_of_nonneg_left hsum_le (by simp only [C]; positivity : 0 ≤ C)
  rw [hfin_eq] at hmul; linarith

/-- Single-epoch deterministic Extragradient contraction bound for any permutation `π` (`n ≥ 1`). -/
theorem egEpoch_norm_sub_sq_le {n : ℕ} (hn : 0 < n) {F : Fin n → H → H} {g : H → EReal}
    {L μ σStar γ : ℝ} {zStar : H} (hL : IsComponentLipschitz F L) (hμ_pos : 0 < μ)
    (hμ : IsComponentStronglyMonotone F μ) (hσ : IsBoundedAtSol F zStar σStar)
    (hzStar : IsCompositeVISol (finiteSumOp F) g zStar) (hproper : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hlsc : LowerSemicontinuous g) (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ min (1 / (2 * μ * (n : ℝ))) (1 / (6 * L))) (π : Equiv.Perm (Fin n)) (z₀ : H) :
    ‖egEpoch F g γ π z₀ - zStar‖ ^ 2 ≤
      (1 - γ * μ / 2) ^ n * ‖z₀ - zStar‖ ^ 2 + (2320 / 27) * γ ^ 2 * (n : ℝ) ^ 3 * σStar ^ 2 := by
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · rw [Subsingleton.elim (egEpoch F g γ π z₀ - zStar) 0, Subsingleton.elim (z₀ - zStar) 0,
      norm_zero, zero_pow two_ne_zero, mul_zero, zero_add]; positivity
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
    have hμL : μ ≤ L := le_of_isComponentLipschitz_of_isComponentStronglyMonotone hn hL hμ
    have hL_pos : 0 < L := hμ_pos.trans_le hμL
    have hγL : γ * L ≤ 1 / 6 := by
      have hm := mul_le_mul_of_nonneg_right (hγ_le.trans (min_le_right _ _))
        (by positivity : 0 ≤ 6 * L)
      linarith [show 1 / (6 * L) * (6 * L) = 1 by field_simp [hL_pos.ne']]
    have hγμ : γ * μ ≤ 1 / 6 := (mul_le_mul_of_nonneg_left hμL hγ_pos.le).trans hγL
    obtain ⟨hγμn, hx_le_q, hqn_ge⟩ := stepsize_mul_bounds hn hμ_pos hγ_pos hγ_le
    set x : ℝ := γ * μ / 2
    have hx_pos : 0 < x := by positivity
    have hx_le_one : x ≤ 1 := by simp only [x]; linarith
    set q : ℝ := 1 - x
    have hq_pos : 0 < q := by simp only [q, x]; linarith
    have hq_le_one : q ≤ 1 := by simp only [q]; linarith
    set p : ℝ := q⁻¹
    have hp_ge_one : 1 ≤ p := (one_le_inv₀ hq_pos).2 hq_le_one
    have hpn_le : p ^ n ≤ 4 / 3 := by
      rw [inv_pow]; have hi := (inv_le_inv₀ (pow_pos hq_pos n) (by norm_num)).2 hqn_ge
      norm_num at hi ⊢; exact hi
    have hpt_le : ∀ t : ℕ, t ≤ n → p ^ t ≤ 4 / 3 := fun t ht ↦
      (pow_le_pow_right₀ hp_ge_one ht).trans hpn_le
    have hpt_sub_one : ∀ t : ℕ, t ≤ n → p ^ t - 1 ≤ (2 / 3) * γ * μ * (n : ℝ) := fun t ht ↦ by
      have hqt_ge : 3 / 4 ≤ q ^ t := hqn_ge.trans (pow_le_pow_of_le_one hq_pos.le hq_le_one ht)
      have h1_sub : 1 - q ^ t ≤ (n : ℝ) * x := by
        have hb := (bernoulli_sub_pow hx_pos.le hx_le_one t).1
        linarith [mul_le_mul_of_nonneg_right (by exact_mod_cast ht : (t : ℝ) ≤ n) hx_pos.le]
      rw [show p ^ t - 1 = (1 - q ^ t) / q ^ t by
        rw [inv_pow, div_eq_mul_inv, sub_mul, one_mul,
          mul_inv_cancel₀ (pow_ne_zero t hq_pos.ne')], div_le_iff₀ (pow_pos hq_pos t)]
      have hmul := mul_le_mul_of_nonneg_left hqt_ge (by positivity : 0 ≤ (2 / 3) * γ * μ * (n : ℝ))
      simp only [x] at h1_sub; linarith
    set β₁ : ℝ := 1 / (64 * (n : ℝ) ^ 2); have hβ₁_pos : 0 < β₁ := by positivity
    let a_seq : ℕ → ℝ := fun k ↦ ‖egEpochIter F g γ π z₀ k - zStar‖ ^ 2
    let Δ_fin : Fin n → ℝ := fun t ↦
      ‖egHalfEpochIter F g γ π z₀ t - egEpochIter F g γ π z₀ t.val‖ ^ 2
    let D_fin : Fin n → ℝ := fun t ↦ ‖egHalfEpochIter F g γ π z₀ t - z₀‖ ^ 2
    let v_fin : Fin n → H := fun t ↦ F (π t) zStar - finiteSumOp F zStar
    have hpt_step : ∀ t : Fin n, p ^ t.val * a_seq (t.val + 1) ≤
        p ^ t.val * (1 - γ * μ) * a_seq t.val +
          (γ ^ 2 * L ^ 2 + 2 * γ * μ - 1) * (p ^ t.val * Δ_fin t) -
          2 * γ * (p ^ t.val * ⟪v_fin t, z₀ - zStar⟫_ℝ) +
          (γ ^ 2 / β₁) * (p ^ t.val * ‖v_fin t‖ ^ 2) + β₁ * (p ^ t.val * D_fin t) := fun t ↦ by
      have hm := mul_le_mul_of_nonneg_left
        (egEpochIter_step_ineq hL hμ_pos hμ hzStar hproper hconv hlsc hγ_pos hβ₁_pos π z₀ t)
        (pow_nonneg (inv_nonneg.2 hq_pos.le) t.val)
      change p ^ t.val * a_seq (t.val + 1) ≤
        p ^ t.val * ((1 - γ * μ) * a_seq t.val + (γ ^ 2 * L ^ 2 + 2 * γ * μ - 1) * Δ_fin t -
          2 * γ * ⟪v_fin t, z₀ - zStar⟫_ℝ + (γ ^ 2 / β₁) * ‖v_fin t‖ ^ 2 + β₁ * D_fin t) at hm
      linarith
    have hsum_step : ∑ t : Fin n, p ^ t.val * a_seq (t.val + 1) ≤
        ∑ t : Fin n, p ^ t.val * (1 - γ * μ) * a_seq t.val +
          (γ ^ 2 * L ^ 2 + 2 * γ * μ - 1) * ∑ t : Fin n, p ^ t.val * Δ_fin t -
          2 * γ * (∑ t : Fin n, p ^ t.val * ⟪v_fin t, z₀ - zStar⟫_ℝ) +
          (γ ^ 2 / β₁) * (∑ t : Fin n, p ^ t.val * ‖v_fin t‖ ^ 2) +
          β₁ * ∑ t : Fin n, p ^ t.val * D_fin t :=
      (Finset.sum_le_sum fun t _ ↦ hpt_step t).trans_eq
        (by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum])
    have htele : p ^ (n - 1) * a_seq n - (1 - γ * μ) * a_seq 0 ≤
        ∑ t : Fin n, p ^ t.val * a_seq (t.val + 1) -
          ∑ t : Fin n, p ^ t.val * (1 - γ * μ) * a_seq t.val := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ p ^ k * a_seq (k + 1)) n,
        Fin.sum_univ_eq_sum_range (fun k ↦ p ^ k * (1 - γ * μ) * a_seq k) n]
      have hp1 : p * (1 - γ * μ) ≤ 1 :=
        (mul_le_mul_of_nonneg_left
          (show 1 - γ * μ ≤ 1 - γ * μ / 2 by linarith [mul_nonneg hγ_pos.le hμ_pos.le])
          (by positivity)).trans_eq (inv_mul_cancel₀ hq_pos.ne')
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero hn.ne'
      simpa only [Nat.add_sub_cancel] using
        weighted_telescope (by positivity) hp1 (a := a_seq) (fun _ ↦ sq_nonneg _) m
    have hdrift_sum : β₁ * ∑ t : Fin n, p ^ t.val * D_fin t +
        (γ ^ 2 * L ^ 2 + 2 * γ * μ - 1) * ∑ t : Fin n, p ^ t.val * Δ_fin t ≤ 0 := by
      set C : ℝ := 1 + (n : ℝ) + (n : ℝ) * γ ^ 2 * L ^ 2
      have hD_le : ∀ t : Fin n, D_fin t ≤ 8 * C * ∑ i : Fin n, p ^ i.val * Δ_fin i := fun t ↦
        (egHalfEpochIter_drift_sq_le hL hproper hconv hlsc hγ_pos π z₀ t).trans
          (mul_le_mul_of_nonneg_left
            ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans
              (Finset.sum_le_sum fun i _ ↦ le_mul_of_one_le_left (sq_nonneg _)
                (one_le_pow₀ hp_ge_one))) (by positivity))
      have hsum_p : ∑ t : Fin n, p ^ t.val ≤ (4 / 3) * (n : ℝ) :=
        (Finset.sum_le_sum fun t _ ↦ hpt_le t.val t.isLt.le).trans_eq (by simp [mul_comm])
      have hD_sum : ∑ t : Fin n, p ^ t.val * D_fin t ≤
          (32 / 3) * (n : ℝ) * C * ∑ i : Fin n, p ^ i.val * Δ_fin i :=
        ((Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hD_le t) (by positivity)).trans_eq
          (Finset.sum_mul _ _ _).symm).trans
          ((mul_le_mul_of_nonneg_right hsum_p (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ ↦ by positivity))).trans_eq (by ring))
      have hcoef_neg : β₁ * ((32 / 3) * (n : ℝ) * C) + (γ ^ 2 * L ^ 2 + 2 * γ * μ - 1) ≤ 0 := by
        rw [show β₁ * ((32 / 3) * (n : ℝ) * C) =
          1 / (6 * (n : ℝ)) + 1 / 6 + (1 / 6) * (γ ^ 2 * L ^ 2) by
            simp only [β₁, C]; field_simp [hn_pos.ne']; ring]
        have h1_6n : 1 / (6 * (n : ℝ)) ≤ 1 / 6 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        have hsq : γ ^ 2 * L ^ 2 ≤ 1 / 36 := by
          rw [← mul_pow]; exact (pow_le_pow_left₀ (by positivity) hγL 2).trans_eq (by norm_num)
        linarith
      have hΔ0 : 0 ≤ ∑ i : Fin n, p ^ i.val * Δ_fin i := Finset.sum_nonneg fun _ _ ↦ by positivity
      have hm_D := (mul_le_mul_of_nonneg_left hD_sum hβ₁_pos.le).trans_eq (mul_assoc _ _ _).symm
      have hm_C := mul_nonpos_of_nonpos_of_nonneg hcoef_neg hΔ0
      rw [add_mul] at hm_C; linarith
    have hcomb1 : p ^ (n - 1) * a_seq n ≤
        (1 - γ * μ) * a_seq 0 - 2 * γ * (∑ t : Fin n, p ^ t.val * ⟪v_fin t, z₀ - zStar⟫_ℝ) +
          (γ ^ 2 / β₁) * ∑ t : Fin n, p ^ t.val * ‖v_fin t‖ ^ 2 := by
      linarith [htele, hsum_step, hdrift_sum]
    have hq_pow_le_one : q ^ (n - 1) ≤ 1 := pow_le_one₀ hq_pos.le hq_le_one
    have hmul_q := mul_le_mul_of_nonneg_left hcomb1 (pow_pos hq_pos (n - 1)).le
    rw [show q ^ (n - 1) * (p ^ (n - 1) * a_seq n) = a_seq n by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hq_pos.ne', one_pow, one_mul]] at hmul_q
    have hq_a0 : q ^ (n - 1) * (1 - γ * μ) ≤ q ^ n - (3 / 8) * γ * μ := by
      have hq_n1_ge : 3 / 4 ≤ q ^ (n - 1) :=
        hqn_ge.trans (pow_le_pow_of_le_one hq_pos.le hq_le_one (Nat.sub_le n 1))
      have hid_q : q ^ (n - 1) * (1 - γ * μ) = q ^ n - (γ * μ / 2) * q ^ (n - 1) := by
        rw [show q ^ n = q ^ (n - 1) * q by conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]]
        simp only [q, x]; ring
      linarith [mul_le_mul_of_nonneg_left hq_n1_ge (by positivity : 0 ≤ γ * μ / 2)]
    set w : H := ∑ t : Fin n, (p ^ t.val - 1) • v_fin t
    have hinner_w : ∑ t : Fin n, p ^ t.val * ⟪v_fin t, z₀ - zStar⟫_ℝ = ⟪w, z₀ - zStar⟫_ℝ := by
      have hv_zero : ∑ t : Fin n, ⟪v_fin t, z₀ - zStar⟫_ℝ = 0 := by
        rw [← sum_inner, sum_centered_op_eq_zero hn F π zStar, inner_zero_left]
      rw [show ∑ t : Fin n, p ^ t.val * ⟪v_fin t, z₀ - zStar⟫_ℝ =
        ∑ t : Fin n, (p ^ t.val - 1) * ⟪v_fin t, z₀ - zStar⟫_ℝ +
          ∑ t : Fin n, ⟪v_fin t, z₀ - zStar⟫_ℝ by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        hv_zero, add_zero, sum_inner]
      exact Finset.sum_congr rfl fun _ _ ↦ (real_inner_smul_left _ _ _).symm
    have hw_young : -(2 * γ * q ^ (n - 1) * ⟪w, z₀ - zStar⟫_ℝ) ≤
        (3 / 8) * γ * μ * a_seq 0 + (8 * γ / (3 * μ)) * ‖w‖ ^ 2 := by
      have hcs : -⟪w, z₀ - zStar⟫_ℝ ≤ ‖w‖ * ‖z₀ - zStar‖ := by
        rw [← inner_neg_left]; simpa using real_inner_le_norm (-w) (z₀ - zStar)
      have hcs_q : -(2 * γ * q ^ (n - 1) * ⟪w, z₀ - zStar⟫_ℝ) ≤ 2 * γ * ‖w‖ * ‖z₀ - zStar‖ :=
        (by ring_nf : -(2 * γ * q ^ (n - 1) * ⟪w, z₀ - zStar⟫_ℝ) =
            2 * γ * q ^ (n - 1) * (-⟪w, z₀ - zStar⟫_ℝ)).trans_le
          ((mul_le_mul_of_nonneg_left hcs (by positivity)).trans
            ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_pow_le_one (by positivity))
              (by positivity)).trans_eq (by ring)))
      have hsq : 0 ≤ ((3 / 8) * μ * ‖z₀ - zStar‖ - ‖w‖) ^ 2 * (8 * γ / (3 * μ)) := by positivity
      have hexp : ((3 / 8) * μ * ‖z₀ - zStar‖ - ‖w‖) ^ 2 * (8 * γ / (3 * μ)) =
          (3 / 8) * γ * μ * a_seq 0 - 2 * γ * ‖w‖ * ‖z₀ - zStar‖ + (8 * γ / (3 * μ)) * ‖w‖ ^ 2 := by
        change _ = (3 / 8) * γ * μ * ‖z₀ - zStar‖ ^ 2 - _ + _; field_simp [hμ_pos.ne']; ring
      linarith
    have hv_norm_sum : ∑ t : Fin n, ‖v_fin t‖ ^ 2 ≤ (n : ℝ) * σStar ^ 2 :=
      sum_centered_op_norm_sq_le hn hσ π
    have hw_norm : (8 * γ / (3 * μ)) * ‖w‖ ^ 2 ≤ (16 / 27) * γ ^ 2 * (n : ℝ) ^ 3 * σStar ^ 2 := by
      have hcs_w : ‖w‖ ^ 2 ≤
          (n : ℝ) * ∑ t : Fin n, ((4 / 9) * γ ^ 2 * μ ^ 2 * (n : ℝ) ^ 2) * ‖v_fin t‖ ^ 2 := by
        refine (norm_sum_fin_sq_le _).trans (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun t _ ↦ ?_) hn_pos.le)
        have hp0 : 0 ≤ p ^ t.val - 1 := sub_nonneg.2 (one_le_pow₀ hp_ge_one)
        rw [norm_smul, Real.norm_of_nonneg hp0, mul_pow]
        exact mul_le_mul_of_nonneg_right
          ((pow_le_pow_left₀ hp0 (hpt_sub_one t.val t.isLt.le) 2).trans_eq (by ring)) (sq_nonneg _)
      have hw_sq : ‖w‖ ^ 2 ≤ (4 / 9) * γ ^ 2 * μ ^ 2 * (n : ℝ) ^ 4 * σStar ^ 2 := by
        have hcs_eq : (n : ℝ) * ∑ t : Fin n,
            ((4 / 9) * γ ^ 2 * μ ^ 2 * (n : ℝ) ^ 2) * ‖v_fin t‖ ^ 2 =
            (4 / 9) * γ ^ 2 * μ ^ 2 * (n : ℝ) ^ 3 * ∑ t : Fin n, ‖v_fin t‖ ^ 2 := by
          rw [← Finset.mul_sum]; ring
        exact ((hcs_w.trans_eq hcs_eq).trans
          (mul_le_mul_of_nonneg_left hv_norm_sum (by positivity))).trans_eq (by ring)
      exact ((mul_le_mul_of_nonneg_left hw_sq (by positivity)).trans_eq
        (show (8 * γ / (3 * μ)) * ((4 / 9) * γ ^ 2 * μ ^ 2 * (n : ℝ) ^ 4 * σStar ^ 2) =
            (32 / 27) * (γ * μ * (n : ℝ)) * (γ ^ 2 * (n : ℝ) ^ 3 * σStar ^ 2) by
          field_simp [hμ_pos.ne']; ring)).trans
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγμn (by norm_num))
          (by positivity)).trans_eq (by ring))
    have hvar_term : q ^ (n - 1) * ((γ ^ 2 / β₁) * ∑ t : Fin n, p ^ t.val * ‖v_fin t‖ ^ 2) ≤
        (2304 / 27) * γ ^ 2 * (n : ℝ) ^ 3 * σStar ^ 2 := by
      have hsum_pv : ∑ t : Fin n, p ^ t.val * ‖v_fin t‖ ^ 2 ≤ (4 / 3) * ((n : ℝ) * σStar ^ 2) :=
        ((Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_right (hpt_le t.val t.isLt.le)
          (sq_nonneg _)).trans_eq (Finset.mul_sum _ _ _).symm).trans
          (mul_le_mul_of_nonneg_left hv_norm_sum (by norm_num))
      have h1 : (γ ^ 2 / β₁) * ∑ t : Fin n, p ^ t.val * ‖v_fin t‖ ^ 2 ≤
          (2304 / 27) * γ ^ 2 * (n : ℝ) ^ 3 * σStar ^ 2 :=
        (mul_le_mul_of_nonneg_left hsum_pv (by positivity)).trans_eq
          (by simp only [β₁]; field_simp [hn_pos.ne']; ring)
      exact (mul_le_mul hq_pow_le_one h1
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity))
        zero_le_one).trans_eq (one_mul _)
    rw [hinner_w] at hmul_q
    have hmul_a0 : q ^ (n - 1) * ((1 - γ * μ) * a_seq 0) ≤
        (q ^ n - (3 / 8) * γ * μ) * a_seq 0 := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hq_a0 (sq_nonneg _)
    change a_seq n ≤ q ^ n * a_seq 0 + (2320 / 27) * γ ^ 2 * (n : ℝ) ^ 3 * σStar ^ 2
    linarith [hmul_q, hmul_a0, hw_young, hw_norm, hvar_term]

section MultiEpochConvergence
variable {n : ℕ} {F : Fin n → H → H} {g : H → EReal} {L μ σStar γ : ℝ} {zStar : H}

/-- Pathwise multi-epoch convergence bound for `rrExtragradDet` (`n ≥ 1`). -/
theorem rrExtragradDet_norm_sq_le (hn : 0 < n) (hL : IsComponentLipschitz F L) (hμ_pos : 0 < μ)
    (hμ : IsComponentStronglyMonotone F μ) (hσ : IsBoundedAtSol F zStar σStar)
    (hzStar : IsCompositeVISol (finiteSumOp F) g zStar) (hproper : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hlsc : LowerSemicontinuous g) (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ min (1 / (2 * μ * (n : ℝ))) (1 / (6 * L))) (z₀ : H) (S : ℕ)
    (πs : Fin S → Equiv.Perm (Fin n)) :
    ‖rrExtragradDet F g γ z₀ S πs - zStar‖ ^ 2 ≤
      (1 - γ * μ / 2) ^ (S * n) * ‖z₀ - zStar‖ ^ 2 + 256 * γ * (n : ℝ) ^ 2 * σStar ^ 2 / μ := by
  obtain ⟨_, hx_le_q, hqn_ge⟩ := stepsize_mul_bounds hn hμ_pos hγ_pos hγ_le
  set q : ℝ := 1 - γ * μ / 2
  have hq_nonneg : 0 ≤ q := by simp only [q]; linarith
  set C_noise : ℝ := 256 * γ * (n : ℝ) ^ 2 * σStar ^ 2 / μ
  set c_epoch : ℝ := (2320 / 27) * γ ^ 2 * (n : ℝ) ^ 3 * σStar ^ 2
  have h1_sub_qn : (3 / 8) * γ * μ * (n : ℝ) ≤ 1 - q ^ n := by
    have hge := one_sub_pow_ge_mul_pow (by positivity : 0 ≤ γ * μ / 2) (by linarith) n
    have hmul := mul_le_mul_of_nonneg_left hqn_ge (by positivity : 0 ≤ (n : ℝ) * (γ * μ / 2))
    simp only [q] at hge hmul ⊢; linarith
  have hstep_noise : q ^ n * C_noise + c_epoch ≤ C_noise := by
    have hm := mul_le_mul_of_nonneg_right h1_sub_qn (by positivity : 0 ≤ C_noise)
    have hprod : (3 / 8) * γ * μ * (n : ℝ) * C_noise = 96 * γ ^ 2 * (n : ℝ) ^ 3 * σStar ^ 2 := by
      simp only [C_noise]; field_simp [hμ_pos.ne']; ring
    have hc_le : c_epoch ≤ 96 * γ ^ 2 * (n : ℝ) ^ 3 * σStar ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg γ)) (by positivity)) (sq_nonneg σStar)
    linarith
  induction S with
  | zero =>
      simp only [rrExtragradDet_zero, Nat.zero_mul, pow_zero, one_mul]
      exact le_add_of_nonneg_right (by positivity)
  | succ S ih =>
      rw [rrExtragradDet_succ, Nat.succ_mul, pow_add, mul_comm (q ^ (S * n)) (q ^ n)]
      have hepoch := egEpoch_norm_sub_sq_le hn hL hμ_pos hμ hσ hzStar hproper hconv hlsc hγ_pos
        hγ_le (πs (Fin.last S)) (rrExtragradDet F g γ z₀ S (Fin.init πs))
      change ‖_‖ ^ 2 ≤ q ^ n * ‖_‖ ^ 2 + c_epoch at hepoch
      have hmul_ih := mul_le_mul_of_nonneg_left (ih (Fin.init πs)) (pow_nonneg hq_nonneg n)
      rw [mul_add, ← mul_assoc] at hmul_ih; linarith
/-- Pathwise multi-epoch convergence bound for `soExtragradDet` (`n ≥ 1`). -/
theorem soExtragradDet_norm_sq_le (hn : 0 < n) (hL : IsComponentLipschitz F L) (hμ_pos : 0 < μ)
    (hμ : IsComponentStronglyMonotone F μ) (hσ : IsBoundedAtSol F zStar σStar)
    (hzStar : IsCompositeVISol (finiteSumOp F) g zStar) (hproper : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hlsc : LowerSemicontinuous g) (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ min (1 / (2 * μ * (n : ℝ))) (1 / (6 * L))) (z₀ : H) (π : Equiv.Perm (Fin n))
    (S : ℕ) :
    ‖soExtragradDet F g γ z₀ π S - zStar‖ ^ 2 ≤
      (1 - γ * μ / 2) ^ (S * n) * ‖z₀ - zStar‖ ^ 2 + 256 * γ * (n : ℝ) ^ 2 * σStar ^ 2 / μ := by
  rw [soExtragradDet_eq_rrExtragradDet]
  exact rrExtragradDet_norm_sq_le hn hL hμ_pos hμ hσ hzStar hproper hconv hlsc hγ_pos hγ_le
    z₀ S (fun _ ↦ π)
/-- Deterministic multi-epoch convergence bound for `cyclicExtragradDet` (`n ≥ 1`). -/
theorem cyclicExtragradDet_norm_sq_le (hn : 0 < n) (hL : IsComponentLipschitz F L) (hμ_pos : 0 < μ)
    (hμ : IsComponentStronglyMonotone F μ) (hσ : IsBoundedAtSol F zStar σStar)
    (hzStar : IsCompositeVISol (finiteSumOp F) g zStar) (hproper : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hlsc : LowerSemicontinuous g) (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ min (1 / (2 * μ * (n : ℝ))) (1 / (6 * L))) (z₀ : H) (S : ℕ) :
    ‖cyclicExtragradDet F g γ z₀ S - zStar‖ ^ 2 ≤
      (1 - γ * μ / 2) ^ (S * n) * ‖z₀ - zStar‖ ^ 2 + 256 * γ * (n : ℝ) ^ 2 * σStar ^ 2 / μ :=
  soExtragradDet_norm_sq_le hn hL hμ_pos hμ hσ hzStar hproper hconv hlsc hγ_pos hγ_le
    z₀ (Equiv.refl (Fin n)) S
/-- Convergence in expectation for Random Reshuffling Extragradient after `S` epochs (`n ≥ 1`). -/
theorem rrExtragrad_convergence (hn : 0 < n) (hL : IsComponentLipschitz F L) (hμ_pos : 0 < μ)
    (hμ : IsComponentStronglyMonotone F μ) (hσ : IsBoundedAtSol F zStar σStar)
    (hzStar : IsCompositeVISol (finiteSumOp F) g zStar) (hproper : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hlsc : LowerSemicontinuous g) (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ min (1 / (2 * μ * (n : ℝ))) (1 / (6 * L))) (z₀ : H) (S : ℕ) :
    rrExtragradExpect F g γ z₀ S (fun z ↦ ‖z - zStar‖ ^ 2) ≤
      (1 - γ * μ / 2) ^ (S * n) * ‖z₀ - zStar‖ ^ 2 + 256 * γ * (n : ℝ) ^ 2 * σStar ^ 2 / μ :=
  (pmfExpect_mono (rrSamplePMF n S) fun πs ↦
    rrExtragradDet_norm_sq_le hn hL hμ_pos hμ hσ hzStar hproper hconv hlsc hγ_pos hγ_le
      z₀ S πs).trans_eq (pmfExpect_const _ _)
/-- Convergence in expectation for Shuffle Once Extragradient after `S` epochs (`n ≥ 1`). -/
theorem soExtragrad_convergence (hn : 0 < n) (hL : IsComponentLipschitz F L) (hμ_pos : 0 < μ)
    (hμ : IsComponentStronglyMonotone F μ) (hσ : IsBoundedAtSol F zStar σStar)
    (hzStar : IsCompositeVISol (finiteSumOp F) g zStar) (hproper : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hlsc : LowerSemicontinuous g) (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ min (1 / (2 * μ * (n : ℝ))) (1 / (6 * L))) (z₀ : H) (S : ℕ) :
    soExtragradExpect F g γ z₀ S (fun z ↦ ‖z - zStar‖ ^ 2) ≤
      (1 - γ * μ / 2) ^ (S * n) * ‖z₀ - zStar‖ ^ 2 + 256 * γ * (n : ℝ) ^ 2 * σStar ^ 2 / μ :=
  (pmfExpect_mono (uniformPermPMF n) fun π ↦
    soExtragradDet_norm_sq_le hn hL hμ_pos hμ hσ hzStar hproper hconv hlsc hγ_pos hγ_le
      z₀ π S).trans_eq (pmfExpect_const _ _)
end MultiEpochConvergence
end ConvergenceProof

/-! ### Stich stepsize tuning and iteration/oracle complexity bounds -/
section StichComplexity
/-- Stich stepsize schedule for `T = S * n` total Extragradient iterations. -/
@[expose] def stichExtragradStepsize (n : ℕ) (L μ σStar R₀ : ℝ) (T : ℕ) : ℝ :=
  min (min (1 / (2 * μ * (n : ℝ))) (1 / (6 * L)))
    (2 * Real.log (max 2 (μ ^ 2 * R₀ ^ 2 * (T : ℝ) / (512 * (n : ℝ) ^ 2 * σStar ^ 2))) /
      (μ * (T : ℝ)))
/-- Defining formula for `stichExtragradStepsize`. -/
theorem stichExtragradStepsize_def (n : ℕ) (L μ σStar R₀ : ℝ) (T : ℕ) :
    stichExtragradStepsize n L μ σStar R₀ T = min (min (1 / (2 * μ * (n : ℝ))) (1 / (6 * L)))
      (2 * Real.log (max 2 (μ ^ 2 * R₀ ^ 2 * (T : ℝ) / (512 * (n : ℝ) ^ 2 * σStar ^ 2))) /
        (μ * (T : ℝ))) := rfl
/-- Positivity of `stichExtragradStepsize` when `0 < n`, `0 < L`, `0 < μ`, and `0 < T`. -/
theorem stichExtragradStepsize_pos {n T : ℕ} {L μ σStar R₀ : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hμ : 0 < μ) (hT : 0 < T) :
    0 < stichExtragradStepsize n L μ σStar R₀ T := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hlog_pos : 0 < Real.log (max 2 (μ ^ 2 * R₀ ^ 2 * (T : ℝ) /
      (512 * (n : ℝ) ^ 2 * σStar ^ 2))) :=
    Real.log_pos ((by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _))
  exact lt_min (lt_min (by positivity) (by positivity)) (by positivity)
/-- `stichExtragradStepsize` always satisfies `≤ min (1 / (2 * μ * n)) (1 / (6 * L))`. -/
theorem stichExtragradStepsize_le_min (n : ℕ) (L μ σStar R₀ : ℝ) (T : ℕ) :
    stichExtragradStepsize n L μ σStar R₀ T ≤ min (1 / (2 * μ * (n : ℝ))) (1 / (6 * L)) :=
  min_le_left _ _

private lemma stich_algebraic_bound {n T : ℕ} {L μ σStar R₀ : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hμ : 0 < μ) (hσ : 0 < σStar) (hT : 0 < T) (hR₀ : 0 ≤ R₀) :
    let γ := stichExtragradStepsize n L μ σStar R₀ T
    let Λ := max 2 (μ ^ 2 * R₀ ^ 2 * (T : ℝ) / (512 * (n : ℝ) ^ 2 * σStar ^ 2))
    (1 - γ * μ / 2) ^ T * R₀ ^ 2 + 256 * γ * (n : ℝ) ^ 2 * σStar ^ 2 / μ ≤
      Real.exp (-(min (1 / (2 * μ * (n : ℝ))) (1 / (6 * L)) * μ * (T : ℝ) / 2)) * R₀ ^ 2 +
        512 * (n : ℝ) ^ 2 * σStar ^ 2 * (1 + Real.log Λ) / (μ ^ 2 * (T : ℝ)) := by
  intro γ Λ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  set γ_max : ℝ := min (1 / (2 * μ * (n : ℝ))) (1 / (6 * L))
  have hΛ_pos : 0 < Λ := (by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _)
  set γ_stich : ℝ := 2 * Real.log Λ / (μ * (T : ℝ))
  have hγ_def : γ = min γ_max γ_stich := rfl
  have hγ_pos : 0 < γ := stichExtragradStepsize_pos hn hL hμ hT
  have hγ_le_stich : γ ≤ γ_stich := min_le_right _ _
  obtain ⟨_, hx_le_q, _⟩ := stepsize_mul_bounds hn hμ hγ_pos (min_le_left _ _)
  have hpow_exp : (1 - γ * μ / 2) ^ T ≤ Real.exp (-(γ * μ * (T : ℝ) / 2)) := by
    have h1 : 1 - γ * μ / 2 ≤ Real.exp (-(γ * μ / 2)) := by
      linarith [Real.add_one_le_exp (-(γ * μ / 2))]
    exact ((pow_le_pow_left₀ (by linarith) h1 T).trans_eq (Real.exp_nat_mul _ T).symm).trans_eq
      (by ring_nf)
  have hterm2 : 256 * γ * (n : ℝ) ^ 2 * σStar ^ 2 / μ ≤
      512 * (n : ℝ) ^ 2 * σStar ^ 2 * Real.log Λ / (μ ^ 2 * (T : ℝ)) :=
    (show 256 * γ * (n : ℝ) ^ 2 * σStar ^ 2 / μ ≤ 256 * γ_stich * (n : ℝ) ^ 2 * σStar ^ 2 / μ by
      gcongr).trans_eq (by simp only [γ_stich]; field_simp [hμ.ne', hT_pos.ne']; ring)
  have hsplit : 512 * (n : ℝ) ^ 2 * σStar ^ 2 * (1 + Real.log Λ) / (μ ^ 2 * (T : ℝ)) =
      512 * (n : ℝ) ^ 2 * σStar ^ 2 / (μ ^ 2 * (T : ℝ)) +
        512 * (n : ℝ) ^ 2 * σStar ^ 2 * Real.log Λ / (μ ^ 2 * (T : ℝ)) := by ring
  rcases le_total γ_max γ_stich with hcase | hcase
  · have hterm1 : (1 - γ * μ / 2) ^ T * R₀ ^ 2 ≤
        Real.exp (-(γ_max * μ * (T : ℝ) / 2)) * R₀ ^ 2 := by
      have hγ_eq : γ = γ_max := hγ_def.trans (min_eq_left hcase)
      rw [← hγ_eq]; exact mul_le_mul_of_nonneg_right hpow_exp (sq_nonneg R₀)
    linarith [show (0 : ℝ) ≤ 512 * (n : ℝ) ^ 2 * σStar ^ 2 / (μ ^ 2 * (T : ℝ)) by positivity]
  · have hexp_stich : Real.exp (-(γ * μ * (T : ℝ) / 2)) = Λ⁻¹ := by
      rw [show -(γ * μ * (T : ℝ) / 2) = -Real.log Λ by
        rw [hγ_def, min_eq_right hcase]; simp only [γ_stich]; field_simp [hμ.ne', hT_pos.ne'],
        Real.exp_neg, Real.exp_log hΛ_pos]
    have hR_div_Λ : R₀ ^ 2 * Λ⁻¹ ≤ 512 * (n : ℝ) ^ 2 * σStar ^ 2 / (μ ^ 2 * (T : ℝ)) := by
      rcases eq_or_lt_of_le hR₀ with rfl | hR_pos
      · rw [zero_pow two_ne_zero, zero_mul]; positivity
      · exact (mul_le_mul_of_nonneg_left
          ((inv_le_inv₀ hΛ_pos (by positivity)).2 (le_max_right _ _)) (sq_nonneg R₀)).trans_eq
          (by field_simp [hμ.ne', hT_pos.ne', hn_pos.ne', hσ.ne', hR_pos.ne'])
    have hterm1 : (1 - γ * μ / 2) ^ T * R₀ ^ 2 ≤
        512 * (n : ℝ) ^ 2 * σStar ^ 2 / (μ ^ 2 * (T : ℝ)) :=
      ((mul_le_mul_of_nonneg_right hpow_exp (sq_nonneg R₀)).trans_eq
        (by rw [hexp_stich, mul_comm])).trans hR_div_Λ
    linarith [show (0 : ℝ) ≤ Real.exp (-(γ_max * μ * (T : ℝ) / 2)) * R₀ ^ 2 by positivity]

private lemma stich_budget_implies_eps {n T : ℕ} {L μ σStar R₀ ε : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hμ : 0 < μ) (hσ : 0 < σStar) (hT : 0 < T)
    (hR₀ : 0 ≤ R₀) (hε : 0 < ε)
    (hbudget : max (4 * (n : ℝ)) (12 * L / μ) * Real.log (max 2 (2 * R₀ ^ 2 / ε)) +
        2048 * (n : ℝ) ^ 2 * σStar ^ 2 *
          (1 + Real.log (max 2 (4 * R₀ ^ 2 / ε))) / (μ ^ 2 * ε) ≤ (T : ℝ)) :
    let γ := stichExtragradStepsize n L μ σStar R₀ T
    (1 - γ * μ / 2) ^ T * R₀ ^ 2 + 256 * γ * (n : ℝ) ^ 2 * σStar ^ 2 / μ ≤ ε := by
  intro γ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hbase := stich_algebraic_bound hn hL hμ hσ hT hR₀
  set γ_max : ℝ := min (1 / (2 * μ * (n : ℝ))) (1 / (6 * L))
  set Λ : ℝ := max 2 (μ ^ 2 * R₀ ^ 2 * (T : ℝ) / (512 * (n : ℝ) ^ 2 * σStar ^ 2))
  set κ : ℝ := max (4 * (n : ℝ)) (12 * L / μ)
  have hκ_pos : 0 < κ := (by positivity : (0 : ℝ) < 4 * (n : ℝ)).trans_le (le_max_left _ _)
  set K : ℝ := 512 * (n : ℝ) ^ 2 * σStar ^ 2 / μ ^ 2
  have hK_pos : 0 < K := by positivity
  set M₁ : ℝ := max 2 (2 * R₀ ^ 2 / ε)
  set M₂ : ℝ := max 2 (4 * R₀ ^ 2 / ε)
  have hM₂_pos : 0 < M₂ := (by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _)
  have hlog_M₁_pos : 0 < Real.log M₁ :=
    Real.log_pos ((by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _))
  have hlog_M₂_pos : 0 < Real.log M₂ :=
    Real.log_pos ((by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _))
  have hT_ge1 : κ * Real.log M₁ ≤ (T : ℝ) := by
    linarith [show (0 : ℝ) ≤ 2048 * (n : ℝ) ^ 2 * σStar ^ 2 * (1 + Real.log M₂) / (μ ^ 2 * ε) by
      positivity]
  have hT_ge2 : 4 * K * (1 + Real.log M₂) / ε ≤ (T : ℝ) := by
    have heq : 4 * K * (1 + Real.log M₂) / ε =
        2048 * (n : ℝ) ^ 2 * σStar ^ 2 * (1 + Real.log M₂) / (μ ^ 2 * ε) := by
      simp only [K]; field_simp [hμ.ne', hε.ne']; ring
    linarith [show (0 : ℝ) ≤ κ * Real.log M₁ by positivity]
  have hpart1 : Real.exp (-(γ_max * μ * (T : ℝ) / 2)) * R₀ ^ 2 ≤ ε / 2 := by
    rcases eq_or_lt_of_le hR₀ with rfl | hR_pos
    · rw [zero_pow two_ne_zero, mul_zero]; positivity
    · have hκ_inv : γ_max * μ / 2 = κ⁻¹ := by
        simp only [γ_max, κ]
        rw [mul_div_assoc, min_mul_of_nonneg _ _ (by positivity),
          show (1 / (2 * μ * (n : ℝ))) * (μ / 2) = (4 * (n : ℝ))⁻¹ by
            field_simp [hμ.ne', hn_pos.ne']; ring,
          show (1 / (6 * L)) * (μ / 2) = (12 * L / μ)⁻¹ by field_simp [hL.ne', hμ.ne']; ring]
        rcases le_total (4 * (n : ℝ)) (12 * L / μ) with hle | hle
        · rw [max_eq_right hle, min_eq_right ((inv_le_inv₀ (by positivity) (by positivity)).2 hle)]
        · rw [max_eq_left hle, min_eq_left ((inv_le_inv₀ (by positivity) (by positivity)).2 hle)]
      have hexp_le : -(γ_max * μ * (T : ℝ) / 2) ≤ Real.log (ε / (2 * R₀ ^ 2)) := by
        have hdiv : Real.log (2 * R₀ ^ 2 / ε) ≤ (T : ℝ) * κ⁻¹ :=
          (Real.log_le_log (by positivity) (le_max_right _ _)).trans
            (div_eq_mul_inv (T : ℝ) κ ▸ (le_div_iff₀' hκ_pos).2 hT_ge1)
        rw [show γ_max * μ * (T : ℝ) / 2 = (T : ℝ) * (γ_max * μ / 2) by ring, hκ_inv]
        linarith [show -Real.log (2 * R₀ ^ 2 / ε) = Real.log (ε / (2 * R₀ ^ 2)) by
          rw [← Real.log_inv, inv_div]]
      exact ((mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hexp_le) (sq_nonneg R₀)).trans_eq
        (by rw [Real.exp_log (by positivity)])).trans_eq (by field_simp [hR_pos.ne'])
  have hpart2 : 512 * (n : ℝ) ^ 2 * σStar ^ 2 * (1 + Real.log Λ) / (μ ^ 2 * (T : ℝ)) ≤
      ε / 2 := by
    rw [show 512 * (n : ℝ) ^ 2 * σStar ^ 2 * (1 + Real.log Λ) / (μ ^ 2 * (T : ℝ)) =
        K * (1 + Real.log Λ) / (T : ℝ) by simp only [K]; field_simp [hμ.ne', hT_pos.ne']]
    have hΛ_eq : Λ = max 2 (R₀ ^ 2 * (T : ℝ) / K) := by
      simp only [Λ, K]; congr 1; field_simp [hμ.ne', hn_pos.ne', hσ.ne']
    have hsplit_Λ : K * (1 + Real.log Λ) / (T : ℝ) ≤
        ε / 4 + K * (1 + Real.log M₂) / (T : ℝ) := by
      rw [hΛ_eq]
      rcases le_or_gt (R₀ ^ 2 * (T : ℝ) / K) 2 with hle2 | hgt2
      · rw [max_eq_left hle2]
        have hlog2 : Real.log 2 ≤ Real.log M₂ := Real.log_le_log (by norm_num) (le_max_left _ _)
        have hle_t : K * (1 + Real.log 2) / (T : ℝ) ≤ K * (1 + Real.log M₂) / (T : ℝ) := by gcongr
        linarith
      · rw [max_eq_right hgt2.le]
        set X : ℝ := R₀ ^ 2 * (T : ℝ) / K
        have hX_pos : 0 < X := by linarith
        have hlog_ineq : 1 + Real.log X ≤ X / M₂ + (1 + Real.log M₂) := by
          have hsub := Real.log_le_sub_one_of_pos (div_pos hX_pos hM₂_pos)
          rw [Real.log_div hX_pos.ne' hM₂_pos.ne'] at hsub; linarith
        have hmul_KT : K * (1 + Real.log X) / (T : ℝ) ≤
            R₀ ^ 2 / M₂ + K * (1 + Real.log M₂) / (T : ℝ) := by
          have hm := mul_le_mul_of_nonneg_left hlog_ineq (div_nonneg hK_pos.le hT_pos.le)
          have h1 : K / (T : ℝ) * (1 + Real.log X) = K * (1 + Real.log X) / (T : ℝ) :=
            div_mul_eq_mul_div _ _ _
          have h2 : K / (T : ℝ) * (X / M₂ + (1 + Real.log M₂)) =
              R₀ ^ 2 / M₂ + K * (1 + Real.log M₂) / (T : ℝ) := by
            simp only [X]; field_simp [hK_pos.ne', hT_pos.ne', hM₂_pos.ne']
          linarith
        have hR_M₂ : R₀ ^ 2 / M₂ ≤ ε / 4 := by
          rcases eq_or_lt_of_le hR₀ with rfl | hR_pos
          · rw [zero_pow two_ne_zero, zero_div]; positivity
          · rw [div_le_iff₀ hM₂_pos]
            have hm := mul_le_mul_of_nonneg_left (le_max_right 2 (4 * R₀ ^ 2 / ε))
              (by positivity : 0 ≤ ε / 4)
            have hc : ε / 4 * (4 * R₀ ^ 2 / ε) = R₀ ^ 2 := by field_simp [hε.ne']
            linarith
        linarith
    have hKM₂_le : K * (1 + Real.log M₂) / (T : ℝ) ≤ ε / 4 := by
      rw [div_le_iff₀ hT_pos]
      have hm := mul_le_mul_of_nonneg_left hT_ge2 (by positivity : 0 ≤ ε / 4)
      have hc : ε / 4 * (4 * K * (1 + Real.log M₂) / ε) = K * (1 + Real.log M₂) := by
        field_simp [hε.ne']
      linarith
    linarith
  linarith

section StichConvergence
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {n S : ℕ} {F : Fin n → H → H} {g : H → EReal} {L μ σStar : ℝ} {zStar : H}

private lemma det_stich_rate (hn : 0 < n) (hS : 0 < S) (hL : IsComponentLipschitz F L)
    (hμ_pos : 0 < μ) (hμ : IsComponentStronglyMonotone F μ) (hσ_pos : 0 < σStar)
    (hσ : IsBoundedAtSol F zStar σStar) (hzStar : IsCompositeVISol (finiteSumOp F) g zStar)
    (hproper : TauCeti.IsProper g) (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (z₀ : H) (πs : Fin S → Equiv.Perm (Fin n)) :
    let T := S * n; let R₀ := ‖z₀ - zStar‖
    let γ := stichExtragradStepsize n L μ σStar R₀ T
    let Λ := max 2 (μ ^ 2 * R₀ ^ 2 * (T : ℝ) / (512 * (n : ℝ) ^ 2 * σStar ^ 2))
    ‖rrExtragradDet F g γ z₀ S πs - zStar‖ ^ 2 ≤
      Real.exp (-(min (1 / (2 * μ * (n : ℝ))) (1 / (6 * L)) * μ * (T : ℝ) / 2)) * R₀ ^ 2 +
        512 * (n : ℝ) ^ 2 * σStar ^ 2 * (1 + Real.log Λ) / (μ ^ 2 * (T : ℝ)) := by
  intro T R₀ γ Λ
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · rw [Subsingleton.elim (rrExtragradDet F g γ z₀ S πs - zStar) 0, norm_zero, zero_pow two_ne_zero]
    have hlog_pos : 0 < Real.log Λ :=
      Real.log_pos ((by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _))
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 (Nat.mul_pos hS hn)
    positivity
  · have hL_pos : 0 < L :=
      hμ_pos.trans_le (le_of_isComponentLipschitz_of_isComponentStronglyMonotone hn hL hμ)
    have hT : 0 < T := Nat.mul_pos hS hn
    exact (rrExtragradDet_norm_sq_le hn hL hμ_pos hμ hσ hzStar hproper hconv hlsc
      (stichExtragradStepsize_pos hn hL_pos hμ_pos hT)
      (stichExtragradStepsize_le_min n L μ σStar R₀ T) z₀ S πs).trans
      (stich_algebraic_bound hn hL_pos hμ_pos hσ_pos hT (norm_nonneg _))

private lemma det_stich_complexity (hn : 0 < n) {ε : ℝ}
    (hL : IsComponentLipschitz F L) (hμ_pos : 0 < μ) (hμ : IsComponentStronglyMonotone F μ)
    (hσ_pos : 0 < σStar) (hσ : IsBoundedAtSol F zStar σStar)
    (hzStar : IsCompositeVISol (finiteSumOp F) g zStar) (hproper : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hlsc : LowerSemicontinuous g)
    (z₀ : H) (hε : 0 < ε)
    (hbudget : max (4 * (n : ℝ)) (12 * L / μ) * Real.log (max 2 (2 * ‖z₀ - zStar‖ ^ 2 / ε)) +
        2048 * (n : ℝ) ^ 2 * σStar ^ 2 *
          (1 + Real.log (max 2 (4 * ‖z₀ - zStar‖ ^ 2 / ε))) / (μ ^ 2 * ε) ≤ ((S * n : ℕ) : ℝ))
    (πs : Fin S → Equiv.Perm (Fin n)) :
    let γ := stichExtragradStepsize n L μ σStar ‖z₀ - zStar‖ (S * n)
    ‖rrExtragradDet F g γ z₀ S πs - zStar‖ ^ 2 ≤ ε := by
  intro γ
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · rw [Subsingleton.elim (rrExtragradDet F g γ z₀ S πs - zStar) 0, norm_zero, zero_pow two_ne_zero]
    exact hε.le
  · have hL_pos : 0 < L :=
      hμ_pos.trans_le (le_of_isComponentLipschitz_of_isComponentStronglyMonotone hn hL hμ)
    have hlog₁ : 0 < Real.log (max 2 (2 * ‖z₀ - zStar‖ ^ 2 / ε)) :=
      Real.log_pos ((by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _))
    have hlog₂ : 0 < Real.log (max 2 (4 * ‖z₀ - zStar‖ ^ 2 / ε)) :=
      Real.log_pos ((by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _))
    have hκ : (0 : ℝ) < max (4 * (n : ℝ)) (12 * L / μ) :=
      (by positivity : (0 : ℝ) < 4 * (n : ℝ)).trans_le (le_max_left _ _)
    have hSn_pos : 0 < ((S * n : ℕ) : ℝ) := by
      have hpos : 0 < max (4 * (n : ℝ)) (12 * L / μ) *
          Real.log (max 2 (2 * ‖z₀ - zStar‖ ^ 2 / ε)) +
          2048 * (n : ℝ) ^ 2 * σStar ^ 2 *
            (1 + Real.log (max 2 (4 * ‖z₀ - zStar‖ ^ 2 / ε))) / (μ ^ 2 * ε) := by positivity
      exact hpos.trans_le hbudget
    have hT : 0 < S * n := Nat.cast_pos.1 hSn_pos
    exact (rrExtragradDet_norm_sq_le hn hL hμ_pos hμ hσ hzStar hproper hconv hlsc
      (stichExtragradStepsize_pos hn hL_pos hμ_pos hT)
      (stichExtragradStepsize_le_min n L μ σStar ‖z₀ - zStar‖ (S * n)) z₀ S πs).trans
      (stich_budget_implies_eps hn hL_pos hμ_pos hσ_pos hT (norm_nonneg _) hε hbudget)

/-- Non-asymptotic Stich rate for Random Reshuffling Extragradient after `S` epochs. -/
theorem rrExtragrad_stich_rate (hn : 0 < n) (hS : 0 < S) (hL : IsComponentLipschitz F L)
    (hμ_pos : 0 < μ) (hμ : IsComponentStronglyMonotone F μ) (hσ_pos : 0 < σStar)
    (hσ : IsBoundedAtSol F zStar σStar) (hzStar : IsCompositeVISol (finiteSumOp F) g zStar)
    (hproper : TauCeti.IsProper g) (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (z₀ : H) :
    let T := S * n; let R₀ := ‖z₀ - zStar‖
    let γ := stichExtragradStepsize n L μ σStar R₀ T
    let Λ := max 2 (μ ^ 2 * R₀ ^ 2 * (T : ℝ) / (512 * (n : ℝ) ^ 2 * σStar ^ 2))
    rrExtragradExpect F g γ z₀ S (fun z ↦ ‖z - zStar‖ ^ 2) ≤
      Real.exp (-(min (1 / (2 * μ * (n : ℝ))) (1 / (6 * L)) * μ * (T : ℝ) / 2)) * R₀ ^ 2 +
        512 * (n : ℝ) ^ 2 * σStar ^ 2 * (1 + Real.log Λ) / (μ ^ 2 * (T : ℝ)) := by
  intro T R₀ γ Λ
  exact (pmfExpect_mono (rrSamplePMF n S) fun πs ↦
    det_stich_rate hn hS hL hμ_pos hμ hσ_pos hσ hzStar hproper hconv hlsc z₀ πs).trans_eq
    (pmfExpect_const _ _)

/-- Non-asymptotic Stich rate for Shuffle Once Extragradient after `S` epochs. -/
theorem soExtragrad_stich_rate (hn : 0 < n) (hS : 0 < S) (hL : IsComponentLipschitz F L)
    (hμ_pos : 0 < μ) (hμ : IsComponentStronglyMonotone F μ) (hσ_pos : 0 < σStar)
    (hσ : IsBoundedAtSol F zStar σStar) (hzStar : IsCompositeVISol (finiteSumOp F) g zStar)
    (hproper : TauCeti.IsProper g) (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (z₀ : H) :
    let T := S * n; let R₀ := ‖z₀ - zStar‖
    let γ := stichExtragradStepsize n L μ σStar R₀ T
    let Λ := max 2 (μ ^ 2 * R₀ ^ 2 * (T : ℝ) / (512 * (n : ℝ) ^ 2 * σStar ^ 2))
    soExtragradExpect F g γ z₀ S (fun z ↦ ‖z - zStar‖ ^ 2) ≤
      Real.exp (-(min (1 / (2 * μ * (n : ℝ))) (1 / (6 * L)) * μ * (T : ℝ) / 2)) * R₀ ^ 2 +
        512 * (n : ℝ) ^ 2 * σStar ^ 2 * (1 + Real.log Λ) / (μ ^ 2 * (T : ℝ)) := by
  intro T R₀ γ Λ
  refine (pmfExpect_mono (uniformPermPMF n) fun π ↦ ?_).trans_eq (pmfExpect_const _ _)
  rw [soExtragradDet_eq_rrExtragradDet]
  exact det_stich_rate hn hS hL hμ_pos hμ hσ_pos hσ hzStar hproper hconv hlsc z₀ (fun _ ↦ π)

/-- Iteration and oracle complexity bound for Random Reshuffling Extragradient. -/
theorem rrExtragrad_stich_complexity (hn : 0 < n) {ε : ℝ}
    (hL : IsComponentLipschitz F L) (hμ_pos : 0 < μ) (hμ : IsComponentStronglyMonotone F μ)
    (hσ_pos : 0 < σStar) (hσ : IsBoundedAtSol F zStar σStar)
    (hzStar : IsCompositeVISol (finiteSumOp F) g zStar) (hproper : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hlsc : LowerSemicontinuous g)
    (z₀ : H) (hε : 0 < ε)
    (hbudget : max (4 * (n : ℝ)) (12 * L / μ) * Real.log (max 2 (2 * ‖z₀ - zStar‖ ^ 2 / ε)) +
        2048 * (n : ℝ) ^ 2 * σStar ^ 2 *
          (1 + Real.log (max 2 (4 * ‖z₀ - zStar‖ ^ 2 / ε))) / (μ ^ 2 * ε) ≤ ((S * n : ℕ) : ℝ)) :
    let γ := stichExtragradStepsize n L μ σStar ‖z₀ - zStar‖ (S * n)
    rrExtragradExpect F g γ z₀ S (fun z ↦ ‖z - zStar‖ ^ 2) ≤ ε ∧
      egOracleCalls S n = 2 * (S * n) := by
  intro γ
  exact ⟨(pmfExpect_mono (rrSamplePMF n S) fun πs ↦
    det_stich_complexity hn hL hμ_pos hμ hσ_pos hσ hzStar hproper hconv hlsc z₀ hε hbudget
      πs).trans_eq (pmfExpect_const _ _), rfl⟩

/-- Iteration and oracle complexity bound for Shuffle Once Extragradient. -/
theorem soExtragrad_stich_complexity (hn : 0 < n) {ε : ℝ}
    (hL : IsComponentLipschitz F L) (hμ_pos : 0 < μ) (hμ : IsComponentStronglyMonotone F μ)
    (hσ_pos : 0 < σStar) (hσ : IsBoundedAtSol F zStar σStar)
    (hzStar : IsCompositeVISol (finiteSumOp F) g zStar) (hproper : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hlsc : LowerSemicontinuous g)
    (z₀ : H) (hε : 0 < ε)
    (hbudget : max (4 * (n : ℝ)) (12 * L / μ) * Real.log (max 2 (2 * ‖z₀ - zStar‖ ^ 2 / ε)) +
        2048 * (n : ℝ) ^ 2 * σStar ^ 2 *
          (1 + Real.log (max 2 (4 * ‖z₀ - zStar‖ ^ 2 / ε))) / (μ ^ 2 * ε) ≤ ((S * n : ℕ) : ℝ)) :
    let γ := stichExtragradStepsize n L μ σStar ‖z₀ - zStar‖ (S * n)
    soExtragradExpect F g γ z₀ S (fun z ↦ ‖z - zStar‖ ^ 2) ≤ ε ∧
      egOracleCalls S n = 2 * (S * n) := by
  intro γ
  refine ⟨(pmfExpect_mono (uniformPermPMF n) fun π ↦ ?_).trans_eq (pmfExpect_const _ _), rfl⟩
  rw [soExtragradDet_eq_rrExtragradDet]
  exact det_stich_complexity hn hL hμ_pos hμ hσ_pos hσ hzStar hproper hconv hlsc z₀ hε
    hbudget (fun _ ↦ π)

end StichConvergence
end StichComplexity

/-! ### Tikhonov regularization reduction for monotone finite-sum variational inequalities -/

section TikhonovMonotone
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Componentwise monotonicity implies monotonicity of `finiteSumOp F` for `0 < n`. -/
theorem IsComponentMonotone.finiteSumOp {n : ℕ} {F : Fin n → H → H} (hn : 0 < n)
    (hmono : IsComponentMonotone F) (z₁ z₂ : H) :
    0 ≤ ⟪finiteSumOp F z₁ - finiteSumOp F z₂, z₁ - z₂⟫_ℝ := by
  have h0 : IsComponentStronglyMonotone F 0 := fun i x y ↦ by simpa using hmono i x y
  simpa using inner_finiteSumOp_sub_ge hn h0 z₁ z₂
/-- Tikhonov regularization lifts componentwise monotonicity of `F` to `μ`-strong monotonicity. -/
theorem IsComponentMonotone.isComponentStronglyMonotone_tikhonovOp {n : ℕ} {F : Fin n → H → H}
    (hmono : IsComponentMonotone F) (μ : ℝ) (z₀ : H) :
    IsComponentStronglyMonotone (fun i ↦ tikhonovOp (F i) μ z₀) μ :=
  fun i z₁ z₂ ↦ tikhonovOp_stronglyMonotone (hmono i) μ z₀ z₁ z₂
/-- Tikhonov regularization preserves componentwise Lipschitz continuity with constant `L + μ`. -/
theorem IsComponentLipschitz.tikhonovOp {n : ℕ} {F : Fin n → H → H} {L μ : ℝ}
    (hL : IsComponentLipschitz F L) (hμ : 0 ≤ μ) (z₀ : H) :
    IsComponentLipschitz (fun i ↦ tikhonovOp (F i) μ z₀) (L + μ) :=
  fun i z₁ z₂ ↦ tikhonovOp_lipschitz (hL i) hμ z₀ z₁ z₂

/-- Second-moment bound `IsBoundedAtSol` at the Tikhonov-regularized solution `zMu` derived from
`IsBoundedAtSol F zStar σStar` at an unregularized monotone solution `zStar`. -/
theorem isBoundedAtSol_tikhonovOp {n : ℕ} (hn : 0 < n) {F : Fin n → H → H} {g : H → EReal}
    {L μ σStar : ℝ} {z₀ zStar zMu : H} (hmono : IsComponentMonotone F)
    (hL : IsComponentLipschitz F L) (hμ : 0 < μ)
    (hzStar : IsCompositeVISol (finiteSumOp F) g zStar) (hσ : IsBoundedAtSol F zStar σStar)
    (hzMu : IsCompositeVISol (finiteSumOp (fun i ↦ tikhonovOp (F i) μ z₀)) g zMu) :
    IsBoundedAtSol (fun i ↦ tikhonovOp (F i) μ z₀) zMu
      (Real.sqrt (2 * σStar ^ 2 + 4 * (L ^ 2 + μ ^ 2) * ‖z₀ - zStar‖ ^ 2)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hzMu' : IsCompositeVISol (tikhonovOp (finiteSumOp F) μ z₀) g zMu := by
    rwa [← funext (finiteSumOp_tikhonovOp F hn μ z₀)]
  have hprox_sq := norm_tikhonov_sol_sub_sq_add_le (hmono.finiteSumOp hn) hμ hzStar hzMu'
  refine isBoundedAtSol_of_mean_norm_sq_le ?_
  rw [Real.sq_sqrt (by positivity)]
  have hpt : ∀ i : Fin n, ‖tikhonovOp (F i) μ z₀ zMu‖ ^ 2 ≤
      2 * ‖F i zStar‖ ^ 2 + 4 * (L ^ 2 + μ ^ 2) * ‖z₀ - zStar‖ ^ 2 := fun i ↦ by
    rw [show tikhonovOp (F i) μ z₀ zMu = F i zStar + ((F i zMu - F i zStar) + μ • (zMu - z₀)) by
      simp only [tikhonovOp_def]; module]
    have h1 := norm_add_sq_le_two_mul (F i zStar) ((F i zMu - F i zStar) + μ • (zMu - z₀))
    have h2 := norm_add_sq_le_two_mul (F i zMu - F i zStar) (μ • (zMu - z₀))
    rw [norm_smul, Real.norm_of_nonneg hμ.le, mul_pow] at h2
    have hlip := hL.norm_sub_sq_le i zMu zStar
    have hm := mul_le_mul_of_nonneg_left hprox_sq (by positivity : 0 ≤ L ^ 2 + μ ^ 2)
    nlinarith [sq_nonneg L, sq_nonneg μ, sq_nonneg ‖zMu - zStar‖, sq_nonneg ‖zMu - z₀‖]
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, ‖tikhonovOp (F i) μ z₀ zMu‖ ^ 2
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (2 * ‖F i zStar‖ ^ 2 + 4 * (L ^ 2 + μ ^ 2) * ‖z₀ - zStar‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt i) (inv_nonneg.2 hn_pos.le)
    _ = 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖F i zStar‖ ^ 2) +
          4 * (L ^ 2 + μ ^ 2) * ‖z₀ - zStar‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; field_simp [hn_pos.ne']
    _ ≤ 2 * σStar ^ 2 + 4 * (L ^ 2 + μ ^ 2) * ‖z₀ - zStar‖ ^ 2 := by linarith [hσ.mean_norm_sq_le]

section CompleteSpace
variable [CompleteSpace H]
variable {n : ℕ} {F : Fin n → H → H} {g : H → EReal} {L μ σStar γ : ℝ} {z₀ zStar zMu : H}

private lemma tikhonov_det_norm_sq_le (hn : 0 < n) (hmono : IsComponentMonotone F)
    (hL : IsComponentLipschitz F L) (hμ : 0 < μ)
    (hzStar : IsCompositeVISol (finiteSumOp F) g zStar) (hσ : IsBoundedAtSol F zStar σStar)
    (hzMu : IsCompositeVISol (finiteSumOp (fun i ↦ tikhonovOp (F i) μ z₀)) g zMu)
    (hproper : TauCeti.IsProper g) (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ min (1 / (2 * μ * (n : ℝ))) (1 / (6 * (L + μ)))) (S : ℕ)
    (πs : Fin S → Equiv.Perm (Fin n)) :
    ‖rrExtragradDet (fun i ↦ tikhonovOp (F i) μ z₀) g γ z₀ S πs - zMu‖ ^ 2 ≤
      (1 - γ * μ / 2) ^ (S * n) * ‖z₀ - zStar‖ ^ 2 +
        256 * γ * (n : ℝ) ^ 2 * (2 * σStar ^ 2 + 4 * (L ^ 2 + μ ^ 2) * ‖z₀ - zStar‖ ^ 2) / μ := by
  have hdet := rrExtragradDet_norm_sq_le hn (hL.tikhonovOp hμ.le z₀) hμ
    (hmono.isComponentStronglyMonotone_tikhonovOp μ z₀)
    (isBoundedAtSol_tikhonovOp hn hmono hL hμ hzStar hσ hzMu) hzMu hproper hconv hlsc
    hγ_pos hγ_le z₀ S πs
  rw [Real.sq_sqrt (by positivity)] at hdet
  have hzMu' : IsCompositeVISol (tikhonovOp (finiteSumOp F) μ z₀) g zMu := by
    rwa [← funext (finiteSumOp_tikhonovOp F hn μ z₀)]
  have hprox_sq := norm_tikhonov_sol_sub_sq_add_le (hmono.finiteSumOp hn) hμ hzStar hzMu'
  have hz0_mu : ‖z₀ - zMu‖ ^ 2 ≤ ‖z₀ - zStar‖ ^ 2 := by
    rw [norm_sub_rev z₀ zMu]; linarith [sq_nonneg ‖zMu - zStar‖]
  obtain ⟨_, hx_le_q, _⟩ := stepsize_mul_bounds hn hμ hγ_pos hγ_le
  linarith [mul_le_mul_of_nonneg_left hz0_mu
    (pow_nonneg (show 0 ≤ 1 - γ * μ / 2 by linarith) (S * n))]

/-- Random Reshuffling Extragradient convergence on `fun i ↦ tikhonovOp (F i) μ z₀`. -/
theorem tikhonov_rrExtragrad_convergence (hn : 0 < n) (hmono : IsComponentMonotone F)
    (hL : IsComponentLipschitz F L) (hμ : 0 < μ)
    (hzStar : IsCompositeVISol (finiteSumOp F) g zStar) (hσ : IsBoundedAtSol F zStar σStar)
    (hzMu : IsCompositeVISol (finiteSumOp (fun i ↦ tikhonovOp (F i) μ z₀)) g zMu)
    (hproper : TauCeti.IsProper g) (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ min (1 / (2 * μ * (n : ℝ))) (1 / (6 * (L + μ)))) (S : ℕ) :
    rrExtragradExpect (fun i ↦ tikhonovOp (F i) μ z₀) g γ z₀ S (fun z ↦ ‖z - zMu‖ ^ 2) ≤
      (1 - γ * μ / 2) ^ (S * n) * ‖z₀ - zStar‖ ^ 2 +
        256 * γ * (n : ℝ) ^ 2 * (2 * σStar ^ 2 + 4 * (L ^ 2 + μ ^ 2) * ‖z₀ - zStar‖ ^ 2) / μ :=
  (pmfExpect_mono (rrSamplePMF n S) fun πs ↦
    tikhonov_det_norm_sq_le hn hmono hL hμ hzStar hσ hzMu hproper hconv hlsc hγ_pos hγ_le
      S πs).trans_eq (pmfExpect_const _ _)

/-- Shuffle Once Extragradient convergence on `fun i ↦ tikhonovOp (F i) μ z₀`. -/
theorem tikhonov_soExtragrad_convergence (hn : 0 < n) (hmono : IsComponentMonotone F)
    (hL : IsComponentLipschitz F L) (hμ : 0 < μ)
    (hzStar : IsCompositeVISol (finiteSumOp F) g zStar) (hσ : IsBoundedAtSol F zStar σStar)
    (hzMu : IsCompositeVISol (finiteSumOp (fun i ↦ tikhonovOp (F i) μ z₀)) g zMu)
    (hproper : TauCeti.IsProper g) (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ min (1 / (2 * μ * (n : ℝ))) (1 / (6 * (L + μ)))) (S : ℕ) :
    soExtragradExpect (fun i ↦ tikhonovOp (F i) μ z₀) g γ z₀ S (fun z ↦ ‖z - zMu‖ ^ 2) ≤
      (1 - γ * μ / 2) ^ (S * n) * ‖z₀ - zStar‖ ^ 2 +
        256 * γ * (n : ℝ) ^ 2 * (2 * σStar ^ 2 + 4 * (L ^ 2 + μ ^ 2) * ‖z₀ - zStar‖ ^ 2) / μ :=
  (pmfExpect_mono (uniformPermPMF n) fun π ↦ by
    rw [soExtragradDet_eq_rrExtragradDet]
    exact tikhonov_det_norm_sq_le hn hmono hL hμ hzStar hσ hzMu hproper hconv hlsc hγ_pos hγ_le
      S (fun _ ↦ π)).trans_eq (pmfExpect_const _ _)

/-- Monotone regularization trick with `μ = ε / D`: unique regularized solution `zMu` within `D`
of `zStar` with variational residual `(ε / (2 * D)) * ‖u - z₀‖ ^ 2`, and both Random Reshuffling
and Shuffle Once achieve `E[‖z_S^n - zMu‖ ^ 2] ≤ ε / 2` under the explicit
$\widetilde{\mathcal{O}}((n + LD/\varepsilon)\log(D^2/\varepsilon) +
D^2 n^2 \hat{\sigma}_*^2 / \varepsilon^3)$ iteration budget. -/
theorem tikhonov_extragrad_complexity {S : ℕ} (hn : 0 < n) {D ε : ℝ}
    (hmono : IsComponentMonotone F) (hL : IsComponentLipschitz F L)
    (hzStar : IsCompositeVISol (finiteSumOp F) g zStar) (hσ : IsBoundedAtSol F zStar σStar)
    (hproper : TauCeti.IsProper g) (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hD_pos : 0 < D) (hD : ‖z₀ - zStar‖ ≤ D) (hε : 0 < ε)
    (hbudget :
      let σHatSq := 2 * σStar ^ 2 + 4 * (L ^ 2 + (ε / D) ^ 2) * D ^ 2
      max (4 * (n : ℝ)) (12 * (L + ε / D) * D / ε) * Real.log (max 2 (4 * D ^ 2 / ε)) +
        4096 * (n : ℝ) ^ 2 * D ^ 2 * σHatSq *
          (1 + Real.log (max 2 (8 * D ^ 2 / ε))) / ε ^ 3 ≤ ((S * n : ℕ) : ℝ)) :
    let μ := ε / D; let FHat : Fin n → H → H := fun i ↦ tikhonovOp (F i) μ z₀
    let σHat := Real.sqrt (2 * σStar ^ 2 + 4 * (L ^ 2 + μ ^ 2) * D ^ 2)
    ∃! zMu : H, IsCompositeVISol (finiteSumOp FHat) g zMu ∧ ‖zMu - zStar‖ ≤ D ∧
      (∀ u : H, g u ≠ ⊥ → g u ≠ ⊤ →
        ⟪finiteSumOp F zMu, zMu - u⟫_ℝ + (g zMu).toReal - (g u).toReal ≤
          (ε / (2 * D)) * ‖u - z₀‖ ^ 2) ∧
      (let γ := stichExtragradStepsize n (L + μ) μ σHat ‖z₀ - zMu‖ (S * n)
       rrExtragradExpect FHat g γ z₀ S (fun z ↦ ‖z - zMu‖ ^ 2) ≤ ε / 2 ∧
         soExtragradExpect FHat g γ z₀ S (fun z ↦ ‖z - zMu‖ ^ 2) ≤ ε / 2 ∧
         egOracleCalls S n = 2 * (S * n)) := by
  intro μ FHat σHat
  have hμ_pos : 0 < μ := div_pos hε hD_pos
  obtain ⟨zMu, hzMu, hzMu_uniq⟩ := existsUnique_isCompositeVISol_finiteSumOp hn
    (hL.tikhonovOp hμ_pos.le z₀) hμ_pos (hmono.isComponentStronglyMonotone_tikhonovOp μ z₀)
    hproper hconv hlsc
  refine ⟨zMu, ?_, fun y hy ↦ hzMu_uniq y hy.1⟩
  have hzMu' : IsCompositeVISol (tikhonovOp (finiteSumOp F) μ z₀) g zMu := by
    rwa [← funext (finiteSumOp_tikhonovOp F hn μ z₀)]
  have hprox_sq := norm_tikhonov_sol_sub_sq_add_le (hmono.finiteSumOp hn) hμ_pos hzStar hzMu'
  have hdist_le : ‖zMu - zStar‖ ≤ D :=
    (norm_tikhonov_sol_sub_le (hmono.finiteSumOp hn) hμ_pos hzStar hzMu').trans hD
  have hz0_sq : ‖z₀ - zMu‖ ^ 2 ≤ D ^ 2 := by
    rw [norm_sub_rev z₀ zMu]
    linarith [pow_le_pow_left₀ (norm_nonneg _) hD 2, sq_nonneg ‖zMu - zStar‖]
  have hres : ∀ u : H, g u ≠ ⊥ → g u ≠ ⊤ →
      ⟪finiteSumOp F zMu, zMu - u⟫_ℝ + (g zMu).toReal - (g u).toReal ≤
        (ε / (2 * D)) * ‖u - z₀‖ ^ 2 := fun u hubot hutop ↦ by
    simpa [show μ / 2 = ε / (2 * D) by simp only [μ]; ring] using
      tikhonov_sol_variational_residual_le hμ_pos.le hzMu' hubot hutop
  have hσHat_sq_pos : 0 < 2 * σStar ^ 2 + 4 * (L ^ 2 + μ ^ 2) * D ^ 2 := by
    have hμD : μ ^ 2 * D ^ 2 = ε ^ 2 := by simp only [μ]; field_simp [hD_pos.ne']
    nlinarith [sq_pos_of_pos hε, show 0 ≤ 2 * σStar ^ 2 + 4 * L ^ 2 * D ^ 2 by positivity]
  have hσHat_pos : 0 < σHat := Real.sqrt_pos.2 hσHat_sq_pos
  have hσ_D : IsBoundedAtSol FHat zMu σHat := by
    have hσ0 := isBoundedAtSol_tikhonovOp hn hmono hL hμ_pos hzStar hσ hzMu
    have hrad_le : 2 * σStar ^ 2 + 4 * (L ^ 2 + μ ^ 2) * ‖z₀ - zStar‖ ^ 2 ≤ σHat ^ 2 := by
      rw [Real.sq_sqrt hσHat_sq_pos.le]
      linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hD 2)
        (by positivity : 0 ≤ 4 * (L ^ 2 + μ ^ 2))]
    exact isBoundedAtSol_of_mean_norm_sq_le
      (hσ0.mean_norm_sq_le.trans ((Real.sq_sqrt (by positivity)).trans_le hrad_le))
  have hbudget_mu :
      max (4 * (n : ℝ)) (12 * (L + μ) / μ) *
          Real.log (max 2 (2 * ‖z₀ - zMu‖ ^ 2 / (ε / 2))) +
        2048 * (n : ℝ) ^ 2 * σHat ^ 2 *
          (1 + Real.log (max 2 (4 * ‖z₀ - zMu‖ ^ 2 / (ε / 2)))) / (μ ^ 2 * (ε / 2)) ≤
        ((S * n : ℕ) : ℝ) := by
    have h4 : 2 * ‖z₀ - zMu‖ ^ 2 / (ε / 2) ≤ 4 * D ^ 2 / ε := by
      rw [show 2 * ‖z₀ - zMu‖ ^ 2 / (ε / 2) = 4 * ‖z₀ - zMu‖ ^ 2 / ε by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz0_sq (by norm_num)) hε.le
    have h8 : 4 * ‖z₀ - zMu‖ ^ 2 / (ε / 2) ≤ 8 * D ^ 2 / ε := by
      rw [show 4 * ‖z₀ - zMu‖ ^ 2 / (ε / 2) = 8 * ‖z₀ - zMu‖ ^ 2 / ε by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz0_sq (by norm_num)) hε.le
    have hlog1 := Real.log_le_log ((by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _))
      (max_le_max le_rfl h4)
    have hlog2 := Real.log_le_log ((by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _))
      (max_le_max le_rfl h8)
    have ht1 : max (4 * (n : ℝ)) (12 * (L + μ) / μ) *
        Real.log (max 2 (2 * ‖z₀ - zMu‖ ^ 2 / (ε / 2))) ≤
        max (4 * (n : ℝ)) (12 * (L + ε / D) * D / ε) * Real.log (max 2 (4 * D ^ 2 / ε)) := by
      rw [show 12 * (L + μ) / μ = 12 * (L + ε / D) * D / ε by
        simp only [μ]; field_simp [hε.ne', hD_pos.ne']]
      exact mul_le_mul_of_nonneg_left hlog1
        ((by positivity : 0 ≤ 4 * (n : ℝ)).trans (le_max_left _ _))
    have ht2 : 2048 * (n : ℝ) ^ 2 * σHat ^ 2 *
        (1 + Real.log (max 2 (4 * ‖z₀ - zMu‖ ^ 2 / (ε / 2)))) / (μ ^ 2 * (ε / 2)) ≤
        4096 * (n : ℝ) ^ 2 * D ^ 2 *
          (2 * σStar ^ 2 + 4 * (L ^ 2 + (ε / D) ^ 2) * D ^ 2) *
          (1 + Real.log (max 2 (8 * D ^ 2 / ε))) / ε ^ 3 := by
      rw [show 2048 * (n : ℝ) ^ 2 * σHat ^ 2 *
          (1 + Real.log (max 2 (4 * ‖z₀ - zMu‖ ^ 2 / (ε / 2)))) / (μ ^ 2 * (ε / 2)) =
          4096 * (n : ℝ) ^ 2 * D ^ 2 *
            (2 * σStar ^ 2 + 4 * (L ^ 2 + (ε / D) ^ 2) * D ^ 2) *
            (1 + Real.log (max 2 (4 * ‖z₀ - zMu‖ ^ 2 / (ε / 2)))) / ε ^ 3 by
        rw [Real.sq_sqrt hσHat_sq_pos.le]; simp only [μ]; field_simp [hε.ne', hD_pos.ne']; ring]
      gcongr
    exact (add_le_add ht1 ht2).trans hbudget
  have hrr := rrExtragrad_stich_complexity hn (hL.tikhonovOp hμ_pos.le z₀) hμ_pos
    (hmono.isComponentStronglyMonotone_tikhonovOp μ z₀) hσHat_pos hσ_D hzMu hproper hconv hlsc
    z₀ (half_pos hε) hbudget_mu
  have hso := soExtragrad_stich_complexity hn (hL.tikhonovOp hμ_pos.le z₀) hμ_pos
    (hmono.isComponentStronglyMonotone_tikhonovOp μ z₀) hσHat_pos hσ_D hzMu hproper hconv hlsc
    z₀ (half_pos hε) hbudget_mu
  exact ⟨hzMu, hdist_le, hres, hrr.1, hso.1, rfl⟩

end CompleteSpace
end TikhonovMonotone
end Papers.arxiv_2509_04133
