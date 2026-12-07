module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michaël Darche, Raphaël Assier, Sébastien
   Guenneau, Bruno Lombard, Marie Touboul, "Scattering of transient waves by an interface with
   time-modulated jump conditions", arXiv:2503.23129 (v2), https://arxiv.org/abs/2503.23129.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Separation.Hausdorff

/-!
# One-Sided Spatial Limits, Jump Operator, and Mean Operator

One-sided trace operators `g^±(x₀)`, jump operator `⟦g⟧_{x₀}`, mean operator `⟪g⟫_{x₀}`, and the
product identity `⟦g h⟧_{x₀} = ⟦g⟧_{x₀} ⟪h⟫_{x₀} + ⟪g⟫_{x₀} ⟦h⟧_{x₀}` for 1D wave scattering
across an imperfect interface (`arXiv:2503.23129v2`).

## Main declarations

- `Papers.arxiv_2503_23129.HasSideLimitsAt`: existence of right and left spatial limits at `x₀`.
- `Papers.arxiv_2503_23129.rightLimit`, `leftLimit`: one-sided traces `g⁺(x₀)` and `g⁻(x₀)`.
- `Papers.arxiv_2503_23129.jumpAt`, `meanAt`: jump `⟦g⟧_{x₀}` and arithmetic mean `⟪g⟫_{x₀}`.
- `Papers.arxiv_2503_23129.jumpAt_mul`: product identity `⟦g h⟧ = ⟦g⟧ ⟪h⟫ + ⟪g⟫ ⟦h⟧`.

## Source correspondence

- `crmeca-V2_clean.tex`, Section 2.1 (Eqs. (2.2)–(2.4)).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2503_23129

open Filter Topology Set

section SideLimits

variable {E : Type*} [NormedAddCommGroup E]

/-- Existence of both right-hand (`x → x₀⁺`) and left-hand (`x → x₀⁻`) limits of `g` at `x₀`. -/
def HasSideLimitsAt (g : ℝ → E) (x₀ : ℝ) : Prop :=
  (∃ a : E, Tendsto g (𝓝[>] x₀) (𝓝 a)) ∧ (∃ b : E, Tendsto g (𝓝[<] x₀) (𝓝 b))

theorem hasSideLimitsAt_def (g : ℝ → E) (x₀ : ℝ) :
    HasSideLimitsAt g x₀ =
      ((∃ a : E, Tendsto g (𝓝[>] x₀) (𝓝 a)) ∧ (∃ b : E, Tendsto g (𝓝[<] x₀) (𝓝 b))) := by
  rfl

theorem hasSideLimitsAt_iff {g : ℝ → E} {x₀ : ℝ} :
    HasSideLimitsAt g x₀ ↔
      (∃ a : E, Tendsto g (𝓝[>] x₀) (𝓝 a)) ∧ (∃ b : E, Tendsto g (𝓝[<] x₀) (𝓝 b)) := by
  rfl

/-- Right-hand trace `g⁺(x₀) = lim_{η → 0⁺} g(x₀ + η)`. -/
noncomputable def rightLimit (g : ℝ → E) (x₀ : ℝ) : E :=
  @limUnder _ _ _ ⟨0⟩ (𝓝[>] x₀) g

/-- Left-hand trace `g⁻(x₀) = lim_{η → 0⁺} g(x₀ - η)`. -/
noncomputable def leftLimit (g : ℝ → E) (x₀ : ℝ) : E :=
  @limUnder _ _ _ ⟨0⟩ (𝓝[<] x₀) g

/-- Interface jump `⟦g⟧_{x₀} = g⁺(x₀) - g⁻(x₀)`. -/
noncomputable def jumpAt (g : ℝ → E) (x₀ : ℝ) : E :=
  rightLimit g x₀ - leftLimit g x₀

theorem jumpAt_def (g : ℝ → E) (x₀ : ℝ) :
    jumpAt g x₀ = rightLimit g x₀ - leftLimit g x₀ := by
  rfl

private theorem nhdsGT_real_neBot (x₀ : ℝ) : NeBot (𝓝[>] x₀) :=
  nhdsGT_neBot_of_exists_gt ⟨x₀ + 1, by linarith⟩

private theorem nhdsLT_real_neBot (x₀ : ℝ) : NeBot (𝓝[<] x₀) :=
  nhdsLT_neBot_of_exists_lt ⟨x₀ - 1, by linarith⟩

/-- If `g` tends to `a` from the right at `x₀`, then `rightLimit g x₀ = a`. -/
theorem rightLimit_eq_of_tendsto {g : ℝ → E} {x₀ : ℝ} {a : E}
    (ha : Tendsto g (𝓝[>] x₀) (𝓝 a)) : rightLimit g x₀ = a :=
  @Filter.Tendsto.limUnder_eq _ _ _ _ _ _ (nhdsGT_real_neBot x₀) _ ha

/-- If `g` tends to `b` from the left at `x₀`, then `leftLimit g x₀ = b`. -/
theorem leftLimit_eq_of_tendsto {g : ℝ → E} {x₀ : ℝ} {b : E}
    (hb : Tendsto g (𝓝[<] x₀) (𝓝 b)) : leftLimit g x₀ = b :=
  @Filter.Tendsto.limUnder_eq _ _ _ _ _ _ (nhdsLT_real_neBot x₀) _ hb

/-- A function with one-sided limits at `x₀` tends to `rightLimit g x₀` from the right. -/
theorem HasSideLimitsAt.tendsto_right {g : ℝ → E} {x₀ : ℝ} (h : HasSideLimitsAt g x₀) :
    Tendsto g (𝓝[>] x₀) (𝓝 (rightLimit g x₀)) := by
  rcases h.1 with ⟨a, ha⟩
  rwa [rightLimit_eq_of_tendsto ha]

/-- A function with one-sided limits at `x₀` tends to `leftLimit g x₀` from the left. -/
theorem HasSideLimitsAt.tendsto_left {g : ℝ → E} {x₀ : ℝ} (h : HasSideLimitsAt g x₀) :
    Tendsto g (𝓝[<] x₀) (𝓝 (leftLimit g x₀)) := by
  rcases h.2 with ⟨b, hb⟩
  rwa [leftLimit_eq_of_tendsto hb]

/-- Evaluation of `jumpAt g x₀` from explicit right and left limits `a` and `b`. -/
theorem jumpAt_eq_of_tendsto {g : ℝ → E} {x₀ : ℝ} {a b : E}
    (ha : Tendsto g (𝓝[>] x₀) (𝓝 a)) (hb : Tendsto g (𝓝[<] x₀) (𝓝 b)) :
    jumpAt g x₀ = a - b := by
  rw [jumpAt, rightLimit_eq_of_tendsto ha, leftLimit_eq_of_tendsto hb]

/-- Every constant function has one-sided limits at `x₀`. -/
theorem hasSideLimitsAt_const (c : E) (x₀ : ℝ) : HasSideLimitsAt (fun _ ↦ c) x₀ :=
  ⟨⟨c, tendsto_const_nhds⟩, ⟨c, tendsto_const_nhds⟩⟩

@[simp]
theorem rightLimit_const (c : E) (x₀ : ℝ) : rightLimit (fun _ ↦ c) x₀ = c :=
  rightLimit_eq_of_tendsto tendsto_const_nhds

@[simp]
theorem leftLimit_const (c : E) (x₀ : ℝ) : leftLimit (fun _ ↦ c) x₀ = c :=
  leftLimit_eq_of_tendsto tendsto_const_nhds

@[simp]
theorem jumpAt_const (c : E) (x₀ : ℝ) : jumpAt (fun _ ↦ c) x₀ = 0 := by
  simp [jumpAt]

/-- Continuity at `x₀` implies existence of both one-sided limits at `x₀`. -/
theorem HasSideLimitsAt.of_continuousAt {g : ℝ → E} {x₀ : ℝ} (hg : ContinuousAt g x₀) :
    HasSideLimitsAt g x₀ :=
  ⟨⟨g x₀, hg.tendsto.mono_left nhdsWithin_le_nhds⟩,
   ⟨g x₀, hg.tendsto.mono_left nhdsWithin_le_nhds⟩⟩

/-- A function continuous at `x₀` has zero jump across `x₀`. -/
theorem jumpAt_eq_zero_of_continuousAt {g : ℝ → E} {x₀ : ℝ} (hg : ContinuousAt g x₀) :
    jumpAt g x₀ = 0 := by
  rw [jumpAt_eq_of_tendsto (hg.tendsto.mono_left nhdsWithin_le_nhds)
    (hg.tendsto.mono_left nhdsWithin_le_nhds), sub_self]

/-- Closure of `HasSideLimitsAt` under pointwise addition. -/
theorem HasSideLimitsAt.add {f g : ℝ → E} {x₀ : ℝ}
    (hf : HasSideLimitsAt f x₀) (hg : HasSideLimitsAt g x₀) :
    HasSideLimitsAt (fun x ↦ f x + g x) x₀ :=
  ⟨⟨_, hf.tendsto_right.add hg.tendsto_right⟩, ⟨_, hf.tendsto_left.add hg.tendsto_left⟩⟩

/-- Closure of `HasSideLimitsAt` under pointwise subtraction. -/
theorem HasSideLimitsAt.sub {f g : ℝ → E} {x₀ : ℝ}
    (hf : HasSideLimitsAt f x₀) (hg : HasSideLimitsAt g x₀) :
    HasSideLimitsAt (fun x ↦ f x - g x) x₀ :=
  ⟨⟨_, hf.tendsto_right.sub hg.tendsto_right⟩, ⟨_, hf.tendsto_left.sub hg.tendsto_left⟩⟩

/-- Closure of `HasSideLimitsAt` under pointwise negation. -/
theorem HasSideLimitsAt.neg {f : ℝ → E} {x₀ : ℝ} (hf : HasSideLimitsAt f x₀) :
    HasSideLimitsAt (fun x ↦ -f x) x₀ :=
  ⟨⟨_, hf.tendsto_right.neg⟩, ⟨_, hf.tendsto_left.neg⟩⟩

/-- Additivity of the right-hand trace `rightLimit` at `x₀`. -/
theorem rightLimit_add {f g : ℝ → E} {x₀ : ℝ}
    (hf : HasSideLimitsAt f x₀) (hg : HasSideLimitsAt g x₀) :
    rightLimit (fun x ↦ f x + g x) x₀ = rightLimit f x₀ + rightLimit g x₀ :=
  rightLimit_eq_of_tendsto (hf.tendsto_right.add hg.tendsto_right)

/-- Additivity of the left-hand trace `leftLimit` at `x₀`. -/
theorem leftLimit_add {f g : ℝ → E} {x₀ : ℝ}
    (hf : HasSideLimitsAt f x₀) (hg : HasSideLimitsAt g x₀) :
    leftLimit (fun x ↦ f x + g x) x₀ = leftLimit f x₀ + leftLimit g x₀ :=
  leftLimit_eq_of_tendsto (hf.tendsto_left.add hg.tendsto_left)

/-- Additivity of the jump operator `jumpAt` at `x₀`. -/
theorem jumpAt_add {f g : ℝ → E} {x₀ : ℝ}
    (hf : HasSideLimitsAt f x₀) (hg : HasSideLimitsAt g x₀) :
    jumpAt (fun x ↦ f x + g x) x₀ = jumpAt f x₀ + jumpAt g x₀ := by
  rw [jumpAt, rightLimit_add hf hg, leftLimit_add hf hg, jumpAt, jumpAt]
  abel

/-- Subtraction rule for the jump operator `jumpAt` at `x₀`. -/
theorem jumpAt_sub {f g : ℝ → E} {x₀ : ℝ}
    (hf : HasSideLimitsAt f x₀) (hg : HasSideLimitsAt g x₀) :
    jumpAt (fun x ↦ f x - g x) x₀ = jumpAt f x₀ - jumpAt g x₀ := by
  rw [jumpAt, rightLimit_eq_of_tendsto (hf.tendsto_right.sub hg.tendsto_right),
    leftLimit_eq_of_tendsto (hf.tendsto_left.sub hg.tendsto_left), jumpAt, jumpAt]
  abel

/-- Existence of one-sided limits at `x₀` for a piecewise function split at `x < x₀`. -/
theorem hasSideLimitsAt_piecewise {gL gR : ℝ → E} {x₀ : ℝ} {a b : E}
    (ha : Tendsto gR (𝓝[>] x₀) (𝓝 a)) (hb : Tendsto gL (𝓝[<] x₀) (𝓝 b)) :
    HasSideLimitsAt (fun x ↦ if x < x₀ then gL x else gR x) x₀ := by
  refine ⟨⟨a, ha.congr' ?_⟩, ⟨b, hb.congr' ?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hnot : ¬ x < x₀ := not_lt_of_gt hx
    simp [hnot]
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hlt : x < x₀ := hx
    simp [hlt]

/-- Right-hand trace at `x₀` of a piecewise function split at `x < x₀`. -/
theorem rightLimit_piecewise {gL gR : ℝ → E} {x₀ : ℝ} {a : E}
    (ha : Tendsto gR (𝓝[>] x₀) (𝓝 a)) :
    rightLimit (fun x ↦ if x < x₀ then gL x else gR x) x₀ = a := by
  apply rightLimit_eq_of_tendsto (ha.congr' _)
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hnot : ¬ x < x₀ := not_lt_of_gt hx
  simp [hnot]

/-- Left-hand trace at `x₀` of a piecewise function split at `x < x₀`. -/
theorem leftLimit_piecewise {gL gR : ℝ → E} {x₀ : ℝ} {b : E}
    (hb : Tendsto gL (𝓝[<] x₀) (𝓝 b)) :
    leftLimit (fun x ↦ if x < x₀ then gL x else gR x) x₀ = b := by
  apply leftLimit_eq_of_tendsto (hb.congr' _)
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hlt : x < x₀ := hx
  simp [hlt]

end SideLimits

section MeanAndProduct

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Interface mean `⟪g⟫_{x₀} = (1/2) (g⁺(x₀) + g⁻(x₀))`. -/
noncomputable def meanAt (g : ℝ → E) (x₀ : ℝ) : E :=
  (2⁻¹ : ℝ) • (rightLimit g x₀ + leftLimit g x₀)

theorem meanAt_def (g : ℝ → E) (x₀ : ℝ) :
    meanAt g x₀ = (2⁻¹ : ℝ) • (rightLimit g x₀ + leftLimit g x₀) := by
  rfl

/-- Real-valued division form `⟪g⟫_{x₀} = (g⁺(x₀) + g⁻(x₀)) / 2` of `meanAt`. -/
theorem meanAt_real_eq (g : ℝ → ℝ) (x₀ : ℝ) :
    meanAt g x₀ = (rightLimit g x₀ + leftLimit g x₀) / 2 := by
  rw [meanAt, smul_eq_mul, div_eq_inv_mul]

/-- Evaluation of `meanAt g x₀` from explicit right and left limits `a` and `b`. -/
theorem meanAt_eq_of_tendsto {g : ℝ → E} {x₀ : ℝ} {a b : E}
    (ha : Tendsto g (𝓝[>] x₀) (𝓝 a)) (hb : Tendsto g (𝓝[<] x₀) (𝓝 b)) :
    meanAt g x₀ = (2⁻¹ : ℝ) • (a + b) := by
  rw [meanAt, rightLimit_eq_of_tendsto ha, leftLimit_eq_of_tendsto hb]

@[simp]
theorem meanAt_const (c : E) (x₀ : ℝ) : meanAt (fun _ ↦ c) x₀ = c := by
  rw [meanAt, rightLimit_const, leftLimit_const, ← two_smul ℝ c, smul_smul]
  norm_num

/-- A function continuous at `x₀` has interface mean equal to `g x₀`. -/
theorem meanAt_of_continuousAt {g : ℝ → E} {x₀ : ℝ} (hg : ContinuousAt g x₀) :
    meanAt g x₀ = g x₀ := by
  rw [meanAt_eq_of_tendsto (hg.tendsto.mono_left nhdsWithin_le_nhds)
    (hg.tendsto.mono_left nhdsWithin_le_nhds), ← two_smul ℝ (g x₀), smul_smul]
  norm_num

/-- Closure of `HasSideLimitsAt` under pointwise real scalar multiplication. -/
theorem HasSideLimitsAt.smul {c : ℝ → ℝ} {g : ℝ → E} {x₀ : ℝ}
    (hc : HasSideLimitsAt c x₀) (hg : HasSideLimitsAt g x₀) :
    HasSideLimitsAt (fun x ↦ c x • g x) x₀ :=
  ⟨⟨_, hc.tendsto_right.smul hg.tendsto_right⟩, ⟨_, hc.tendsto_left.smul hg.tendsto_left⟩⟩

/-- Closure of `HasSideLimitsAt` under constant real scalar multiplication. -/
theorem HasSideLimitsAt.const_smul {g : ℝ → E} {x₀ : ℝ} (c : ℝ) (hg : HasSideLimitsAt g x₀) :
    HasSideLimitsAt (fun x ↦ c • g x) x₀ :=
  (hasSideLimitsAt_const c x₀).smul hg

/-- Real scalar homogeneity of the jump operator `jumpAt` at `x₀`. -/
theorem jumpAt_const_smul {g : ℝ → E} {x₀ : ℝ} (c : ℝ) (hg : HasSideLimitsAt g x₀) :
    jumpAt (fun x ↦ c • g x) x₀ = c • jumpAt g x₀ := by
  rw [jumpAt_eq_of_tendsto (hg.tendsto_right.const_smul c) (hg.tendsto_left.const_smul c),
    jumpAt, smul_sub]

/-- Real scalar homogeneity of the mean operator `meanAt` at `x₀`. -/
theorem meanAt_const_smul {g : ℝ → E} {x₀ : ℝ} (c : ℝ) (hg : HasSideLimitsAt g x₀) :
    meanAt (fun x ↦ c • g x) x₀ = c • meanAt g x₀ := by
  rw [meanAt_eq_of_tendsto (hg.tendsto_right.const_smul c) (hg.tendsto_left.const_smul c),
    meanAt, ← smul_add, smul_comm]

/-- Additivity of the mean operator `meanAt` at `x₀`. -/
theorem meanAt_add {f g : ℝ → E} {x₀ : ℝ}
    (hf : HasSideLimitsAt f x₀) (hg : HasSideLimitsAt g x₀) :
    meanAt (fun x ↦ f x + g x) x₀ = meanAt f x₀ + meanAt g x₀ := by
  rw [meanAt, rightLimit_add hf hg, leftLimit_add hf hg, meanAt, meanAt, ← smul_add]
  exact congrArg ((2⁻¹ : ℝ) • ·) (by abel)

/-- Decomposition of the right-hand trace as `g⁺(x₀) = ⟪g⟫_{x₀} + (1/2) ⟦g⟧_{x₀}`. -/
theorem rightLimit_eq_meanAt_add_half_jumpAt (g : ℝ → E) (x₀ : ℝ) :
    rightLimit g x₀ = meanAt g x₀ + (2⁻¹ : ℝ) • jumpAt g x₀ := by
  have h : rightLimit g x₀ + leftLimit g x₀ + (rightLimit g x₀ - leftLimit g x₀) =
      (2 : ℝ) • rightLimit g x₀ := by
    rw [two_smul]; abel
  rw [meanAt, jumpAt, ← smul_add, h, smul_smul]
  norm_num

/-- Decomposition of the left-hand trace as `g⁻(x₀) = ⟪g⟫_{x₀} - (1/2) ⟦g⟧_{x₀}`. -/
theorem leftLimit_eq_meanAt_sub_half_jumpAt (g : ℝ → E) (x₀ : ℝ) :
    leftLimit g x₀ = meanAt g x₀ - (2⁻¹ : ℝ) • jumpAt g x₀ := by
  have h : rightLimit g x₀ + leftLimit g x₀ - (rightLimit g x₀ - leftLimit g x₀) =
      (2 : ℝ) • leftLimit g x₀ := by
    rw [two_smul]; abel
  rw [meanAt, jumpAt, ← smul_sub, h, smul_smul]
  norm_num

/-- Closure of `HasSideLimitsAt` under pointwise multiplication in a normed commutative ring. -/
theorem HasSideLimitsAt.mul {A : Type*} [NormedCommRing A]
    {g h : ℝ → A} {x₀ : ℝ} (hg : HasSideLimitsAt g x₀) (hh : HasSideLimitsAt h x₀) :
    HasSideLimitsAt (fun x ↦ g x * h x) x₀ :=
  ⟨⟨_, hg.tendsto_right.mul hh.tendsto_right⟩, ⟨_, hg.tendsto_left.mul hh.tendsto_left⟩⟩

/-- Product rule for the interface jump and mean operators:
`⟦g h⟧_{x₀} = ⟦g⟧_{x₀} ⟪h⟫_{x₀} + ⟪g⟫_{x₀} ⟦h⟧_{x₀}`. -/
theorem jumpAt_mul {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    {g h : ℝ → A} {x₀ : ℝ} (hg : HasSideLimitsAt g x₀) (hh : HasSideLimitsAt h x₀) :
    jumpAt (fun x ↦ g x * h x) x₀ = jumpAt g x₀ * meanAt h x₀ + meanAt g x₀ * jumpAt h x₀ := by
  have hr : rightLimit (fun x ↦ g x * h x) x₀ = rightLimit g x₀ * rightLimit h x₀ :=
    rightLimit_eq_of_tendsto (hg.tendsto_right.mul hh.tendsto_right)
  have hl : leftLimit (fun x ↦ g x * h x) x₀ = leftLimit g x₀ * leftLimit h x₀ :=
    leftLimit_eq_of_tendsto (hg.tendsto_left.mul hh.tendsto_left)
  rw [jumpAt, hr, hl, jumpAt, jumpAt, meanAt, meanAt, Algebra.smul_def, Algebra.smul_def]
  have h2 : algebraMap ℝ A 2⁻¹ * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℝ A) 2, ← map_mul]
    norm_num
  have halg (x y z w : A) :
      x * y - z * w =
        (x - z) * (algebraMap ℝ A 2⁻¹ * (y + w)) +
          algebraMap ℝ A 2⁻¹ * (x + z) * (y - w) := by
    calc
      x * y - z * w = (algebraMap ℝ A 2⁻¹ * 2) * (x * y - z * w) := by rw [h2, one_mul]
      _ = algebraMap ℝ A 2⁻¹ * ((x - z) * (y + w) + (x + z) * (y - w)) := by ring
      _ = (x - z) * (algebraMap ℝ A 2⁻¹ * (y + w)) +
            algebraMap ℝ A 2⁻¹ * (x + z) * (y - w) := by ring
  exact halg _ _ _ _

theorem hasSideLimitsAt_pi_iff {ι : Type*} [Fintype ι] {U : ℝ → ι → ℝ} {x₀ : ℝ} :
    HasSideLimitsAt U x₀ ↔ ∀ i, HasSideLimitsAt (fun x ↦ U x i) x₀ := by
  constructor
  · intro h i
    exact ⟨⟨rightLimit U x₀ i, (tendsto_pi_nhds.mp h.tendsto_right) i⟩,
      ⟨leftLimit U x₀ i, (tendsto_pi_nhds.mp h.tendsto_left) i⟩⟩
  · intro h
    exact ⟨⟨fun i ↦ rightLimit (fun x ↦ U x i) x₀,
        tendsto_pi_nhds.mpr fun i ↦ (h i).tendsto_right⟩,
      ⟨fun i ↦ leftLimit (fun x ↦ U x i) x₀,
        tendsto_pi_nhds.mpr fun i ↦ (h i).tendsto_left⟩⟩

theorem rightLimit_pi_apply {ι : Type*} [Fintype ι] {U : ℝ → ι → ℝ} {x₀ : ℝ}
    (h : HasSideLimitsAt U x₀) (i : ι) :
    rightLimit U x₀ i = rightLimit (fun x ↦ U x i) x₀ :=
  (rightLimit_eq_of_tendsto ((tendsto_pi_nhds.mp h.tendsto_right) i)).symm

theorem leftLimit_pi_apply {ι : Type*} [Fintype ι] {U : ℝ → ι → ℝ} {x₀ : ℝ}
    (h : HasSideLimitsAt U x₀) (i : ι) :
    leftLimit U x₀ i = leftLimit (fun x ↦ U x i) x₀ :=
  (leftLimit_eq_of_tendsto ((tendsto_pi_nhds.mp h.tendsto_left) i)).symm

theorem jumpAt_pi_apply {ι : Type*} [Fintype ι] {U : ℝ → ι → ℝ} {x₀ : ℝ}
    (h : HasSideLimitsAt U x₀) (i : ι) :
    jumpAt U x₀ i = jumpAt (fun x ↦ U x i) x₀ := by
  simp [jumpAt, rightLimit_pi_apply h, leftLimit_pi_apply h]

theorem meanAt_pi_apply {ι : Type*} [Fintype ι] {U : ℝ → ι → ℝ} {x₀ : ℝ}
    (h : HasSideLimitsAt U x₀) (i : ι) :
    meanAt U x₀ i = meanAt (fun x ↦ U x i) x₀ := by
  simp [meanAt, rightLimit_pi_apply h, leftLimit_pi_apply h]

end MeanAndProduct

end Papers.arxiv_2503_23129
