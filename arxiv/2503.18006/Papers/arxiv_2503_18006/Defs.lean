module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Victoria Grushkovskaya,
   "On classical solutions in the stabilization problem for nonholonomic control systems with
   time-varying feedback laws", arXiv:2503.18006 (v1), https://arxiv.org/abs/2503.18006, DOI:
   https://doi.org/10.1109/CDC57313.2025.11312233. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Definitions for Nonholonomic Stabilization with Oscillatory Feedback

Core definitions for driftless control-affine systems on Euclidean space `EuclideanSpace ℝ (Fin n)`,
bracket-generating rank conditions of degree of nonholonomy `2`, oscillatory time-varying feedback
controls, and the associated closed-loop vector fields and Lyapunov increment functions from
Sections 1–2 of `arXiv:2503.18006v1`.

## Main declarations

* `Papers.arxiv_2503_18006.lieDeriv`: directional derivative `L_f V(x) = DV(x)(f(x))` of a scalar
  function along a vector field.
* `Papers.arxiv_2503_18006.vecFieldDeriv`: directional derivative `L_f g(x) = Dg(x)(f(x))` of a
  vector field along another vector field.
* `Papers.arxiv_2503_18006.IsPositiveDefiniteOn` and
  `Papers.arxiv_2503_18006.IsNegativeDefiniteOn`: local positive/negative definiteness around `0`.
* `Papers.arxiv_2503_18006.IsBracketGenerating`: degree-2 bracket-generating controllability rank
  condition `(2.1)`.
* `Papers.arxiv_2503_18006.oscillatingInput` and `Papers.arxiv_2503_18006.IsNonresonant`:
  oscillatory time-varying basis functions `(2.3)` and non-resonance
  condition `(2.4)`.
* `Papers.arxiv_2503_18006.feedbackControl`, `Papers.arxiv_2503_18006.closedLoopDrift`,
  `Papers.arxiv_2503_18006.closedLoopOscField`, and `Papers.arxiv_2503_18006.closedLoopField`:
  closed-loop control law `(2.2)` and system `(2.5)`–`(2.6)`.
* `Papers.arxiv_2503_18006.lyapunovMainPart`: principal Lyapunov drift `W(x)` from `(2.10)`.
* `Papers.arxiv_2503_18006.lieBracket_smul_vecField`: expansion `(2.8)` of `[v₁ f₁, v₂ f₂]`.

## Source correspondence

* Section 1, Eq. `(1.1)`.
* Section 2, Eqs. `(2.1)`–`(2.6)`, Eq. `(2.8)`, and Eq. `(2.10)`.
-/

@[expose] public section

noncomputable section

open Set Real VectorField
open scoped Topology

namespace Papers.arxiv_2503_18006

/-- Directional derivative `L_f V(x) = DV(x)(f(x))` of a scalar function `V` along a vector field
`f` on Euclidean space `EuclideanSpace ℝ (Fin n)`. -/
def lieDeriv {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ V x (f x)

lemma lieDeriv_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lieDeriv f V x = fderiv ℝ V x (f x) := rfl

@[simp]
lemma lieDeriv_zero_left {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    lieDeriv (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) V x = 0 := by
  simp [lieDeriv]

lemma lieDeriv_add_left {n : ℕ}
    (f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lieDeriv (f + g) V x = lieDeriv f V x + lieDeriv g V x := by
  simp [lieDeriv, map_add]

lemma lieDeriv_smul_left {n : ℕ} (c : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lieDeriv (fun y ↦ c • f y) V x = c * lieDeriv f V x := by
  simp [lieDeriv, map_smul, smul_eq_mul]

lemma lieDeriv_sum_left {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lieDeriv (fun y ↦ ∑ i ∈ s, f i y) V x = ∑ i ∈ s, lieDeriv (f i) V x := by
  simp [lieDeriv, map_sum]

/-- Directional derivative `L_f g(x) = Dg(x)(f(x))` of a vector field `g` along `f` on
`EuclideanSpace ℝ (Fin n)`. -/
def vecFieldDeriv {n : ℕ} (f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  fderiv ℝ g x (f x)

lemma vecFieldDeriv_def {n : ℕ} (f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    vecFieldDeriv f g x = fderiv ℝ g x (f x) := rfl

lemma vecFieldDeriv_sub_symm {n : ℕ}
    (f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    vecFieldDeriv f g x - vecFieldDeriv g f x = VectorField.lieBracket ℝ f g x := rfl

/-- A scalar function `V` is positive definite on `S` if `V 0 = 0` and `V x > 0` for all
`x ∈ S \ {0}`. -/
def IsPositiveDefiniteOn {E : Type*} [Zero E] (V : E → ℝ) (S : Set E) : Prop :=
  V 0 = 0 ∧ ∀ x ∈ S, x ≠ 0 → 0 < V x

/-- A scalar function `W` is negative definite on `S` if `W 0 = 0` and `W x < 0` for all
`x ∈ S \ {0}`. -/
def IsNegativeDefiniteOn {E : Type*} [Zero E] (W : E → ℝ) (S : Set E) : Prop :=
  W 0 = 0 ∧ ∀ x ∈ S, x ≠ 0 → W x < 0

lemma isPositiveDefiniteOn_iff {E : Type*} [Zero E] {V : E → ℝ} {S : Set E} :
    IsPositiveDefiniteOn V S ↔ V 0 = 0 ∧ ∀ x ∈ S, x ≠ 0 → 0 < V x := Iff.rfl

lemma isNegativeDefiniteOn_iff {E : Type*} [Zero E] {W : E → ℝ} {S : Set E} :
    IsNegativeDefiniteOn W S ↔ W 0 = 0 ∧ ∀ x ∈ S, x ≠ 0 → W x < 0 := Iff.rfl

lemma IsNegativeDefiniteOn.mono {E : Type*} [Zero E] {W : E → ℝ} {S₁ S₂ : Set E}
    (hW : IsNegativeDefiniteOn W S₂) (hsub : S₁ ⊆ S₂) : IsNegativeDefiniteOn W S₁ :=
  ⟨hW.1, fun x hx hx0 ↦ hW.2 x (hsub hx) hx0⟩

lemma IsPositiveDefiniteOn.mono {E : Type*} [Zero E] {V : E → ℝ} {S₁ S₂ : Set E}
    (hV : IsPositiveDefiniteOn V S₂) (hsub : S₁ ⊆ S₂) : IsPositiveDefiniteOn V S₁ :=
  ⟨hV.1, fun x hx hx0 ↦ hV.2 x (hsub hx) hx0⟩

/-- Bracket-generating condition `(2.1)` of degree of nonholonomy `2` on `D ⊆ ℝⁿ`: the `m` control
vector fields `f_k(x)` together with the `n - m` Lie brackets `[f_i, f_j](x)` indexed by `I ∈ S`
span `ℝⁿ` at every point `x ∈ D`. -/
def IsBracketGenerating (m n : ℕ)
    (f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S : Finset (Fin m × Fin m)) (D : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∀ I ∈ S, I.1 ≠ I.2) ∧
  S.card + m = n ∧
  ∀ x ∈ D,
    Submodule.span ℝ
      (Set.range (fun k ↦ f k x) ∪
        (fun I : Fin m × Fin m ↦ VectorField.lieBracket ℝ (f I.1) (f I.2) x) ''
          (S : Set (Fin m × Fin m))) = ⊤

/-- Oscillatory time-varying basis functions `φ_k^{I, ε}(t)` defined in `(2.3)` for an index
pair `I = (i, j)` with `i ≠ j` and frequency multiplier
`κ I`: `2 √(κ_I π / ε) cos(κ_I ω t)` at `k = i`, `2 √(κ_I π / ε) sin(κ_I ω t)` at `k = j`, and `0`
for `k ∉ {i, j}`, where `ω = 2π / ε`. -/
def oscillatingInput (m : ℕ) (κ : Fin m × Fin m → ℕ) (I : Fin m × Fin m) (ε : ℝ)
    (k : Fin m) (t : ℝ) : ℝ :=
  if k = I.1 then
    2 * Real.sqrt ((κ I : ℝ) * Real.pi / ε) * Real.cos ((κ I : ℝ) * (2 * Real.pi / ε) * t)
  else if k = I.2 then
    2 * Real.sqrt ((κ I : ℝ) * Real.pi / ε) * Real.sin ((κ I : ℝ) * (2 * Real.pi / ε) * t)
  else
    0

lemma oscillatingInput_def (m : ℕ) (κ : Fin m × Fin m → ℕ) (I : Fin m × Fin m) (ε : ℝ)
    (k : Fin m) (t : ℝ) :
    oscillatingInput m κ I ε k t =
      if k = I.1 then
        2 * Real.sqrt ((κ I : ℝ) * Real.pi / ε) * Real.cos ((κ I : ℝ) * (2 * Real.pi / ε) * t)
      else if k = I.2 then
        2 * Real.sqrt ((κ I : ℝ) * Real.pi / ε) * Real.sin ((κ I : ℝ) * (2 * Real.pi / ε) * t)
      else
        0 := rfl

@[simp]
lemma oscillatingInput_fst {m : ℕ} (κ : Fin m × Fin m → ℕ) (I : Fin m × Fin m)
    (ε t : ℝ) :
    oscillatingInput m κ I ε I.1 t =
      2 * Real.sqrt ((κ I : ℝ) * Real.pi / ε) * Real.cos ((κ I : ℝ) * (2 * Real.pi / ε) * t) := by
  simp [oscillatingInput]

@[simp]
lemma oscillatingInput_snd {m : ℕ} (κ : Fin m × Fin m → ℕ) (I : Fin m × Fin m)
    (hI : I.1 ≠ I.2) (ε t : ℝ) :
    oscillatingInput m κ I ε I.2 t =
      2 * Real.sqrt ((κ I : ℝ) * Real.pi / ε) * Real.sin ((κ I : ℝ) * (2 * Real.pi / ε) * t) := by
  simp [oscillatingInput, Ne.symm hI]

@[simp]
lemma oscillatingInput_of_ne {m : ℕ} (κ : Fin m × Fin m → ℕ) (I : Fin m × Fin m)
    (ε : ℝ) {k : Fin m} (hk1 : k ≠ I.1) (hk2 : k ≠ I.2) (t : ℝ) :
    oscillatingInput m κ I ε k t = 0 := by
  simp [oscillatingInput, hk1, hk2]

lemma oscillatingInput_add_nat_mul {m : ℕ} (κ : Fin m × Fin m → ℕ) (I : Fin m × Fin m)
    {ε : ℝ} (hε : ε ≠ 0) (k : Fin m) (t : ℝ) (j : ℕ) :
    oscillatingInput m κ I ε k (t + (j : ℝ) * ε) = oscillatingInput m κ I ε k t := by
  have harg : (κ I : ℝ) * (2 * Real.pi / ε) * (t + (j : ℝ) * ε) =
      (κ I : ℝ) * (2 * Real.pi / ε) * t + ((κ I * j : ℕ) : ℝ) * (2 * Real.pi) := by
    push_cast
    field_simp [hε]
  simp only [oscillatingInput, harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

/-- Non-resonance condition `(2.4)`: the frequency multipliers `κ_I` are
strictly positive and pairwise distinct across `I ∈ S`. -/
def IsNonresonant {m : ℕ} (S : Finset (Fin m × Fin m)) (κ : Fin m × Fin m → ℕ) : Prop :=
  (∀ I ∈ S, 0 < κ I) ∧ Set.InjOn κ S

/-- Time-varying feedback law `h_k^ε(x, t)` in `(2.2)`. -/
def feedbackControl {m n : ℕ} (S : Finset (Fin m × Fin m)) (κ : Fin m × Fin m → ℕ)
    (v0 : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (vI : Fin m × Fin m → Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (γ ε : ℝ) (k : Fin m) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  v0 k x + γ * ∑ I ∈ S, vI I k x * oscillatingInput m κ I ε k t

/-- Autonomous drift vector field `g_0(x) = ∑_{k=1}^m v_k^0(x) f_k(x)` in `(2.6)`. -/
def closedLoopDrift {m n : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (v0 : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ∑ k : Fin m, v0 k x • f k x

lemma closedLoopDrift_def {m n : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (v0 : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    closedLoopDrift f v0 x = ∑ k : Fin m, v0 k x • f k x := rfl

/-- Oscillatory vector field `g_k^I(x) = v_k^I(x) f_k(x)` in `(2.6)`. -/
def closedLoopOscField {m n : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (vI : Fin m × Fin m → Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (I : Fin m × Fin m) (k : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  vI I k x • f k x

lemma closedLoopOscField_def {m n : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (vI : Fin m × Fin m → Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (I : Fin m × Fin m) (k : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) :
    closedLoopOscField f vI I k x = vI I k x • f k x := rfl

/-- Right-hand side of the nonautonomous closed-loop system `(2.5)`. -/
def closedLoopField {m n : ℕ} (S : Finset (Fin m × Fin m)) (κ : Fin m × Fin m → ℕ)
    (g0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (gI : Fin m × Fin m → Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  g0 x + γ • ∑ I ∈ S, ∑ k : Fin m, oscillatingInput m κ I ε k t • gI I k x

lemma closedLoopField_def {m n : ℕ} (S : Finset (Fin m × Fin m)) (κ : Fin m × Fin m → ℕ)
    (g0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (gI : Fin m × Fin m → Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    closedLoopField S κ g0 gI γ ε x t =
      g0 x + γ • ∑ I ∈ S, ∑ k : Fin m, oscillatingInput m κ I ε k t • gI I k x := rfl

lemma closedLoopField_add_nat_mul {m n : ℕ} (S : Finset (Fin m × Fin m))
    (κ : Fin m × Fin m → ℕ)
    (g0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (gI : Fin m × Fin m → Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ : ℝ) {ε : ℝ} (hε : ε ≠ 0) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) (j : ℕ) :
    closedLoopField S κ g0 gI γ ε x (t + (j : ℝ) * ε) = closedLoopField S κ g0 gI γ ε x t := by
  simp only [closedLoopField, oscillatingInput_add_nat_mul κ _ hε]

/-- Principal Lyapunov drift function `W(x)` from `(2.10)`:
`W(x) = L_{g_0} V(x) + γ^2 ∑_{I=(i,j) ∈ S} L_{[g_i^I, g_j^I]} V(x)`. -/
def lyapunovMainPart {m n : ℕ} (S : Finset (Fin m × Fin m))
    (g0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (gI : Fin m × Fin m → Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  lieDeriv g0 V x +
    γ ^ 2 * ∑ I ∈ S, lieDeriv (VectorField.lieBracket ℝ (gI I I.1) (gI I I.2)) V x

lemma lyapunovMainPart_def {m n : ℕ} (S : Finset (Fin m × Fin m))
    (g0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (gI : Fin m × Fin m → Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    lyapunovMainPart S g0 gI V γ x =
      lieDeriv g0 V x +
        γ ^ 2 * ∑ I ∈ S, lieDeriv (VectorField.lieBracket ℝ (gI I I.1) (gI I I.2)) V x := rfl

/-- A curve `x : ℝ → E` is a classical solution of `x' = F(x, t)` in `D` on an interval `T` if
`x t ∈ D` and `HasDerivAt x (F (x t) t) t` for every `t ∈ T`. -/
def IsClassicalSolutionOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ → E) (D : Set E) (T : Set ℝ) (x : ℝ → E) : Prop :=
  ∀ t ∈ T, x t ∈ D ∧ HasDerivAt x (F (x t) t) t

lemma IsClassicalSolutionOn.shift_period {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ → E} {T₀ : ℝ} (hF : ∀ y t, F y (t + T₀) = F y t)
    {D : Set E} {T : Set ℝ} {x : ℝ → E}
    (hx : IsClassicalSolutionOn F D T x) {s : ℝ} (hs : s + T₀ ∈ T) :
    (fun t ↦ x (t + T₀)) s ∈ D ∧
      HasDerivAt (fun t ↦ x (t + T₀)) (F ((fun t ↦ x (t + T₀)) s) s) s := by
  refine ⟨(hx (s + T₀) hs).1, ?_⟩
  have hd : HasDerivAt (fun t ↦ t + T₀) 1 s := (hasDerivAt_id s).add_const T₀
  have hcomp := (hx (s + T₀) hs).2.scomp s hd
  rw [one_smul, hF] at hcomp
  exact hcomp

/-- Expansion `(2.8)` for the Lie bracket of scalar multiples of vector
fields: `[v₁ f₁, v₂ f₂](x) = v₁(x) v₂(x) [f₁, f₂](x) + v₁(x) (Dv₂(x)(f₁(x))) f₂(x) -
v₂(x) (Dv₁(x)(f₂(x))) f₁(x)`. -/
theorem lieBracket_smul_vecField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v₁ v₂ : E → ℝ} {f₁ f₂ : E → E} {x : E}
    (hv₁ : DifferentiableAt ℝ v₁ x) (hv₂ : DifferentiableAt ℝ v₂ x)
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) :
    VectorField.lieBracket ℝ (fun y ↦ v₁ y • f₁ y) (fun y ↦ v₂ y • f₂ y) x =
      (v₁ x * v₂ x) • VectorField.lieBracket ℝ f₁ f₂ x +
        (v₁ x * fderiv ℝ v₂ x (f₁ x)) • f₂ x -
        (v₂ x * fderiv ℝ v₁ x (f₂ x)) • f₁ x := by
  rw [VectorField.lieBracket_smul_left hv₁ hf₁, VectorField.lieBracket_smul_right hv₂ hf₂]
  simp only [map_smul, smul_add, smul_smul, smul_eq_mul, neg_smul]
  abel

end Papers.arxiv_2503_18006
