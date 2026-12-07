module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nobutaka Nakazono, "Solutions to an
   autonomous discrete KdV equation via Painlevé-type ordinary difference equations",
   arXiv:2503.06013 (v4), https://arxiv.org/abs/2503.06013v4. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Autonomous Discrete KdV Equation, Bilinear Form, and Painlevé Systems

This module formalizes the autonomous discrete Korteweg--de Vries (dKdV) equation with parameter
$\varepsilon$, its reductions from the Kajiwara--Ohta non-autonomous dKdV equation and to
Hirota's dKdV equation, its non-autonomous $\tau$-function bilinearization (Remark 1.1), and the
$A_6^{(1)}$- and $A_5^{(1)}$-surface type discrete Painlevé transcendent systems from Sections 1
and 2.1 of Nobutaka Nakazono's paper (`arXiv:2503.06013v4`). All results are proved
unconditionally under standard Lean axioms.

## Main declarations

- `isAutonomousDKdV`: the autonomous discrete KdV equation with parameter $\varepsilon$.
- `isHirotaDKdV`: Hirota's autonomous discrete KdV equation ($\varepsilon = 1$).
- `isNonautonomousDKdV`: the Kajiwara--Ohta non-autonomous discrete KdV equation.
- `tauRatio` and `isTauBilinear`: the $\tau$-function parametrization and bilinear equation.
- `isAutonomousDKdV_of_isTauBilinear`, `exists_isTauBilinear_of_isAutonomousDKdV`, and
  `isAutonomousDKdV_tauRatio_iff`: equivalence between autonomous dKdV for `tauRatio τ` and the
  non-autonomous $\tau$-bilinear equation.
- `IsA6SystemL`, `IsA6SystemM`, `IsA6TranscendentSystem`: $A_6^{(1)}$-surface type $q$-Painlevé
  systems in the $l$- and $m$-directions.
- `IsA5SystemL`, `IsA5SystemM`, `IsA5TranscendentSystem`: $A_5^{(1)}$-surface type $q$-Painlevé
  systems in the $l$- and $m$-directions.

## Source correspondence

- `\label{eqn:dkdv_ep}`: `isAutonomousDKdV`
- `\label{eqn:Hirota_dkdv}`: `isHirotaDKdV`, `isAutonomousDKdV_one_iff_isHirotaDKdV`
- `\label{eqn:KO_dKdV}`: `isNonautonomousDKdV`, `isNonautonomousDKdV_scaling_iff`
- `\label{Remark:tau}`: `tauRatio`, `isTauBilinear`, `isAutonomousDKdV_of_isTauBilinear`,
  `exists_isTauBilinear_of_isAutonomousDKdV`, `isAutonomousDKdV_tauRatio_iff`
- `\label{eqn:A6_sol_l}`, `\label{eqn:A6_sol_FGH}`: `IsA6SystemL`,
  `IsA6SystemM`, `IsA6TranscendentSystem`
- `\label{eqn:A5_sol_l}`, `\label{eqn:A5_sol_m}`: `IsA5SystemL`, `IsA5SystemM`,
  `IsA5TranscendentSystem`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_06013

section DiscreteKdV

variable {K : Type*} [Field K]

/-- The autonomous two-dimensional partial difference equation
$\varepsilon u_{l+1,m+1} - u_{l,m} = \varepsilon / u_{l,m+1} - 1 / u_{l+1,m}$,
which reduces to Hirota's discrete KdV equation when $\varepsilon = 1$. -/
def isAutonomousDKdV (ε : K) (u : ℤ → ℤ → K) : Prop :=
  ∀ l m : ℤ,
    ε * u (l + 1) (m + 1) - u l m = ε / u l (m + 1) - 1 / u (l + 1) m

/-- Unfolding lemma for `isAutonomousDKdV`. -/
theorem isAutonomousDKdV_iff (ε : K) (u : ℤ → ℤ → K) :
    isAutonomousDKdV ε u ↔
      ∀ l m : ℤ, ε * u (l + 1) (m + 1) - u l m = ε / u l (m + 1) - 1 / u (l + 1) m :=
  Iff.rfl

/-- Hirota's autonomous discrete KdV equation
$u_{l+1,m+1} - u_{l,m} = 1 / u_{l,m+1} - 1 / u_{l+1,m}$. -/
def isHirotaDKdV (u : ℤ → ℤ → K) : Prop :=
  ∀ l m : ℤ,
    u (l + 1) (m + 1) - u l m = 1 / u l (m + 1) - 1 / u (l + 1) m

/-- Unfolding lemma for `isHirotaDKdV`. -/
theorem isHirotaDKdV_iff (u : ℤ → ℤ → K) :
    isHirotaDKdV u ↔
      ∀ l m : ℤ, u (l + 1) (m + 1) - u l m = 1 / u l (m + 1) - 1 / u (l + 1) m :=
  Iff.rfl

/-- When $\varepsilon = 1$, the autonomous equation `isAutonomousDKdV 1 u` coincides with
Hirota's discrete KdV equation `isHirotaDKdV u`. -/
theorem isAutonomousDKdV_one_iff_isHirotaDKdV (u : ℤ → ℤ → K) :
    isAutonomousDKdV (1 : K) u ↔ isHirotaDKdV u := by
  simp [isAutonomousDKdV_iff, isHirotaDKdV_iff]

/-- The Kajiwara--Ohta non-autonomous discrete KdV equation
$U_{l+1,m+1} - U_{l,m} = (q_{m+1} - p_l) / U_{l,m+1} - (q_m - p_{l+1}) / U_{l+1,m}$. -/
def isNonautonomousDKdV (p q : ℤ → K) (U : ℤ → ℤ → K) : Prop :=
  ∀ l m : ℤ,
    U (l + 1) (m + 1) - U l m =
      (q (m + 1) - p l) / U l (m + 1) - (q m - p (l + 1)) / U (l + 1) m

/-- Unfolding lemma for `isNonautonomousDKdV`. -/
theorem isNonautonomousDKdV_iff (p q : ℤ → K) (U : ℤ → ℤ → K) :
    isNonautonomousDKdV p q U ↔
      ∀ l m : ℤ,
        U (l + 1) (m + 1) - U l m =
          (q (m + 1) - p l) / U l (m + 1) - (q m - p (l + 1)) / U (l + 1) m :=
  Iff.rfl

/-- Substituting $p_l = 0$, $q_m = \varepsilon^{2m}$, and $U_{l,m} = \varepsilon^m u_{l,m}$
(for $\varepsilon \neq 0$) reduces the non-autonomous discrete KdV equation to
`isAutonomousDKdV ε u`. -/
theorem isNonautonomousDKdV_scaling_iff {ε : K} (hε : ε ≠ 0) (u : ℤ → ℤ → K) :
    isNonautonomousDKdV (fun _ ↦ 0) (fun m ↦ ε ^ (2 * m)) (fun l m ↦ ε ^ m * u l m) ↔
      isAutonomousDKdV ε u := by
  rw [isNonautonomousDKdV_iff, isAutonomousDKdV_iff]
  have hpow1 : ∀ m : ℤ, ε ^ (m + 1) = ε ^ m * ε := fun m ↦ zpow_add_one₀ hε m
  have hpow2 : ∀ m : ℤ, ε ^ (2 * (m + 1)) = ε ^ m * (ε ^ m * ε ^ 2) := by
    intro m
    have hidx : (2 : ℤ) * (m + 1) = m + m + 2 := by ring
    rw [hidx, zpow_add₀ hε, zpow_add₀ hε, zpow_two]
    ring
  have hpow2m : ∀ m : ℤ, ε ^ (2 * m) = ε ^ m * ε ^ m := by
    intro m
    have hidx : (2 : ℤ) * m = m + m := by ring
    rw [hidx, zpow_add₀ hε]
  constructor
  · intro h l m
    have hlm := h l m
    have hpowm : ε ^ m ≠ 0 := zpow_ne_zero m hε
    rw [hpow1, hpow2, hpow2m] at hlm
    simp only [sub_zero] at hlm
    have hscaled :
        ε ^ m * (ε * u (l + 1) (m + 1) - u l m) =
          ε ^ m * (ε / u l (m + 1) - 1 / u (l + 1) m) := by
      calc
        ε ^ m * (ε * u (l + 1) (m + 1) - u l m)
            = ε ^ m * ε * u (l + 1) (m + 1) - ε ^ m * u l m := by ring
        _ = ε ^ m * (ε ^ m * ε ^ 2) / (ε ^ m * ε * u l (m + 1)) -
              ε ^ m * ε ^ m / (ε ^ m * u (l + 1) m) := hlm
        _ = ε ^ m * (ε / u l (m + 1) - 1 / u (l + 1) m) := by
              field_simp [hpowm, hε]
    exact mul_left_cancel₀ hpowm hscaled
  · intro h l m
    have hlm := h l m
    have hpowm : ε ^ m ≠ 0 := zpow_ne_zero m hε
    rw [hpow1, hpow2, hpow2m]
    simp only [sub_zero]
    calc
      ε ^ m * ε * u (l + 1) (m + 1) - ε ^ m * u l m
          = ε ^ m * (ε * u (l + 1) (m + 1) - u l m) := by ring
      _ = ε ^ m * (ε / u l (m + 1) - 1 / u (l + 1) m) := by rw [hlm]
      _ = ε ^ m * (ε ^ m * ε ^ 2) / (ε ^ m * ε * u l (m + 1)) -
            ε ^ m * ε ^ m / (ε ^ m * u (l + 1) m) := by
            field_simp [hpowm, hε]

/-- The $\tau$-function transformation
$u_{l,m} = (\tau_{l,m} \tau_{l+1,m+1}) / (\tau_{l+1,m} \tau_{l,m+1})$. -/
def tauRatio (τ : ℤ → ℤ → K) (l m : ℤ) : K :=
  (τ l m * τ (l + 1) (m + 1)) / (τ (l + 1) m * τ l (m + 1))

/-- Unfolding lemma for `tauRatio`. -/
theorem tauRatio_def (τ : ℤ → ℤ → K) (l m : ℤ) :
    tauRatio τ l m = (τ l m * τ (l + 1) (m + 1)) / (τ (l + 1) m * τ l (m + 1)) := by
  rfl

/-- The non-autonomous bilinear equation satisfied by the $\tau$-function:
$\tau_{l+2,m+1}\tau_{l,m} - \tau_{l+2,m}\tau_{l,m+1}
  - (\gamma_l / \varepsilon^m)\tau_{l+1,m+1}\tau_{l+1,m} = 0$. -/
def isTauBilinear (ε : K) (γ : ℤ → K) (τ : ℤ → ℤ → K) : Prop :=
  ∀ l m : ℤ,
    τ (l + 2) (m + 1) * τ l m - τ (l + 2) m * τ l (m + 1) -
      (γ l / ε ^ m) * τ (l + 1) (m + 1) * τ (l + 1) m = 0

/-- Unfolding lemma for `isTauBilinear`. -/
theorem isTauBilinear_iff (ε : K) (γ : ℤ → K) (τ : ℤ → ℤ → K) :
    isTauBilinear ε γ τ ↔
      ∀ l m : ℤ,
        τ (l + 2) (m + 1) * τ l m - τ (l + 2) m * τ l (m + 1) -
          (γ l / ε ^ m) * τ (l + 1) (m + 1) * τ (l + 1) m = 0 :=
  Iff.rfl

private theorem tauRatio_dkdv_factor (ε : K) {τ : ℤ → ℤ → K}
    (hτ_ne : ∀ l m : ℤ, τ l m ≠ 0) (l m : ℤ) :
    (ε * tauRatio τ (l + 1) (m + 1) - tauRatio τ l m) -
        (ε / tauRatio τ l (m + 1) - 1 / tauRatio τ (l + 1) m) =
      (τ (l + 1) (m + 1) / (τ (l + 1) m * τ l (m + 1) * τ (l + 1) (m + 2) * τ (l + 2) (m + 1))) *
        (ε * τ (l + 1) m *
            (τ (l + 2) (m + 2) * τ l (m + 1) - τ (l + 2) (m + 1) * τ l (m + 2)) -
          τ (l + 1) (m + 2) *
            (τ (l + 2) (m + 1) * τ l m - τ (l + 2) m * τ l (m + 1))) := by
  have hidx1 : l + 1 + 1 = l + 2 := by ring
  have hidx2 : m + 1 + 1 = m + 2 := by ring
  simp only [tauRatio_def, hidx1, hidx2]
  have t1 := hτ_ne l m
  have t2 := hτ_ne (l + 1) m
  have t3 := hτ_ne (l + 2) m
  have t4 := hτ_ne l (m + 1)
  have t5 := hτ_ne (l + 1) (m + 1)
  have t6 := hτ_ne (l + 2) (m + 1)
  have t7 := hτ_ne l (m + 2)
  have t8 := hτ_ne (l + 1) (m + 2)
  field_simp [t1, t2, t3, t4, t5, t6, t7, t8]
  ring

/-- If a nowhere-vanishing $\tau$-function satisfies the non-autonomous bilinear equation
`isTauBilinear ε γ τ` for some $\gamma : \mathbb{Z} \to K$, then `tauRatio τ` solves the
autonomous discrete KdV equation `isAutonomousDKdV ε`. -/
theorem isAutonomousDKdV_of_isTauBilinear {ε : K} (hε : ε ≠ 0) {γ : ℤ → K} {τ : ℤ → ℤ → K}
    (hτ_ne : ∀ l m : ℤ, τ l m ≠ 0) (hτ : isTauBilinear ε γ τ) :
    isAutonomousDKdV ε (tauRatio τ) := by
  rw [isAutonomousDKdV_iff]
  intro l m
  rw [← sub_eq_zero, tauRatio_dkdv_factor ε hτ_ne l m]
  have hpowm : ε ^ m ≠ 0 := zpow_ne_zero m hε
  have hpow1 : ε ^ (m + 1) = ε ^ m * ε := zpow_add_one₀ hε m
  have hb1 :
      τ (l + 2) (m + 1) * τ l m - τ (l + 2) m * τ l (m + 1) =
        (γ l / ε ^ m) * τ (l + 1) (m + 1) * τ (l + 1) m :=
    sub_eq_zero.mp (hτ l m)
  have hb2 :
      τ (l + 2) (m + 2) * τ l (m + 1) - τ (l + 2) (m + 1) * τ l (m + 2) =
        (γ l / (ε ^ m * ε)) * τ (l + 1) (m + 2) * τ (l + 1) (m + 1) := by
    have h := sub_eq_zero.mp (hτ l (m + 1))
    have hidx2 : m + 1 + 1 = m + 2 := by ring
    rwa [hpow1, hidx2] at h
  rw [hb1, hb2]
  have hzero :
      ε * τ (l + 1) m * ((γ l / (ε ^ m * ε)) * τ (l + 1) (m + 2) * τ (l + 1) (m + 1)) -
        τ (l + 1) (m + 2) * ((γ l / ε ^ m) * τ (l + 1) (m + 1) * τ (l + 1) m) = 0 := by
    field_simp [hpowm, hε]
    ring
  rw [hzero, mul_zero]

/-- Conversely (Remark 1.1), if `tauRatio τ` solves `isAutonomousDKdV ε` for a nowhere-vanishing
$\tau$-function and $\varepsilon \neq 0$, then $\tau$ satisfies `isTauBilinear ε γ τ` for some
function $\gamma : \mathbb{Z} \to K$. -/
theorem exists_isTauBilinear_of_isAutonomousDKdV {ε : K} (hε : ε ≠ 0) {τ : ℤ → ℤ → K}
    (hτ_ne : ∀ l m : ℤ, τ l m ≠ 0) (hu : isAutonomousDKdV ε (tauRatio τ)) :
    ∃ γ : ℤ → K, isTauBilinear ε γ τ := by
  let Q : ℤ → ℤ → K := fun l m ↦
    ε ^ m * (τ (l + 2) (m + 1) * τ l m - τ (l + 2) m * τ l (m + 1)) /
      (τ (l + 1) (m + 1) * τ (l + 1) m)
  have hQ_step : ∀ l m : ℤ, Q l (m + 1) = Q l m := by
    intro l m
    have hfac := tauRatio_dkdv_factor ε hτ_ne l m
    have hdiff : (ε * tauRatio τ (l + 1) (m + 1) - tauRatio τ l m) -
        (ε / tauRatio τ l (m + 1) - 1 / tauRatio τ (l + 1) m) = 0 :=
      sub_eq_zero.mpr (hu l m)
    rw [hdiff] at hfac
    have hpre_ne :
        τ (l + 1) (m + 1) /
          (τ (l + 1) m * τ l (m + 1) * τ (l + 1) (m + 2) * τ (l + 2) (m + 1)) ≠ 0 :=
      div_ne_zero (hτ_ne _ _)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (hτ_ne _ _) (hτ_ne _ _)) (hτ_ne _ _))
          (hτ_ne _ _))
    have hzero :
        ε * τ (l + 1) m *
            (τ (l + 2) (m + 2) * τ l (m + 1) - τ (l + 2) (m + 1) * τ l (m + 2)) -
          τ (l + 1) (m + 2) *
            (τ (l + 2) (m + 1) * τ l m - τ (l + 2) m * τ l (m + 1)) = 0 :=
      (mul_eq_zero.mp hfac.symm).resolve_left hpre_ne
    dsimp only [Q]
    have hpowm : ε ^ m ≠ 0 := zpow_ne_zero m hε
    have hpow1 : ε ^ (m + 1) = ε ^ m * ε := zpow_add_one₀ hε m
    have hm1 : m + 1 + 1 = m + 2 := by ring
    rw [hm1, hpow1, div_eq_div_iff
      (mul_ne_zero (hτ_ne _ _) (hτ_ne _ _)) (mul_ne_zero (hτ_ne _ _) (hτ_ne _ _))]
    calc
      ε ^ m * ε * (τ (l + 2) (m + 2) * τ l (m + 1) - τ (l + 2) (m + 1) * τ l (m + 2)) *
          (τ (l + 1) (m + 1) * τ (l + 1) m)
          = ε ^ m * τ (l + 1) (m + 1) *
              (ε * τ (l + 1) m *
                (τ (l + 2) (m + 2) * τ l (m + 1) - τ (l + 2) (m + 1) * τ l (m + 2))) := by ring
      _ = ε ^ m * τ (l + 1) (m + 1) *
            (τ (l + 1) (m + 2) *
              (τ (l + 2) (m + 1) * τ l m - τ (l + 2) m * τ l (m + 1))) := by
            rw [sub_eq_zero.mp hzero]
      _ = ε ^ m * (τ (l + 2) (m + 1) * τ l m - τ (l + 2) m * τ l (m + 1)) *
            (τ (l + 1) (m + 2) * τ (l + 1) (m + 1)) := by ring
  have hQ_const : ∀ l m : ℤ, Q l m = Q l 0 := by
    intro l m
    induction m using Int.induction_on with
    | zero => rfl
    | succ k ih => rw [hQ_step l k, ih]
    | pred k ih =>
      have hk : Q l (-k) = Q l (-k - 1) := by
        have h := hQ_step l (-k - 1)
        rwa [sub_add_cancel] at h
      rw [← hk, ih]
  refine ⟨fun l ↦ Q l 0, fun l m ↦ ?_⟩
  dsimp only
  rw [← hQ_const l m]
  dsimp only [Q]
  have hpowm : ε ^ m ≠ 0 := zpow_ne_zero m hε
  have t5 := hτ_ne (l + 1) (m + 1)
  have t2 := hτ_ne (l + 1) m
  field_simp [hpowm, t5, t2]
  ring

/-- Equivalence (Remark 1.1): for $\varepsilon \neq 0$ and nowhere-vanishing $\tau$, `tauRatio τ`
solves `isAutonomousDKdV ε` if and only if $\tau$ satisfies `isTauBilinear ε γ τ` for some
$\gamma : \mathbb{Z} \to K$. -/
theorem isAutonomousDKdV_tauRatio_iff {ε : K} (hε : ε ≠ 0) {τ : ℤ → ℤ → K}
    (hτ_ne : ∀ l m : ℤ, τ l m ≠ 0) :
    isAutonomousDKdV ε (tauRatio τ) ↔ ∃ γ : ℤ → K, isTauBilinear ε γ τ :=
  ⟨exists_isTauBilinear_of_isAutonomousDKdV hε hτ_ne,
    fun ⟨_, hτ⟩ ↦ isAutonomousDKdV_of_isTauBilinear hε hτ_ne hτ⟩

end DiscreteKdV

section DiscretePainleveSystems

variable {K : Type*} [Field K]

/-- The $l$-direction $q$-Painlevé system of $A_6^{(1)}$-surface type (equivalent to
$q$-P$_{\mathrm{II}}$), with $\alpha_l = \varepsilon^l \alpha_0$ and
$\beta_m = \varepsilon^m \beta_0$. -/
def IsA6SystemL (ε α₀ β₀ : K) (F G : ℤ → ℤ → K) : Prop :=
  ∀ l m : ℤ,
    let αl1 := ε ^ (l + 1) * α₀
    let βm := ε ^ m * β₀
    F (l + 1) m * F l m = (G (l + 1) m + 1) / (αl1 ^ 2 * G (l + 1) m) ∧
      G (l + 1) m * G l m = (βm ^ 2 * (F l m + 1)) / (αl1 ^ 2 * F l m)

/-- The $m$-direction $q$-Painlevé system of $A_6^{(1)}$-surface type (equivalent to
$q$-P$_{\mathrm{III}}^{D_7^{(1)}}$), with $\alpha_l = \varepsilon^l \alpha_0$ and
$\beta_m = \varepsilon^m \beta_0$. -/
def IsA6SystemM (ε α₀ β₀ : K) (G H : ℤ → ℤ → K) : Prop :=
  ∀ l m : ℤ,
    let αl := ε ^ l * α₀
    let βm := ε ^ m * β₀
    G l (m + 1) * G l m =
        (βm ^ 2 * (H l (m + 1) + αl ^ 2)) /
          (H l (m + 1) * (βm ^ 2 * H l (m + 1) + αl ^ 2)) ∧
      H l (m + 1) * H l m = αl ^ 2 / (G l m * (G l m + 1))

/-- Combined $A_6^{(1)}$-surface type discrete Painlevé transcendent system in the $l$- and
$m$-directions together with $H_{l,m} = (F_{l,m} G_{l,m})^{-1}$. -/
structure IsA6TranscendentSystem (ε α₀ β₀ : K) (F G H : ℤ → ℤ → K) : Prop where
  sysL : IsA6SystemL ε α₀ β₀ F G
  sysM : IsA6SystemM ε α₀ β₀ G H
  relH : ∀ l m : ℤ, H l m = 1 / (F l m * G l m)

/-- The $l$-direction $q$-Painlevé system of $A_5^{(1)}$-surface type (equivalent to
$q$-P$_{\mathrm{IV}}$), with $\beta_m = \varepsilon^m \beta_0$. -/
def IsA5SystemL (ε β₀ γ : K) (F G H : ℤ → ℤ → K) : Prop :=
  ∀ l m : ℤ,
    let βm := ε ^ m * β₀
    F (l + 1) m / G l m =
        (βm ^ 2 * (1 + H l m + H l m * F l m)) / (1 + F l m + F l m * G l m) ∧
      G (l + 1) m / H l m =
        (1 + F l m + F l m * G l m) / (γ ^ 2 * (1 + G l m + G l m * H l m)) ∧
      H (l + 1) m / F l m =
        (ε ^ 2 * γ ^ 2 * (1 + G l m + G l m * H l m)) /
          (βm ^ 2 * (1 + H l m + H l m * F l m))

/-- The $m$-direction $q$-Painlevé system of $A_5^{(1)}$-surface type (equivalent to
$q$-P$_{\mathrm{III}}$), with $\alpha_l = \varepsilon^l \alpha_0$ and
$\beta_m = \varepsilon^m \beta_0$. -/
def IsA5SystemM (ε α₀ β₀ γ : K) (F H : ℤ → ℤ → K) : Prop :=
  ∀ l m : ℤ,
    let αl := ε ^ l * α₀
    let βm := ε ^ m * β₀
    F l (m + 1) * F l m =
        (αl ^ 2 * βm ^ 2 * γ ^ 2 * (1 + H l (m + 1))) /
          (H l (m + 1) * (γ ^ 2 + βm ^ 2 * H l (m + 1))) ∧
      H l (m + 1) * H l m =
        (αl ^ 2 * γ ^ 2 * (βm ^ 2 + F l m)) / (βm ^ 2 * F l m * (1 + F l m))

/-- Combined $A_5^{(1)}$-surface type discrete Painlevé transcendent system in the $l$- and
$m$-directions together with $H_{l,m} = \alpha_l^2 / (F_{l,m} G_{l,m})$. -/
structure IsA5TranscendentSystem (ε α₀ β₀ γ : K) (F G H : ℤ → ℤ → K) : Prop where
  sysL : IsA5SystemL ε β₀ γ F G H
  sysM : IsA5SystemM ε α₀ β₀ γ F H
  relH : ∀ l m : ℤ, H l m = (ε ^ l * α₀) ^ 2 / (F l m * G l m)

/-- Unfolding lemma for `IsA6SystemL`. -/
theorem isA6SystemL_iff (ε α₀ β₀ : K) (F G : ℤ → ℤ → K) :
    IsA6SystemL ε α₀ β₀ F G ↔
      ∀ l m : ℤ,
        let αl1 := ε ^ (l + 1) * α₀
        let βm := ε ^ m * β₀
        F (l + 1) m * F l m = (G (l + 1) m + 1) / (αl1 ^ 2 * G (l + 1) m) ∧
          G (l + 1) m * G l m = (βm ^ 2 * (F l m + 1)) / (αl1 ^ 2 * F l m) :=
  Iff.rfl

/-- Unfolding lemma for `IsA6SystemM`. -/
theorem isA6SystemM_iff (ε α₀ β₀ : K) (G H : ℤ → ℤ → K) :
    IsA6SystemM ε α₀ β₀ G H ↔
      ∀ l m : ℤ,
        let αl := ε ^ l * α₀
        let βm := ε ^ m * β₀
        G l (m + 1) * G l m =
            (βm ^ 2 * (H l (m + 1) + αl ^ 2)) /
              (H l (m + 1) * (βm ^ 2 * H l (m + 1) + αl ^ 2)) ∧
          H l (m + 1) * H l m = αl ^ 2 / (G l m * (G l m + 1)) :=
  Iff.rfl

/-- Unfolding lemma for `IsA5SystemL`. -/
theorem isA5SystemL_iff (ε β₀ γ : K) (F G H : ℤ → ℤ → K) :
    IsA5SystemL ε β₀ γ F G H ↔
      ∀ l m : ℤ,
        let βm := ε ^ m * β₀
        F (l + 1) m / G l m =
            (βm ^ 2 * (1 + H l m + H l m * F l m)) / (1 + F l m + F l m * G l m) ∧
          G (l + 1) m / H l m =
            (1 + F l m + F l m * G l m) / (γ ^ 2 * (1 + G l m + G l m * H l m)) ∧
          H (l + 1) m / F l m =
            (ε ^ 2 * γ ^ 2 * (1 + G l m + G l m * H l m)) /
              (βm ^ 2 * (1 + H l m + H l m * F l m)) :=
  Iff.rfl

/-- Unfolding lemma for `IsA5SystemM`. -/
theorem isA5SystemM_iff (ε α₀ β₀ γ : K) (F H : ℤ → ℤ → K) :
    IsA5SystemM ε α₀ β₀ γ F H ↔
      ∀ l m : ℤ,
        let αl := ε ^ l * α₀
        let βm := ε ^ m * β₀
        F l (m + 1) * F l m =
            (αl ^ 2 * βm ^ 2 * γ ^ 2 * (1 + H l (m + 1))) /
              (H l (m + 1) * (γ ^ 2 + βm ^ 2 * H l (m + 1))) ∧
          H l (m + 1) * H l m =
            (αl ^ 2 * γ ^ 2 * (βm ^ 2 + F l m)) / (βm ^ 2 * F l m * (1 + F l m)) :=
  Iff.rfl

end DiscretePainleveSystems

end Papers.arxiv_2503_06013
