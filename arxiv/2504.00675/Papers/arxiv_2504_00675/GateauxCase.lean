module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Fischer, Jobst Ziebell, "Tikhonov
   Well-Posedness and Differentiability on Asymmetrically Normed Spaces", arXiv:2504.00675 (v2),
   https://arxiv.org/abs/2504.00675v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00675.Preliminaries
import TauCeti.Data.EReal.Operations

/-!
# Section 4: The Gâteaux Case

Formalizes Section 4 (`document.tex:599-839`) of Jan Fischer and Jobst Ziebell,
*Tikhonov Well-Posedness and Differentiability on Asymmetrically Normed Spaces*,
`arXiv:2504.00675v2`, establishing the duality between weak Tikhonov well-posedness in the
conjugate asymmetric norm and right Gâteaux differentiability of the Fenchel conjugate.

## Main declarations

- `Papers.arxiv_2504_00675.GateauxCondI`,
  `Papers.arxiv_2504_00675.GateauxCondII`,
  `Papers.arxiv_2504_00675.GateauxCondIII`: the three conditions `(i)`, `(ii)`, and `(iii)` of
  the Section 4 theorem.
- `Papers.arxiv_2504_00675.gateauxCase_one_imp_two`: `(i) → (ii)`.
- `Papers.arxiv_2504_00675.gateauxCase_two_imp_three`: `(ii) → (iii)`.
- `Papers.arxiv_2504_00675.gateauxCase_two_imp_one`: `(ii) → (i)` when $f$ is convex.
- `Papers.arxiv_2504_00675.gateauxCase`: combined statement `(i) → (ii) → (iii)` and
  `(i) ↔ (ii)` under convexity.
- `Papers.arxiv_2504_00675.gateauxCase_symmetric_of_seqWeakLsc_deriv`: Section 4 Remark showing
  that in the symmetric setting ($\bar{p} = p$), sequential weak lower semicontinuity and
  right Gâteaux differentiability yield `(i)`, `(ii)`, and `(iii)` automatically.

## Source correspondence

Corresponds to Section 4 (`document.tex:599-839`) of `arXiv:2504.00675v2`:

- Theorem (`document.tex:601-620`): `Papers.arxiv_2504_00675.gateauxCase` and its components
  `gateauxCase_one_imp_two`, `gateauxCase_two_imp_three`, `gateauxCase_two_imp_one`.
- Remark (`document.tex:622-625`):
  `Papers.arxiv_2504_00675.gateauxCase_symmetric_of_seqWeakLsc_deriv` shows that in the
  symmetric case a weakly convergent minimizing sequence follows automatically; in general
  asymmetric spaces, omitting it would require left differentiability, forcing the setting back
  to a symmetric norm (cf. Remark `rem:WhyNotLeftDiffability`).
-/

public section

noncomputable section

open Filter Metric PaperLib.Metric Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_00675

section Definitions

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Condition `(i)` of the Section 4 Gâteaux theorem (`document.tex:605-610`): $f$ is
sequentially weakly lower semicontinuous at $x$, $f^*$ is right Gâteaux differentiable at $\phi$
with derivative $\psi \mapsto \psi(x)$, and there exists a minimizing sequence $(y_n)$ of
$g = f - \phi$ converging weakly to $x$ in $(E, p)$. -/
def GateauxCondI (p : AsymmetricNorm E) (f : E → EReal) (x : E)
    (φ : AsymmetricNorm.DualCone p.conj) : Prop :=
  AsymmetricNorm.SeqWeakLowerSemicontinuousAt p f x ∧
    HasRightGateauxDerivAt p.conj.dualConeNorm (fenchelConj p f) φ
      (fun ψ : AsymmetricNorm.DualCone p.conj ↦ ψ x) ∧
    ∃ y : ℕ → E,
      Tendsto (fun n ↦ f (y n) - (φ (y n) : EReal)) atTop
        (nhds (⨅ z : E, f z - (φ z : EReal))) ∧
      WeakConverges p y x

lemma gateauxCondI_iff {p : AsymmetricNorm E} {f : E → EReal} {x : E}
    {φ : AsymmetricNorm.DualCone p.conj} :
    GateauxCondI p f x φ ↔
      AsymmetricNorm.SeqWeakLowerSemicontinuousAt p f x ∧
        HasRightGateauxDerivAt p.conj.dualConeNorm (fenchelConj p f) φ
          (fun ψ : AsymmetricNorm.DualCone p.conj ↦ ψ x) ∧
        ∃ y : ℕ → E,
          Tendsto (fun n ↦ f (y n) - (φ (y n) : EReal)) atTop
            (nhds (⨅ z : E, f z - (φ z : EReal))) ∧
          WeakConverges p y x := Iff.rfl

lemma gateauxCondI_def (p : AsymmetricNorm E) (f : E → EReal) (x : E)
    (φ : AsymmetricNorm.DualCone p.conj) :
    GateauxCondI p f x φ =
      (AsymmetricNorm.SeqWeakLowerSemicontinuousAt p f x ∧
        HasRightGateauxDerivAt p.conj.dualConeNorm (fenchelConj p f) φ
          (fun ψ : AsymmetricNorm.DualCone p.conj ↦ ψ x) ∧
        ∃ y : ℕ → E,
          Tendsto (fun n ↦ f (y n) - (φ (y n) : EReal)) atTop
            (nhds (⨅ z : E, f z - (φ z : EReal))) ∧
          WeakConverges p y x) := propext gateauxCondI_iff

/-- Condition `(ii)` of the Section 4 Gâteaux theorem (`document.tex:611-614`): $x$ minimizes
$g = f - \phi$, and every minimizing sequence $(y_n)$ of $g$ converges weakly to $x$ in the
conjugate space $\bar{X} = (E, p^*)$. -/
def GateauxCondII (p : AsymmetricNorm E) (f : E → EReal) (x : E)
    (φ : AsymmetricNorm.DualCone p.conj) : Prop :=
  f x - (φ x : EReal) = (⨅ z : E, f z - (φ z : EReal)) ∧
    ∀ y : ℕ → E,
      Tendsto (fun n ↦ f (y n) - (φ (y n) : EReal)) atTop (nhds (f x - (φ x : EReal))) →
        WeakConverges p.conj y x

lemma gateauxCondII_iff {p : AsymmetricNorm E} {f : E → EReal} {x : E}
    {φ : AsymmetricNorm.DualCone p.conj} :
    GateauxCondII p f x φ ↔
      f x - (φ x : EReal) = (⨅ z : E, f z - (φ z : EReal)) ∧
        ∀ y : ℕ → E,
          Tendsto (fun n ↦ f (y n) - (φ (y n) : EReal)) atTop
            (nhds (f x - (φ x : EReal))) →
            WeakConverges p.conj y x := Iff.rfl

lemma gateauxCondII_def (p : AsymmetricNorm E) (f : E → EReal) (x : E)
    (φ : AsymmetricNorm.DualCone p.conj) :
    GateauxCondII p f x φ =
      (f x - (φ x : EReal) = (⨅ z : E, f z - (φ z : EReal)) ∧
        ∀ y : ℕ → E,
          Tendsto (fun n ↦ f (y n) - (φ (y n) : EReal)) atTop
            (nhds (f x - (φ x : EReal))) →
            WeakConverges p.conj y x) := propext gateauxCondII_iff

/-- Condition `(iii)` of the Section 4 Gâteaux theorem (`document.tex:615`): $f(x)$ is finite
and coincides with its biconjugate $f^{**}(x) = f(x)$. -/
def GateauxCondIII (p : AsymmetricNorm E) (f : E → EReal) (x : E) : Prop :=
  f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ fenchelPreconj p (fenchelConj p f) x = f x

lemma gateauxCondIII_iff {p : AsymmetricNorm E} {f : E → EReal} {x : E} :
    GateauxCondIII p f x ↔ f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ fenchelPreconj p (fenchelConj p f) x = f x :=
  Iff.rfl

lemma gateauxCondIII_def (p : AsymmetricNorm E) (f : E → EReal) (x : E) :
    GateauxCondIII p f x =
      (f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ fenchelPreconj p (fenchelConj p f) x = f x) :=
  propext gateauxCondIII_iff

end Definitions

section Helpers

private lemma ereal_iSup_neg {α : Type*} (u : α → EReal) :
    (⨆ a, -u a) = -⨅ a, u a := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun a ↦ ?_
    exact EReal.neg_le_neg_iff.mpr (iInf_le u a)
  · rw [← neg_neg (⨆ a, -u a), EReal.neg_le_neg_iff]
    refine le_iInf fun a ↦ ?_
    rw [← neg_neg (u a), EReal.neg_le_neg_iff]
    exact le_iSup (fun a' ↦ -u a') a

private lemma ereal_sub_coe_ne_bot {a : EReal} (ha : a ≠ ⊥) (r : ℝ) :
    a - (r : EReal) ≠ ⊥ := by
  induction a with
  | bot => exact absurd rfl ha
  | coe s =>
    rw [← EReal.coe_sub]
    exact EReal.coe_ne_bot _
  | top =>
    rw [EReal.top_sub_coe]
    exact top_ne_bot

private lemma ereal_le_of_forall_pos_sub_le {a : ℝ} {b : EReal}
    (h : ∀ ε > 0, ((a - ε : ℝ) : EReal) ≤ b) : (a : EReal) ≤ b := by
  induction b with
  | bot =>
    exfalso
    have h1 := h 1 zero_lt_one
    exact not_le_of_gt (EReal.bot_lt_coe (a - 1)) h1
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hε' := EReal.coe_le_coe_iff.mp (h ε hε)
    linarith
  | top => exact le_top

private lemma ereal_le_of_forall_pos_le_add {a : EReal} (ha : a ≠ ⊥) {b : ℝ}
    (h : ∀ ε > 0, a ≤ ((b + ε : ℝ) : EReal)) : a ≤ (b : EReal) := by
  induction a with
  | bot => exact absurd rfl ha
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    exact EReal.coe_le_coe_iff.mp (h ε hε)
  | top =>
    exfalso
    have h1 := h 1 zero_lt_one
    exact not_le_of_gt (EReal.coe_lt_top (b + 1)) h1

private lemma ereal_tendsto_of_bounds {u : ℕ → EReal} {m : ℝ}
    (hlo : ∀ᶠ n in atTop, (m : EReal) ≤ u n)
    (hhi : ∀ ε > 0, ∀ᶠ n in atTop, u n ≤ ((m + ε : ℝ) : EReal)) :
    Tendsto u atTop (nhds (m : EReal)) := by
  rw [tendsto_order]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · induction b with
    | bot => exact hlo.mono fun n hn ↦ lt_of_lt_of_le (EReal.bot_lt_coe m) hn
    | coe c =>
      have hcm : (c : EReal) < (m : EReal) := hb
      exact hlo.mono fun n hn ↦ lt_of_lt_of_le hcm hn
    | top => exact absurd hb (not_lt_of_ge le_top)
  · induction b with
    | bot => exact absurd hb (not_lt_of_ge bot_le)
    | coe c =>
      have hmc : m < c := EReal.coe_lt_coe_iff.mp hb
      have hε : 0 < (c - m) / 2 := by linarith
      refine (hhi ((c - m) / 2) hε).mono fun n hn ↦ ?_
      exact lt_of_le_of_lt hn (EReal.coe_lt_coe_iff.mpr (by linarith))
    | top =>
      refine (hhi 1 zero_lt_one).mono fun n hn ↦ ?_
      exact lt_of_le_of_lt hn (EReal.coe_lt_top (m + 1))

private noncomputable def buildSubseq_aux {P : ℕ → ℕ → Prop} (h : ∀ k N : ℕ, ∃ n ≥ N, P k n) :
    ℕ → ℕ
  | 0 => Classical.choose (h 0 1)
  | k + 1 => Classical.choose (h (k + 1) (buildSubseq_aux h k + 1))

private lemma buildSubseq_one_le {P : ℕ → ℕ → Prop} (h : ∀ k N : ℕ, ∃ n ≥ N, P k n) :
    ∀ k, 1 ≤ buildSubseq_aux h k
  | 0 => (Classical.choose_spec (h 0 1)).1
  | k + 1 =>
    le_trans (Nat.le_add_left 1 _) (Classical.choose_spec (h (k + 1) (buildSubseq_aux h k + 1))).1

private lemma buildSubseq_strictMono {P : ℕ → ℕ → Prop} (h : ∀ k N : ℕ, ∃ n ≥ N, P k n) :
    StrictMono (buildSubseq_aux h) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hk := (Classical.choose_spec (h (k + 1) (buildSubseq_aux h k + 1))).1
  exact Nat.lt_of_succ_le hk

private lemma buildSubseq_spec {P : ℕ → ℕ → Prop} (h : ∀ k N : ℕ, ∃ n ≥ N, P k n) :
    ∀ k, P k (buildSubseq_aux h k)
  | 0 => (Classical.choose_spec (h 0 1)).2
  | k + 1 => (Classical.choose_spec (h (k + 1) (buildSubseq_aux h k + 1))).2

private lemma fenchelConj_eq_neg_iInf_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : AsymmetricNorm E) (f : E → EReal) (φ : AsymmetricNorm.DualCone p.conj) :
    fenchelConj p f φ = -(⨅ z : E, f z - (φ z : EReal)) := by
  rw [fenchelConj_apply, ← ereal_iSup_neg]
  refine iSup_congr fun z ↦ ?_
  exact (EReal.neg_sub_coe (f z) (φ z)).symm

private lemma fenchelConj_ne_bot_of_proper {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : AsymmetricNorm E) {f : E → EReal} (hf : IsProperFunc f)
    (φ : AsymmetricNorm.DualCone p.conj) : fenchelConj p f φ ≠ ⊥ := by
  obtain ⟨hbot, x₀, htop⟩ := isProperFunc_iff.mp hf
  have hle : ((φ x₀ : EReal) - f x₀) ≤ fenchelConj p f φ := by
    rw [fenchelConj_apply]
    exact le_iSup (fun z ↦ (φ z : EReal) - f z) x₀
  intro hbot_eq
  rw [hbot_eq, le_bot_iff] at hle
  have hreal : f x₀ = ((f x₀).toReal : EReal) := (EReal.coe_toReal htop (hbot x₀)).symm
  rw [hreal, ← EReal.coe_sub] at hle
  exact EReal.coe_ne_bot _ hle

private lemma isContinuousConeLinearReal_eval_conj {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : AsymmetricNorm E) (x : E) :
    IsContinuousConeLinearReal p.conj.dualConeNorm
      (fun ψ : AsymmetricNorm.DualCone p.conj ↦ ψ x) :=
  isContinuousConeLinearReal_iff.mpr
    ⟨fun ψ₁ ψ₂ ↦ AsymmetricNorm.DualCone.add_apply ψ₁ ψ₂ x,
     fun r ψ ↦ AsymmetricNorm.DualCone.smul_apply r ψ x,
     p.continuous_eval_dualCone_conj x⟩

end Helpers

section MainTheorems

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Gâteaux case, `(ii) → (iii)`** (`document.tex:630`): if $x$ minimizes $g = f - \phi$
(in particular if `(ii)` holds), then $f(x) \in \mathbb{R}$ and $f^{**}(x) = f(x)$. -/
theorem gateauxCase_two_imp_three (p : AsymmetricNorm E) {f : E → EReal}
    (hf : IsProperFunc f) (x : E) (φ : AsymmetricNorm.DualCone p.conj)
    (hii : GateauxCondII p f x φ) :
    GateauxCondIII p f x := by
  obtain ⟨hbot, x₀, htop⟩ := isProperFunc_iff.mp hf
  obtain ⟨hx_min, _⟩ := gateauxCondII_iff.mp hii
  have hgx_ne_bot : f x - (φ x : EReal) ≠ ⊥ := ereal_sub_coe_ne_bot (hbot x) (φ x)
  have hgx_le : f x - (φ x : EReal) ≤ f x₀ - (φ x₀ : EReal) := by
    rw [hx_min]
    exact iInf_le (fun z ↦ f z - (φ z : EReal)) x₀
  have hgx₀_ne_top : f x₀ - (φ x₀ : EReal) ≠ ⊤ := by
    have hreal : f x₀ = ((f x₀).toReal : EReal) := (EReal.coe_toReal htop (hbot x₀)).symm
    rw [hreal, ← EReal.coe_sub]
    exact EReal.coe_ne_top _
  have hgx_ne_top : f x - (φ x : EReal) ≠ ⊤ :=
    ne_top_of_le_ne_top hgx₀_ne_top hgx_le
  have hfx_ne_top : f x ≠ ⊤ := by
    intro hfx_top
    rw [hfx_top, EReal.top_sub_coe] at hgx_ne_top
    exact hgx_ne_top rfl
  have hconj_eq : fenchelConj p f φ = (φ x : EReal) - f x := by
    rw [fenchelConj_eq_neg_iInf_sub, ← hx_min]
    exact EReal.neg_sub_coe (f x) (φ x)
  have hbiconj_ge : f x ≤ fenchelPreconj p (fenchelConj p f) x := by
    have hle : (φ x : EReal) - fenchelConj p f φ ≤ fenchelPreconj p (fenchelConj p f) x := by
      rw [fenchelPreconj_apply]
      exact le_iSup (fun ψ : AsymmetricNorm.DualCone p.conj ↦ (ψ x : EReal) - fenchelConj p f ψ) φ
    have hfx_real : f x = ((f x).toReal : EReal) := (EReal.coe_toReal hfx_ne_top (hbot x)).symm
    have heq : (φ x : EReal) - fenchelConj p f φ = f x := by
      rw [hconj_eq, hfx_real, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
      ring
    exact heq ▸ hle
  refine gateauxCondIII_iff.mpr ⟨hbot x, hfx_ne_top, le_antisymm ?_ hbiconj_ge⟩
  exact double_conjugate_le p f x

private lemma gateauxCase_one_imp_two_weak (p : AsymmetricNorm E) {f : E → EReal}
    (hf : IsProperFunc f) (x : E) (φ : AsymmetricNorm.DualCone p.conj)
    (hdiff : HasRightGateauxDerivAt p.conj.dualConeNorm (fenchelConj p f) φ
      (fun ψ : AsymmetricNorm.DualCone p.conj ↦ ψ x))
    {y : ℕ → E}
    (hy : Tendsto (fun n ↦ f (y n) - (φ (y n) : EReal)) atTop
      (nhds (⨅ z : E, f z - (φ z : EReal)))) :
    WeakConverges p.conj y x := by
  obtain ⟨hbot, _, _⟩ := isProperFunc_iff.mp hf
  have hdiff' := (p.conj.dualConeNorm.hasRightGateauxDerivAt_iff_real (fenchelConj p f) φ
    (fun ψ : AsymmetricNorm.DualCone p.conj ↦ ψ x)).mp
    (hasRightGateauxDerivAt_iff.mp hdiff)
  obtain ⟨r₀, hconj_real, _, hd⟩ := hdiff'
  have hinf_eq : (⨅ z : E, f z - (φ z : EReal)) = ((-r₀ : ℝ) : EReal) := by
    have hneg := fenchelConj_eq_neg_iInf_sub p f φ
    rw [hconj_real] at hneg
    have h2 := congrArg Neg.neg hneg
    simpa using h2.symm
  by_contra hnot
  rw [weakConverges_iff] at hnot
  push Not at hnot
  obtain ⟨ψ₀, hψ₀_pos⟩ := hnot
  set L := Filter.limsup (fun n ↦ (ψ₀ (y n - x) : EReal)) atTop
  have hc_pos : ∃ c : ℝ, 0 < c ∧ (c : EReal) < L := by
    by_cases htop : L = ⊤
    · exact ⟨1, zero_lt_one, htop ▸ EReal.coe_lt_top 1⟩
    · have hne_bot : L ≠ ⊥ := fun h ↦ not_lt_of_ge (by simp [h]) hψ₀_pos
      have hreal : 0 < L.toReal := by
        have hlt : ((0 : ℝ) : EReal) < (L.toReal : EReal) := by
          simpa [EReal.coe_toReal htop hne_bot] using hψ₀_pos
        exact EReal.coe_lt_coe_iff.mp hlt
      refine ⟨L.toReal / 2, half_pos hreal, ?_⟩
      have hlt : (L.toReal / 2 : ℝ) < L.toReal := half_lt_self hreal
      rw [← EReal.coe_toReal htop hne_bot]
      exact EReal.coe_lt_coe_iff.mpr hlt
  obtain ⟨c, hc, hcL⟩ := hc_pos
  have hfreq : ∀ N : ℕ, ∃ n ≥ N, c < ψ₀ (y n - x) := by
    intro N
    by_contra! hle
    have hlim_le : L ≤ (c : EReal) := by
      refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
      rw [eventually_atTop]
      exact ⟨N, fun n hn ↦ EReal.coe_le_coe_iff.mpr (hle n hn)⟩
    exact not_lt_of_ge hlim_le hcL
  let s : ℝ≥0 := (c⁻¹).toNNReal
  have hs_val : (s : ℝ) = c⁻¹ := Real.coe_toNNReal c⁻¹ (inv_nonneg.mpr hc.le)
  let ψ : AsymmetricNorm.DualCone p.conj := s • ψ₀
  have hfreq_ge1 : ∀ _ N : ℕ, ∃ n ≥ N, 1 ≤ ψ (y n - x) := by
    intro _ N
    obtain ⟨n, hn, hcn⟩ := hfreq N
    refine ⟨n, hn, ?_⟩
    have hmul : 1 ≤ c⁻¹ * ψ₀ (y n - x) := by
      calc (1 : ℝ) = c⁻¹ * c := (inv_mul_cancel₀ hc.ne').symm
        _ ≤ c⁻¹ * ψ₀ (y n - x) := mul_le_mul_of_nonneg_left hcn.le (inv_nonneg.mpr hc.le)
    rw [show ψ (y n - x) = (s : ℝ) * ψ₀ (y n - x) from AsymmetricNorm.DualCone.smul_apply s ψ₀ _,
      hs_val]
    exact hmul
  let idx : ℕ → ℕ := buildSubseq_aux hfreq_ge1
  have hidx_mono : StrictMono idx := buildSubseq_strictMono hfreq_ge1
  have hidx_ge1 : ∀ k, 1 ≤ ψ (y (idx k) - x) := buildSubseq_spec hfreq_ge1
  let z : ℕ → E := fun k ↦ y (idx k)
  have hz_tend : Tendsto (fun k ↦ f (z k) - (φ (z k) : EReal)) atTop (nhds ((-r₀ : ℝ) : EReal)) :=
    hinf_eq ▸ hy.comp hidx_mono.tendsto_atTop
  have h_lower : ∀ t : ℝ, 0 < t →
      ((t * (ψ x + 1) : ℝ) : EReal) ≤
        fenchelConj p f (φ + t.toNNReal • ψ) - fenchelConj p f φ := by
    intro t ht
    refine ereal_le_of_forall_pos_sub_le fun ε hε ↦ ?_
    have ht_val : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.le
    have hev_hi : ∀ᶠ k in atTop,
        f (z k) - (φ (z k) : EReal) < ((-r₀ + ε : ℝ) : EReal) :=
      hz_tend (Iio_mem_nhds (EReal.coe_lt_coe_iff.mpr (by linarith)))
    have hev_lo : ∀ᶠ k in atTop,
        ((-r₀ - ε : ℝ) : EReal) < f (z k) - (φ (z k) : EReal) :=
      hz_tend (Ioi_mem_nhds (EReal.coe_lt_coe_iff.mpr (by linarith)))
    obtain ⟨k, hk_hi, hk_lo⟩ := (hev_hi.and hev_lo).exists
    have hgk_ne_bot : f (z k) - (φ (z k) : EReal) ≠ ⊥ := ereal_sub_coe_ne_bot (hbot (z k)) _
    have hgk_ne_top : f (z k) - (φ (z k) : EReal) ≠ ⊤ :=
      ne_top_of_lt hk_hi
    have hfk_ne_top : f (z k) ≠ ⊤ := by
      intro htop
      rw [htop, EReal.top_sub_coe] at hgk_ne_top
      exact hgk_ne_top rfl
    let fzk : ℝ := (f (z k)).toReal
    have hfk_real : f (z k) = (fzk : EReal) :=
      (EReal.coe_toReal hfk_ne_top (hbot (z k))).symm
    have hgk_real : f (z k) - (φ (z k) : EReal) = ((fzk - φ (z k) : ℝ) : EReal) := by
      rw [hfk_real, ← EReal.coe_sub]
    rw [hgk_real, EReal.coe_lt_coe_iff] at hk_hi
    have hfy : (((φ + t.toNNReal • ψ) (z k) : ℝ) : EReal) - f (z k) ≤
        fenchelConj p f (φ + t.toNNReal • ψ) := by
      rw [fenchelConj_apply]
      exact le_iSup (fun w ↦ (((φ + t.toNNReal • ψ) w : ℝ) : EReal) - f w) (z k)
    have hlin_sub : (((φ + t.toNNReal • ψ) (z k) : ℝ) : EReal) - f (z k) - fenchelConj p f φ ≤
        fenchelConj p f (φ + t.toNNReal • ψ) - fenchelConj p f φ := by
      rw [hconj_real]
      exact EReal.sub_le_sub hfy le_rfl
    refine le_trans ?_ hlin_sub
    rw [hfk_real, hconj_real, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    rw [AsymmetricNorm.DualCone.add_apply,
      AsymmetricNorm.DualCone.smul_apply t.toNNReal ψ (z k), ht_val]
    have hψ_ge : ψ x + 1 ≤ ψ (z k) := by
      have h1 := hidx_ge1 k
      dsimp [z] at h1 ⊢
      rw [ψ.map_sub] at h1
      linarith
    have hmul : t * (ψ x + 1) ≤ t * ψ (z k) := mul_le_mul_of_nonneg_left hψ_ge ht.le
    linarith
  obtain ⟨δ, hδ, hδ_prop⟩ := hd ψ (1 / 2) (by norm_num)
  let t : ℝ := δ / 2
  have ht0 : 0 < t := half_pos hδ
  have htδ : t < δ := half_lt_self hδ
  obtain ⟨s_val, hs_eq, hs_bound⟩ := hδ_prop t ht0 htδ
  have h1 := h_lower t ht0
  rw [hs_eq, hconj_real, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h1
  have h2 := (abs_le.mp hs_bound).2
  linarith

/-- **Gâteaux case, `(i) → (ii)`** (`document.tex:648-680`): if $f$ is proper and `(i)` holds,
then $x$ minimizes $g = f - \phi$ and every minimizing sequence converges weakly to $x$ in
$\bar{X} = (E, p^*)$. -/
theorem gateauxCase_one_imp_two (p : AsymmetricNorm E) {f : E → EReal}
    (hf : IsProperFunc f) (x : E) (φ : AsymmetricNorm.DualCone p.conj)
    (hi : GateauxCondI p f x φ) :
    GateauxCondII p f x φ := by
  obtain ⟨hbot, _, _⟩ := isProperFunc_iff.mp hf
  obtain ⟨hf_lsc, hf_diff, y₀, hy₀_tend, hy₀_weak⟩ := gateauxCondI_iff.mp hi
  have hy₀_conj : WeakConverges p.conj y₀ x :=
    gateauxCase_one_imp_two_weak p hf x φ hf_diff hy₀_tend
  have hdiff' := (p.conj.dualConeNorm.hasRightGateauxDerivAt_iff_real (fenchelConj p f) φ
    (fun ψ : AsymmetricNorm.DualCone p.conj ↦ ψ x)).mp
    (hasRightGateauxDerivAt_iff.mp hf_diff)
  obtain ⟨r₀, hconj_real, _, _⟩ := hdiff'
  have hinf_eq : (⨅ z : E, f z - (φ z : EReal)) = ((-r₀ : ℝ) : EReal) := by
    have hneg := fenchelConj_eq_neg_iInf_sub p f φ
    rw [hconj_real] at hneg
    have h2 := congrArg Neg.neg hneg
    simpa using h2.symm
  have hgx_le_inf : f x - (φ x : EReal) ≤ (⨅ z : E, f z - (φ z : EReal)) := by
    rw [hinf_eq]
    have hfx_le_liminf : f x ≤ Filter.liminf (fun n ↦ f (y₀ n)) atTop :=
      (AsymmetricNorm.seqWeakLowerSemicontinuousAt_iff.mp hf_lsc) y₀
        (AsymmetricNorm.weakTendsto_iff.mpr (weakConverges_iff.mp hy₀_weak))
    have hφ_lim : Filter.limsup (fun n ↦ (φ (y₀ n - x) : EReal)) atTop ≤ 0 :=
      (weakConverges_iff.mp hy₀_conj) φ
    have hfx_le_eps : ∀ ε > 0, f x ≤ ((-r₀ + φ x + ε : ℝ) : EReal) := by
      intro ε hε
      have hε2 : 0 < ε / 2 := half_pos hε
      have hev_g : ∀ᶠ n in atTop,
          f (y₀ n) - (φ (y₀ n) : EReal) < ((-r₀ + ε / 2 : ℝ) : EReal) :=
        (hinf_eq ▸ hy₀_tend) (Iio_mem_nhds (EReal.coe_lt_coe_iff.mpr (by linarith)))
      have hev_φ : ∀ᶠ n in atTop, (φ (y₀ n - x) : EReal) < ((ε / 2 : ℝ) : EReal) :=
        eventually_lt_of_limsup_lt (lt_of_le_of_lt hφ_lim (EReal.coe_lt_coe_iff.mpr hε2))
      have hev_f : ∀ᶠ n in atTop, f (y₀ n) ≤ ((-r₀ + φ x + ε : ℝ) : EReal) := by
        refine (hev_g.and hev_φ).mono fun n ⟨hn_g, hn_φ⟩ ↦ ?_
        have hn_φ' : φ (y₀ n) - φ x < ε / 2 := by
          rw [← φ.map_sub]
          exact EReal.coe_lt_coe_iff.mp hn_φ
        have hfn_ne_top : f (y₀ n) ≠ ⊤ := by
          intro htop
          rw [htop, EReal.top_sub_coe] at hn_g
          exact not_lt_of_ge le_top hn_g
        have hfn_real : f (y₀ n) = ((f (y₀ n)).toReal : EReal) :=
          (EReal.coe_toReal hfn_ne_top (hbot (y₀ n))).symm
        rw [hfn_real, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hn_g
        rw [hfn_real, EReal.coe_le_coe_iff]
        linarith
      have hlim_le : Filter.liminf (fun n ↦ f (y₀ n)) atTop ≤ ((-r₀ + φ x + ε : ℝ) : EReal) :=
        Filter.liminf_le_of_frequently_le hev_f.frequently
      exact le_trans hfx_le_liminf hlim_le
    have hfx_le : f x ≤ ((-r₀ + φ x : ℝ) : EReal) :=
      ereal_le_of_forall_pos_le_add (hbot x) hfx_le_eps
    have hfx_ne_top : f x ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) (hfx_le_eps 1 zero_lt_one)
    have hfx_real : f x = ((f x).toReal : EReal) := (EReal.coe_toReal hfx_ne_top (hbot x)).symm
    rw [hfx_real, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    rw [hfx_real, EReal.coe_le_coe_iff] at hfx_le
    linarith
  have hx_min : f x - (φ x : EReal) = (⨅ z : E, f z - (φ z : EReal)) :=
    le_antisymm hgx_le_inf (iInf_le (fun z ↦ f z - (φ z : EReal)) x)
  refine gateauxCondII_iff.mpr ⟨hx_min, fun y hy ↦ ?_⟩
  exact gateauxCase_one_imp_two_weak p hf x φ hf_diff (hx_min ▸ hy)

private lemma fenchelConj_secant_mono (p : AsymmetricNorm E) (f : E → EReal) (hf : IsProperFunc f)
    (φ ψ : AsymmetricNorm.DualCone p.conj)
    {m : ℝ} (hφ : fenchelConj p f φ = ((-m : ℝ) : EReal))
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    ((s⁻¹ : ℝ) : EReal) * (fenchelConj p f (φ + s.toNNReal • ψ) - fenchelConj p f φ) ≤
      ((t⁻¹ : ℝ) : EReal) * (fenchelConj p f (φ + t.toNNReal • ψ) - fenchelConj p f φ) := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  by_cases htop : fenchelConj p f (φ + t.toNNReal • ψ) = ⊤
  · rw [htop, hφ, EReal.top_sub_coe, EReal.coe_mul_top_of_pos (inv_pos.mpr ht)]
    exact le_top
  · have hconv : IsEpigraphConvex (fenchelConj p f) :=
      isConvexFunc_iff.mp (fenchelConj_isConvexFunc p f)
    let a : ℝ≥0 := (1 - s / t).toNNReal
    let b : ℝ≥0 := (s / t).toNNReal
    have ha_val : (a : ℝ) = 1 - s / t :=
      Real.coe_toNNReal _ (sub_nonneg.mpr ((div_le_one ht).mpr hst))
    have hb_val : (b : ℝ) = s / t :=
      Real.coe_toNNReal _ (div_nonneg hs.le ht.le)
    have hab : a + b = 1 := by
      ext
      simp [ha_val, hb_val]
    have hcomb : a • φ + b • (φ + t.toNNReal • ψ) = φ + s.toNNReal • ψ := by
      ext z
      rw [AsymmetricNorm.DualCone.add_apply, AsymmetricNorm.DualCone.smul_apply,
        AsymmetricNorm.DualCone.smul_apply, AsymmetricNorm.DualCone.add_apply,
        AsymmetricNorm.DualCone.add_apply, AsymmetricNorm.DualCone.smul_apply,
        AsymmetricNorm.DualCone.smul_apply, ha_val, hb_val,
        Real.coe_toNNReal s hs.le, Real.coe_toNNReal t ht.le]
      have hst_mul : (s / t) * t = s := div_mul_cancel₀ s ht.ne'
      calc (1 - s / t) * φ z + (s / t) * (φ z + t * ψ z)
          = ((1 - s / t) + s / t) * φ z + ((s / t) * t) * ψ z := by ring
        _ = φ z + s * ψ z := by rw [hst_mul]; ring
    have hφ_ne_top : fenchelConj p f φ ≠ ⊤ := hφ ▸ EReal.coe_ne_top (-m)
    have hle := hconv.le_coe (x := φ) (y := φ + t.toNNReal • ψ) hφ_ne_top htop hab
    rw [hcomb, hφ, EReal.toReal_coe] at hle
    have hbot_s : fenchelConj p f (φ + s.toNNReal • ψ) ≠ ⊥ :=
      fenchelConj_ne_bot_of_proper p hf (φ + s.toNNReal • ψ)
    have htop_s : fenchelConj p f (φ + s.toNNReal • ψ) ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) hle
    have hs_real : fenchelConj p f (φ + s.toNNReal • ψ) =
        ((fenchelConj p f (φ + s.toNNReal • ψ)).toReal : EReal) :=
      (EReal.coe_toReal htop_s hbot_s).symm
    have hbot_t : fenchelConj p f (φ + t.toNNReal • ψ) ≠ ⊥ :=
      fenchelConj_ne_bot_of_proper p hf (φ + t.toNNReal • ψ)
    have ht_real : fenchelConj p f (φ + t.toNNReal • ψ) =
        ((fenchelConj p f (φ + t.toNNReal • ψ)).toReal : EReal) :=
      (EReal.coe_toReal htop hbot_t).symm
    rw [hs_real, EReal.coe_le_coe_iff, ha_val, hb_val] at hle
    rw [hs_real, ht_real, hφ, ← EReal.coe_sub, ← EReal.coe_sub,
      ← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    set S := (fenchelConj p f (φ + s.toNNReal • ψ)).toReal
    set T := (fenchelConj p f (φ + t.toNNReal • ψ)).toReal
    have hs_diff : S - -m ≤ (s / t) * (T - -m) := by linarith
    have hs_inv : 0 ≤ s⁻¹ := inv_nonneg.mpr hs.le
    calc s⁻¹ * (S - -m) ≤ s⁻¹ * ((s / t) * (T - -m)) :=
          mul_le_mul_of_nonneg_left hs_diff hs_inv
      _ = t⁻¹ * (T - -m) := by
          rw [← mul_assoc]
          congr 1
          field_simp [hs.ne', ht.ne']

private lemma g_convex_combination_le (p : AsymmetricNorm E) {f : E → EReal}
    (hconv : IsConvexFunc f) (φ : AsymmetricNorm.DualCone p.conj)
    {x y : E} {r₀ fy : ℝ} (hfx : f x = (r₀ : EReal)) (hfy : f (x + y) = (fy : EReal))
    {t : ℝ} (ht : 1 < t) :
    f (x + (t⁻¹) • y) - (φ (x + (t⁻¹) • y) : EReal) ≤
      (((r₀ - φ x) + t⁻¹ * ((fy - φ (x + y)) - (r₀ - φ x)) : ℝ) : EReal) := by
  have hconv_r : Convex ℝ {q : E × ℝ | f q.1 ≤ (q.2 : EReal)} :=
    (isEpigraphConvex_iff_convex_real f).mp (isConvexFunc_iff.mp hconv)
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  let a : ℝ := t⁻¹
  let b : ℝ := 1 - t⁻¹
  have ha : 0 ≤ a := inv_nonneg.mpr ht0.le
  have hb : 0 ≤ b := sub_nonneg.mpr ((inv_le_one₀ ht0).mpr ht.le)
  have hab : a + b = 1 := by ring
  have hmem := hconv_r (x := (x + y, fy)) (by simp [hfy]) (y := (x, r₀)) (by simp [hfx])
    ha hb hab
  have hpt : a • (x + y) + b • x = x + (t⁻¹) • y := by
    dsimp [a, b]
    rw [smul_add, add_right_comm, ← add_smul]
    have h1 : t⁻¹ + (1 - t⁻¹) = (1 : ℝ) := by ring
    rw [h1, one_smul]
  have hf_le_pre : f (a • (x + y) + b • x) ≤ ((a * fy + b * r₀ : ℝ) : EReal) := by
    simpa [smul_eq_mul] using hmem
  have hf_le : f (x + (t⁻¹) • y) ≤ ((a * fy + b * r₀ : ℝ) : EReal) := by
    rwa [hpt] at hf_le_pre
  have hφ_eq : φ (x + (t⁻¹) • y) = a * φ (x + y) + b * φ x := by
    rw [φ.map_add, φ.map_smul, φ.map_add]
    dsimp [a, b]
    ring
  have hsub : f (x + (t⁻¹) • y) - (φ (x + (t⁻¹) • y) : EReal) ≤
      ((a * fy + b * r₀ : ℝ) : EReal) - ((a * φ (x + y) + b * φ x : ℝ) : EReal) := by
    rw [hφ_eq]
    exact EReal.sub_le_sub hf_le le_rfl
  refine hsub.trans_eq ?_
  rw [← EReal.coe_sub, EReal.coe_eq_coe_iff]
  dsimp [a, b]
  ring

private lemma gateauxCase_two_imp_one_secant_bound (p : AsymmetricNorm E) {f : E → EReal}
    (hf : IsProperFunc f) (hconv : IsConvexFunc f) (x : E)
    (φ : AsymmetricNorm.DualCone p.conj) (hx_min : f x - (φ x : EReal) = ⨅ z, f z - (φ z : EReal))
    (hseq : ∀ y : ℕ → E,
      Tendsto (fun n ↦ f (y n) - (φ (y n) : EReal)) atTop (nhds (f x - (φ x : EReal))) →
        WeakConverges p.conj y x)
    {r₀ m : ℝ} (hfx : f x = (r₀ : EReal)) (hm : m = r₀ - φ x)
    (hconj_eq : fenchelConj p f φ = ((-m : ℝ) : EReal))
    (ψ : AsymmetricNorm.DualCone p.conj) {μ : ℝ} (hμ : 0 < μ) :
    ∃ δ > 0, ((δ⁻¹ : ℝ) : EReal) *
        (fenchelConj p f (φ + δ.toNNReal • ψ) - fenchelConj p f φ) ≤
      ((ψ x + μ : ℝ) : EReal) := by
  obtain ⟨hbot, _, _⟩ := isProperFunc_iff.mp hf
  have hgx : f x - (φ x : EReal) = (m : EReal) := by
    rw [hfx, hm, ← EReal.coe_sub]
  by_contra! hstrict
  have hstep_y : ∀ n : ℕ, 1 ≤ n → ∃ y : E,
      ∃ fn : ℝ, f (x + y) = (fn : EReal) ∧
        0 ≤ (fn - φ (x + y)) - m ∧
        (fn - φ (x + y)) - m < ψ y / (n : ℝ) - μ / (n : ℝ) ∧
        μ < ψ y := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let t : ℝ := 1 / (n : ℝ)
    have ht : 0 < t := div_pos zero_lt_one hn_pos
    have hlt_t := hstrict t ht
    let φn : AsymmetricNorm.DualCone p.conj := φ + t.toNNReal • ψ
    have hlt_conj : (((1 / (n : ℝ)) * (ψ x + μ) - m : ℝ) : EReal) < fenchelConj p f φn := by
      have hconj_ne_bot : fenchelConj p f φn ≠ ⊥ := fenchelConj_ne_bot_of_proper p hf φn
      generalize hval : fenchelConj p f φn = V at hlt_t hconj_ne_bot ⊢
      induction V with
      | bot => exact absurd rfl hconj_ne_bot
      | coe s =>
        rw [hconj_eq, ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hlt_t
        rw [EReal.coe_lt_coe_iff]
        have ht_inv : t⁻¹ = (n : ℝ) := by simp [t]
        rw [ht_inv] at hlt_t
        have hdiv : (1 / (n : ℝ)) * (ψ x + μ) < s - -m := by
          calc (1 / (n : ℝ)) * (ψ x + μ) < (1 / (n : ℝ)) * ((n : ℝ) * (s - -m)) :=
                mul_lt_mul_of_pos_left hlt_t (by positivity)
            _ = s - -m := by field_simp [hn_pos.ne']
        linarith
      | top => exact EReal.coe_lt_top _
    rw [fenchelConj_apply, lt_iSup_iff] at hlt_conj
    obtain ⟨z, hz⟩ := hlt_conj
    refine ⟨z - x, ?_⟩
    have hfz_ne_top : f z ≠ ⊤ := by
      intro htop
      rw [htop] at hz
      have hbot_eq : ((φn z : ℝ) : EReal) - ⊤ = ⊥ := by simp [sub_eq_add_neg]
      rw [hbot_eq] at hz
      exact not_lt_of_ge bot_le hz
    have hfz_real : f z = ((f z).toReal : EReal) := (EReal.coe_toReal hfz_ne_top (hbot z)).symm
    refine ⟨(f z).toReal, by simpa [add_sub_cancel] using hfz_real, ?_, ?_, ?_⟩
    · have hmin_le : (m : EReal) ≤ f (x + (z - x)) - (φ (x + (z - x)) : EReal) := by
        rw [← hgx, hx_min]
        exact iInf_le (fun w ↦ f w - (φ w : EReal)) (x + (z - x))
      rw [add_sub_cancel, hfz_real, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hmin_le
      simpa [add_sub_cancel] using sub_nonneg.mpr hmin_le
    · rw [hfz_real, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hz
      have hφn_z : φn z = φ z + (1 / (n : ℝ)) * ψ z := by
        dsimp [φn]
        rw [max_eq_left ht.le]
      rw [hφn_z] at hz
      have hψ_z : ψ z = ψ x + ψ (z - x) := by
        have hsub := ψ.map_sub z x
        linarith
      rw [hψ_z] at hz
      simp only [add_sub_cancel]
      have hcalc : (f z).toReal - φ z - m < ψ (z - x) / (n : ℝ) - μ / (n : ℝ) := by
        have h1 :
            1 / (n : ℝ) * (ψ x + μ) - m < φ z + 1 / (n : ℝ) * (ψ x + ψ (z - x)) - (f z).toReal :=
          hz
        have h2 : ψ (z - x) / (n : ℝ) = 1 / (n : ℝ) * ψ (z - x) := by ring
        have h3 : μ / (n : ℝ) = 1 / (n : ℝ) * μ := by ring
        rw [h2, h3]
        linarith
      exact hcalc
    · rw [hfz_real, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hz
      have hφn_z : φn z = φ z + (1 / (n : ℝ)) * ψ z := by
        dsimp [φn]
        rw [max_eq_left ht.le]
      rw [hφn_z] at hz
      have hψ_z : ψ z = ψ x + ψ (z - x) := by
        have hsub := ψ.map_sub z x
        linarith
      rw [hψ_z] at hz
      have hmin_le : (m : EReal) ≤ f z - (φ z : EReal) := by
        rw [← hgx, hx_min]
        exact iInf_le (fun w ↦ f w - (φ w : EReal)) z
      rw [hfz_real, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hmin_le
      have hdiv_lt : μ / (n : ℝ) < ψ (z - x) / (n : ℝ) := by
        have h2 : ψ (z - x) / (n : ℝ) = 1 / (n : ℝ) * ψ (z - x) := by ring
        have h3 : μ / (n : ℝ) = 1 / (n : ℝ) * μ := by ring
        rw [h2, h3]
        linarith
      exact (div_lt_div_iff_of_pos_right hn_pos).mp hdiv_lt
  let y : ℕ → E := fun n ↦ if hn : 1 ≤ n then (hstep_y n hn).choose else 0
  let fn : ℕ → ℝ := fun n ↦ if hn : 1 ≤ n then (hstep_y n hn).choose_spec.choose else r₀
  have hy_fn : ∀ n, 1 ≤ n → f (x + y n) = (fn n : EReal) := fun n hn ↦ by
    dsimp only [y, fn]
    split_ifs
    exact (hstep_y n hn).choose_spec.choose_spec.1
  have hy_nonneg : ∀ n, 1 ≤ n → 0 ≤ (fn n - φ (x + y n)) - m := fun n hn ↦ by
    dsimp only [y, fn]
    split_ifs
    exact (hstep_y n hn).choose_spec.choose_spec.2.1
  have hy_bound : ∀ n, 1 ≤ n →
      (fn n - φ (x + y n)) - m < ψ (y n) / (n : ℝ) - μ / (n : ℝ) := fun n hn ↦ by
    dsimp only [y, fn]
    split_ifs
    exact (hstep_y n hn).choose_spec.choose_spec.2.2.1
  have hy_gt_μ : ∀ n, 1 ≤ n → μ < ψ (y n) := fun n hn ↦ by
    dsimp only [y]
    split_ifs
    exact (hstep_y n hn).choose_spec.choose_spec.2.2.2
  have hψ_tend : Tendsto (fun n ↦ ψ (y n)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    by_contra! hbdd
    obtain ⟨M, hM⟩ := hbdd
    have hfreq : ∀ _ N : ℕ, ∃ n ≥ N, ψ (y n) < M := fun _ N ↦ by
      obtain ⟨n, hn, hlt⟩ := hM N
      exact ⟨n, hn, hlt⟩
    let nk : ℕ → ℕ := buildSubseq_aux hfreq
    have hnk_mono : StrictMono nk := buildSubseq_strictMono hfreq
    have hnk_ge1 : ∀ k, 1 ≤ nk k := buildSubseq_one_le hfreq
    have hnk_ltM : ∀ k, ψ (y (nk k)) < M := buildSubseq_spec hfreq
    have hM_pos : 0 < M := lt_trans hμ (lt_trans (hy_gt_μ (nk 0) (hnk_ge1 0)) (hnk_ltM 0))
    have hnk_tend_top : Tendsto nk atTop atTop := hnk_mono.tendsto_atTop
    have hg_tend : Tendsto (fun k ↦ f (x + y (nk k)) - (φ (x + y (nk k)) : EReal))
        atTop (nhds (f x - (φ x : EReal))) := by
      rw [hgx]
      refine ereal_tendsto_of_bounds ?_ ?_
      · refine Eventually.of_forall fun k ↦ ?_
        rw [hy_fn (nk k) (hnk_ge1 k), ← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith [hy_nonneg (nk k) (hnk_ge1 k)]
      · intro ε hε
        have hdiv_tend : Tendsto (fun k ↦ M / (nk k : ℝ)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hnk_tend_top)
        have hev_div : ∀ᶠ k in atTop, M / (nk k : ℝ) < ε := hdiv_tend (Iio_mem_nhds hε)
        refine hev_div.mono fun k hk ↦ ?_
        rw [hy_fn (nk k) (hnk_ge1 k), ← EReal.coe_sub, EReal.coe_le_coe_iff]
        have hn_pos : (0 : ℝ) < (nk k : ℝ) := Nat.cast_pos.mpr (hnk_ge1 k)
        have hb1 := hy_bound (nk k) (hnk_ge1 k)
        have hb2 : ψ (y (nk k)) / (nk k : ℝ) < M / (nk k : ℝ) :=
          div_lt_div_of_pos_right (hnk_ltM k) hn_pos
        have hb3 : 0 < μ / (nk k : ℝ) := div_pos hμ hn_pos
        linarith
    have hweak := (weakConverges_iff.mp (hseq (fun k ↦ x + y (nk k)) hg_tend)) ψ
    have hsub : (fun k ↦ (ψ (x + y (nk k) - x) : EReal)) = fun k ↦ (ψ (y (nk k)) : EReal) := by
      ext k
      simp [add_sub_cancel_left]
    rw [hsub] at hweak
    have hev : ∀ᶠ k in atTop, (ψ (y (nk k)) : EReal) < (μ : EReal) :=
      eventually_lt_of_limsup_lt (lt_of_le_of_lt hweak (EReal.coe_lt_coe_iff.mpr hμ))
    obtain ⟨k, hk⟩ := hev.exists
    exact not_lt_of_gt (hy_gt_μ (nk k) (hnk_ge1 k)) (EReal.coe_lt_coe_iff.mp hk)
  have hlimsup_unbounded : ∀ M : ℝ, ∀ N : ℕ, ∃ n ≥ N, M < ψ (y n) / (n : ℝ) := by
    by_contra! hbdd
    obtain ⟨M, N₀, hM⟩ := hbdd
    have hN1_ex : ∃ N₁ ≥ max N₀ 1, ∀ n ≥ N₁, 4 ≤ ψ (y n) := by
      obtain ⟨N₁, hN₁⟩ := (tendsto_atTop_atTop.mp hψ_tend) 4
      exact ⟨max N₁ (max N₀ 1), le_max_right _ _,
        fun n hn ↦ hN₁ n (le_trans (le_max_left _ _) hn)⟩
    obtain ⟨N₁, hN₁_ge, hN₁_4⟩ := hN1_ex
    let t_seq : ℕ → ℝ := fun n ↦ Real.sqrt (ψ (y n))
    let x_seq : ℕ → E := fun n ↦ (t_seq n)⁻¹ • y n
    have ht_tend : Tendsto t_seq atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro B
      obtain ⟨N₂, hN₂⟩ := (tendsto_atTop_atTop.mp hψ_tend) ((max B 0) ^ 2)
      refine ⟨N₂, fun n hn ↦ ?_⟩
      have h1 : (max B 0) ^ 2 ≤ ψ (y n) := hN₂ n hn
      have h2 : max B 0 ≤ Real.sqrt (ψ (y n)) :=
        (Real.le_sqrt (le_max_right B 0) (le_trans (sq_nonneg _) h1)).mpr h1
      exact le_trans (le_max_left B 0) h2
    have hg_tend : Tendsto (fun n ↦ f (x + x_seq n) - (φ (x + x_seq n) : EReal))
        atTop (nhds (f x - (φ x : EReal))) := by
      rw [hgx]
      refine ereal_tendsto_of_bounds ?_ ?_
      · refine Eventually.of_forall fun n ↦ ?_
        rw [← hgx, hx_min]
        exact iInf_le (fun z ↦ f z - (φ z : EReal)) (x + x_seq n)
      · intro ε hε
        have hM_pos : 0 < M := by
          have h1 := hM N₁ (le_trans (le_max_left N₀ 1) hN₁_ge)
          have h2 : 0 < ψ (y N₁) := by linarith [hN₁_4 N₁ le_rfl]
          have h3 : 0 < (N₁ : ℝ) := Nat.cast_pos.mpr
            (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N₀ 1) hN₁_ge))
          exact lt_of_lt_of_le (div_pos h2 h3) h1
        have hdiv_tend : Tendsto (fun n ↦ M / t_seq n) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop ht_tend
        have hev_ge := eventually_ge_atTop N₁
        have hev_div : ∀ᶠ n in atTop, M / t_seq n < ε := hdiv_tend (Iio_mem_nhds hε)
        refine (hev_ge.and hev_div).mono fun n ⟨hn_ge, hn_div⟩ ↦ ?_
        have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right N₀ 1) hN₁_ge) hn_ge
        have hnN₀ : N₀ ≤ n := le_trans (le_trans (le_max_left N₀ 1) hN₁_ge) hn_ge
        have h4 : 4 ≤ ψ (y n) := hN₁_4 n hn_ge
        have ht_ge2 : 2 ≤ t_seq n := by
          have hsq : (2 : ℝ) ^ 2 ≤ ψ (y n) := by linarith
          exact (Real.le_sqrt (by norm_num) (by linarith)).mpr hsq
        have ht_gt1 : 1 < t_seq n := by linarith
        have hconv_le : f (x + x_seq n) - (φ (x + x_seq n) : EReal) ≤
            (((r₀ - φ x) + (t_seq n)⁻¹ * ((fn n - φ (x + y n)) - (r₀ - φ x)) : ℝ) : EReal) :=
          g_convex_combination_le p hconv φ hfx (hy_fn n hn1) ht_gt1
        refine hconv_le.trans ?_
        rw [← hm, EReal.coe_le_coe_iff]
        have hgn : (fn n - φ (x + y n)) - m ≤ ψ (y n) / (n : ℝ) := by
          have hb := hy_bound n hn1
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
          have hμn : 0 < μ / (n : ℝ) := div_pos hμ hn_pos
          linarith
        have ht_pos : 0 < t_seq n := by linarith
        have hmul1 : (t_seq n)⁻¹ * ((fn n - φ (x + y n)) - m) ≤
            (t_seq n)⁻¹ * (ψ (y n) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hgn (inv_nonneg.mpr ht_pos.le)
        have hmul2 : (t_seq n)⁻¹ * (ψ (y n) / (n : ℝ)) = (ψ (y n) / (n : ℝ)) / t_seq n := by
          ring
        have hmul3 : (ψ (y n) / (n : ℝ)) / t_seq n ≤ M / t_seq n :=
          div_le_div_of_nonneg_right (hM n hnN₀) ht_pos.le
        have hlt_ε : M / t_seq n < ε := hn_div
        linarith
    have hweak := (weakConverges_iff.mp (hseq (fun n ↦ x + x_seq n) hg_tend)) ψ
    have hsub : (fun n ↦ (ψ (x + x_seq n - x) : EReal)) = fun n ↦ (ψ (x_seq n) : EReal) := by
      ext n
      simp [add_sub_cancel_left]
    rw [hsub] at hweak
    have hev : ∀ᶠ n in atTop, (ψ (x_seq n) : EReal) < (1 : EReal) :=
      eventually_lt_of_limsup_lt (lt_of_le_of_lt hweak (EReal.coe_lt_coe_iff.mpr zero_lt_one))
    have hev_ge := eventually_ge_atTop N₁
    obtain ⟨n, hn_lt, hn_ge⟩ := (hev.and hev_ge).exists
    have h4 : 4 ≤ ψ (y n) := hN₁_4 n hn_ge
    have ht_ge2 : 2 ≤ t_seq n := by
      have hsq : (2 : ℝ) ^ 2 ≤ ψ (y n) := by linarith
      exact (Real.le_sqrt (by norm_num) (by linarith)).mpr hsq
    have hψ_x : ψ (x_seq n) = t_seq n := by
      dsimp [x_seq, t_seq]
      rw [ψ.map_smul]
      have hpos : 0 < ψ (y n) := by linarith
      have hsq : Real.sqrt (ψ (y n)) * Real.sqrt (ψ (y n)) = ψ (y n) :=
        Real.mul_self_sqrt hpos.le
      calc (Real.sqrt (ψ (y n)))⁻¹ * ψ (y n)
          = (Real.sqrt (ψ (y n)))⁻¹ * (Real.sqrt (ψ (y n)) * Real.sqrt (ψ (y n))) := by rw [hsq]
        _ = Real.sqrt (ψ (y n)) := by
            have hne : Real.sqrt (ψ (y n)) ≠ 0 := by linarith
            field_simp [hne]
    have hn_lt' : ψ (x_seq n) < 1 := EReal.coe_lt_coe_iff.mp hn_lt
    linarith
  have hsubseq_hyp : ∀ k N : ℕ, ∃ n ≥ N, (k : ℝ) + 1 < ψ (y n) / (n : ℝ) :=
    fun k N ↦ hlimsup_unbounded ((k : ℝ) + 1) N
  let nk : ℕ → ℕ := buildSubseq_aux hsubseq_hyp
  have hnk_mono : StrictMono nk := buildSubseq_strictMono hsubseq_hyp
  have hnk_ge1 : ∀ k, 1 ≤ nk k := buildSubseq_one_le hsubseq_hyp
  have hnk_spec : ∀ k : ℕ, (k : ℝ) + 1 < ψ (y (nk k)) / (nk k : ℝ) :=
    buildSubseq_spec hsubseq_hyp
  have hnk_ge_succ : ∀ k, k + 1 ≤ nk k := by
    intro k
    induction k with
    | zero => exact hnk_ge1 0
    | succ k ih => exact Nat.lt_of_le_of_lt ih (hnk_mono (Nat.lt_succ_self k))
  let tk : ℕ → ℝ := fun k ↦ ψ (y (nk k)) / Real.sqrt (nk k : ℝ)
  let xk : ℕ → E := fun k ↦ (tk k)⁻¹ • y (nk k)
  have htk_gt1 : ∀ k, 1 < tk k := by
    intro k
    have hn_pos : (0 : ℝ) < (nk k : ℝ) := Nat.cast_pos.mpr (hnk_ge1 k)
    have hsqrt_ge1 : 1 ≤ Real.sqrt (nk k : ℝ) := by
      have h1 : (1 : ℝ) ≤ (nk k : ℝ) := by exact_mod_cast hnk_ge1 k
      exact (Real.le_sqrt zero_le_one hn_pos.le).mpr (by linarith)
    have hsqrt_pos : 0 < Real.sqrt (nk k : ℝ) := by linarith
    have heq : tk k = (ψ (y (nk k)) / (nk k : ℝ)) * Real.sqrt (nk k : ℝ) := by
      dsimp [tk]
      have hsq : Real.sqrt (nk k : ℝ) * Real.sqrt (nk k : ℝ) = (nk k : ℝ) :=
        Real.mul_self_sqrt hn_pos.le
      calc ψ (y (nk k)) / Real.sqrt (nk k : ℝ)
          = (ψ (y (nk k)) / (Real.sqrt (nk k : ℝ) * Real.sqrt (nk k : ℝ))) *
              Real.sqrt (nk k : ℝ) := by
            field_simp [hsqrt_pos.ne']
        _ = (ψ (y (nk k)) / (nk k : ℝ)) * Real.sqrt (nk k : ℝ) := by rw [hsq]
    rw [heq]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
    have hk_lt : 1 < ψ (y (nk k)) / (nk k : ℝ) := lt_of_le_of_lt hk1 (hnk_spec k)
    nlinarith
  have hg_tend_k : Tendsto (fun k ↦ f (x + xk k) - (φ (x + xk k) : EReal))
      atTop (nhds (f x - (φ x : EReal))) := by
    rw [hgx]
    refine ereal_tendsto_of_bounds ?_ ?_
    · refine Eventually.of_forall fun k ↦ ?_
      rw [← hgx, hx_min]
      exact iInf_le (fun z ↦ f z - (φ z : EReal)) (x + xk k)
    · intro ε hε
      have hsqrt_tend : Tendsto (fun k : ℕ ↦ Real.sqrt (k + 1 : ℝ)) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro B
        obtain ⟨N, hN⟩ := exists_nat_gt ((max B 0) ^ 2)
        refine ⟨N, fun k hk ↦ ?_⟩
        have h1 : (max B 0) ^ 2 ≤ (k : ℝ) + 1 := by
          have hk' : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        have h2 : max B 0 ≤ Real.sqrt ((k : ℝ) + 1) :=
          (Real.le_sqrt (le_max_right B 0) (by positivity)).mpr h1
        exact le_trans (le_max_left B 0) h2
      have hinv_tend : Tendsto (fun k : ℕ ↦ 1 / Real.sqrt ((k : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hsqrt_tend
      have hev_inv : ∀ᶠ k : ℕ in atTop, 1 / Real.sqrt ((k : ℝ) + 1) < ε :=
        hinv_tend (Iio_mem_nhds hε)
      refine hev_inv.mono fun k hk ↦ ?_
      have hconv_le : f (x + xk k) - (φ (x + xk k) : EReal) ≤
          (((r₀ - φ x) + (tk k)⁻¹ * ((fn (nk k) - φ (x + y (nk k))) - (r₀ - φ x)) : ℝ) : EReal) :=
        g_convex_combination_le p hconv φ hfx (hy_fn (nk k) (hnk_ge1 k)) (htk_gt1 k)
      refine hconv_le.trans ?_
      rw [← hm, EReal.coe_le_coe_iff]
      have hn_pos : (0 : ℝ) < (nk k : ℝ) := Nat.cast_pos.mpr (hnk_ge1 k)
      have hgn : (fn (nk k) - φ (x + y (nk k))) - m ≤ ψ (y (nk k)) / (nk k : ℝ) := by
        have hb := hy_bound (nk k) (hnk_ge1 k)
        have hμn : 0 < μ / (nk k : ℝ) := div_pos hμ hn_pos
        linarith
      have htk_pos : 0 < tk k := lt_trans zero_lt_one (htk_gt1 k)
      have hmul1 : (tk k)⁻¹ * ((fn (nk k) - φ (x + y (nk k))) - m) ≤
          (tk k)⁻¹ * (ψ (y (nk k)) / (nk k : ℝ)) :=
        mul_le_mul_of_nonneg_left hgn (inv_nonneg.mpr htk_pos.le)
      have hψ_pos : 0 < ψ (y (nk k)) := lt_trans hμ (hy_gt_μ (nk k) (hnk_ge1 k))
      have hsqrt_pos : 0 < Real.sqrt (nk k : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hmul2 : (tk k)⁻¹ * (ψ (y (nk k)) / (nk k : ℝ)) = 1 / Real.sqrt (nk k : ℝ) := by
        dsimp [tk]
        have hsq : Real.sqrt (nk k : ℝ) * Real.sqrt (nk k : ℝ) = (nk k : ℝ) :=
          Real.mul_self_sqrt hn_pos.le
        calc (ψ (y (nk k)) / Real.sqrt (nk k : ℝ))⁻¹ * (ψ (y (nk k)) / (nk k : ℝ))
            = (Real.sqrt (nk k : ℝ) / ψ (y (nk k))) *
                (ψ (y (nk k)) / (Real.sqrt (nk k : ℝ) * Real.sqrt (nk k : ℝ))) := by
              rw [inv_div, hsq]
          _ = 1 / Real.sqrt (nk k : ℝ) := by
              field_simp [hψ_pos.ne', hsqrt_pos.ne']
      have hk_le_nk : (k : ℝ) + 1 ≤ (nk k : ℝ) := by exact_mod_cast hnk_ge_succ k
      have hsqrt_le : Real.sqrt ((k : ℝ) + 1) ≤ Real.sqrt (nk k : ℝ) :=
        Real.sqrt_le_sqrt hk_le_nk
      have hsqrt_k_pos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      have hdiv_le : 1 / Real.sqrt (nk k : ℝ) ≤ 1 / Real.sqrt ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le hsqrt_k_pos hsqrt_le
      have hk_mem : 1 / Real.sqrt ((k : ℝ) + 1) < ε := hk
      linarith
  have hweak := (weakConverges_iff.mp (hseq (fun k ↦ x + xk k) hg_tend_k)) ψ
  have hsub : (fun k ↦ (ψ (x + xk k - x) : EReal)) = fun k ↦ (ψ (xk k) : EReal) := by
    ext k
    simp [add_sub_cancel_left]
  rw [hsub] at hweak
  have hev : ∀ᶠ k in atTop, (ψ (xk k) : EReal) < (1 : EReal) :=
    eventually_lt_of_limsup_lt (lt_of_le_of_lt hweak (EReal.coe_lt_coe_iff.mpr zero_lt_one))
  obtain ⟨k, hk⟩ := hev.exists
  have hψ_xk : ψ (xk k) = Real.sqrt (nk k : ℝ) := by
    dsimp [xk, tk]
    rw [ψ.map_smul]
    have hψ_pos : 0 < ψ (y (nk k)) := lt_trans hμ (hy_gt_μ (nk k) (hnk_ge1 k))
    rw [inv_div]
    field_simp [hψ_pos.ne']
  have hsqrt_ge1 : 1 ≤ Real.sqrt (nk k : ℝ) := by
    have h1 : (1 : ℝ) ≤ (nk k : ℝ) := by exact_mod_cast hnk_ge1 k
    exact (Real.le_sqrt zero_le_one (by positivity)).mpr (by linarith)
  have hk' : ψ (xk k) < 1 := EReal.coe_lt_coe_iff.mp hk
  linarith

/-- **Gâteaux case, `(ii) → (i)` when $f$ is convex** (`document.tex:682-838`): if $f$ is proper
and convex and `(ii)` holds, then `(i)` holds. -/
theorem gateauxCase_two_imp_one (p : AsymmetricNorm E) {f : E → EReal}
    (hf : IsProperFunc f) (hconv : IsConvexFunc f) (x : E)
    (φ : AsymmetricNorm.DualCone p.conj) (hii : GateauxCondII p f x φ) :
    GateauxCondI p f x φ := by
  obtain ⟨hbot, _, _⟩ := isProperFunc_iff.mp hf
  obtain ⟨hx_min, hseq⟩ := gateauxCondII_iff.mp hii
  have hiii := gateauxCondIII_iff.mp (gateauxCase_two_imp_three p hf x φ hii)
  obtain ⟨_, hfx_ne_top, _⟩ := hiii
  let r₀ : ℝ := (f x).toReal
  have hfx : f x = (r₀ : EReal) := (EReal.coe_toReal hfx_ne_top (hbot x)).symm
  let m : ℝ := r₀ - φ x
  have hm : m = r₀ - φ x := rfl
  have hgx : f x - (φ x : EReal) = (m : EReal) := by
    rw [hfx, hm, ← EReal.coe_sub]
  have hconj_eq : fenchelConj p f φ = ((-m : ℝ) : EReal) := by
    rw [fenchelConj_eq_neg_iInf_sub, ← hx_min, hgx, EReal.coe_neg]
  have hmin_seq : ∃ y : ℕ → E,
      Tendsto (fun n ↦ f (y n) - (φ (y n) : EReal)) atTop
        (nhds (⨅ z : E, f z - (φ z : EReal))) ∧ WeakConverges p y x := by
    refine ⟨fun _ ↦ x, ?_, ?_⟩
    · rw [← hx_min]
      exact tendsto_const_nhds
    · rw [weakConverges_iff]
      intro χ
      rw [sub_self, χ.map_zero, EReal.coe_zero, Filter.limsup_const]
  have hlsc : AsymmetricNorm.SeqWeakLowerSemicontinuousAt p f x := by
    rw [AsymmetricNorm.seqWeakLowerSemicontinuousAt_iff]
    intro u hu
    let φ₀ : AsymmetricNorm.DualCone p := (AsymmetricNorm.DualCone.negEquiv p).symm φ
    have hneg_lsc :=
      (AsymmetricNorm.seqWeakLowerSemicontinuousAt_iff.mp
        (p.seqWeakLowerSemicontinuousAt_neg_dualCone φ₀ x)) u hu
    have hφ_eq : ∀ z : E, -φ₀ z = φ z := fun z ↦ by
      change -((AsymmetricNorm.DualCone.negEquiv p).symm φ z) = φ z
      rw [AsymmetricNorm.DualCone.negEquiv_symm_apply, neg_neg]
    have hφ_lim : (φ x : EReal) ≤ Filter.liminf (fun n ↦ (φ (u n) : EReal)) atTop := by
      have hx_eq : (-φ₀ x : EReal) = (φ x : EReal) :=
        congrArg (fun r : ℝ ↦ (r : EReal)) (hφ_eq x)
      have hn_eq : (fun n ↦ (-φ₀ (u n) : EReal)) = fun n ↦ (φ (u n) : EReal) := by
        ext n
        exact congrArg (fun r : ℝ ↦ (r : EReal)) (hφ_eq (u n))
      rwa [hx_eq, hn_eq] at hneg_lsc
    refine le_of_forall_lt fun b hb ↦ ?_
    induction b with
    | bot =>
      refine lt_of_lt_of_le (EReal.bot_lt_coe (m + φ x - 1)) ?_
      have hlt : ((m + φ x - 1 - m : ℝ) : EReal) <
          Filter.liminf (fun n ↦ (φ (u n) : EReal)) atTop := by
        have h1 : ((m + φ x - 1 - m : ℝ) : EReal) < (φ x : EReal) :=
          EReal.coe_lt_coe_iff.mpr (by linarith)
        exact lt_of_lt_of_le h1 hφ_lim
      have hev : ∀ᶠ n in atTop, ((m + φ x - 1 - m : ℝ) : EReal) < (φ (u n) : EReal) :=
        eventually_lt_of_lt_liminf hlt
      have hev_f : ∀ᶠ n in atTop, ((m + φ x - 1 : ℝ) : EReal) ≤ f (u n) := by
        refine hev.mono fun n hn ↦ ?_
        have hφn : m + φ x - 1 - m < φ (u n) := EReal.coe_lt_coe_iff.mp hn
        have hmin_n : (m : EReal) ≤ f (u n) - (φ (u n) : EReal) := by
          rw [← hgx, hx_min]
          exact iInf_le (fun z ↦ f z - (φ z : EReal)) (u n)
        generalize hfn : f (u n) = V at hmin_n ⊢
        induction V with
        | bot =>
          rw [EReal.bot_sub] at hmin_n
          exact absurd hmin_n (not_le_of_gt (EReal.bot_lt_coe m))
        | coe s =>
          rw [← EReal.coe_sub, EReal.coe_le_coe_iff] at hmin_n
          rw [EReal.coe_le_coe_iff]
          linarith
        | top => exact le_top
      exact le_liminf_of_le (by isBoundedDefault) hev_f
    | top => exact absurd hb (not_lt_of_ge le_top)
    | coe c =>
      have hcm : c < r₀ := by
        rw [hfx] at hb
        exact EReal.coe_lt_coe_iff.mp hb
      let c' : ℝ := (c + r₀) / 2
      have hc' : c < c' := by dsimp [c']; linarith
      have hlt : ((c' - m : ℝ) : EReal) < Filter.liminf (fun n ↦ (φ (u n) : EReal)) atTop := by
        have h1 : ((c' - m : ℝ) : EReal) < (φ x : EReal) := by
          rw [EReal.coe_lt_coe_iff, hm]
          dsimp [c']
          linarith
        exact lt_of_lt_of_le h1 hφ_lim
      have hev : ∀ᶠ n in atTop, ((c' - m : ℝ) : EReal) < (φ (u n) : EReal) :=
        eventually_lt_of_lt_liminf hlt
      have hev_f : ∀ᶠ n in atTop, (c' : EReal) ≤ f (u n) := by
        refine hev.mono fun n hn ↦ ?_
        have hφn : c' - m < φ (u n) := EReal.coe_lt_coe_iff.mp hn
        have hmin_n : (m : EReal) ≤ f (u n) - (φ (u n) : EReal) := by
          rw [← hgx, hx_min]
          exact iInf_le (fun z ↦ f z - (φ z : EReal)) (u n)
        generalize hfn : f (u n) = V at hmin_n ⊢
        induction V with
        | bot =>
          rw [EReal.bot_sub] at hmin_n
          exact absurd hmin_n (not_le_of_gt (EReal.bot_lt_coe m))
        | coe s =>
          rw [← EReal.coe_sub, EReal.coe_le_coe_iff] at hmin_n
          rw [EReal.coe_le_coe_iff]
          linarith
        | top => exact le_top
      exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hc')
        (le_liminf_of_le (by isBoundedDefault) hev_f)
  have hdiff : HasRightGateauxDerivAt p.conj.dualConeNorm (fenchelConj p f) φ
      (fun ψ : AsymmetricNorm.DualCone p.conj ↦ ψ x) := by
    rw [hasRightGateauxDerivAt_iff, p.conj.dualConeNorm.hasRightGateauxDerivAt_iff_real]
    refine ⟨-m, hconj_eq, isContinuousConeLinearReal_eval_conj p x, fun ψ ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hδ_le⟩ := gateauxCase_two_imp_one_secant_bound p hf hconv x φ hx_min hseq
      hfx hm hconj_eq ψ hε
    refine ⟨δ, hδ, fun t ht0 htδ ↦ ?_⟩
    have hq_ge : ((ψ x : ℝ) : EReal) ≤ ((t⁻¹ : ℝ) : EReal) *
        (fenchelConj p f (φ + t.toNNReal • ψ) - fenchelConj p f φ) := by
      have hsub : (((φ + t.toNNReal • ψ) x : ℝ) : EReal) - f x ≤
          fenchelConj p f (φ + t.toNNReal • ψ) := by
        rw [fenchelConj_apply]
        exact le_iSup (fun z ↦ (((φ + t.toNNReal • ψ) z : ℝ) : EReal) - f z) x
      have hbot_t := fenchelConj_ne_bot_of_proper p hf (φ + t.toNNReal • ψ)
      generalize hval : fenchelConj p f (φ + t.toNNReal • ψ) = V at hsub hbot_t ⊢
      induction V with
      | bot => exact absurd rfl hbot_t
      | coe s =>
        rw [hconj_eq, ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_le_coe_iff]
        rw [hfx, ← EReal.coe_sub, EReal.coe_le_coe_iff, AsymmetricNorm.DualCone.add_apply,
          AsymmetricNorm.DualCone.smul_apply t.toNNReal ψ x, Real.coe_toNNReal t ht0.le] at hsub
        have hdiff_s : t * ψ x ≤ s - -m := by linarith
        calc ψ x = t⁻¹ * (t * ψ x) := by field_simp [ht0.ne']
          _ ≤ t⁻¹ * (s - -m) := mul_le_mul_of_nonneg_left hdiff_s (inv_nonneg.mpr ht0.le)
      | top =>
        rw [hconj_eq, EReal.top_sub_coe, EReal.coe_mul_top_of_pos (inv_pos.mpr ht0)]
        exact le_top
    have hq_mono := fenchelConj_secant_mono p f hf φ ψ hconj_eq ht0 htδ.le
    have hq_le : ((t⁻¹ : ℝ) : EReal) *
        (fenchelConj p f (φ + t.toNNReal • ψ) - fenchelConj p f φ) ≤
        ((ψ x + ε : ℝ) : EReal) :=
      hq_mono.trans hδ_le
    have hne_top : fenchelConj p f (φ + t.toNNReal • ψ) ≠ ⊤ := by
      intro htop
      rw [htop, hconj_eq, EReal.top_sub_coe, EReal.coe_mul_top_of_pos (inv_pos.mpr ht0)] at hq_le
      exact not_le_of_gt (EReal.coe_lt_top _) hq_le
    have hne_bot : fenchelConj p f (φ + t.toNNReal • ψ) ≠ ⊥ :=
      fenchelConj_ne_bot_of_proper p hf (φ + t.toNNReal • ψ)
    set s : ℝ := (fenchelConj p f (φ + t.toNNReal • ψ)).toReal
    have hs_eq : fenchelConj p f (φ + t.toNNReal • ψ) = (s : EReal) :=
      (EReal.coe_toReal hne_top hne_bot).symm
    refine ⟨s, hs_eq, ?_⟩
    rw [hs_eq, hconj_eq, ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_le_coe_iff] at hq_ge hq_le
    have hmul_lo : t * ψ x ≤ s - -m := by
      calc t * ψ x ≤ t * (t⁻¹ * (s - -m)) := mul_le_mul_of_nonneg_left hq_ge ht0.le
        _ = s - -m := by field_simp [ht0.ne']
    have hmul_hi : s - -m ≤ t * (ψ x + ε) := by
      calc s - -m = t * (t⁻¹ * (s - -m)) := by field_simp [ht0.ne']
        _ ≤ t * (ψ x + ε) := mul_le_mul_of_nonneg_left hq_le ht0.le
    rw [abs_le]
    constructor <;> linarith
  exact gateauxCondI_iff.mpr ⟨hlsc, hdiff, hmin_seq⟩

/-- **Section 4 Gâteaux Theorem** (`document.tex:601-620`): for an asymmetrically normed space
$(E, p)$, a proper function $f : E \to \overline{\mathbb{R}}$, $x \in E$, and
$\phi \in \bar{X}^*$, we have `(i) → (ii) → (iii)`, and `(i) ↔ (ii)` whenever $f$ is convex. -/
theorem gateauxCase (p : AsymmetricNorm E) {f : E → EReal}
    (hf : IsProperFunc f) (x : E) (φ : AsymmetricNorm.DualCone p.conj) :
    (GateauxCondI p f x φ → GateauxCondII p f x φ) ∧
      (GateauxCondII p f x φ → GateauxCondIII p f x) ∧
      (IsConvexFunc f → (GateauxCondI p f x φ ↔ GateauxCondII p f x φ)) :=
  ⟨gateauxCase_one_imp_two p hf x φ,
   gateauxCase_two_imp_three p hf x φ,
   fun hconv ↦ ⟨gateauxCase_one_imp_two p hf x φ,
     gateauxCase_two_imp_one p hf hconv x φ⟩⟩

/-- **Section 4 Remark (`document.tex:622-625`), symmetric setting**: in a symmetric normed space
($\bar{p} = p$), sequential weak lower semicontinuity of $f$ at $x$ together with right Gâteaux
differentiability of $f^*$ at $\phi$ with derivative $\mathrm{ev}_x$ automatically furnishes a
weakly convergent minimizing sequence, yielding `(i)`, `(ii)`, and `(iii)` of the Section 4
Gâteaux theorem without separately assuming a minimizing sequence. -/
theorem gateauxCase_symmetric_of_seqWeakLsc_deriv (p : AsymmetricNorm E) (hsymm : p.conj = p)
    {f : E → EReal} (hf : IsProperFunc f) (x : E) (φ : AsymmetricNorm.DualCone p.conj)
    (hlsc : AsymmetricNorm.SeqWeakLowerSemicontinuousAt p f x)
    (hderiv : HasRightGateauxDerivAt p.conj.dualConeNorm (fenchelConj p f) φ
      (fun ψ : AsymmetricNorm.DualCone p.conj ↦ ψ x)) :
    GateauxCondI p f x φ ∧ GateauxCondII p f x φ ∧ GateauxCondIII p f x := by
  have hdiff' := (p.conj.dualConeNorm.hasRightGateauxDerivAt_iff_real (fenchelConj p f) φ
    (fun ψ : AsymmetricNorm.DualCone p.conj ↦ ψ x)).mp (hasRightGateauxDerivAt_iff.mp hderiv)
  obtain ⟨r₀, hconj_real, _, _⟩ := hdiff'
  have hinf : (⨅ z : E, f z - (φ z : EReal)) = ((-r₀ : ℝ) : EReal) := by
    have hneg := fenchelConj_eq_neg_iInf_sub p f φ
    rw [hconj_real] at hneg
    have h2 := congrArg Neg.neg hneg
    simpa using h2.symm
  have hy_ex : ∀ n : ℕ, ∃ y : E,
      f y - (φ y : EReal) < ((-r₀ + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
    intro n
    by_contra! hge
    have hle := le_iInf hge
    rw [hinf, EReal.coe_le_coe_iff] at hle
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  choose y hy_lt using hy_ex
  have hy_g : Tendsto (fun n ↦ f (y n) - (φ (y n) : EReal)) atTop
      (nhds (⨅ z : E, f z - (φ z : EReal))) := by
    have hreal : ∀ n : ℕ, ∃ a : ℝ,
        f (y n) - (φ (y n) : EReal) = (a : EReal) ∧ -r₀ ≤ a ∧ a < -r₀ + 1 / ((n : ℝ) + 1) := by
      intro n
      have hge : ((-r₀ : ℝ) : EReal) ≤ f (y n) - (φ (y n) : EReal) :=
        hinf ▸ iInf_le (fun z : E ↦ f z - (φ z : EReal)) (y n)
      have hlt := hy_lt n
      generalize hz : f (y n) - (φ (y n) : EReal) = z at hge hlt
      induction z with
      | bot => exact absurd hge (not_le_of_gt (EReal.bot_lt_coe (-r₀)))
      | top => exact absurd hlt (not_lt_of_ge le_top)
      | coe a => exact ⟨a, rfl, EReal.coe_le_coe_iff.mp hge, EReal.coe_lt_coe_iff.mp hlt⟩
    choose a ha_eq ha_ge ha_lt using hreal
    have ha_tendsto : Tendsto a atTop (nhds (-r₀)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ ha_ge
        (fun n ↦ (ha_lt n).le)
      simpa using (tendsto_const_nhds (x := -r₀)).add tendsto_one_div_add_atTop_nhds_zero_nat
    have hg_eq : (fun n ↦ f (y n) - (φ (y n) : EReal)) = fun n ↦ (a n : EReal) :=
      funext ha_eq
    rw [hg_eq, hinf]
    exact EReal.tendsto_coe.mpr ha_tendsto
  have hy_conj : WeakConverges p.conj y x :=
    gateauxCase_one_imp_two_weak p hf x φ hderiv hy_g
  have hy_p : WeakConverges p y x := by simpa [hsymm] using hy_conj
  have hi : GateauxCondI p f x φ := gateauxCondI_iff.mpr ⟨hlsc, hderiv, ⟨y, hy_g, hy_p⟩⟩
  have hii := gateauxCase_one_imp_two p hf x φ hi
  exact ⟨hi, hii, gateauxCase_two_imp_three p hf x φ hii⟩

end MainTheorems

end Papers.arxiv_2504_00675
