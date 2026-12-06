module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned,
"Derivation of resonance-based schemes via normal forms", arXiv:2511.07838,
https://arxiv.org/abs/2511.07838. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07838.DecoratedTrees
public import Papers.arxiv_2511_07838.ExpPoly
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oscillatory Integrals $\Pi$, Root Decomposition, and Cubic NLS Tree Examples

This module formalizes the oscillatory integral map $\Pi : H \to \mathcal{C}$ (`\eqref{def_Pi}`),
the derivative factor $D^\alpha(T)$ and basic order bound
$\|(\Pi T)(t)\| \le |t|^{|T|_{\mathrm{ord}}} D^\alpha(T)$, the root corolla factorization
$T = (\prod_j T_j) \star T_r$ (`\eqref{star_decomp}`), Proposition `int_decomp`, and the cubic
nonlinear Schrödinger Section 2 examples $T_0, T_1, T_2, T_3$.

## Main declarations

- `treeOscExp`, `forestOscExp`, `treeOsc`, `forestOsc`: oscillatory integral map
  $\Pi : H \to \mathcal{C}$ (`\eqref{def_Pi}`).
- `treeDAlpha`, `forestDAlpha`, `norm_treeOsc_le`, `norm_forestOsc_le`: derivative factor
  $D^\alpha$ and order-$|T|_{\mathrm{ord}}$ bound.
- `rootCorolla`, `upperForest`, `evalTreePhase`, `treeOsc_eq_rootCorolla_integral`,
  `hasDerivAt_treeOsc_of_t2`: root decomposition `\eqref{star_decomp}` and Proposition `int_decomp`.
- `nlsT0`, `nlsCorolla`, `nlsCorollaConj`, `nlsT1`, `nlsT2`, `nlsT3`,
  `treeSymFactor_nlsT0`..`treeSymFactor_nlsT3`, `treePhase_nlsCorolla`: Section 2 cubic NLS trees.

## Source correspondence

- Oscillatory integral `\eqref{def_Pi}` (`arXiv:2511.07838`, Section 2):
  `treeOscExp`, `treeOsc`, `treeOsc_plantT1`, `treeOsc_plantT2`, `forestOsc_add`.
- Cubic NLS examples (`arXiv:2511.07838`, Section 2): `nlsT0`, `nlsT1`, `nlsT2`, `nlsT3`,
  `treeSymFactor_nlsT0`, `treeSymFactor_nlsT1`, `treeSymFactor_nlsT2`, `treeSymFactor_nlsT3`.
- Root factorization `\eqref{star_decomp}` and Proposition `int_decomp` (`arXiv:2511.07838`,
  Section 3): `rootCorolla`, `upperForest`, `treeOsc_eq_rootCorolla_integral`.
- Derivative factor $D^\alpha$ and basic bound (`arXiv:2511.07838`, Section 5, proof of
  `\label{main_theorem}`): `treeDAlpha`, `forestDAlpha`, `norm_treeOsc_le`.

## Formalization Notes

None (the oscillatory integral map $\Pi$ is parametrized by a general operator weight
`μ : EdgeParity → SymFreq ι → ℂ`, specializing to the uniform paper formula $|\nabla|^\alpha(k)$
as well as the complex-conjugate Duhamel weight
$(-1)^{\mathfrak{p}} \overline{|\nabla|^\alpha((-1)^{\mathfrak{p}} k)}$).
-/

public section

namespace Papers.arxiv_2511_07838

/-! ### 1. Oscillatory integral map $\Pi : H \to \mathcal{C}$ and order bound -/

/-- Oscillatory exponential-polynomial map $\Pi : \mathcal{T} \to \mathcal{C}$ (`\eqref{def_Pi}`),
parametrized by evaluated edge phases `ω : EdgeLabel → SymFreq ι → ℝ` and operator weights
`μ : EdgeParity → SymFreq ι → ℂ`. -/
noncomputable def treeOscExp {ι : Type*} (ω : EdgeLabel → SymFreq ι → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) (T : DecTree ι) : ExpPoly :=
  DecTree.fold
    (fun o k cs ↦
      let childProd : ExpPoly := (cs.map Prod.snd).prod
      match o.1 with
      | .t1 => expBasis 0 (ω o k) * childProd
      | .t2 => (-Complex.I * μ o.2 k) • intExpPoly (expBasis 0 (ω o k) * childProd))
    T

/-- Oscillatory exponential-polynomial map $\Pi : H \to \mathcal{C}$ extended multiplicatively
to forests (`\eqref{def_Pi}`). -/
noncomputable def forestOscExp {ι : Type*} (ω : EdgeLabel → SymFreq ι → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) (F : Forest ι) : ExpPoly :=
  (F.map (treeOscExp ω μ)).prod

theorem forestOscExp_def {ι : Type*} (ω : EdgeLabel → SymFreq ι → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) (F : Forest ι) :
    forestOscExp ω μ F = (F.map (treeOscExp ω μ)).prod := by rfl

@[simp]
theorem forestOscExp_zero {ι : Type*} (ω : EdgeLabel → SymFreq ι → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) : forestOscExp ω μ (0 : Forest ι) = 1 := by
  simp [forestOscExp_def]

@[simp]
theorem forestOscExp_singleton {ι : Type*} (ω : EdgeLabel → SymFreq ι → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) (T : DecTree ι) :
    forestOscExp ω μ ({T} : Forest ι) = treeOscExp ω μ T := by
  simp [forestOscExp_def]

@[simp]
theorem forestOscExp_add {ι : Type*} (ω : EdgeLabel → SymFreq ι → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) (F₁ F₂ : Forest ι) :
    forestOscExp ω μ (F₁ + F₂) = forestOscExp ω μ F₁ * forestOscExp ω μ F₂ := by
  simp [forestOscExp_def]

theorem treeOscExp_plantT1 {ι : Type*} (ω : EdgeLabel → SymFreq ι → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) (p : EdgeParity) (k : SymFreq ι) (F : Forest ι) :
    treeOscExp ω μ (plantT1 p k F) = expBasis 0 (ω (.t1, p) k) * forestOscExp ω μ F := by
  rw [treeOscExp, plantT1_def, DecTree.fold_plant, forestOscExp_def, Multiset.map_map]
  rfl

theorem treeOscExp_plantT2 {ι : Type*} (ω : EdgeLabel → SymFreq ι → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) (p : EdgeParity) (k : SymFreq ι) (F : Forest ι) :
    treeOscExp ω μ (plantT2 p k F) =
      (-Complex.I * μ p k) • intExpPoly (expBasis 0 (ω (.t2, p) k) * forestOscExp ω μ F) := by
  rw [treeOscExp, plantT2_def, DecTree.fold_plant, forestOscExp_def, Multiset.map_map]
  rfl

/-- Evaluated oscillatory integral $(\Pi T)(t) \in \mathbb{C}$ of a decorated tree. -/
noncomputable def treeOsc {ι : Type*} (ω : EdgeLabel → SymFreq ι → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) (T : DecTree ι) (t : ℝ) : ℂ :=
  evalExpPoly t (treeOscExp ω μ T)

/-- Evaluated oscillatory integral $(\Pi F)(t) \in \mathbb{C}$ of a forest. -/
noncomputable def forestOsc {ι : Type*} (ω : EdgeLabel → SymFreq ι → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) (F : Forest ι) (t : ℝ) : ℂ :=
  evalExpPoly t (forestOscExp ω μ F)

theorem treeOsc_def {ι : Type*} (ω : EdgeLabel → SymFreq ι → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) (T : DecTree ι) (t : ℝ) :
    treeOsc ω μ T t = evalExpPoly t (treeOscExp ω μ T) := by rfl

theorem forestOsc_def {ι : Type*} (ω : EdgeLabel → SymFreq ι → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) (F : Forest ι) (t : ℝ) :
    forestOsc ω μ F t = evalExpPoly t (forestOscExp ω μ F) := by rfl

@[simp]
theorem forestOsc_zero {ι : Type*} (ω : EdgeLabel → SymFreq ι → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) (t : ℝ) : forestOsc ω μ (0 : Forest ι) t = 1 := by
  simp [forestOsc_def]

@[simp]
theorem forestOsc_singleton {ι : Type*} (ω : EdgeLabel → SymFreq ι → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) (T : DecTree ι) (t : ℝ) :
    forestOsc ω μ ({T} : Forest ι) t = treeOsc ω μ T t := by
  simp [forestOsc_def, treeOsc_def]

@[simp]
theorem forestOsc_add {ι : Type*} (ω : EdgeLabel → SymFreq ι → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) (F₁ F₂ : Forest ι) (t : ℝ) :
    forestOsc ω μ (F₁ + F₂) t = forestOsc ω μ F₁ t * forestOsc ω μ F₂ t := by
  simp [forestOsc_def]

/-- First defining identity of `\eqref{def_Pi}` for $\mathcal{I}_{o_1}(\lambda_k F)$. -/
theorem treeOsc_plantT1 {ι : Type*} (ω : EdgeLabel → SymFreq ι → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) (p : EdgeParity) (k : SymFreq ι) (F : Forest ι) (t : ℝ) :
    treeOsc ω μ (plantT1 p k F) t =
      Complex.exp (Complex.I * (t : ℂ) * (ω (.t1, p) k : ℂ)) * forestOsc ω μ F t := by
  simp [treeOsc_def, forestOsc_def, treeOscExp_plantT1]

/-- Second defining identity of `\eqref{def_Pi}` for $\mathcal{I}_{o_2}(\lambda_k F)$. -/
theorem treeOsc_plantT2 {ι : Type*} (ω : EdgeLabel → SymFreq ι → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) (p : EdgeParity) (k : SymFreq ι) (F : Forest ι) (t : ℝ) :
    treeOsc ω μ (plantT2 p k F) t =
      -Complex.I * μ p k *
        ∫ s in (0 : ℝ)..t,
          Complex.exp (Complex.I * (s : ℂ) * (ω (.t2, p) k : ℂ)) * forestOsc ω μ F s := by
  rw [treeOsc_def, treeOscExp_plantT2, map_smul, smul_eq_mul, evalExpPoly_intExpPoly_eq_integral]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp [forestOsc_def]

/-- Every $\mathfrak{t}_2$-rooted tree has $(\Pi T)(0) = 0$. -/
theorem treeOsc_zero_of_t2 {ι : Type*} (ω : EdgeLabel → SymFreq ι → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) {T : DecTree ι} (h : T.rootLabel.1 = .t2) :
    treeOsc ω μ T 0 = 0 := by
  have h1 : T = plantT2 T.rootLabel.2 T.rootFreq T.children := by
    rw [plantT2_def]
    have hlab : T.rootLabel = (.t2, T.rootLabel.2) := Prod.ext h rfl
    conv_lhs => rw [← DecTree.plant_eta T, hlab]
  rw [h1, treeOsc_plantT2, intervalIntegral.integral_same, mul_zero]

/-- Derivative factor $D^\alpha(T) = \prod_{e \in E_T, \mathfrak{t}(e) = \mathfrak{t}_2}
\|\mu(e)\|$ from `\eqref{local_error}`. -/
noncomputable def treeDAlpha {ι : Type*} (μ : EdgeParity → SymFreq ι → ℂ) (T : DecTree ι) : ℝ :=
  DecTree.fold
    (fun o k cs ↦ (if o.1 = .t2 then ‖μ o.2 k‖ else 1) * (cs.map Prod.snd).prod)
    T

/-- Multiplicative extension $D^\alpha(F) = \prod_{T \in F} D^\alpha(T)$ to forests. -/
noncomputable def forestDAlpha {ι : Type*} (μ : EdgeParity → SymFreq ι → ℂ) (F : Forest ι) : ℝ :=
  (F.map (treeDAlpha μ)).prod

theorem forestDAlpha_def {ι : Type*} (μ : EdgeParity → SymFreq ι → ℂ) (F : Forest ι) :
    forestDAlpha μ F = (F.map (treeDAlpha μ)).prod := by rfl

@[simp]
theorem forestDAlpha_zero {ι : Type*} (μ : EdgeParity → SymFreq ι → ℂ) :
    forestDAlpha μ (0 : Forest ι) = 1 := by simp [forestDAlpha_def]

@[simp]
theorem forestDAlpha_singleton {ι : Type*} (μ : EdgeParity → SymFreq ι → ℂ) (T : DecTree ι) :
    forestDAlpha μ ({T} : Forest ι) = treeDAlpha μ T := by simp [forestDAlpha_def]

@[simp]
theorem forestDAlpha_add {ι : Type*} (μ : EdgeParity → SymFreq ι → ℂ) (F₁ F₂ : Forest ι) :
    forestDAlpha μ (F₁ + F₂) = forestDAlpha μ F₁ * forestDAlpha μ F₂ := by simp [forestDAlpha_def]

@[simp]
theorem treeDAlpha_plant {ι : Type*} (μ : EdgeParity → SymFreq ι → ℂ) (o : EdgeLabel)
    (k : SymFreq ι) (F : Forest ι) :
    treeDAlpha μ (DecTree.plant o k F) =
      (if o.1 = .t2 then ‖μ o.2 k‖ else 1) * forestDAlpha μ F := by
  rw [treeDAlpha, DecTree.fold_plant, forestDAlpha_def, Multiset.map_map]
  rfl

theorem treeDAlpha_nonneg {ι : Type*} (μ : EdgeParity → SymFreq ι → ℂ) (T : DecTree ι) :
    0 ≤ treeDAlpha μ T := by
  induction T using DecTree.induction with
  | hplant o k F ih =>
    rw [treeDAlpha_plant, forestDAlpha_def]
    refine mul_nonneg (by split_ifs <;> positivity) ?_
    exact Multiset.prod_nonneg fun x hx ↦ by
      rcases Multiset.mem_map.mp hx with ⟨c, hc, rfl⟩; exact ih c hc

theorem forestDAlpha_nonneg {ι : Type*} (μ : EdgeParity → SymFreq ι → ℂ) (F : Forest ι) :
    0 ≤ forestDAlpha μ F := by
  rw [forestDAlpha_def]
  exact Multiset.prod_nonneg fun x hx ↦ by
    rcases Multiset.mem_map.mp hx with ⟨c, _, rfl⟩; exact treeDAlpha_nonneg μ c

/-- Fundamental order-$|T|_{\mathrm{ord}}$ bound
$\|(\Pi T)(t)\| \le |t|^{|T|_{\mathrm{ord}}} D^\alpha(T)$ used in the proof of
Theorem `main_theorem`. -/
theorem norm_treeOsc_le {ι : Type*} (ω : EdgeLabel → SymFreq ι → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) (T : DecTree ι) (t : ℝ) :
    ‖treeOsc ω μ T t‖ ≤ |t| ^ treeOrd T * treeDAlpha μ T := by
  induction T using DecTree.induction generalizing t with
  | hplant o k F ih =>
    have hF : ∀ s : ℝ, ‖forestOsc ω μ F s‖ ≤ |s| ^ forestOrd F * forestDAlpha μ F := fun s ↦ by
      clear t
      induction F using Multiset.induction_on with
      | empty => simp
      | cons c F' ihF =>
        rw [← Multiset.singleton_add, forestOsc_add, forestOrd_add, forestDAlpha_add, pow_add,
          norm_mul, forestOsc_singleton, forestOrd_singleton, forestDAlpha_singleton]
        have hc := ih c (Multiset.mem_cons_self c F') s
        have hF' := ihF (fun x hx ↦ ih x (Multiset.mem_cons_of_mem hx))
        calc
          ‖treeOsc ω μ c s‖ * ‖forestOsc ω μ F' s‖
            ≤ (|s| ^ treeOrd c * treeDAlpha μ c) * (|s| ^ forestOrd F' * forestDAlpha μ F') :=
              mul_le_mul hc hF' (norm_nonneg _) (mul_nonneg (by positivity) (treeDAlpha_nonneg μ c))
          _ = |s| ^ treeOrd c * |s| ^ forestOrd F' * (treeDAlpha μ c * forestDAlpha μ F') := by ring
    rcases o with ⟨ty, p⟩
    cases ty with
    | t1 =>
      rw [← plantT1_def, treeOsc_plantT1, norm_mul, norm_exp_I_mul_real, one_mul,
        plantT1_def, treeOrd_plant, treeDAlpha_plant]
      simpa using hF t
    | t2 =>
      rw [← plantT2_def, treeOsc_plantT2, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
        plantT2_def, treeOrd_plant, treeDAlpha_plant]
      simp only [↓reduceIte, add_comm 1 (forestOrd F), pow_succ]
      have hbound :=
        intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
          (C := |t| ^ forestOrd F * forestDAlpha μ F)
          (f := fun s : ℝ ↦
            Complex.exp (Complex.I * (s : ℂ) * (ω (.t2, p) k : ℂ)) * forestOsc ω μ F s)
          fun s hs ↦ by
            rw [norm_mul, norm_exp_I_mul_real, one_mul]
            have habs : |s| ≤ |t| := by
              rcases Set.mem_uIoc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [abs_of_nonneg h1.le, abs_of_nonneg (h1.le.trans h2)]; exact h2
              · rw [abs_of_nonpos h2, abs_of_nonpos (h1.le.trans h2)]; linarith
            exact (hF s).trans (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (abs_nonneg s) habs _) (forestDAlpha_nonneg μ F))
      rw [sub_zero] at hbound
      calc
        ‖μ p k‖ *
            ‖∫ s in (0 : ℝ)..t,
              Complex.exp (Complex.I * (s : ℂ) * (ω (.t2, p) k : ℂ)) * forestOsc ω μ F s‖
          ≤ ‖μ p k‖ * (|t| ^ forestOrd F * forestDAlpha μ F * |t|) :=
            mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
        _ = |t| ^ forestOrd F * |t| * (‖μ p k‖ * forestDAlpha μ F) := by ring

/-- Forest order bound $\|(\Pi F)(t)\| \le |t|^{|F|_{\mathrm{ord}}} D^\alpha(F)$. -/
theorem norm_forestOsc_le {ι : Type*} (ω : EdgeLabel → SymFreq ι → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) (F : Forest ι) (t : ℝ) :
    ‖forestOsc ω μ F t‖ ≤ |t| ^ forestOrd F * forestDAlpha μ F := by
  induction F using Multiset.induction_on with
  | empty => simp
  | cons c F' ih =>
    rw [← Multiset.singleton_add, forestOsc_add, forestOrd_add, forestDAlpha_add, pow_add,
      norm_mul, forestOsc_singleton, forestOrd_singleton, forestDAlpha_singleton]
    calc
      ‖treeOsc ω μ c t‖ * ‖forestOsc ω μ F' t‖
        ≤ (|t| ^ treeOrd c * treeDAlpha μ c) * (|t| ^ forestOrd F' * forestDAlpha μ F') :=
          mul_le_mul (norm_treeOsc_le ω μ c t) ih (norm_nonneg _)
            (mul_nonneg (by positivity) (treeDAlpha_nonneg μ c))
      _ = |t| ^ treeOrd c * |t| ^ forestOrd F' * (treeDAlpha μ c * forestDAlpha μ F') := by ring

/-! ### 2. Root decomposition `\eqref{star_decomp}` and Proposition `int_decomp` -/

/-- Root corolla $T_r$ extracted from a decorated tree $T$ of the form `\eqref{T_dec}` by
truncating each child $\mathcal{I}_{(\mathfrak{t}_1, a_j)}(\lambda_{\ell_j} T_j)$ to a leaf. -/
noncomputable def rootCorolla {ι : Type*} (T : DecTree ι) : DecTree ι :=
  DecTree.plant T.rootLabel T.rootFreq (T.children.map fun c ↦ leaf c.rootLabel.2 c.rootFreq)

theorem rootCorolla_def {ι : Type*} (T : DecTree ι) :
    rootCorolla T =
      DecTree.plant T.rootLabel T.rootFreq
        (T.children.map fun c ↦ leaf c.rootLabel.2 c.rootFreq) := by rfl

/-- Upper grafted forest $\prod_j T_j$ attached to the leaves of `rootCorolla T` in
`\eqref{star_decomp}`. -/
def upperForest {ι : Type*} (T : DecTree ι) : Forest ι :=
  T.children.bind DecTree.children

theorem upperForest_def {ι : Type*} (T : DecTree ι) :
    upperForest T = T.children.bind DecTree.children := by rfl

theorem rootCorolla_isLetter {ι : Type*} {T : DecTree ι} (h : T.rootLabel.1 = .t2) :
    IsLetter (rootCorolla T) := by
  rw [isLetter_iff]
  refine ⟨by simp [rootCorolla, h], fun c hc ↦ ?_⟩
  rw [rootCorolla, DecTree.children_plant] at hc
  rcases Multiset.mem_map.mp hc with ⟨u, _, rfl⟩
  simp [leaf_def]

/-- Evaluated phase $\mathscr{F}(T_r)$ of a tree under an edge-phase map `ω`. -/
noncomputable def evalTreePhase {ι : Type*} (ω : EdgeLabel → SymFreq ι → ℝ) (T : DecTree ι) : ℝ :=
  DecTree.fold (fun o k cs ↦ ω o k + (cs.map Prod.snd).sum) T

@[simp]
theorem evalTreePhase_plant {ι : Type*} (ω : EdgeLabel → SymFreq ι → ℝ) (o : EdgeLabel)
    (k : SymFreq ι) (F : Forest ι) :
    evalTreePhase ω (DecTree.plant o k F) = ω o k + (F.map (evalTreePhase ω)).sum := by
  rw [evalTreePhase, DecTree.fold_plant, Multiset.map_map]; rfl

@[simp]
theorem evalTreePhase_leaf {ι : Type*} (ω : EdgeLabel → SymFreq ι → ℝ) (p : EdgeParity)
    (k : SymFreq ι) : evalTreePhase ω (leaf p k) = ω (.t1, p) k := by
  simp [leaf_def]

/-- Evaluating `treePhase P T` along `κ` matches `evalTreePhase` on the evaluated edge phases. -/
theorem evalFreqPoly_treePhase {ι : Type*} {d : ℕ} (κ : ι → Fin d → ℤ)
    (P : EdgeType → SymFreq ι → FreqPoly ι d) (T : DecTree ι) :
    evalFreqPoly κ (treePhase P T) =
      evalTreePhase (fun o k ↦ evalFreqPoly κ (edgePoly P o k)) T := by
  induction T using DecTree.induction with
  | hplant o k F ih =>
    rw [treePhase_plant, forestPhase_def, evalTreePhase_plant, map_add, map_multiset_sum,
      Multiset.map_map]
    congr 1
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun c hc ↦ ih c hc)

private lemma treeOsc_integrand_eq_rootCorolla {ι : Type*} (ω : EdgeLabel → SymFreq ι → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) {T : DecTree ι}
    (ht2 : T.rootLabel.1 = .t2) (hch : ∀ c ∈ T.children, c.rootLabel.1 = .t1) (s : ℝ) :
    Complex.exp (Complex.I * (s : ℂ) * (ω (.t2, T.rootLabel.2) T.rootFreq : ℂ)) *
        forestOsc ω μ T.children s =
      Complex.exp (Complex.I * (s : ℂ) * (evalTreePhase ω (rootCorolla T) : ℂ)) *
        forestOsc ω μ (upperForest T) s := by
  have hphase : evalTreePhase ω (rootCorolla T) =
      ω (.t2, T.rootLabel.2) T.rootFreq +
        (T.children.map fun c ↦ ω (.t1, c.rootLabel.2) c.rootFreq).sum := by
    have hlab : T.rootLabel = (.t2, T.rootLabel.2) := Prod.ext ht2 rfl
    rw [rootCorolla, evalTreePhase_plant, hlab, Multiset.map_map]
    simp
  have hchild : forestOsc ω μ T.children s =
      Complex.exp
        (Complex.I * (s : ℂ) *
          ((T.children.map fun c ↦ ω (.t1, c.rootLabel.2) c.rootFreq).sum : ℂ)) *
        forestOsc ω μ (upperForest T) s := by
    rw [upperForest]
    generalize T.children = F at hch ⊢
    induction F using Multiset.induction_on with
    | empty => simp
    | cons c F' ih =>
      rw [← Multiset.singleton_add, forestOsc_add, forestOsc_singleton, Multiset.map_add,
        Multiset.map_singleton, Multiset.sum_add, Multiset.sum_singleton, Multiset.add_bind,
        Multiset.singleton_bind, forestOsc_add]
      have hc1 : c = plantT1 c.rootLabel.2 c.rootFreq c.children := by
        rw [plantT1_def]
        have hlab : c.rootLabel = (.t1, c.rootLabel.2) :=
          Prod.ext (hch c (Multiset.mem_cons_self c F')) rfl
        conv_lhs => rw [← DecTree.plant_eta c, hlab]
      rw [hc1, treeOsc_plantT1, ← hc1,
        ih (fun x hx ↦ hch x (Multiset.mem_cons_of_mem hx))]
      simp only [Complex.ofReal_add, mul_add, Complex.exp_add]
      ring
  rw [hchild, hphase]
  simp only [Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

/-- **Proposition `int_decomp`** (`arXiv:2511.07838`, Section 3): for every decorated tree
$T = \mathcal{I}_{(\mathfrak{t}_2, a)}(\lambda_\ell
\prod_{j=1}^n \mathcal{I}_{(\mathfrak{t}_1, a_j)}(\lambda_{\ell_j} T_j))$,
$$(\Pi T)(t) = -i \mu(a, \ell) \int_0^t e^{i s \mathscr{F}(T_r)} (\Pi (\prod_j T_j))(s)\, ds.$$ -/
theorem treeOsc_eq_rootCorolla_integral {ι : Type*} (ω : EdgeLabel → SymFreq ι → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) {T : DecTree ι}
    (ht2 : T.rootLabel.1 = .t2) (hch : ∀ c ∈ T.children, c.rootLabel.1 = .t1) (t : ℝ) :
    treeOsc ω μ T t =
      -Complex.I * μ T.rootLabel.2 T.rootFreq *
        ∫ s in (0 : ℝ)..t,
          Complex.exp (Complex.I * (s : ℂ) * (evalTreePhase ω (rootCorolla T) : ℂ)) *
            forestOsc ω μ (upperForest T) s := by
  have hT : T = plantT2 T.rootLabel.2 T.rootFreq T.children := by
    rw [plantT2_def]
    have hlab : T.rootLabel = (.t2, T.rootLabel.2) := Prod.ext ht2 rfl
    conv_lhs => rw [← DecTree.plant_eta T, hlab]
  conv_lhs => rw [hT, treeOsc_plantT2]
  congr 1
  exact intervalIntegral.integral_congr fun s _ ↦
    treeOsc_integrand_eq_rootCorolla ω μ ht2 hch s

/-- Time-derivative version of Proposition `int_decomp` for any alternating $\mathfrak{t}_2$
tree. -/
theorem hasDerivAt_treeOsc_of_t2 {ι : Type*} (ω : EdgeLabel → SymFreq ι → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) {T : DecTree ι}
    (ht2 : T.rootLabel.1 = .t2) (hch : ∀ c ∈ T.children, c.rootLabel.1 = .t1) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ treeOsc ω μ T s)
      (-Complex.I * μ T.rootLabel.2 T.rootFreq *
        (Complex.exp (Complex.I * (t : ℂ) * (evalTreePhase ω (rootCorolla T) : ℂ)) *
          forestOsc ω μ (upperForest T) t)) t := by
  have hT : T = plantT2 T.rootLabel.2 T.rootFreq T.children := by
    rw [plantT2_def]
    have hlab : T.rootLabel = (.t2, T.rootLabel.2) := Prod.ext ht2 rfl
    conv_lhs => rw [← DecTree.plant_eta T, hlab]
  have h1 : HasDerivAt (fun s : ℝ ↦ treeOsc ω μ T s)
      (-Complex.I * μ T.rootLabel.2 T.rootFreq *
        (Complex.exp (Complex.I * (t : ℂ) * (ω (.t2, T.rootLabel.2) T.rootFreq : ℂ)) *
          forestOsc ω μ T.children t)) t := by
    have hfun : (fun s : ℝ ↦ treeOsc ω μ T s) =
        fun s : ℝ ↦ (-Complex.I * μ T.rootLabel.2 T.rootFreq) *
          evalExpPoly s (intExpPoly (expBasis 0 (ω (.t2, T.rootLabel.2) T.rootFreq) *
            forestOscExp ω μ T.children)) := by
      ext s
      conv_lhs => rw [hT, treeOsc_def, treeOscExp_plantT2]
      simp
    rw [hfun]
    have hd := (hasDerivAt_evalExpPoly_intExpPoly
      (expBasis 0 (ω (.t2, T.rootLabel.2) T.rootFreq) * forestOscExp ω μ T.children) t).const_mul
      (-Complex.I * μ T.rootLabel.2 T.rootFreq)
    simpa [forestOsc_def] using hd
  rwa [treeOsc_integrand_eq_rootCorolla ω μ ht2 hch t] at h1

/-! ### 3. Cubic NLS Section 2 example trees $T_0, T_1, T_2, T_3$ -/

/-- Order-0 cubic NLS tree $T_0 = \mathcal{I}_{(\mathfrak{t}_1,0)}(\lambda_k)$. -/
noncomputable def nlsT0 {ι : Type*} (k : SymFreq ι) : DecTree ι := leaf .pos k

theorem nlsT0_def {ι : Type*} (k : SymFreq ι) : nlsT0 k = leaf .pos k := by rfl

/-- Order-1 cubic NLS $\mathfrak{t}_2$-corolla
$\mathcal{I}_{(\mathfrak{t}_2,0)}(\lambda_{-k_1+k_2+k_3}
\mathcal{I}_{(\mathfrak{t}_1,1)}(\lambda_{k_1})
\mathcal{I}_{(\mathfrak{t}_1,0)}(\lambda_{k_2})
\mathcal{I}_{(\mathfrak{t}_1,0)}(\lambda_{k_3}))$. -/
noncomputable def nlsCorolla {ι : Type*} (k₁ k₂ k₃ : SymFreq ι) : DecTree ι :=
  plantT2 .pos (-k₁ + k₂ + k₃) {leaf .conj k₁, leaf .pos k₂, leaf .pos k₃}

theorem nlsCorolla_def {ι : Type*} (k₁ k₂ k₃ : SymFreq ι) :
    nlsCorolla k₁ k₂ k₃ =
      plantT2 .pos (-k₁ + k₂ + k₃) {leaf .conj k₁, leaf .pos k₂, leaf .pos k₃} := by rfl

/-- Conjugated order-1 cubic NLS $\mathfrak{t}_2$-corolla with parity `conj`. -/
noncomputable def nlsCorollaConj {ι : Type*} (k₁ k₂ k₃ : SymFreq ι) : DecTree ι :=
  plantT2 .conj (-k₁ + k₂ + k₃) {leaf .pos k₁, leaf .conj k₂, leaf .conj k₃}

theorem nlsCorollaConj_def {ι : Type*} (k₁ k₂ k₃ : SymFreq ι) :
    nlsCorollaConj k₁ k₂ k₃ =
      plantT2 .conj (-k₁ + k₂ + k₃) {leaf .pos k₁, leaf .conj k₂, leaf .conj k₃} := by rfl

/-- Order-1 cubic NLS tree $T_1 = \mathcal{I}_{(\mathfrak{t}_1,0)}(\lambda_k\,T_{\mathrm{cor}})$. -/
noncomputable def nlsT1 {ι : Type*} (k₁ k₂ k₃ : SymFreq ι) : DecTree ι :=
  plantT1 .pos (-k₁ + k₂ + k₃) {nlsCorolla k₁ k₂ k₃}

theorem nlsT1_def {ι : Type*} (k₁ k₂ k₃ : SymFreq ι) :
    nlsT1 k₁ k₂ k₃ = plantT1 .pos (-k₁ + k₂ + k₃) {nlsCorolla k₁ k₂ k₃} := by rfl

/-- Order-2 cubic NLS tree $T_2$ (non-conjugated inner subtree). -/
noncomputable def nlsT2 {ι : Type*} (k₁ k₂ k₃ k₄ k₅ : SymFreq ι) : DecTree ι :=
  let ℓ₁ := -k₁ + k₂ + k₃
  let k := -k₄ + ℓ₁ + k₅
  let sub := plantT2 .pos k
    {leaf .conj k₄, plantT1 .pos ℓ₁ {nlsCorolla k₁ k₂ k₃}, leaf .pos k₅}
  plantT1 .pos k {sub}

theorem nlsT2_def {ι : Type*} (k₁ k₂ k₃ k₄ k₅ : SymFreq ι) :
    nlsT2 k₁ k₂ k₃ k₄ k₅ =
      plantT1 .pos (-k₄ + (-k₁ + k₂ + k₃) + k₅)
        {plantT2 .pos (-k₄ + (-k₁ + k₂ + k₃) + k₅)
          {leaf .conj k₄, plantT1 .pos (-k₁ + k₂ + k₃) {nlsCorolla k₁ k₂ k₃},
            leaf .pos k₅}} := by rfl

/-- Order-2 cubic NLS tree $T_3$ (conjugated inner subtree). -/
noncomputable def nlsT3 {ι : Type*} (k₁ k₂ k₃ k₄ k₅ : SymFreq ι) : DecTree ι :=
  let ℓ₁ := -k₁ + k₂ + k₃
  let k := k₄ - ℓ₁ + k₅
  let sub := plantT2 .pos k
    {leaf .pos k₄, plantT1 .conj ℓ₁ {nlsCorollaConj k₁ k₂ k₃}, leaf .pos k₅}
  plantT1 .pos k {sub}

theorem nlsT3_def {ι : Type*} (k₁ k₂ k₃ k₄ k₅ : SymFreq ι) :
    nlsT3 k₁ k₂ k₃ k₄ k₅ =
      plantT1 .pos (k₄ - (-k₁ + k₂ + k₃) + k₅)
        {plantT2 .pos (k₄ - (-k₁ + k₂ + k₃) + k₅)
          {leaf .pos k₄, plantT1 .conj (-k₁ + k₂ + k₃) {nlsCorollaConj k₁ k₂ k₃},
            leaf .pos k₅}} := by rfl

private lemma leaf_ne_leaf_of_parity {ι : Type*} {p₁ p₂ : EdgeParity} {k₁ k₂ : SymFreq ι}
    (h : p₁ ≠ p₂) : leaf p₁ k₁ ≠ leaf p₂ k₂ := fun heq ↦ by
  rw [leaf_def, leaf_def] at heq
  exact h (by simpa using (DecTree.plant_injective heq).1)

/-- Symmetry factor $S(T_0) = 1$ for the order-0 cubic NLS tree. -/
theorem treeSymFactor_nlsT0 {ι : Type*} (k : SymFreq ι) :
    treeSymFactor (nlsT0 k) = 1 := by simp [nlsT0]

/-- Symmetry factor $S(T_1) = 2$ for the order-1 cubic NLS tree. -/
theorem treeSymFactor_nlsT1 {ι : Type*} (k₁ k₂ k₃ : SymFreq ι) :
    treeSymFactor (nlsT1 k₁ k₂ k₃) = 2 := by
  classical
  have hcor : treeSymFactor (nlsCorolla k₁ k₂ k₃) = 2 := by
    rw [nlsCorolla, plantT2_def, treeSymFactor_plant, forestSymFactor_eq_prod_eraseFreq]
    have hmap : ({leaf .conj k₁, leaf .pos k₂, leaf .pos k₃} : Forest ι).map eraseFreq =
        {leaf .conj (0 : SymFreq ι), leaf .pos 0, leaf .pos 0} := by
      simp [leaf_def]
    rw [hmap]
    have hne : leaf .conj (0 : SymFreq ι) ≠ leaf .pos 0 :=
      leaf_ne_leaf_of_parity (by decide)
    have hfin : ({leaf .conj (0 : SymFreq ι), leaf .pos 0, leaf .pos 0} : Forest ι).toFinset =
        {leaf .conj 0, leaf .pos 0} := by ext x; simp
    rw [hfin, Finset.prod_pair hne]
    have hc1 : ({leaf .conj (0 : SymFreq ι), leaf .pos 0, leaf .pos 0} : Forest ι).count
        (leaf .conj 0) = 1 := by simp [hne]
    have hc2 : ({leaf .conj (0 : SymFreq ι), leaf .pos 0, leaf .pos 0} : Forest ι).count
        (leaf .pos 0) = 2 := by simp [hne.symm]
    rw [hc1, hc2, treeSymFactor_leaf, treeSymFactor_leaf]
    norm_num
  rw [nlsT1, plantT1_def, treeSymFactor_plant, forestSymFactor_eq_prod_eraseFreq]
  simp [treeSymFactor_eraseFreq, hcor]

/-- Symmetry factor $S(T_2) = 2$ for the first order-2 cubic NLS tree. -/
theorem treeSymFactor_nlsT2 {ι : Type*} (k₁ k₂ k₃ k₄ k₅ : SymFreq ι) :
    treeSymFactor (nlsT2 k₁ k₂ k₃ k₄ k₅) = 2 := by
  classical
  let mid : DecTree ι := plantT1 .pos (-k₁ + k₂ + k₃) {nlsCorolla k₁ k₂ k₃}
  have hmid : treeSymFactor mid = 2 := by
    simpa [mid, nlsT1] using treeSymFactor_nlsT1 k₁ k₂ k₃
  have hne1 : leaf .conj (0 : SymFreq ι) ≠ eraseFreq mid := fun h ↦ by
    have hc := congrArg DecTree.children h
    simp [leaf_def, mid, plantT1_def] at hc
  have hne2 : leaf .pos (0 : SymFreq ι) ≠ eraseFreq mid := fun h ↦ by
    have hc := congrArg DecTree.children h
    simp [leaf_def, mid, plantT1_def] at hc
  have hne3 : leaf .conj (0 : SymFreq ι) ≠ leaf .pos 0 := leaf_ne_leaf_of_parity (by decide)
  rw [nlsT2, plantT1_def, treeSymFactor_plant, forestSymFactor_eq_prod_eraseFreq]
  simp only [Multiset.map_singleton, Multiset.toFinset_singleton, Finset.prod_singleton,
    Multiset.count_singleton_self, pow_one, Nat.factorial_one, mul_one, treeSymFactor_eraseFreq]
  rw [plantT2_def, treeSymFactor_plant, forestSymFactor_eq_prod_eraseFreq]
  have hmap : ({leaf .conj k₄, mid, leaf .pos k₅} : Forest ι).map eraseFreq =
      {leaf .conj (0 : SymFreq ι), eraseFreq mid, leaf .pos 0} := by
    simp [leaf_def]
  change ∏ S ∈ (({leaf .conj k₄, mid, leaf .pos k₅} : Forest ι).map eraseFreq).toFinset, _ = 2
  rw [hmap]
  have hfin : ({leaf .conj (0 : SymFreq ι), eraseFreq mid, leaf .pos 0} : Forest ι).toFinset =
      {leaf .conj 0, eraseFreq mid, leaf .pos 0} := by ext x; simp
  rw [hfin, Finset.prod_insert (by simp [hne1, hne3]), Finset.prod_pair hne2.symm]
  have hc1 : ({leaf .conj (0 : SymFreq ι), eraseFreq mid, leaf .pos 0} : Forest ι).count
      (leaf .conj 0) = 1 := by simp [hne1, hne3]
  have hc2 : ({leaf .conj (0 : SymFreq ι), eraseFreq mid, leaf .pos 0} : Forest ι).count
      (eraseFreq mid) = 1 := by simp [hne1.symm, hne2.symm]
  have hc3 : ({leaf .conj (0 : SymFreq ι), eraseFreq mid, leaf .pos 0} : Forest ι).count
      (leaf .pos 0) = 1 := by simp [hne3.symm, hne2]
  rw [hc1, hc2, hc3, treeSymFactor_leaf, treeSymFactor_leaf, treeSymFactor_eraseFreq, hmid]
  norm_num

/-- Symmetry factor $S(T_3) = 4$ for the conjugated order-2 cubic NLS tree. -/
theorem treeSymFactor_nlsT3 {ι : Type*} (k₁ k₂ k₃ k₄ k₅ : SymFreq ι) :
    treeSymFactor (nlsT3 k₁ k₂ k₃ k₄ k₅) = 4 := by
  classical
  have hcor : treeSymFactor (nlsCorollaConj k₁ k₂ k₃) = 2 := by
    rw [nlsCorollaConj, plantT2_def, treeSymFactor_plant, forestSymFactor_eq_prod_eraseFreq]
    have hmap : ({leaf .pos k₁, leaf .conj k₂, leaf .conj k₃} : Forest ι).map eraseFreq =
        {leaf .pos (0 : SymFreq ι), leaf .conj 0, leaf .conj 0} := by
      simp [leaf_def]
    rw [hmap]
    have hne : leaf .pos (0 : SymFreq ι) ≠ leaf .conj 0 := leaf_ne_leaf_of_parity (by decide)
    have hfin : ({leaf .pos (0 : SymFreq ι), leaf .conj 0, leaf .conj 0} : Forest ι).toFinset =
        {leaf .pos 0, leaf .conj 0} := by ext x; simp
    rw [hfin, Finset.prod_pair hne]
    have hc1 : ({leaf .pos (0 : SymFreq ι), leaf .conj 0, leaf .conj 0} : Forest ι).count
        (leaf .pos 0) = 1 := by simp [hne]
    have hc2 : ({leaf .pos (0 : SymFreq ι), leaf .conj 0, leaf .conj 0} : Forest ι).count
        (leaf .conj 0) = 2 := by simp [hne.symm]
    rw [hc1, hc2, treeSymFactor_leaf, treeSymFactor_leaf]
    norm_num
  let mid : DecTree ι := plantT1 .conj (-k₁ + k₂ + k₃) {nlsCorollaConj k₁ k₂ k₃}
  have hmid : treeSymFactor mid = 2 := by
    dsimp only [mid]
    rw [plantT1_def, treeSymFactor_plant, forestSymFactor_eq_prod_eraseFreq]
    simp [treeSymFactor_eraseFreq, hcor]
  have hne : leaf .pos (0 : SymFreq ι) ≠ eraseFreq mid := fun h ↦ by
    have hc := congrArg DecTree.children h
    simp [leaf_def, mid, plantT1_def] at hc
  rw [nlsT3, plantT1_def, treeSymFactor_plant, forestSymFactor_eq_prod_eraseFreq]
  simp only [Multiset.map_singleton, Multiset.toFinset_singleton, Finset.prod_singleton,
    Multiset.count_singleton_self, pow_one, Nat.factorial_one, mul_one, treeSymFactor_eraseFreq]
  rw [plantT2_def, treeSymFactor_plant, forestSymFactor_eq_prod_eraseFreq]
  have hmap : ({leaf .pos k₄, mid, leaf .pos k₅} : Forest ι).map eraseFreq =
      {leaf .pos (0 : SymFreq ι), eraseFreq mid, leaf .pos 0} := by
    simp [leaf_def]
  change ∏ S ∈ (({leaf .pos k₄, mid, leaf .pos k₅} : Forest ι).map eraseFreq).toFinset, _ = 4
  rw [hmap]
  have hfin : ({leaf .pos (0 : SymFreq ι), eraseFreq mid, leaf .pos 0} : Forest ι).toFinset =
      {leaf .pos 0, eraseFreq mid} := by ext x; simp [or_comm]
  rw [hfin, Finset.prod_pair hne]
  have hc1 : ({leaf .pos (0 : SymFreq ι), eraseFreq mid, leaf .pos 0} : Forest ι).count
      (leaf .pos 0) = 2 := by simp [hne]
  have hc2 : ({leaf .pos (0 : SymFreq ι), eraseFreq mid, leaf .pos 0} : Forest ι).count
      (eraseFreq mid) = 1 := by simp [hne.symm]
  rw [hc1, hc2, treeSymFactor_leaf, treeSymFactor_eraseFreq, hmid]
  norm_num

/-- Phase $\mathscr{F}(\mathrm{nlsCorolla})$ of the cubic NLS corolla matches `nlsCorollaPhase`
from `\eqref{exemple_1}` and Example `ex_f`. -/
theorem treePhase_nlsCorolla (d : ℕ) :
    treePhase (dispBasePoly (nlsDispersion d))
        (nlsCorolla (symVar (0 : Fin 3)) (symVar 1) (symVar 2)) =
      symFreqPow d 2 (-symVar (0 : Fin 3) + symVar 1 + symVar 2) +
        symFreqPow d 2 (symVar 0) - symFreqPow d 2 (symVar 1) - symFreqPow d 2 (symVar 2) := by
  rw [nlsCorolla, plantT2_def, treePhase_plant, forestPhase_def]
  simp [leaf_def, edgePoly_def]
  ring

end Papers.arxiv_2511_07838
