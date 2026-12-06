module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neil Thapen, "On the consistency of
   stronger lower bounds for NEXP", arXiv:2504.03320, https://arxiv.org/abs/2504.03320, DOI:
   https://doi.org/10.46298/lmcs-21(4:23)2025. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03320.ModelConstruction
import Mathlib.Tactic.FinCases

/-!
# Main Results of Thapen (2025)

This module proves the headline theorems of Neil Thapen, *"On the consistency of stronger lower
bounds for NEXP"* (`arXiv:2504.03320`, LMCS 21(4:23), 2025):

- `lemma_model` (Lemma 2.2, `lem:model`): for every `k : ℕ`, there is a two-sorted model `M` with
  `y` (writing `n = |y| ∈ Log`) and relations `R, Z` satisfying $T_2(R, Z)$,
  $\forall e < 2^{n^k}\,\mathrm{comp}(e, 2^{n^k}, Z^e)$, and $\neg\mathrm{PHP}(2^n, R)$.
- `prop_exp_poly_simple_consistent`, `prop_exp_poly_simple`
  (Proposition 2.1, `pro:exp_poly_simple`):
  $V^0_2 + \mathrm{Exp} \nvdash \mathsf{NEXP} \subseteq \mathsf{EXP}/\mathsf{poly}$.
- `theorem_exp_poly_consistent`, `theorem_exp_poly` (Theorem 1.2, `the:exp_poly`):
  $V^0_2 + \forall\tilde\Sigma^{1,b}_1(\mathbb{N}) \nvdash
  \mathsf{NEXP} \subseteq \mathsf{EXP}/\mathsf{poly}$.
- `theorem_conexp_consistent`, `theorem_conexp` (Theorem 1.3, `the:conexp`):
  $V^0_2 + \forall\tilde\Sigma^{1,b}_1(\mathbb{N}) \nvdash
  \mathsf{NEXP} \subseteq \mathsf{coNEXP}$ (parameter-free $\mathsf{coNEXP}$).
-/

public section

namespace Papers.arxiv_2504_03320

open FirstOrder Language

/-! ## Slice coding `Z^e` and `ModelsT2Rel` from `V02` -/

/-- Syntactic slice transformation: replaces every membership atom `t ∈ X_{j₀}` in a formula
`φ : Formula n m` by `⟨e, t⟩ ∈ X_{j₀}`, expressing `φ` with set variable `j₀` instantiated at
the `e`-th slice `Z^e = { y | ⟨e, y⟩ ∈ Z }`. -/
@[expose] def Formula.sliceSet : ∀ {n m : ℕ}, Fin m → Formula n m → BATerm n → Formula n m
  | _, _, _, .bot, _ => .bot
  | _, _, _, .eq t₁ t₂, _ => .eq t₁ t₂
  | _, _, _, .le t₁ t₂, _ => .le t₁ t₂
  | _, _, j₀, .mem t j, e => if j = j₀ then .mem (BATerm.pair e t) j else .mem t j
  | _, _, j₀, .imp φ ψ, e => .imp (φ.sliceSet j₀ e) (ψ.sliceSet j₀ e)
  | _, _, j₀, .allNum φ, e => .allNum (φ.sliceSet j₀ e.weaken)
  | _, _, j₀, .allSet φ, e => .allSet (φ.sliceSet j₀.succ e)

/-- The $\Sigma^b_\infty(Z)$ formula $\mathrm{comp}(e, t, Z^e)$ with number variables `0 = e`,
`1 = t` and single set variable `0 = Z`. -/
@[expose] noncomputable def compSliceFormula : Formula 2 1 :=
  compFormula.sliceSet 0 (BATerm.var 0)

theorem isSigma1b0_sliceSet {n m : ℕ} {φ : Formula n m} (hφ : IsSigma1b0 φ) :
    ∀ (j₀ : Fin m) (e : BATerm n), IsSigma1b0 (φ.sliceSet j₀ e) := by
  induction hφ with
  | bot => intro _ _; exact .bot
  | eq _ _ => intro _ _; exact .eq _ _
  | le _ _ => intro _ _; exact .le _ _
  | mem t j =>
    intro j₀ e
    dsimp only [Formula.sliceSet]
    split_ifs <;> exact .mem _ _
  | imp _ _ ih₁ ih₂ => intro j₀ e; exact (ih₁ j₀ e).imp (ih₂ j₀ e)
  | bAllNum b _ ih =>
    intro j₀ e
    change IsSigma1b0 (Formula.bAllNum b (_))
    exact IsSigma1b0.bAllNum b (ih j₀ e.weaken)

theorem isSigma1b0_compSliceFormula : IsSigma1b0 compSliceFormula :=
  isSigma1b0_sliceSet isSigma1b0_compFormula 0 _

theorem realize_sliceSet {N S : Type*} (M : TwoSortedStruct N S)
    {n m : ℕ} {φ : Formula n m} (hφ : IsSigma1b0 φ) :
    ∀ (j₀ : Fin m) (e : BATerm n) (v : Fin n → N) (V V' : Fin m → S),
      (∀ j : Fin m, j ≠ j₀ → V j = V' j) →
      (∀ y : N, M.mem (pairVal M (e.eval M v) y) (V j₀) ↔ M.mem y (V' j₀)) →
      ((φ.sliceSet j₀ e).Realize M v V ↔ φ.Realize M v V') := by
  induction hφ with
  | bot => intros; exact Iff.rfl
  | eq _ _ => intros; exact Iff.rfl
  | le _ _ => intros; exact Iff.rfl
  | mem t j =>
    intro j₀ e v V V' hother hZW
    dsimp only [Formula.sliceSet]
    split_ifs with h
    · subst h
      simp only [Formula.realize_mem, pairVal_eq_eval]
      exact hZW (t.eval M v)
    · simp only [Formula.realize_mem, hother j h]
  | imp _ _ ih₁ ih₂ =>
    intro j₀ e v V V' hother hZW
    exact imp_congr (ih₁ j₀ e v V V' hother hZW) (ih₂ j₀ e v V V' hother hZW)
  | bAllNum b _ ih =>
    intro j₀ e v V V' hother hZW
    change (Formula.bAllNum b _).Realize M v V ↔ (Formula.bAllNum b _).Realize M v V'
    simp only [Formula.realize_bAllNum]
    refine forall_congr' fun a => imp_congr_right fun _ => ?_
    refine ih j₀ e.weaken (Fin.cons a v) V V' hother fun y => ?_
    rw [BATerm.eval_weaken]
    exact hZW y

/-- Any model of $V^0_2$ satisfies the relativized theory $T_2(\vec V)$ for every tuple of sets
`V : Fin m → S`. -/
theorem v02_modelsT2Rel {N S : Type*} (M : TwoSortedStruct N S) (hM : M.Models V02)
    {m : ℕ} (V : Fin m → S) : ModelsT2Rel M V := by
  refine ⟨fun σ hσ => hM σ (Or.inl (Or.inl hσ)), fun n φ hφ v z h0 hstep => ?_⟩
  have hInd := hM (IndAxiom φ) (Or.inl (Or.inr ⟨n, m, φ, hφ, rfl⟩))
  rw [realize_indAxiom] at hInd
  exact hInd v V z h0 hstep

/-! ## Lemma 2.2 (`lem:model`) -/

private theorem ms_pow_one (x : MStar) : msPow x (msNat 1) = x := by
  have ht := transfer_univ (k := 1)
    (mPow (mv 0) (mnat 1) =' mv 0)
    (fun v => by
      simp only [BoundedFormula.realize_bdEqual, realize_mPow_nat, realize_mnat_nat,
        realize_mv_nat, pow_one]) ![x]
  simp only [BoundedFormula.realize_bdEqual, realize_mPow_ms, realize_mnat_ms,
    realize_mv_ms] at ht
  exact ht

/-- **Lemma 2.2** (`lem:model` in Thapen 2025): for every `k : ℕ`, there is a model `M`, an element
`y` (giving `n = |y| ∈ Log`), and relations `R, Z` on `M` such that:
- `M ⊨ T_2(R, Z)`,
- `∀ e < 2^{n^k}, comp(e, 2^{n^k}, Z^e)` holds in `M`, and
- `¬ PHP(2^n, R)` holds in `M`. -/
theorem lemma_model (k : ℕ) :
    ∃ (N S : Type) (M : TwoSortedStruct N S) (y : N) (R Z : S),
      ModelsT2Rel M ![R, Z] ∧
      (∀ e : N,
        (M.le e ((BATerm.pow2 k (BATerm.var 0)).eval M ![y]) ∧
          e ≠ (BATerm.pow2 k (BATerm.var 0)).eval M ![y]) →
        let tK := (BATerm.pow2 k (BATerm.var 0)).eval M ![y]
        compSliceFormula.Realize M ![e, tK] ![Z]) ∧
      negPhpFormula.Realize M ![(BATerm.pow2 1 (BATerm.var 0)).eval M ![y] ] ![R] := by
  have hlem := ms_y_lem_props k
  have hlem1 := ms_y_lem_props 1
  let y : CutElem := ⟨msTwoPow (msSub nNs msOne), ⟨1, by omega, hlem.1⟩⟩
  let tK : CutElem := (BATerm.pow2 k (BATerm.var 0)).eval ForcingModel ![y]
  let Z : DefSet := ZDefSet tK
  refine ⟨CutElem, DefSet, ForcingModel, y, RDefSet, Z,
    v02_modelsT2Rel ForcingModel forcingModel_models_V02 ![RDefSet, Z], ?_, ?_⟩
  · intro e _
    have hcomp := forcingModel_compDefSet e tK
    refine (realize_sliceSet ForcingModel isSigma1b0_compFormula 0 (BATerm.var 0)
      ![e, tK] ![Z] ![compDefSet e tK] (fun j hj => False.elim (hj (Subsingleton.elim j 0)))
      (fun x => ?_)).mpr hcomp
    simp only [BATerm.eval_var, Matrix.cons_val_zero]
    exact mem_Z_defSet_pair_iff e tK x
  · have hpow1 : (BATerm.pow2 1 (BATerm.var 0)).eval ForcingModel ![y] = aCut := by
      apply Subtype.ext
      rw [eval_bat_forcing_val]
      have hv : (fun i : Fin 1 => (![y] i).1) = ![msTwoPow (msSub nNs msOne)] := by
        ext i; fin_cases i; rfl
      rw [hv, hlem1.2.2, ms_pow_one]
      rfl
    rw [hpow1]
    exact forcingModel_negPhp

/-! ## Refutation of $\alpha^c_{\phi_{\mathrm{PHP}}}$ in `ForcingModel` -/

private theorem forcingModel_phiPHP_a_cut :
    phiPHP.Realize ForcingModel ![aCut] Fin.elim0 := by
  rw [realize_phiPHP]
  exact ⟨RDefSet, forcingModel_negPhp⟩

private theorem forcingModel_accExp_iff (e t : CutElem) :
    accExpFormula.Realize ForcingModel ![e, t] Fin.elim0 ↔
      acceptsFormula.Realize ForcingModel ![t] ![compDefSet e t] := by
  rw [realize_accExpFormula]
  constructor
  · rintro ⟨W, hcompW, haccW⟩
    exact (v02_comp_unique_accepts ForcingModel forcingModel_models_V02 e t W (compDefSet e t)
      hcompW (forcingModel_compDefSet e t)).mp haccW
  · intro hacc
    exact ⟨compDefSet e t, forcingModel_compDefSet e t, hacc⟩

private theorem pow2_relabel {n m : ℕ} (f : Fin n → Fin m) :
    ∀ (c : ℕ) (y : BATerm n), (BATerm.pow2 c y).relabel f = BATerm.pow2 c (y.relabel f)
  | 0, _ => rfl
  | 1, _ => rfl
  | c + 2, y => by
    simp only [BATerm.pow2, BATerm.relabel, pow2_relabel f (c + 1) y]

/-- For every exponent `c : ℕ`, `ForcingModel` refutes $\alpha^c_{\phi_{\mathrm{PHP}}}$ via
$\Sigma^{1,b}_0$-induction on the lookup formula in `ZDefSet`. -/
theorem forcingModel_not_alphaExpPoly (c : ℕ) :
    ¬ (alphaExpPoly c phiPHP).Realize ForcingModel Fin.elim0 Fin.elim0 := by
  intro hα
  have hB : ForcingModel.Models BASIC :=
    fun σ hσ => forcingModel_models_V02 σ (Or.inl (Or.inl hσ))
  have hexp := ms_y_exp_props c
  dsimp only at hexp
  -- Instantiate ∀ n ∀ y, n = |y| → ... at n = |aCut|, y = aCut
  rw [realize_alphaExpPoly] at hα
  have hinst := hα (ForcingModel.len aCut) aCut rfl
  rcases hinst with ⟨e, _, hall⟩
  let tC : CutElem := (BATerm.pow2 c (BATerm.var 0)).eval ForcingModel ![aCut]
  let b1 : CutElem := (BATerm.pow2 1 (BATerm.var 0)).eval ForcingModel ![aCut]
  have ha_lt_b1 : ForcingModel.le aCut b1 ∧ aCut ≠ b1 := by
    have hb1_val : b1.1 = msTwoPow (msAdd nNs msOne) := by
      dsimp only [b1]
      rw [eval_bat_forcing_val]
      have hv : (fun i : Fin 1 => (![aCut] i).1) = ![msTwoPow nNs] := by
        ext i; fin_cases i; rfl
      rw [hv]
      exact hexp.2.1
    refine ⟨?_, fun heq => hexp.2.2.1.2 ?_⟩
    · change msLe aCut.1 b1.1
      rw [hb1_val]
      exact hexp.2.2.1.1
    · have hval := congrArg Subtype.val heq
      rw [hb1_val] at hval
      exact hval
  have hequiv : ∀ x : CutElem, ForcingModel.le x aCut →
      (acceptsFormula.Realize ForcingModel ![tC] ![compDefSet (pairVal ForcingModel e x) tC] ↔
        phiPHP.Realize ForcingModel ![x] Fin.elim0) := by
    intro x hxle
    have hx_lt_b1 : ForcingModel.le x b1 ∧ x ≠ b1 :=
      basic_lt_of_le_of_lt ForcingModel hB hxle ha_lt_b1
    have hpow1_eq : (BATerm.pow2 1 (BATerm.var 1)).eval ForcingModel
        (Fin.cons e (Fin.cons aCut (Fin.cons (ForcingModel.len aCut) Fin.elim0))) = b1 := by
      dsimp only [b1]
      have hsub : BATerm.pow2 1 (BATerm.var (n := 3) 1) =
          (BATerm.pow2 1 (BATerm.var (n := 1) 0)).relabel (fun _ => (1 : Fin 3)) := by
        rw [pow2_relabel]; rfl
      rw [hsub, BATerm.eval_relabel]
      congr 1; ext i; fin_cases i; rfl
    have hpowC_eq : (BATerm.pow2 c (BATerm.var 2)).eval ForcingModel
        (Fin.cons x (Fin.cons e (Fin.cons aCut (Fin.cons (ForcingModel.len aCut) Fin.elim0)))) =
        tC := by
      dsimp only [tC]
      have hsub : BATerm.pow2 c (BATerm.var (n := 4) 2) =
          (BATerm.pow2 c (BATerm.var (n := 1) 0)).relabel (fun _ => (2 : Fin 4)) := by
        rw [pow2_relabel]; rfl
      rw [hsub, BATerm.eval_relabel]
      congr 1; ext i; fin_cases i; rfl
    have hx_iff := hall x (by rw [hpow1_eq]; exact hx_lt_b1)
    have hvec : (fun i : Fin 2 =>
        (Fin.cases (motive := fun _ => BATerm 4) (BATerm.pair (BATerm.var 1) (BATerm.var 0))
          (fun _ => BATerm.pow2 c (BATerm.var 2)) i).eval ForcingModel
          (Fin.cons x (Fin.cons e (Fin.cons aCut
            (Fin.cons (ForcingModel.len aCut) Fin.elim0))))) =
        ![pairVal ForcingModel e x, tC] := by
      ext i
      fin_cases i
      · simp [pairVal_eq_eval, BATerm.eval_var]
      · exact hpowC_eq
    have hphi_vec : ((Fin.cons x (Fin.cons e (Fin.cons aCut
        (Fin.cons (ForcingModel.len aCut) Fin.elim0)))) ∘ fun _ : Fin 1 => (0 : Fin 4)) =
        ![x] := by
      ext i; fin_cases i; rfl
    have hset_vec : (Fin.elim0 ∘ id : Fin 0 → DefSet) = Fin.elim0 := rfl
    rw [hvec, hphi_vec, hset_vec, forcingModel_accExp_iff] at hx_iff
    exact hx_iff
  -- Σ^{1,b}_0 formula θ(x, e, t; Z) := ¬ (⟨⟨e, x⟩, ⟨3, ⟨t, 1⟩⟩⟩ ∈ Z)
  let θ : Formula 3 1 :=
    (Formula.mem
      (BATerm.pair (BATerm.pair (BATerm.var 1) (BATerm.var 0))
        (BATerm.pair (BATerm.natConst 3) (BATerm.pair (BATerm.var 2) BATerm.one))) 0).not
  have hθ_sig : IsSigma1b0 θ := (IsSigma1b0.mem _ _).not
  have hθ_iff : ∀ x : CutElem,
      θ.Realize ForcingModel (Fin.cons x ![e, tC]) ![ZDefSet tC] ↔
        ¬ acceptsFormula.Realize ForcingModel ![tC]
            ![compDefSet (pairVal ForcingModel e x) tC] := by
    intro x
    simp only [θ, Formula.realize_not, Formula.realize_mem, Matrix.cons_val_zero, pairVal_eq_eval,
      BATerm.eval_var, BATerm.eval_one, Fin.cons_zero, Fin.cons_one]
    rw [mem_Z_defSet_pair_iff, realize_acceptsFormula]
    rfl
  -- Apply Σ^{1,b}_0-IND to θ from 0 to aCut
  have hInd := forcingModel_models_V02 (IndAxiom θ) (Or.inl (Or.inr ⟨2, 1, θ, hθ_sig, rfl⟩))
  rw [realize_indAxiom] at hInd
  have hbase : θ.Realize ForcingModel (Fin.cons ForcingModel.zero ![e, tC]) ![ZDefSet tC] := by
    rw [hθ_iff, hequiv ForcingModel.zero (basic_zero_le ForcingModel hB aCut)]
    exact v02_not_phiPHP_zero ForcingModel forcingModel_models_V02
  have hstep : ∀ y : CutElem, (ForcingModel.le y aCut ∧ y ≠ aCut) →
      θ.Realize ForcingModel (Fin.cons y ![e, tC]) ![ZDefSet tC] →
      θ.Realize ForcingModel (Fin.cons (ForcingModel.add y ForcingModel.one) ![e, tC])
        ![ZDefSet tC] := by
    intro y hylt hθy
    have hy1_le : ForcingModel.le (ForcingModel.add y ForcingModel.one) aCut :=
      (basic_lt_iff_add_one_le ForcingModel hB y aCut).mp hylt
    rw [hθ_iff, hequiv y hylt.1] at hθy
    rw [hθ_iff, hequiv (ForcingModel.add y ForcingModel.one) hy1_le]
    intro hphi1
    exact hθy (v02_phiPHP_step_down ForcingModel forcingModel_models_V02 y hphi1)
  have hres := hInd ![e, tC] ![ZDefSet tC] aCut hbase hstep
  rw [hθ_iff, hequiv aCut (basic_le_refl ForcingModel hB aCut)] at hres
  exact hres forcingModel_phiPHP_a_cut

/-! ## Proposition 2.1 (`pro:exp_poly_simple`) -/

/-- **Proposition 2.1** (consistency form, `pro:exp_poly_simple` in Thapen 2025):
$V^0_2 + \mathrm{Exp} + \{ \neg \alpha^c_{\phi_{\mathrm{PHP}}} : c \in \mathbb{N} \}$ is
consistent. -/
theorem prop_exp_poly_simple_consistent :
    Consistent (V02 ∪ {expAxiom} ∪ { σ | ∃ c : ℕ, σ = (alphaExpPoly c phiPHP).not }) := by
  refine ⟨CutElem, DefSet, ForcingModel, ?_⟩
  intro σ hσ
  rcases hσ with (hV | hE) | ⟨c, rfl⟩
  · exact forcingModel_models_V02 σ hV
  · rw [Set.mem_singleton_iff] at hE
    subst hE
    exact forcingModel_models_forallSigmaTilde1b1True expAxiom expAxiom_mem_forallSigmaTilde1b1True
  · rw [Formula.realize_not]
    exact forcingModel_not_alphaExpPoly c

/-- **Proposition 2.1** (`pro:exp_poly_simple` in Thapen 2025):
$V^0_2 + \mathrm{Exp} \nvdash \mathsf{NEXP} \subseteq \mathsf{EXP}/\mathsf{poly}$, witnessed by the
$\tilde\Sigma^{1,b}_1$ formula `phiPHP` ($\exists Y\,\neg\mathrm{PHP}(x, Y)$). -/
theorem prop_exp_poly_simple :
    ∃ φ : Formula 1 0, IsSigmaTilde1b1 φ ∧
      ∀ c : ℕ, ¬ Entails (V02 ∪ {expAxiom}) (alphaExpPoly c φ) ∧
        ¬ Provable (V02 ∪ {expAxiom}) (alphaExpPoly c φ) := by
  refine ⟨phiPHP, isSigmaTilde1b1_phiPHP, fun c => ?_⟩
  have hM : ForcingModel.Models (V02 ∪ {expAxiom}) := by
    intro σ hσ
    rcases hσ with hV | hE
    · exact forcingModel_models_V02 σ hV
    · rw [Set.mem_singleton_iff] at hE
      subst hE
      exact forcingModel_models_forallSigmaTilde1b1True expAxiom
        expAxiom_mem_forallSigmaTilde1b1True
  have hnotEnt : ¬ Entails (V02 ∪ {expAxiom}) (alphaExpPoly c phiPHP) :=
    not_entails_of_countermodel ForcingModel hM (forcingModel_not_alphaExpPoly c)
  exact ⟨hnotEnt, not_provable_of_not_entails hnotEnt⟩

/-! ## Theorem 1.2 (`the:exp_poly`) -/

/-- **Theorem 1.2** (consistency form, `the:exp_poly` in Thapen 2025):
$V^0_2 + \forall\tilde\Sigma^{1,b}_1(\mathbb{N}) +
\{ \neg \alpha^c_{\phi_{\mathrm{PHP}}} : c \in \mathbb{N} \}$ is consistent. -/
theorem theorem_exp_poly_consistent :
    Consistent
      (V02 ∪ ForallSigmaTilde1b1True ∪ { σ | ∃ c : ℕ, σ = (alphaExpPoly c phiPHP).not }) := by
  refine ⟨CutElem, DefSet, ForcingModel, ?_⟩
  intro σ hσ
  rcases hσ with (hV | hF) | ⟨c, rfl⟩
  · exact forcingModel_models_V02 σ hV
  · exact forcingModel_models_forallSigmaTilde1b1True σ hF
  · rw [Formula.realize_not]
    exact forcingModel_not_alphaExpPoly c

/-- **Theorem 1.2** (`the:exp_poly` in Thapen 2025):
$V^0_2 + \forall\tilde\Sigma^{1,b}_1(\mathbb{N}) \nvdash
\mathsf{NEXP} \subseteq \mathsf{EXP}/\mathsf{poly}$, witnessed by `phiPHP`. -/
theorem theorem_exp_poly :
    ∃ φ : Formula 1 0, IsSigmaTilde1b1 φ ∧
      ∀ c : ℕ, ¬ Entails (V02 ∪ ForallSigmaTilde1b1True) (alphaExpPoly c φ) ∧
        ¬ Provable (V02 ∪ ForallSigmaTilde1b1True) (alphaExpPoly c φ) := by
  refine ⟨phiPHP, isSigmaTilde1b1_phiPHP, fun c => ?_⟩
  have hM : ForcingModel.Models (V02 ∪ ForallSigmaTilde1b1True) := by
    intro σ hσ
    rcases hσ with hV | hF
    · exact forcingModel_models_V02 σ hV
    · exact forcingModel_models_forallSigmaTilde1b1True σ hF
  have hnotEnt : ¬ Entails (V02 ∪ ForallSigmaTilde1b1True) (alphaExpPoly c phiPHP) :=
    not_entails_of_countermodel ForcingModel hM (forcingModel_not_alphaExpPoly c)
  exact ⟨hnotEnt, not_provable_of_not_entails hnotEnt⟩

/-! ## Theorem 1.3 (`the:conexp`) -/

/-- The sentence $\forall x,\ (\phi(x) \leftrightarrow \forall S\,\chi(x, S))$ asserting that the
$\mathsf{NEXP}$ predicate `φ` equals the parameter-free $\mathsf{coNEXP}$ predicate
`∀ S, χ(x, S)`. -/
@[expose] def coNexpEquiv (φ : Formula 1 0) (χ : Formula 1 1) : Sentence :=
  Formula.allNum (Formula.iff φ (Formula.allSet χ))

/-- **Theorem 1.3** (consistency form, `the:conexp` in Thapen 2025):
for every parameter-free $\Sigma^b_\infty(S)$ formula `χ(x, S)`, the theory
$V^0_2 + \forall\tilde\Sigma^{1,b}_1(\mathbb{N}) +
\{ \neg \forall x\,(\phi_{\mathrm{PHP}}(x) \leftrightarrow \forall S\,\chi(x, S)) \}$ is
consistent. -/
theorem theorem_conexp_consistent (χ : Formula 1 1) (hχ : IsSigma1b0 χ) :
    Consistent (V02 ∪ ForallSigmaTilde1b1True ∪ { (coNexpEquiv phiPHP χ).not }) := by
  by_cases hstd : (coNexpEquiv phiPHP χ).Realize StdModel Fin.elim0 Fin.elim0
  · -- In `StdModel`, `¬ phiPHP(x)` for all `x`, hence `∀ x ∃ S, ¬ χ(x, S)` is in `∀Σ̃¹ᵇ₁(ℕ)`
    let σ : Sentence := Formula.allNum (Formula.exSet χ.not)
    have hσ_mem : σ ∈ ForallSigmaTilde1b1True := by
      refine ⟨⟨1, 1, χ.not, hχ.not, rfl⟩, ?_⟩
      intro x
      rw [Formula.realize_exSet]
      have hx := hstd x
      rw [Formula.realize_iff] at hx
      have hnotAll : ¬ ∀ S : BddSet,
          χ.Realize StdModel (Fin.cons x Fin.elim0) (Fin.cons S Fin.elim0) := by
        intro hall
        have hphi : phiPHP.Realize StdModel ![x] Fin.elim0 := by
          convert hx.mpr hall using 1; ext i; fin_cases i; rfl
        exact stdModel_not_phiPHP x hphi
      rcases Classical.not_forall.mp hnotAll with ⟨S, hS⟩
      exact ⟨S, hS⟩
    refine ⟨CutElem, DefSet, ForcingModel, ?_⟩
    intro τ hτ
    rcases hτ with (hV | hF) | hneg
    · exact forcingModel_models_V02 τ hV
    · exact forcingModel_models_forallSigmaTilde1b1True τ hF
    · rw [Set.mem_singleton_iff] at hneg
      subst hneg
      rw [Formula.realize_not]
      intro heq
      have hσ_forcing := forcingModel_models_forallSigmaTilde1b1True σ hσ_mem
      have ha_ex := hσ_forcing aCut
      rw [Formula.realize_exSet] at ha_ex
      rcases ha_ex with ⟨S, hS⟩
      rw [Formula.realize_not] at hS
      have ha_iff := heq aCut
      rw [Formula.realize_iff] at ha_iff
      have hphi_a : phiPHP.Realize ForcingModel (Fin.cons aCut Fin.elim0) Fin.elim0 := by
        convert forcingModel_phiPHP_a_cut using 1; ext i; fin_cases i; rfl
      exact hS (ha_iff.mp hphi_a S)
  · -- `StdModel` itself refutes `coNexpEquiv phiPHP χ`
    refine ⟨ℕ, BddSet, StdModel, ?_⟩
    intro τ hτ
    rcases hτ with (hV | hF) | hneg
    · exact stdModel_models_V02 τ hV
    · exact stdModel_models_forallSigmaTilde1b1True τ hF
    · rw [Set.mem_singleton_iff] at hneg
      subst hneg
      rw [Formula.realize_not]
      exact hstd

/-- **Theorem 1.3** (`the:conexp` in Thapen 2025):
$V^0_2 + \forall\tilde\Sigma^{1,b}_1(\mathbb{N}) \nvdash \mathsf{NEXP} \subseteq \mathsf{coNEXP}$
(in the parameter-free formulation of $\mathsf{coNEXP}$), witnessed by `phiPHP`. -/
theorem theorem_conexp :
    ∃ φ : Formula 1 0, IsSigmaTilde1b1 φ ∧
      ∀ (χ : Formula 1 1), IsSigma1b0 χ →
        ¬ Entails (V02 ∪ ForallSigmaTilde1b1True) (coNexpEquiv φ χ) ∧
        ¬ Provable (V02 ∪ ForallSigmaTilde1b1True) (coNexpEquiv φ χ) := by
  refine ⟨phiPHP, isSigmaTilde1b1_phiPHP, fun χ hχ => ?_⟩
  obtain ⟨N, S, M, hM⟩ := theorem_conexp_consistent χ hχ
  have hMT : M.Models (V02 ∪ ForallSigmaTilde1b1True) :=
    fun σ hσ => hM σ (Or.inl hσ)
  have hnot : ¬ (coNexpEquiv phiPHP χ).Realize M Fin.elim0 Fin.elim0 := by
    have := hM (coNexpEquiv phiPHP χ).not (Or.inr rfl)
    rwa [Formula.realize_not] at this
  have hnotEnt : ¬ Entails (V02 ∪ ForallSigmaTilde1b1True) (coNexpEquiv phiPHP χ) :=
    not_entails_of_countermodel M hMT hnot
  exact ⟨hnotEnt, not_provable_of_not_entails hnotEnt⟩

end Papers.arxiv_2504_03320
