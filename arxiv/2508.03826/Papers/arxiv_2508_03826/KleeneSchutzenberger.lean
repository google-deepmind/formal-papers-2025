module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Smayan Agarwal, Shobhit Singh, Aalok
   Thakkar, "Identity Testing for Stochastic Languages", arXiv:2508.03826v1,
   https://arxiv.org/abs/2508.03826v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03826.Approximation
public import Papers.arxiv_2508_03826.Automata
public import Papers.arxiv_2508_03826.Defs
public import Papers.arxiv_2508_03826.SRE
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Kleene–Schützenberger Theorem for Rational Stochastic Languages

Formalization of the full Kleene–Schützenberger equivalence (`thm:sre-equivalence`,
`main.tex:616-619`) and the SRE density corollaries (`main.tex:623`) of Smayan Agarwal, Shobhit
Singh, and Aalok Thakkar, *Identity Testing for Stochastic Languages* (`arXiv:2508.03826`).

The `⇐` direction (`SRE.eval_isNonnegRational`) is proved in `Papers.arxiv_2508_03826.SRE`.
This module proves the converse (`⇒`) by trimming a non-negative weighted automaton to live
states and running state elimination on the Cauchy algebra of `A⁺`, proving that every diagonal
loop series has total mass `< 1` so each Kleene plus arises from a discounted Kleene star.

## Main definitions

- `Papers.arxiv_2508_03826.SRE.ofWord`: SRE denoting the Dirac distribution `δ_w`.
- `Papers.arxiv_2508_03826.SRE.ofGeometric`: SRE denoting the geometric distribution `P_w^α`.

## Main results

- `Papers.arxiv_2508_03826.exists_sre_of_isNonnegRational`: every non-negative rational
  stochastic language over a finite alphabet is denoted by an SRE (`thm:sre-equivalence`, `⇒`).
- `Papers.arxiv_2508_03826.kleene_schutzenberger_stochastic`: full equivalence
  `IsNonnegRationalStochasticLanguage f ↔ ∃ r : SRE A, r.eval = f` (`thm:sre-equivalence`).
- `Papers.arxiv_2508_03826.sre_dense_l1` and `Papers.arxiv_2508_03826.sre_dense_linfty`:
  SREs are dense in `Stoch(A)` under both `ℓ₁` and `ℓ_∞` (`main.tex:623`).
-/

namespace Papers.arxiv_2508_03826

open scoped BigOperators Matrix

public section

section PathSplitting

private theorem pathEdgeWeight_cast {A Q K : Type*} [Semiring K]
    (M : WeightedAutomaton A Q K) {l₁ l₂ : List A} (hl : l₁ = l₂)
    (π₁ : Fin (l₁.length + 1) → Q) (π₂ : Fin (l₂.length + 1) → Q)
    (hπ : ∀ i : Fin (l₁.length + 1), π₁ i = π₂ ⟨i.1, by rw [← hl]; exact i.2⟩) :
    M.pathEdgeWeight l₁ π₁ = M.pathEdgeWeight l₂ π₂ := by
  subst hl
  congr 1
  funext i
  exact hπ i

private theorem pathEdgeWeight_append {A Q K : Type*} [Semiring K]
    (M : WeightedAutomaton A Q K) :
    ∀ (l₁ l₂ : List A) (π : Fin ((l₁ ++ l₂).length + 1) → Q),
      M.pathEdgeWeight (l₁ ++ l₂) π =
        M.pathEdgeWeight l₁ (fun i ↦ π ⟨i.1, by
          have := i.2; have := List.length_append (as := l₁) (bs := l₂); omega⟩) *
        M.pathEdgeWeight l₂ (fun i ↦ π ⟨l₁.length + i.1, by
          have := i.2; have := List.length_append (as := l₁) (bs := l₂); omega⟩)
  | [], l₂, π => by
    simp only [List.nil_append, WeightedAutomaton.pathEdgeWeight_nil, one_mul, List.length_nil]
    congr 1
    funext i
    exact congrArg π (Fin.ext (Nat.zero_add i.1).symm)
  | a :: l₁, l₂, π => by
    change M.pathEdgeWeight (a :: (l₁ ++ l₂)) π = _
    rw [WeightedAutomaton.pathEdgeWeight_cons,
      pathEdgeWeight_append M l₁ l₂ (fun i ↦ π i.succ),
      WeightedAutomaton.pathEdgeWeight_cons, mul_assoc]
    congr 1
    congr 1
    congr 1
    funext i
    exact congrArg π (Fin.ext (by simp; omega))

private theorem pathEdgeWeight_take_drop {A Q K : Type*} [Semiring K]
    (M : WeightedAutomaton A Q K) (l : List A) (k : ℕ) (hk : k ≤ l.length)
    (π : Fin (l.length + 1) → Q) :
    M.pathEdgeWeight l π =
      M.pathEdgeWeight (l.take k) (fun i ↦ π ⟨i.1, by
        have hi := i.2; have ht := List.length_take_le k l; omega⟩) *
      M.pathEdgeWeight (l.drop k) (fun i ↦ π ⟨k + i.1, by
        have hi := i.2; have hd : (l.drop k).length = l.length - k := List.length_drop
        omega⟩) := by
  have hcat : l = l.take k ++ l.drop k := (List.take_append_drop k l).symm
  have hlen : (l.take k ++ l.drop k).length = l.length := by rw [← hcat]
  let π' : Fin ((l.take k ++ l.drop k).length + 1) → Q :=
    fun i ↦ π ⟨i.1, by have hi := i.2; omega⟩
  rw [pathEdgeWeight_cast M hcat π π' (fun _ ↦ rfl), pathEdgeWeight_append]
  congr 1
  congr 1
  funext i
  exact congrArg π (Fin.ext (by simp [List.length_take, Nat.min_eq_left hk]))

end PathSplitting

section AutomatonTrimming

private theorem wordMat_nonneg {A Q : Type*} [Fintype Q] [DecidableEq Q]
    (M : WeightedAutomaton A Q ℝ) (hM : M.IsNonneg) (l : List A) (q q' : Q) :
    0 ≤ M.wordMat l q q' := by
  rw [M.wordMat_apply_eq_sum_paths l q q']
  refine Finset.sum_nonneg fun π _ ↦ ?_
  split_ifs
  · exact M.pathEdgeWeight_nonneg hM l π
  · exact le_rfl

private def IsReachable {A : Type*} {n : ℕ} (M : WeightedAutomaton A (Fin n) ℝ)
    (q : Fin n) : Prop :=
  ∃ (q₀ : Fin n) (l : List A), 0 < M.initWeight q₀ ∧ 0 < M.wordMat l q₀ q

private def IsCoreachable {A : Type*} {n : ℕ} (M : WeightedAutomaton A (Fin n) ℝ)
    (q : Fin n) : Prop :=
  ∃ (qf : Fin n) (l : List A), 0 < M.wordMat l q qf ∧ 0 < M.finalWeight qf

private def IsLive {A : Type*} {n : ℕ} (M : WeightedAutomaton A (Fin n) ℝ)
    (q : Fin n) : Prop :=
  IsReachable M q ∧ IsCoreachable M q

private theorem pathWeight_pos_implies_live {A : Type*} {n : ℕ}
    (M : WeightedAutomaton A (Fin n) ℝ) (hM : M.IsNonneg) (w : NonemptyWord A)
    (π : Fin (w.length + 1) → Fin n) (hpos : 0 < M.pathWeight w π) :
    ∀ j : Fin (w.length + 1), IsLive M (π j) := by
  have ⟨hM_init, _, hM_fin⟩ := WeightedAutomaton.isNonneg_iff.mp hM
  rw [WeightedAutomaton.pathWeight_eq] at hpos
  have hinit_nn := hM_init (π 0)
  have hedge_nn := M.pathEdgeWeight_nonneg hM w.toList π
  have hfin_nn := hM_fin (π (Fin.last w.length))
  have hinit_pos : 0 < M.initWeight (π 0) := by
    by_contra h
    have h0 : M.initWeight (π 0) = 0 := le_antisymm (not_lt.mp h) hinit_nn
    rw [h0, zero_mul, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  have hedge_pos : 0 < M.pathEdgeWeight w.toList π := by
    by_contra h
    have h0 : M.pathEdgeWeight w.toList π = 0 := le_antisymm (not_lt.mp h) hedge_nn
    rw [h0, mul_zero, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  have hfin_pos : 0 < M.finalWeight (π (Fin.last w.length)) := by
    by_contra h
    have h0 : M.finalWeight (π (Fin.last w.length)) = 0 := le_antisymm (not_lt.mp h) hfin_nn
    rw [h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  intro j
  have hwlen : w.length = w.toList.length := rfl
  have hjle : j.1 ≤ w.toList.length := by have := j.2; omega
  let π' : Fin (w.toList.length + 1) → Fin n := π
  have hsplit := pathEdgeWeight_take_drop M w.toList j.1 hjle π'
  rw [hsplit] at hedge_pos
  set π₁ : Fin ((w.toList.take j.1).length + 1) → Fin n :=
    fun i ↦ π' ⟨i.1, by have := i.2; have := List.length_take_le j.1 w.toList; omega⟩
  set π₂ : Fin ((w.toList.drop j.1).length + 1) → Fin n :=
    fun i ↦ π' ⟨j.1 + i.1, by
      have := i.2; have : (w.toList.drop j.1).length = w.toList.length - j.1 := List.length_drop
      omega⟩
  have h1_nn := M.pathEdgeWeight_nonneg hM (w.toList.take j.1) π₁
  have h2_nn := M.pathEdgeWeight_nonneg hM (w.toList.drop j.1) π₂
  have h1_pos : 0 < M.pathEdgeWeight (w.toList.take j.1) π₁ := by
    by_contra h
    have h0 : M.pathEdgeWeight (w.toList.take j.1) π₁ = 0 := le_antisymm (not_lt.mp h) h1_nn
    rw [h0, zero_mul] at hedge_pos
    exact lt_irrefl 0 hedge_pos
  have h2_pos : 0 < M.pathEdgeWeight (w.toList.drop j.1) π₂ := by
    by_contra h
    have h0 : M.pathEdgeWeight (w.toList.drop j.1) π₂ = 0 := le_antisymm (not_lt.mp h) h2_nn
    rw [h0, mul_zero] at hedge_pos
    exact lt_irrefl 0 hedge_pos
  constructor
  · refine ⟨π 0, w.toList.take j.1, hinit_pos, ?_⟩
    rw [M.wordMat_apply_eq_sum_paths (w.toList.take j.1) (π 0) (π j)]
    have hterm : (if π₁ 0 = π 0 ∧ π₁ (Fin.last (w.toList.take j.1).length) = π j then
        M.pathEdgeWeight (w.toList.take j.1) π₁ else 0) =
        M.pathEdgeWeight (w.toList.take j.1) π₁ := by
      have h0 : π₁ 0 = π 0 := rfl
      have hl : π₁ (Fin.last (w.toList.take j.1).length) = π j :=
        congrArg π (Fin.ext (by simp [List.length_take, Nat.min_eq_left hjle]))
      simp [h0, hl]
    calc 0 < M.pathEdgeWeight (w.toList.take j.1) π₁ := h1_pos
      _ = (if π₁ 0 = π 0 ∧ π₁ (Fin.last (w.toList.take j.1).length) = π j then
            M.pathEdgeWeight (w.toList.take j.1) π₁ else 0) := hterm.symm
      _ ≤ _ := Finset.single_le_sum (f := fun σ ↦
            if σ 0 = π 0 ∧ σ (Fin.last (w.toList.take j.1).length) = π j then
              M.pathEdgeWeight (w.toList.take j.1) σ else 0)
            (fun σ _ ↦ by split_ifs <;> [exact M.pathEdgeWeight_nonneg hM _ σ; exact le_rfl])
            (Finset.mem_univ π₁)
  · refine ⟨π (Fin.last w.length), w.toList.drop j.1, ?_, hfin_pos⟩
    rw [M.wordMat_apply_eq_sum_paths (w.toList.drop j.1) (π j) (π (Fin.last w.length))]
    have hterm : (if π₂ 0 = π j ∧
          π₂ (Fin.last (w.toList.drop j.1).length) = π (Fin.last w.length) then
        M.pathEdgeWeight (w.toList.drop j.1) π₂ else 0) =
        M.pathEdgeWeight (w.toList.drop j.1) π₂ := by
      have h0 : π₂ 0 = π j := congrArg π (Fin.ext (by simp))
      have hl : π₂ (Fin.last (w.toList.drop j.1).length) = π (Fin.last w.length) :=
        congrArg π (Fin.ext (by simp [List.length_drop]; omega))
      simp [h0, hl]
    calc 0 < M.pathEdgeWeight (w.toList.drop j.1) π₂ := h2_pos
      _ = (if π₂ 0 = π j ∧
            π₂ (Fin.last (w.toList.drop j.1).length) = π (Fin.last w.length) then
            M.pathEdgeWeight (w.toList.drop j.1) π₂ else 0) := hterm.symm
      _ ≤ _ := Finset.single_le_sum (f := fun σ ↦
            if σ 0 = π j ∧
                σ (Fin.last (w.toList.drop j.1).length) = π (Fin.last w.length) then
              M.pathEdgeWeight (w.toList.drop j.1) σ else 0)
            (fun σ _ ↦ by split_ifs <;> [exact M.pathEdgeWeight_nonneg hM _ σ; exact le_rfl])
            (Finset.mem_univ π₂)

private theorem exists_trimmed_weightedAutomaton {A : Type*} {n : ℕ}
    (M : WeightedAutomaton A (Fin n) ℝ) (hM : M.IsNonneg) :
    ∃ (m : ℕ) (M' : WeightedAutomaton A (Fin m) ℝ),
      M'.IsNonneg ∧ M'.semantics = M.semantics ∧
        ∀ i j : Fin m, ∃ (c : ℝ), 0 < c ∧ ∃ (l₁ l₂ : List A),
          ∀ w : NonemptyWord A,
            c * M'.wordMat w.toList i j ≤
              M'.semantics ⟨l₁ ++ w.toList ++ l₂, by
                intro h
                have := congrArg List.length h
                simp only [List.length_append, List.length_nil] at this
                have := w.length_pos
                change w.toList.length > 0 at this
                omega⟩ := by
  classical
  have ⟨hM_init, hM_trans, hM_fin⟩ := WeightedAutomaton.isNonneg_iff.mp hM
  let LiveQ := { q : Fin n // IsLive M q }
  let m := Fintype.card LiveQ
  let e : LiveQ ≃ Fin m := Fintype.equivFin LiveQ
  let embed : Fin m → Fin n := fun q ↦ (e.symm q).1
  have hembed_inj : Function.Injective embed := fun q₁ q₂ h ↦
    e.symm.injective (Subtype.ext h)
  let M' : WeightedAutomaton A (Fin m) ℝ :=
    { initWeight := fun q ↦ M.initWeight (embed q)
      transWeight := fun q a q' ↦ M.transWeight (embed q) a (embed q')
      finalWeight := fun q ↦ M.finalWeight (embed q) }
  have hM'_nn : M'.IsNonneg := WeightedAutomaton.isNonneg_iff.mpr
    ⟨fun q ↦ hM_init (embed q), fun q a q' ↦ hM_trans (embed q) a (embed q'),
      fun q ↦ hM_fin (embed q)⟩
  have hedge : ∀ (l : List A) (π : Fin (l.length + 1) → Fin m),
      M'.pathEdgeWeight l π = M.pathEdgeWeight l (fun t ↦ embed (π t)) := by
    intro l
    induction l with
    | nil => intro _; simp [WeightedAutomaton.pathEdgeWeight_nil]
    | cons a l ih =>
      intro π
      simp only [WeightedAutomaton.pathEdgeWeight_cons, ih]
      rfl
  have hsem : ∀ w : NonemptyWord A, M'.semantics w = M.semantics w := by
    intro w
    rw [M'.semantics_eq_sum_paths, M.semantics_eq_sum_paths]
    symm
    rw [← Finset.sum_filter_of_ne (p := fun π : Fin (w.length + 1) → Fin n ↦ ∀ t, IsLive M (π t))]
    · refine (Finset.sum_bij
        (i := fun (π : Fin (w.length + 1) → Fin m) _ ↦ fun t ↦ embed (π t))
        (hi := fun π _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ↦ (e.symm (π t)).2⟩)
        (i_inj := fun π₁ _ π₂ _ h ↦ by
          funext t; exact hembed_inj (congrFun h t))
        (i_surj := fun π hπ ↦ by
          have hlive := (Finset.mem_filter.mp hπ).2
          refine ⟨fun t ↦ e ⟨π t, hlive t⟩, Finset.mem_univ _, ?_⟩
          funext t
          simp [embed])
        (h := fun π _ ↦ by
          rw [WeightedAutomaton.pathWeight_eq, WeightedAutomaton.pathWeight_eq]
          have he := hedge w.toList π
          exact congrArg (fun z ↦ M.initWeight (embed (π 0)) * z *
            M.finalWeight (embed (π (Fin.last w.length)))) he)).symm
    · intro π _ hne
      have hnn : 0 ≤ M.pathWeight w π := by
        rw [WeightedAutomaton.pathWeight_eq]
        exact mul_nonneg (mul_nonneg (hM_init _) (M.pathEdgeWeight_nonneg hM w.toList π)) (hM_fin _)
      exact pathWeight_pos_implies_live M hM w π (lt_of_le_of_ne hnn (Ne.symm hne))
  have hwordMat_le : ∀ (l : List A) (i j : Fin m),
      M'.wordMat l i j ≤ M.wordMat l (embed i) (embed j) := by
    intro l i j
    rw [M'.wordMat_apply_eq_sum_paths, M.wordMat_apply_eq_sum_paths]
    let f : (Fin (l.length + 1) → Fin m) → (Fin (l.length + 1) → Fin n) :=
      fun π t ↦ embed (π t)
    have hfinj : Function.Injective f := fun π₁ π₂ h ↦ by
      funext t; exact hembed_inj (congrFun h t)
    calc ∑ π : Fin (l.length + 1) → Fin m,
          (if π 0 = i ∧ π (Fin.last l.length) = j then M'.pathEdgeWeight l π else 0)
        = ∑ σ ∈ Finset.univ.image f,
          (if σ 0 = embed i ∧ σ (Fin.last l.length) = embed j then
            M.pathEdgeWeight l σ else 0) := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ hfinj h)]
          refine Finset.sum_congr rfl fun π _ ↦ ?_
          have hcond : (π 0 = i ∧ π (Fin.last l.length) = j) ↔
              (embed (π 0) = embed i ∧ embed (π (Fin.last l.length)) = embed j) :=
            and_congr hembed_inj.eq_iff.symm hembed_inj.eq_iff.symm
          exact if_congr hcond (hedge l π) rfl
      _ ≤ ∑ σ : Fin (l.length + 1) → Fin n,
          (if σ 0 = embed i ∧ σ (Fin.last l.length) = embed j then
            M.pathEdgeWeight l σ else 0) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun σ _ _ ↦ ?_
          split_ifs
          · exact M.pathEdgeWeight_nonneg hM l σ
          · exact le_rfl
  refine ⟨m, M', hM'_nn, funext hsem, ?_⟩
  intro i j
  rcases (e.symm i).2.1 with ⟨q₀, l₁, hinit_pos, hreach_pos⟩
  rcases (e.symm j).2.2 with ⟨qf, l₂, hcoreach_pos, hfin_pos⟩
  refine ⟨M.initWeight q₀ * M.wordMat l₁ q₀ (embed i) *
    M.wordMat l₂ (embed j) qf * M.finalWeight qf,
    mul_pos (mul_pos (mul_pos hinit_pos hreach_pos) hcoreach_pos) hfin_pos, l₁, l₂, ?_⟩
  intro w
  set u : NonemptyWord A := ⟨l₁ ++ w.toList ++ l₂, by
    intro h
    have := congrArg List.length h
    simp only [List.length_append, List.length_nil] at this
    have := w.length_pos
    change w.toList.length > 0 at this
    omega⟩
  rw [hsem u, M.semantics_eq_matrix]
  have hmat_le : M.wordMat l₁ q₀ (embed i) * M.wordMat w.toList (embed i) (embed j) *
      M.wordMat l₂ (embed j) qf ≤ M.wordMat u.toList q₀ qf := by
    have hu : u.toList = (l₁ ++ w.toList) ++ l₂ := rfl
    rw [hu, M.wordMat_append, M.wordMat_append, Matrix.mul_apply]
    have hmid : M.wordMat l₁ q₀ (embed i) * M.wordMat w.toList (embed i) (embed j) ≤
        (M.wordMat l₁ * M.wordMat w.toList) q₀ (embed j) := by
      rw [Matrix.mul_apply]
      exact Finset.single_le_sum
        (f := fun r ↦ M.wordMat l₁ q₀ r * M.wordMat w.toList r (embed j))
        (fun r _ ↦ mul_nonneg (wordMat_nonneg M hM l₁ q₀ r)
          (wordMat_nonneg M hM w.toList r (embed j)))
        (Finset.mem_univ (embed i))
    calc M.wordMat l₁ q₀ (embed i) * M.wordMat w.toList (embed i) (embed j) *
          M.wordMat l₂ (embed j) qf
        ≤ (M.wordMat l₁ * M.wordMat w.toList) q₀ (embed j) *
          M.wordMat l₂ (embed j) qf :=
          mul_le_mul_of_nonneg_right hmid (wordMat_nonneg M hM l₂ (embed j) qf)
      _ ≤ ∑ r : Fin n, (M.wordMat l₁ * M.wordMat w.toList) q₀ r * M.wordMat l₂ r qf :=
          Finset.single_le_sum
            (f := fun r ↦ (M.wordMat l₁ * M.wordMat w.toList) q₀ r * M.wordMat l₂ r qf)
            (fun r _ ↦ mul_nonneg (by
              rw [← M.wordMat_append]; exact wordMat_nonneg M hM _ q₀ r)
              (wordMat_nonneg M hM l₂ r qf))
            (Finset.mem_univ (embed j))
  have hdot_le : M.initWeight q₀ * M.wordMat u.toList q₀ qf * M.finalWeight qf ≤
      dotProduct M.initWeight (M.wordMat u.toList *ᵥ M.finalWeight) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    calc M.initWeight q₀ * M.wordMat u.toList q₀ qf * M.finalWeight qf
        = M.initWeight q₀ * (M.wordMat u.toList q₀ qf * M.finalWeight qf) := by ring
      _ ≤ ∑ r : Fin n, M.initWeight q₀ * (M.wordMat u.toList q₀ r * M.finalWeight r) :=
          Finset.single_le_sum
            (f := fun r ↦ M.initWeight q₀ * (M.wordMat u.toList q₀ r * M.finalWeight r))
            (fun r _ ↦ mul_nonneg (hM_init q₀)
              (mul_nonneg (wordMat_nonneg M hM u.toList q₀ r) (hM_fin r)))
            (Finset.mem_univ qf)
      _ ≤ ∑ q : Fin n, ∑ r : Fin n,
          M.initWeight q * (M.wordMat u.toList q r * M.finalWeight r) :=
          Finset.single_le_sum
            (f := fun q ↦ ∑ r : Fin n,
              M.initWeight q * (M.wordMat u.toList q r * M.finalWeight r))
            (fun q _ ↦ Finset.sum_nonneg fun r _ ↦ mul_nonneg (hM_init q)
              (mul_nonneg (wordMat_nonneg M hM u.toList q r) (hM_fin r)))
            (Finset.mem_univ q₀)
  have hc_le : M.initWeight q₀ * M.wordMat l₁ q₀ (embed i) * M.wordMat l₂ (embed j) qf *
      M.finalWeight qf * M'.wordMat w.toList i j ≤
      M.initWeight q₀ * M.wordMat l₁ q₀ (embed i) * M.wordMat l₂ (embed j) qf *
      M.finalWeight qf * M.wordMat w.toList (embed i) (embed j) :=
    mul_le_mul_of_nonneg_left (hwordMat_le w.toList i j)
      (mul_pos (mul_pos (mul_pos hinit_pos hreach_pos) hcoreach_pos) hfin_pos).le
  calc _ ≤ M.initWeight q₀ * M.wordMat l₁ q₀ (embed i) * M.wordMat l₂ (embed j) qf *
          M.finalWeight qf * M.wordMat w.toList (embed i) (embed j) := hc_le
    _ = M.initWeight q₀ * (M.wordMat l₁ q₀ (embed i) *
          M.wordMat w.toList (embed i) (embed j) * M.wordMat l₂ (embed j) qf) *
          M.finalWeight qf := by ring
    _ ≤ M.initWeight q₀ * M.wordMat u.toList q₀ qf * M.finalWeight qf :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmat_le hinit_pos.le) hfin_pos.le
    _ ≤ dotProduct M.initWeight (M.wordMat u.toList *ᵥ M.finalWeight) := hdot_le

end AutomatonTrimming

section StateElimination

private def IsInteriorLt {m n : ℕ} (k : ℕ) (π : Fin (n + 1) → Fin m) : Prop :=
  ∀ t : Fin (n + 1), 0 < t.1 → t.1 < n → (π t).1 < k

private instance {m n : ℕ} (k : ℕ) (π : Fin (n + 1) → Fin m) :
    Decidable (IsInteriorLt k π) :=
  Fintype.decidableForallFintype

private def stateElimSeries {A : Type*} {m : ℕ} (M : WeightedAutomaton A (Fin m) ℝ)
    (k : ℕ) (i j : Fin m) (w : NonemptyWord A) : ℝ :=
  ∑ π : Fin (w.toList.length + 1) → Fin m,
    if π 0 = i ∧ π (Fin.last w.toList.length) = j ∧ IsInteriorLt k π then
      M.pathEdgeWeight w.toList π
    else 0

private theorem stateElimSeries_nonneg {A : Type*} {m : ℕ}
    (M : WeightedAutomaton A (Fin m) ℝ) (hM : M.IsNonneg)
    (k : ℕ) (i j : Fin m) (w : NonemptyWord A) :
    0 ≤ stateElimSeries M k i j w := by
  unfold stateElimSeries
  refine Finset.sum_nonneg fun π _ ↦ ?_
  split_ifs
  · exact M.pathEdgeWeight_nonneg hM w.toList π
  · exact le_rfl

private theorem stateElimSeries_le_wordMat {A : Type*} {m : ℕ}
    (M : WeightedAutomaton A (Fin m) ℝ) (hM : M.IsNonneg)
    (k : ℕ) (i j : Fin m) (w : NonemptyWord A) :
    stateElimSeries M k i j w ≤ M.wordMat w.toList i j := by
  unfold stateElimSeries
  rw [M.wordMat_apply_eq_sum_paths w.toList i j]
  refine Finset.sum_le_sum fun π _ ↦ ?_
  by_cases h1 : π 0 = i ∧ π (Fin.last w.toList.length) = j
  · by_cases h2 : IsInteriorLt k π
    · simp [h1, h2]
    · simp only [h1, h2, and_false, ↓reduceIte]
      exact M.pathEdgeWeight_nonneg hM w.toList π
  · have h1' : ¬ (π 0 = i ∧ π (Fin.last w.toList.length) = j ∧ IsInteriorLt k π) := fun h ↦
      h1 ⟨h.1, h.2.1⟩
    simp [h1, h1']

private theorem stateElimSeries_top {A : Type*} {m : ℕ}
    (M : WeightedAutomaton A (Fin m) ℝ) (i j : Fin m) (w : NonemptyWord A) :
    stateElimSeries M m i j w = M.wordMat w.toList i j := by
  unfold stateElimSeries
  rw [M.wordMat_apply_eq_sum_paths w.toList i j]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hint : IsInteriorLt m π := fun t _ _ ↦ (π t).2
  simp [hint]

private theorem stateElimSeries_zero {A : Type*} [Fintype A] {m : ℕ}
    (M : WeightedAutomaton A (Fin m) ℝ) (i j : Fin m) (w : NonemptyWord A) :
    stateElimSeries M 0 i j w =
      ∑ a : A, M.transWeight i a j * diracDist (NonemptyWord.singleton a) w := by
  classical
  rcases List.exists_cons_of_ne_nil w.nonempty with ⟨a₀, rest, hw⟩
  cases rest with
  | nil =>
    have hw_eq : w = NonemptyWord.singleton a₀ := NonemptyWord.ext hw
    rw [Finset.sum_eq_single a₀]
    · rw [hw_eq, diracDist_self, mul_one]
      unfold stateElimSeries
      let π₀ : Fin ((NonemptyWord.singleton a₀).toList.length + 1) → Fin m :=
        fun t ↦ if t.1 = 0 then i else j
      rw [Finset.sum_eq_single π₀]
      · have h0 : π₀ 0 = i := rfl
        have h1 : π₀ (Fin.last (NonemptyWord.singleton a₀).toList.length) = j := rfl
        have hint : IsInteriorLt 0 π₀ := fun t ht0 ht1 ↦ by
          change t.1 < 1 at ht1; omega
        simp only [h0, h1, hint, and_self, ↓reduceIte]
        change M.pathEdgeWeight [a₀] π₀ = M.transWeight i a₀ j
        simp [WeightedAutomaton.pathEdgeWeight_cons, WeightedAutomaton.pathEdgeWeight_nil, π₀]
      · intro π _ hne
        have hnot : ¬ (π 0 = i ∧ π (Fin.last (NonemptyWord.singleton a₀).toList.length) = j ∧
            IsInteriorLt 0 π) := by
          rintro ⟨h0, h1, _⟩
          apply hne
          funext t
          have ht : t.1 = 0 ∨ t.1 = 1 := by
            have := t.2
            change t.1 < 1 + 1 at this
            omega
          rcases ht with ht0 | ht1
          · have : t = 0 := Fin.ext ht0
            subst this; rw [h0]; rfl
          · have : t = Fin.last (NonemptyWord.singleton a₀).toList.length := Fin.ext ht1
            subst this; rw [h1]; rfl
        simp only [hnot, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ π₀) h
    · intro a _ hne
      have hne_w : NonemptyWord.singleton a ≠ w := by
        intro h
        apply hne
        rw [hw_eq] at h
        have := congrArg NonemptyWord.toList h
        simpa [NonemptyWord.toList_singleton] using this
      rw [diracDist_of_ne (Ne.symm hne_w), mul_zero]
    · intro h; exact absurd (Finset.mem_univ a₀) h
  | cons b rest' =>
    have hwlen : 2 ≤ w.toList.length := by rw [hw]; simp
    have hlhs : stateElimSeries M 0 i j w = 0 := by
      unfold stateElimSeries
      refine Finset.sum_eq_zero fun π _ ↦ ?_
      have hnot : ¬ IsInteriorLt 0 π := by
        intro hint
        have hlt := hint ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        omega
      simp [hnot]
    have hrhs : (∑ a : A, M.transWeight i a j * diracDist (NonemptyWord.singleton a) w) = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hne : w ≠ NonemptyWord.singleton a := by
        intro h
        have := congrArg NonemptyWord.length h
        change w.toList.length = 1 at this
        omega
      rw [diracDist_of_ne hne, mul_zero]
    rw [hlhs, hrhs]

private def gluePath {A : Type*} {m : ℕ} (w : NonemptyWord A) (s : Fin (w.length - 1))
    (π₁ : Fin ((takeSplit w s).toList.length + 1) → Fin m)
    (π₂ : Fin ((dropSplit w s).toList.length + 1) → Fin m) :
    Fin (w.toList.length + 1) → Fin m :=
  fun r ↦
    if hr : r.1 ≤ s.1 + 1 then
      π₁ ⟨r.1, by
        have h1 : (takeSplit w s).toList.length = s.1 + 1 := takeSplit_length w s
        omega⟩
    else
      π₂ ⟨r.1 - (s.1 + 1), by
        have := r.2
        have h2 : (dropSplit w s).toList.length = w.toList.length - (s.1 + 1) :=
          dropSplit_length w s
        omega⟩

private theorem stateElimSeries_succ {A : Type*} {m : ℕ}
    (M : WeightedAutomaton A (Fin m) ℝ) {k : ℕ} (hk : k < m)
    (i j : Fin m) (w : NonemptyWord A) :
    stateElimSeries M (k + 1) i j w =
      stateElimSeries M k i j w +
        cauchyProd (stateElimSeries M k i ⟨k, hk⟩)
          (stateElimSeries M (k + 1) ⟨k, hk⟩ j) w := by
  let q₀ : Fin m := ⟨k, hk⟩
  have hwlen : w.length = w.toList.length := rfl
  let P (r : ℕ) (π : Fin (w.toList.length + 1) → Fin m) : Prop :=
    π 0 = i ∧ π (Fin.last w.toList.length) = j ∧ IsInteriorLt r π
  have hP_mono : ∀ π, P k π → P (k + 1) π := fun π h ↦
    ⟨h.1, h.2.1, fun t ht0 ht1 ↦ Nat.lt_succ_of_lt (h.2.2 t ht0 ht1)⟩
  let firstVisit (s : Fin (w.length - 1)) (π : Fin (w.toList.length + 1) → Fin m) : Prop :=
    P (k + 1) π ∧ π ⟨s.1 + 1, by have := s.2; omega⟩ = q₀ ∧
      ∀ r : Fin (w.length - 1), r.1 < s.1 → π ⟨r.1 + 1, by have := r.2; omega⟩ ≠ q₀
  have hsplit_path : ∀ π : Fin (w.toList.length + 1) → Fin m,
      (if P (k + 1) π then M.pathEdgeWeight w.toList π else 0) =
        (if P k π then M.pathEdgeWeight w.toList π else 0) +
          ∑ s : Fin (w.length - 1), if firstVisit s π then M.pathEdgeWeight w.toList π else 0 := by
    intro π
    by_cases hPk : P k π
    · have hPk1 : P (k + 1) π := hP_mono π hPk
      have hzero : (∑ s : Fin (w.length - 1),
          if firstVisit s π then M.pathEdgeWeight w.toList π else 0) = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hnot : ¬ firstVisit s π := by
          rintro ⟨_, hq, _⟩
          have hs := s.2
          have hlt := hPk.2.2 ⟨s.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          rw [hq] at hlt
          exact lt_irrefl k hlt
        simp [hnot]
      simp [hPk, hPk1, hzero]
    · by_cases hPk1 : P (k + 1) π
      · have hex : ∃ s : Fin (w.length - 1), π ⟨s.1 + 1, by have := s.2; omega⟩ = q₀ := by
          have hnot_int : ¬ IsInteriorLt k π := fun h ↦ hPk ⟨hPk1.1, hPk1.2.1, h⟩
          unfold IsInteriorLt at hnot_int
          push Not at hnot_int
          rcases hnot_int with ⟨t, ht0, ht1, hge⟩
          have hlt := hPk1.2.2 t ht0 ht1
          refine ⟨⟨t.1 - 1, by omega⟩, Fin.ext ?_⟩
          have ht_eq : (⟨(⟨t.1 - 1, by omega⟩ : Fin (w.length - 1)).1 + 1, by omega⟩ :
              Fin (w.toList.length + 1)) = t := Fin.ext (by dsimp; omega)
          rw [ht_eq]
          change (π t).1 = k
          omega
        let s₀ : Fin (w.length - 1) :=
          Fin.find (fun s ↦ π ⟨s.1 + 1, by have := s.2; omega⟩ = q₀) hex
        have hs₀_eq : π ⟨s₀.1 + 1, by have := s₀.2; omega⟩ = q₀ := Fin.find_spec hex
        have hs₀_min : ∀ r : Fin (w.length - 1), r.1 < s₀.1 →
            π ⟨r.1 + 1, by have := r.2; omega⟩ ≠ q₀ := fun r hr ↦
          Fin.find_min hex hr
        have hsum_eq : (∑ s : Fin (w.length - 1),
            if firstVisit s π then M.pathEdgeWeight w.toList π else 0) =
            M.pathEdgeWeight w.toList π := by
          rw [Finset.sum_eq_single s₀]
          · have hf : firstVisit s₀ π := ⟨hPk1, hs₀_eq, hs₀_min⟩
            simp [hf]
          · intro s _ hne
            have hnot : ¬ firstVisit s π := by
              rintro ⟨_, hsq, hsmin⟩
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
              · exact hs₀_min s hlt hsq
              · exact hsmin s₀ hgt hs₀_eq
            simp [hnot]
          · intro h; exact absurd (Finset.mem_univ s₀) h
        simp [hPk, hPk1, hsum_eq]
      · have hzero : (∑ s : Fin (w.length - 1),
            if firstVisit s π then M.pathEdgeWeight w.toList π else 0) = 0 := by
          refine Finset.sum_eq_zero fun s _ ↦ ?_
          have hnot : ¬ firstVisit s π := fun h ↦ hPk1 h.1
          simp [hnot]
        simp [hPk, hPk1, hzero]
  unfold stateElimSeries
  change (∑ π : Fin (w.toList.length + 1) → Fin m,
      if P (k + 1) π then M.pathEdgeWeight w.toList π else 0) = _
  simp_rw [hsplit_path, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  congr 1
  rw [cauchyProd_eq_takeSplit_dropSplit]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  set u := takeSplit w s
  set v := dropSplit w s
  have hu_len : u.toList.length = s.1 + 1 := takeSplit_length w s
  have hv_len : v.toList.length = w.toList.length - (s.1 + 1) := dropSplit_length w s
  have hs_lt : s.1 + 1 < w.toList.length := by have := s.2; omega
  let S_lhs := Finset.univ.filter (firstVisit s)
  let Q₁ (π₁ : Fin (u.toList.length + 1) → Fin m) : Prop :=
    π₁ 0 = i ∧ π₁ (Fin.last u.toList.length) = q₀ ∧ IsInteriorLt k π₁
  let Q₂ (π₂ : Fin (v.toList.length + 1) → Fin m) : Prop :=
    π₂ 0 = q₀ ∧ π₂ (Fin.last v.toList.length) = j ∧ IsInteriorLt (k + 1) π₂
  let S_rhs := Finset.univ.filter
    (fun p : (Fin (u.toList.length + 1) → Fin m) × (Fin (v.toList.length + 1) → Fin m) ↦
      Q₁ p.1 ∧ Q₂ p.2)
  have hlhs_eq : (∑ π : Fin (w.toList.length + 1) → Fin m,
      if firstVisit s π then M.pathEdgeWeight w.toList π else 0) =
      ∑ π ∈ S_lhs, M.pathEdgeWeight w.toList π := by
    rw [Finset.sum_filter]
  have hrhs_eq : (∑ π : Fin (u.toList.length + 1) → Fin m,
        if Q₁ π then M.pathEdgeWeight u.toList π else 0) *
      (∑ π : Fin (v.toList.length + 1) → Fin m,
        if Q₂ π then M.pathEdgeWeight v.toList π else 0) =
      ∑ p ∈ S_rhs, M.pathEdgeWeight u.toList p.1 * M.pathEdgeWeight v.toList p.2 := by
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type', Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h1 : Q₁ p.1
    · by_cases h2 : Q₂ p.2
      · simp [h1, h2]
      · simp [h1, h2]
    · simp [h1]
  change (∑ π : Fin (w.toList.length + 1) → Fin m,
      if firstVisit s π then M.pathEdgeWeight w.toList π else 0) =
      (∑ π : Fin (u.toList.length + 1) → Fin m,
        if Q₁ π then M.pathEdgeWeight u.toList π else 0) *
      (∑ π : Fin (v.toList.length + 1) → Fin m,
        if Q₂ π then M.pathEdgeWeight v.toList π else 0)
  rw [hlhs_eq, hrhs_eq]
  refine (Finset.sum_bij
    (i := fun p _ ↦ gluePath w s p.1 p.2)
    (hi := fun p hp ↦ ?_)
    (i_inj := fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_)
    (i_surj := fun π hπ ↦ ?_)
    (h := fun p hp ↦ ?_)).symm
  · rcases (Finset.mem_filter.mp hp).2 with ⟨⟨h10, h1l, h1i⟩, ⟨_, h2l, h2i⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hg0 : gluePath w s p.1 p.2 0 = i := by
      simp only [gluePath, Fin.val_zero, Nat.zero_le, ↓reduceDIte]
      exact h10
    have hgl : gluePath w s p.1 p.2 (Fin.last w.toList.length) = j := by
      have hnot : ¬ (w.toList.length ≤ s.1 + 1) := by omega
      simp only [gluePath, Fin.val_last, hnot, ↓reduceDIte]
      have hfin : (⟨w.toList.length - (s.1 + 1), by omega⟩ :
          Fin (v.toList.length + 1)) = Fin.last v.toList.length := Fin.ext (by dsimp; omega)
      rw [hfin]
      exact h2l
    have hgq : gluePath w s p.1 p.2 ⟨s.1 + 1, by omega⟩ = q₀ := by
      simp only [gluePath, le_rfl, ↓reduceDIte]
      have hfin : (⟨s.1 + 1, by omega⟩ :
          Fin (u.toList.length + 1)) = Fin.last u.toList.length := Fin.ext (by dsimp; omega)
      rw [hfin]
      exact h1l
    have hgi : IsInteriorLt (k + 1) (gluePath w s p.1 p.2) := by
      intro t ht0 ht1
      dsimp only [gluePath]
      by_cases hle : t.1 ≤ s.1 + 1
      · simp only [hle, ↓reduceDIte]
        by_cases heq : t.1 = s.1 + 1
        · have hfin : (⟨t.1, by omega⟩ :
              Fin (u.toList.length + 1)) = Fin.last u.toList.length := Fin.ext (by dsimp; omega)
          rw [hfin, h1l]
          exact Nat.lt_succ_self k
        · exact Nat.lt_succ_of_lt (h1i ⟨t.1, by omega⟩ (by dsimp; omega) (by dsimp; omega))
      · simp only [hle, ↓reduceDIte]
        exact h2i ⟨t.1 - (s.1 + 1), by have := t.2; omega⟩ (by dsimp; omega) (by dsimp; omega)
    have hgmin : ∀ r : Fin (w.length - 1), r.1 < s.1 →
        gluePath w s p.1 p.2 ⟨r.1 + 1, by have := r.2; omega⟩ ≠ q₀ := by
      intro r hr
      have hle : r.1 + 1 ≤ s.1 + 1 := by omega
      simp only [gluePath, hle, ↓reduceDIte]
      have hlt := h1i ⟨r.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      intro heq
      rw [heq] at hlt
      exact lt_irrefl k hlt
    exact ⟨⟨hg0, hgl, hgi⟩, hgq, hgmin⟩
  · rcases (Finset.mem_filter.mp hp₁).2 with ⟨_, ⟨h1_20, _, _⟩⟩
    rcases (Finset.mem_filter.mp hp₂).2 with ⟨_, ⟨h2_20, _, _⟩⟩
    refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ ?_)
    · have hr_le : r.1 ≤ s.1 + 1 := by have := r.2; omega
      have hval := congrFun hEq ⟨r.1, by have := r.2; omega⟩
      simp only [gluePath, hr_le, ↓reduceDIte] at hval
      exact hval
    · by_cases hr0 : r.1 = 0
      · have hr_eq : r = 0 := Fin.ext hr0
        subst hr_eq
        rw [h1_20, h2_20]
      · have hr_gt : ¬ (s.1 + 1 + r.1 ≤ s.1 + 1) := by omega
        have hval := congrFun hEq ⟨s.1 + 1 + r.1, by have := r.2; omega⟩
        simp only [gluePath, hr_gt, ↓reduceDIte] at hval
        have hsub : (⟨s.1 + 1 + r.1 - (s.1 + 1), by have := r.2; omega⟩ :
            Fin (v.toList.length + 1)) = r := Fin.ext (by dsimp; omega)
        rw [hsub] at hval
        exact hval
  · rcases (Finset.mem_filter.mp hπ).2 with ⟨⟨h0, hl, hint⟩, hq, hmin⟩
    let π₁ : Fin (u.toList.length + 1) → Fin m :=
      fun r ↦ π ⟨r.1, by have := r.2; omega⟩
    let π₂ : Fin (v.toList.length + 1) → Fin m :=
      fun r ↦ π ⟨s.1 + 1 + r.1, by have := r.2; omega⟩
    have hQ₁ : Q₁ π₁ := by
      refine ⟨h0, ?_, ?_⟩
      · have hfin : (⟨(Fin.last u.toList.length).1, by omega⟩ : Fin (w.toList.length + 1)) =
            ⟨s.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        change π ⟨(Fin.last u.toList.length).1, by omega⟩ = q₀
        rw [hfin]; exact hq
      · intro r hr0 hrl
        have hlt := hint ⟨r.1, by have := r.2; omega⟩ (by dsimp; omega) (by dsimp; omega)
        have hne := hmin ⟨r.1 - 1, by omega⟩ (by dsimp; omega)
        have heq : (⟨(⟨r.1 - 1, by omega⟩ : Fin (w.length - 1)).1 + 1, by omega⟩ :
            Fin (w.toList.length + 1)) = ⟨r.1, by have := r.2; omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq] at hne
        have hval_ne : (π ⟨r.1, by have := r.2; omega⟩).1 ≠ k := fun h ↦
          hne (Fin.ext h)
        change (π ⟨r.1, by have := r.2; omega⟩).1 < k
        omega
    have hQ₂ : Q₂ π₂ := by
      refine ⟨?_, ?_, ?_⟩
      · change π ⟨s.1 + 1 + 0, by omega⟩ = q₀
        have hfin : (⟨s.1 + 1 + 0, by omega⟩ : Fin (w.toList.length + 1)) =
            ⟨s.1 + 1, by omega⟩ := Fin.ext (by simp)
        rw [hfin]; exact hq
      · change π ⟨s.1 + 1 + v.toList.length, by omega⟩ = j
        have hfin : (⟨s.1 + 1 + v.toList.length, by omega⟩ : Fin (w.toList.length + 1)) =
            Fin.last w.toList.length := Fin.ext (by dsimp; omega)
        rw [hfin]; exact hl
      · intro r hr0 hrl
        exact hint ⟨s.1 + 1 + r.1, by have := r.2; omega⟩ (by dsimp; omega) (by dsimp; omega)
    refine ⟨(π₁, π₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ₁, hQ₂⟩, ?_⟩
    funext r
    dsimp only [gluePath, π₁, π₂]
    by_cases hr : r.1 ≤ s.1 + 1
    · simp only [hr, ↓reduceDIte]
    · simp only [hr, ↓reduceDIte]
      have hfin : (⟨s.1 + 1 + (r.1 - (s.1 + 1)), by have := r.2; omega⟩ :
          Fin (w.toList.length + 1)) = r := Fin.ext (by dsimp; omega)
      rw [hfin]
  · rcases (Finset.mem_filter.mp hp).2 with ⟨⟨_, h1l, _⟩, ⟨h20, _, _⟩⟩
    symm
    have hle : s.1 + 1 ≤ w.toList.length := by omega
    rw [pathEdgeWeight_take_drop M w.toList (s.1 + 1) hle (gluePath w s p.1 p.2)]
    congr 1
    · refine pathEdgeWeight_cast M (takeSplit_toList w s).symm _ p.1 fun r ↦ ?_
      have hr : r.1 ≤ s.1 + 1 := by
        have := r.2
        have ht2 : (w.toList.take (s.1 + 1)).length = s.1 + 1 := by
          rw [List.length_take]; omega
        omega
      simp only [gluePath, hr, ↓reduceDIte]
    · refine pathEdgeWeight_cast M (dropSplit_toList w s).symm _ p.2 fun r ↦ ?_
      by_cases hr0 : r.1 = 0
      · have hle0 : s.1 + 1 + r.1 ≤ s.1 + 1 := by omega
        simp only [gluePath, hle0, ↓reduceDIte]
        have hfin1 : (⟨s.1 + 1 + r.1, by omega⟩ :
            Fin (u.toList.length + 1)) = Fin.last u.toList.length := Fin.ext (by dsimp; omega)
        have hfin2 : (⟨r.1, by omega⟩ :
            Fin (v.toList.length + 1)) = 0 := Fin.ext (by dsimp; omega)
        rw [hfin1, hfin2, h1l, h20]
      · have hgt0 : ¬ (s.1 + 1 + r.1 ≤ s.1 + 1) := by omega
        simp only [gluePath, hgt0, ↓reduceDIte]
        exact congrArg p.2 (Fin.ext (by dsimp; omega))

private theorem stateElimSeries_diag_eq_cauchyPlus {A : Type*} {m : ℕ}
    (M : WeightedAutomaton A (Fin m) ℝ) {k : ℕ} (hk : k < m) :
    stateElimSeries M (k + 1) ⟨k, hk⟩ ⟨k, hk⟩ =
      cauchyPlus (stateElimSeries M k ⟨k, hk⟩ ⟨k, hk⟩) := by
  ext w
  exact unique_cauchy_fixpoint
    (stateElimSeries M k ⟨k, hk⟩ ⟨k, hk⟩)
    (stateElimSeries M k ⟨k, hk⟩ ⟨k, hk⟩)
    (stateElimSeries M (k + 1) ⟨k, hk⟩ ⟨k, hk⟩)
    (cauchyPlus (stateElimSeries M k ⟨k, hk⟩ ⟨k, hk⟩))
    (fun u ↦ stateElimSeries_succ M hk ⟨k, hk⟩ ⟨k, hk⟩ u)
    (fun u ↦ cauchyPlus_eq_add_cauchyProd _ u) w

private theorem stateElimSeries_row_eq {A : Type*} {m : ℕ}
    (M : WeightedAutomaton A (Fin m) ℝ) {k : ℕ} (hk : k < m) (j : Fin m) :
    ∀ w : NonemptyWord A,
      stateElimSeries M (k + 1) ⟨k, hk⟩ j w =
        stateElimSeries M k ⟨k, hk⟩ j w +
          cauchyProd (stateElimSeries M (k + 1) ⟨k, hk⟩ ⟨k, hk⟩)
            (stateElimSeries M k ⟨k, hk⟩ j) w := by
  let q₀ : Fin m := ⟨k, hk⟩
  let A_ser := stateElimSeries M k q₀ q₀
  let B_ser := stateElimSeries M k q₀ j
  let G₂ : FormalSeries A ℝ := fun u ↦ B_ser u + cauchyProd (cauchyPlus A_ser) B_ser u
  have hG₂ : ∀ u, G₂ u = B_ser u + cauchyProd A_ser G₂ u := by
    intro u
    change B_ser u + cauchyProd (cauchyPlus A_ser) B_ser u =
      B_ser u + cauchyProd A_ser (fun z ↦ B_ser z + cauchyProd (cauchyPlus A_ser) B_ser z) u
    rw [cauchyProd_add_right, ← cauchyProd_assoc, ← cauchyProd_add_left]
    congr 1
    have hplus : (fun z ↦ A_ser z + cauchyProd A_ser (cauchyPlus A_ser) z) =
        cauchyPlus A_ser := funext fun z ↦ (cauchyPlus_eq_add_cauchyProd A_ser z).symm
    rw [hplus]
  intro w
  rw [stateElimSeries_diag_eq_cauchyPlus M hk]
  exact unique_cauchy_fixpoint A_ser B_ser (stateElimSeries M (k + 1) q₀ j) G₂
    (fun u ↦ stateElimSeries_succ M hk q₀ j u) hG₂ w

private theorem cauchyPlus_tsum_lt_one {A : Type*} (f : FormalSeries A ℝ)
    (hf_nn : ∀ w, 0 ≤ f w) (hplus_summ : Summable (cauchyPlus f)) :
    Summable f ∧ ∑' w, f w < 1 := by
  have hf_le : ∀ w, f w ≤ cauchyPlus f w := by
    intro w
    rw [cauchyPlus_eq_add_cauchyProd]
    have hcp : 0 ≤ cauchyProd f (cauchyPlus f) w := by
      rw [cauchyProd_eq_takeSplit_dropSplit]
      refine Finset.sum_nonneg fun t _ ↦ mul_nonneg (hf_nn _) ?_
      rw [cauchyPlus_eq]
      exact Finset.sum_nonneg fun d _ ↦ cauchyPowSucc_nonneg hf_nn d _
    linarith
  have hf_summ : Summable f := Summable.of_nonneg_of_le hf_nn hf_le hplus_summ
  refine ⟨hf_summ, ?_⟩
  by_contra hge
  push Not at hge
  set c := ∑' w, f w
  have hc_has : HasSum f c := hf_summ.hasSum
  have hbound : ∀ N : ℕ, (N : ℝ) ≤ ∑' w, cauchyPlus f w := by
    intro N
    have hsum_d : HasSum (fun w ↦ ∑ d ∈ Finset.range N, cauchyPowSucc f d w)
        (∑ d ∈ Finset.range N, c ^ (d + 1)) :=
      hasSum_sum fun d _ ↦ hasSum_cauchyPowSucc hf_nn hc_has d
    have hpw : ∀ w, (∑ d ∈ Finset.range N, cauchyPowSucc f d w) ≤ cauchyPlus f w := by
      intro w
      rw [cauchyPlus_eq]
      calc ∑ d ∈ Finset.range N, cauchyPowSucc f d w
          ≤ ∑ d ∈ Finset.range (max N w.length), cauchyPowSucc f d w :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _))
              fun d _ _ ↦ cauchyPowSucc_nonneg hf_nn d w
        _ = ∑ d ∈ Finset.range w.length, cauchyPowSucc f d w := by
            symm
            refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun d _ hnot ↦ ?_
            simp only [Finset.mem_range, not_lt] at hnot
            exact cauchyPowSucc_eq_zero_of_length_lt f d w (by omega)
    have hle_tsum : ∑ d ∈ Finset.range N, c ^ (d + 1) ≤ ∑' w, cauchyPlus f w := by
      rw [← hsum_d.tsum_eq]
      exact hsum_d.summable.tsum_le_tsum hpw hplus_summ
    have hN_le : (N : ℝ) ≤ ∑ d ∈ Finset.range N, c ^ (d + 1) := by
      calc (N : ℝ) = ∑ _d ∈ Finset.range N, (1 : ℝ) := by simp
        _ ≤ ∑ d ∈ Finset.range N, c ^ (d + 1) :=
            Finset.sum_le_sum fun d _ ↦ one_le_pow₀ hge
    exact hN_le.trans hle_tsum
  have hcontra := hbound (⌊∑' w, cauchyPlus f w⌋₊ + 1)
  have hlt : ∑' w, cauchyPlus f w < (⌊∑' w, cauchyPlus f w⌋₊ + 1 : ℕ) := by
    push_cast
    exact Nat.lt_floor_add_one _
  linarith

end StateElimination

section ScaledSREAlgebra

private def IsScaledSRE {A : Type*} (f : FormalSeries A ℝ) : Prop :=
  (∀ w, f w = 0) ∨ ∃ (c : ℝ), 0 < c ∧ ∃ r : SRE A, ∀ w, f w = c * r.eval w

private theorem isScaledSRE_zero {A : Type*} :
    IsScaledSRE (fun _ : NonemptyWord A ↦ (0 : ℝ)) :=
  Or.inl fun _ ↦ rfl

private theorem isScaledSRE_char {A : Type*} (a : A) :
    IsScaledSRE (fun w ↦ diracDist (NonemptyWord.singleton a) w) := by
  refine Or.inr ⟨1, zero_lt_one, SRE.char a, fun w ↦ ?_⟩
  rw [one_mul, SRE.eval_char]

private theorem isScaledSRE_smul {A : Type*} {f : FormalSeries A ℝ} (hf : IsScaledSRE f)
    {a : ℝ} (ha : 0 ≤ a) :
    IsScaledSRE (fun w ↦ a * f w) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · exact Or.inl fun _ ↦ zero_mul _
  · rcases hf with h0 | ⟨c, hc, r, hr⟩
    · exact Or.inl fun w ↦ by dsimp only; rw [h0 w, mul_zero]
    · refine Or.inr ⟨a * c, mul_pos ha_pos hc, r, fun w ↦ ?_⟩
      dsimp only
      rw [hr w, mul_assoc]

private theorem isScaledSRE_add {A : Type*} {f₁ f₂ : FormalSeries A ℝ}
    (h₁ : IsScaledSRE f₁) (h₂ : IsScaledSRE f₂) :
    IsScaledSRE (fun w ↦ f₁ w + f₂ w) := by
  rcases h₁ with h10 | ⟨c₁, hc₁, r₁, hr₁⟩
  · rcases h₂ with h20 | ⟨c₂, hc₂, r₂, hr₂⟩
    · exact Or.inl fun w ↦ by dsimp only; rw [h10 w, h20 w, add_zero]
    · exact Or.inr ⟨c₂, hc₂, r₂, fun w ↦ by dsimp only; rw [h10 w, zero_add, hr₂ w]⟩
  · rcases h₂ with h20 | ⟨c₂, hc₂, r₂, hr₂⟩
    · exact Or.inr ⟨c₁, hc₁, r₁, fun w ↦ by dsimp only; rw [h20 w, add_zero, hr₁ w]⟩
    · have hsum_pos : 0 < c₁ + c₂ := add_pos hc₁ hc₂
      have hα0 : 0 < c₁ / (c₁ + c₂) := div_pos hc₁ hsum_pos
      have hα1 : c₁ / (c₁ + c₂) < 1 := (div_lt_one hsum_pos).mpr (by linarith)
      refine Or.inr ⟨c₁ + c₂, hsum_pos, SRE.choice (c₁ / (c₁ + c₂)) hα0 hα1 r₁ r₂, fun w ↦ ?_⟩
      dsimp only
      rw [SRE.eval_choice, convexComb_apply, hr₁ w, hr₂ w]
      have hne : c₁ + c₂ ≠ 0 := hsum_pos.ne'
      field_simp
      ring

private theorem isScaledSRE_finset_sum {A ι : Type*} (s : Finset ι)
    (F : ι → FormalSeries A ℝ) (hF : ∀ i ∈ s, IsScaledSRE (F i)) :
    IsScaledSRE (fun w ↦ ∑ i ∈ s, F i w) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isScaledSRE_zero (A := A)
  | insert i s hi ih =>
    have h1 := hF i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
    have hadd := isScaledSRE_add h1 h2
    have heq : (fun w ↦ ∑ j ∈ insert i s, F j w) = (fun w ↦ F i w + ∑ j ∈ s, F j w) := by
      ext w; exact Finset.sum_insert hi
    rwa [heq]

private theorem isScaledSRE_cauchyProd {A : Type*} {f₁ f₂ : FormalSeries A ℝ}
    (h₁ : IsScaledSRE f₁) (h₂ : IsScaledSRE f₂) :
    IsScaledSRE (cauchyProd f₁ f₂) := by
  rcases h₁ with h10 | ⟨c₁, hc₁, r₁, hr₁⟩
  · refine Or.inl fun w ↦ ?_
    have : f₁ = 0 := funext h10
    rw [this, cauchyProd_zero_left]
  · rcases h₂ with h20 | ⟨c₂, hc₂, r₂, hr₂⟩
    · refine Or.inl fun w ↦ ?_
      have : f₂ = 0 := funext h20
      rw [this, cauchyProd_zero_right]
    · refine Or.inr ⟨c₁ * c₂, mul_pos hc₁ hc₂, SRE.concat r₁ r₂, fun w ↦ ?_⟩
      have hf1 : f₁ = fun u ↦ c₁ * r₁.eval u := funext hr₁
      have hf2 : f₂ = fun u ↦ c₂ * r₂.eval u := funext hr₂
      rw [hf1, hf2, cauchyProd_smul_left, cauchyProd_smul_right, SRE.eval_concat,
        cauchyProdDist_apply]
      ring

private theorem cauchyPowSucc_zero_series {A : Type*} :
    ∀ (k : ℕ) (w : NonemptyWord A), cauchyPowSucc (0 : FormalSeries A ℝ) k w = 0
  | 0, _ => by simp
  | k + 1, w => by rw [cauchyPowSucc_succ, cauchyProd_zero_left]

private theorem isScaledSRE_cauchyPlus {A : Type*} {f : FormalSeries A ℝ}
    (hf : IsScaledSRE f) (hlt : ∑' w, f w < 1) :
    IsScaledSRE (cauchyPlus f) := by
  rcases hf with h0 | ⟨c, hc, r, hr⟩
  · refine Or.inl fun w ↦ ?_
    have hf0 : f = 0 := funext h0
    rw [hf0, cauchyPlus_eq]
    exact Finset.sum_eq_zero fun k _ ↦ cauchyPowSucc_zero_series k w
  · have hhas_r : HasSum (fun w : NonemptyWord A ↦ r.eval w) 1 := by
      simpa [StochasticLanguage.apply_eq_prob] using r.eval.hasSum_one
    have hhas_f : HasSum f c := by
      have := hhas_r.mul_left c
      rw [mul_one] at this
      exact this.congr_fun fun w ↦ hr w
    have hc_lt : c < 1 := by rwa [hhas_f.tsum_eq] at hlt
    have hα0 : 0 < 1 - c := by linarith
    have hα1 : 1 - c < 1 := by linarith
    refine Or.inr ⟨c / (1 - c), div_pos hc hα0, SRE.star (1 - c) hα0 hα1 r, fun w ↦ ?_⟩
    rw [SRE.eval_star, discountedKleeneStar_eq_cauchyPlus r.eval (1 - c) hα0 hα1 w]
    have hsub : 1 - (1 - c) = c := by ring
    rw [hsub]
    have hfun : (fun u ↦ c * r.eval u) = f := funext fun u ↦ (hr u).symm
    rw [hfun]
    have hcne : c ≠ 0 := hc.ne'
    have hαne : 1 - c ≠ 0 := hα0.ne'
    field_simp

end ScaledSREAlgebra

section KleeneSchutzenbergerTheorem

/-- **Kleene–Schützenberger (`⇒`, `thm:sre-equivalence`, `main.tex:616-619`)**:
every non-negative rational stochastic language over a finite alphabet `A` is denoted by some
stochastic regular expression `r : SRE A`. -/
theorem exists_sre_of_isNonnegRational {A : Type*} [Finite A] {f : FormalSeries A ℝ}
    (hf : IsNonnegRationalStochasticLanguage f) :
    ∃ r : SRE A, (r.eval : FormalSeries A ℝ) = f := by
  have : Fintype A := Fintype.ofFinite A
  rw [isNonnegRationalStochasticLanguage_iff] at hf
  rcases hf with ⟨hst, n, M, hM_nn, hM_sem⟩
  rcases exists_trimmed_weightedAutomaton M hM_nn with ⟨m, M', hM'_nn, hM'_sem, htrim⟩
  have ⟨hM'_init, hM'_trans, hM'_fin⟩ := WeightedAutomaton.isNonneg_iff.mp hM'_nn
  have hsem_eq : M'.semantics = f := hM'_sem.trans hM_sem
  have hsem_summ : Summable M'.semantics := by
    rw [hsem_eq]
    exact (isStochasticLanguage_iff.mp hst).2.summable
  have hwordMat_summ :
      ∀ i j : Fin m, Summable (fun w : NonemptyWord A ↦ M'.wordMat w.toList i j) := by
    intro i j
    rcases htrim i j with ⟨c, hc_pos, l₁, l₂, hbound⟩
    let emb : NonemptyWord A → NonemptyWord A := fun w ↦
      ⟨l₁ ++ w.toList ++ l₂, by
        intro h
        have := congrArg List.length h
        simp only [List.length_append, List.length_nil] at this
        have := w.length_pos
        change w.toList.length > 0 at this
        omega⟩
    have hemb_inj : Function.Injective emb := by
      intro w₁ w₂ h
      have hlist : l₁ ++ w₁.toList ++ l₂ = l₁ ++ w₂.toList ++ l₂ :=
        congrArg NonemptyWord.toList h
      have h1 := List.append_cancel_right hlist
      have h2 := List.append_cancel_left h1
      exact NonemptyWord.ext h2
    have hcomp : Summable (fun w ↦ M'.semantics (emb w)) := hsem_summ.comp_injective hemb_inj
    have hmul : Summable (fun w : NonemptyWord A ↦ c * M'.wordMat w.toList i j) :=
      Summable.of_nonneg_of_le
        (fun w ↦ mul_nonneg hc_pos.le (wordMat_nonneg M' hM'_nn w.toList i j))
        hbound hcomp
    have hdiv := hmul.mul_left c⁻¹
    exact hdiv.congr fun (w : NonemptyWord A) ↦ by field_simp [hc_pos.ne']
  have hstateElim_sre : ∀ k ≤ m, ∀ i j : Fin m, IsScaledSRE (stateElimSeries M' k i j) := by
    intro k
    induction k with
    | zero =>
      intro _ i j
      have h0 : stateElimSeries M' 0 i j =
          fun w ↦ ∑ a : A, M'.transWeight i a j * diracDist (NonemptyWord.singleton a) w :=
        funext fun w ↦ stateElimSeries_zero M' i j w
      rw [h0]
      exact isScaledSRE_finset_sum Finset.univ
        (fun a w ↦ M'.transWeight i a j * diracDist (NonemptyWord.singleton a) w)
        fun a _ ↦ isScaledSRE_smul (isScaledSRE_char a) (hM'_trans i a j)
    | succ k ih =>
      intro hkm
      have hk : k < m := Nat.lt_of_succ_le hkm
      have ihk := ih (Nat.le_of_lt hk)
      let q₀ : Fin m := ⟨k, hk⟩
      have hdiag_summ : Summable (cauchyPlus (stateElimSeries M' k q₀ q₀)) := by
        rw [← stateElimSeries_diag_eq_cauchyPlus M' hk]
        exact Summable.of_nonneg_of_le
          (stateElimSeries_nonneg M' hM'_nn (k + 1) q₀ q₀)
          (stateElimSeries_le_wordMat M' hM'_nn (k + 1) q₀ q₀)
          (hwordMat_summ q₀ q₀)
      have hdiag_lt := cauchyPlus_tsum_lt_one (stateElimSeries M' k q₀ q₀)
        (stateElimSeries_nonneg M' hM'_nn k q₀ q₀) hdiag_summ
      have hdiag_sre : IsScaledSRE (stateElimSeries M' (k + 1) q₀ q₀) := by
        rw [stateElimSeries_diag_eq_cauchyPlus M' hk]
        exact isScaledSRE_cauchyPlus (ihk q₀ q₀) hdiag_lt.2
      have hrow_sre : ∀ j : Fin m, IsScaledSRE (stateElimSeries M' (k + 1) q₀ j) := by
        intro j
        have heq : stateElimSeries M' (k + 1) q₀ j =
            fun w ↦ stateElimSeries M' k q₀ j w +
              cauchyProd (stateElimSeries M' (k + 1) q₀ q₀) (stateElimSeries M' k q₀ j) w :=
          funext (stateElimSeries_row_eq M' hk j)
        rw [heq]
        exact isScaledSRE_add (ihk q₀ j) (isScaledSRE_cauchyProd hdiag_sre (ihk q₀ j))
      intro i j
      have heq : stateElimSeries M' (k + 1) i j =
          fun w ↦ stateElimSeries M' k i j w +
            cauchyProd (stateElimSeries M' k i q₀) (stateElimSeries M' (k + 1) q₀ j) w :=
        funext (stateElimSeries_succ M' hk i j)
      rw [heq]
      exact isScaledSRE_add (ihk i j) (isScaledSRE_cauchyProd (ihk i q₀) (hrow_sre j))
  have hf_eq_sum : f = fun w ↦ ∑ i : Fin m, ∑ j : Fin m,
      (M'.initWeight i * M'.finalWeight j) * stateElimSeries M' m i j w := by
    ext w
    rw [← hsem_eq, M'.semantics_eq_matrix w]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [stateElimSeries_top M' i j w]
    ring
  have hf_sre : IsScaledSRE f := by
    rw [hf_eq_sum]
    refine isScaledSRE_finset_sum Finset.univ _ fun i _ ↦ ?_
    refine isScaledSRE_finset_sum Finset.univ _ fun j _ ↦ ?_
    exact isScaledSRE_smul (hstateElim_sre m le_rfl i j)
      (mul_nonneg (hM'_init i) (hM'_fin j))
  rcases hf_sre with hzero | ⟨c, _, r, hr⟩
  · exfalso
    have h1 : HasSum f 1 := (isStochasticLanguage_iff.mp hst).2
    have h0 : HasSum f 0 := hasSum_zero.congr_fun fun w ↦ hzero w
    exact zero_ne_one (h0.unique h1)
  · have h1 : HasSum f 1 := (isStochasticLanguage_iff.mp hst).2
    have hc : HasSum f c := by
      have hhas_r : HasSum (fun w : NonemptyWord A ↦ r.eval w) 1 := by
        simpa [StochasticLanguage.apply_eq_prob] using r.eval.hasSum_one
      have := hhas_r.mul_left c
      rw [mul_one] at this
      exact this.congr_fun fun w ↦ hr w
    have hc1 : c = 1 := hc.unique h1
    refine ⟨r, ?_⟩
    ext w
    rw [hr w, hc1, one_mul]

/-- **Theorem (`thm:sre-equivalence`, `main.tex:616-619`)**:
**Kleene–Schützenberger Theorem for Rational Stochastic Languages**.
Over a finite alphabet `A`, a formal series `f : A⁺ → ℝ` is a non-negative rational stochastic
language (`Stoch_{ℝ⁺}^{rat}(A)`) if and only if it is the semantics `⟦r⟧` of a stochastic regular
expression `r : SRE A`. -/
theorem kleene_schutzenberger_stochastic {A : Type*} [Finite A] (f : FormalSeries A ℝ) :
    IsNonnegRationalStochasticLanguage f ↔ ∃ r : SRE A, (r.eval : FormalSeries A ℝ) = f := by
  constructor
  · exact exists_sre_of_isNonnegRational
  · rintro ⟨r, rfl⟩
    exact r.eval_isNonnegRational

end KleeneSchutzenbergerTheorem

section SREDensity

variable {A : Type*}

/-- SRE representing the Dirac distribution `δ_w` of any non-empty word `w : A⁺`. -/
def SRE.ofWord (w : NonemptyWord A) : SRE A :=
  let rec go : (l : List A) → l ≠ [] → SRE A
    | [a], _ => SRE.char a
    | a :: b :: rest, _ => SRE.concat (SRE.char a) (go (b :: rest) (List.cons_ne_nil b rest))
  go w.toList w.nonempty

private theorem sre_ofWord_go_eval : ∀ (l : List A) (hl : l ≠ []),
    (SRE.ofWord.go l hl).eval = diracDist ⟨l, hl⟩
  | [a], _ => by
    ext u
    simp [SRE.ofWord.go, SRE.eval_char]
    rfl
  | a :: b :: rest, _ => by
    classical
    ext u
    have ih := sre_ofWord_go_eval (b :: rest) (List.cons_ne_nil b rest)
    rw [← StochasticLanguage.apply_eq_prob, ← StochasticLanguage.apply_eq_prob]
    change (SRE.concat (SRE.char a) (SRE.ofWord.go (b :: rest) _)).eval u = _
    rw [SRE.eval_concat, cauchyProdDist_apply, SRE.eval_char, ih,
      cauchyProd_eq_takeSplit_dropSplit]
    by_cases hu : u = ⟨a :: b :: rest, List.cons_ne_nil a _⟩
    · subst hu
      rw [diracDist_self]
      have h0 : 0 < (⟨a :: b :: rest, List.cons_ne_nil a _⟩ : NonemptyWord A).length - 1 := by
        change 0 < (a :: b :: rest).length - 1
        simp
      let t₀ : Fin ((⟨a :: b :: rest, List.cons_ne_nil a _⟩ : NonemptyWord A).length - 1) :=
        ⟨0, h0⟩
      rw [Finset.sum_eq_single t₀]
      · have htake : takeSplit ⟨a :: b :: rest, List.cons_ne_nil a _⟩ t₀ =
            NonemptyWord.singleton a := by
          apply NonemptyWord.ext
          rw [takeSplit_toList]
          rfl
        have hdrop : dropSplit ⟨a :: b :: rest, List.cons_ne_nil a _⟩ t₀ =
            ⟨b :: rest, List.cons_ne_nil b rest⟩ := by
          apply NonemptyWord.ext
          rw [dropSplit_toList]
          rfl
        rw [htake, hdrop, diracDist_self, diracDist_self, mul_one]
      · intro t _ hne
        have ht : t.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
        have hne_s : takeSplit ⟨a :: b :: rest, List.cons_ne_nil a _⟩ t ≠
            NonemptyWord.singleton a := by
          intro h
          have := congrArg NonemptyWord.length h
          rw [takeSplit_length] at this
          change t.1 + 1 = 1 at this
          omega
        rw [diracDist_of_ne hne_s, zero_mul]
      · intro h; exact absurd (Finset.mem_univ t₀) h
    · rw [diracDist_of_ne hu]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      by_cases h1 : takeSplit u t = NonemptyWord.singleton a
      · by_cases h2 : dropSplit u t = ⟨b :: rest, List.cons_ne_nil b rest⟩
        · exfalso
          apply hu
          apply NonemptyWord.ext
          have hcat : u.toList = (takeSplit u t).toList ++ (dropSplit u t).toList := by
            rw [takeSplit_toList, dropSplit_toList]
            exact (List.take_append_drop _ _).symm
          rw [hcat, h1, h2]
          rfl
        · rw [diracDist_of_ne h2, mul_zero]
      · rw [diracDist_of_ne h1, zero_mul]

/-- `SRE.ofWord w` evaluates to the Dirac distribution `δ_w`. -/
@[simp]
theorem SRE.ofWord_eval (w : NonemptyWord A) : (SRE.ofWord w).eval = diracDist w :=
  sre_ofWord_go_eval w.toList w.nonempty

/-- SRE representing the geometric distribution `P_w^α = (δ_w)^*_α` (`main.tex:600`). -/
def SRE.ofGeometric (w : NonemptyWord A) (α : ℝ) (h0 : 0 < α) (h1 : α < 1) : SRE A :=
  SRE.star α h0 h1 (SRE.ofWord w)

/-- `SRE.ofGeometric w α` evaluates to `geometricDist w α`. -/
@[simp]
theorem SRE.ofGeometric_eval (w : NonemptyWord A) (α : ℝ) (h0 : 0 < α) (h1 : α < 1) :
    (SRE.ofGeometric w α h0 h1).eval = geometricDist w α h0 h1 := by
  rw [SRE.ofGeometric, SRE.eval_star, SRE.ofWord_eval w,
    ← geometricDist_eq_discountedKleeneStar_dirac]

private theorem exists_sre_of_finiteConvexComb :
    ∀ (n : ℕ) (coeff : Fin n → ℝ) (hnn : ∀ i, 0 ≤ coeff i) (hsum : ∑ i, coeff i = 1)
      (P : Fin n → StochasticLanguage A), (∀ i, ∃ r : SRE A, r.eval = P i) →
      ∃ r : SRE A, r.eval = finiteConvexComb n coeff hnn hsum P
  | 0, _, _, hsum, _, _ => by
    simp at hsum
  | 1, coeff, hnn, hsum, P, hP => by
    rcases hP 0 with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    ext u
    rw [← StochasticLanguage.apply_eq_prob, ← StochasticLanguage.apply_eq_prob,
      finiteConvexComb_apply, Fin.sum_univ_one]
    have hc : coeff 0 = 1 := by simpa using hsum
    rw [hc, one_mul, hr]
  | n + 2, coeff, hnn, hsum, P, hP => by
    by_cases h0 : coeff 0 = 0
    · let P' : Fin (n + 1) → StochasticLanguage A := fun i ↦ P i.succ
      let c' : Fin (n + 1) → ℝ := fun i ↦ coeff i.succ
      have hc'_nn : ∀ i, 0 ≤ c' i := fun i ↦ hnn i.succ
      have hc'_sum : ∑ i, c' i = 1 := by
        rw [Fin.sum_univ_succ] at hsum
        linarith
      rcases exists_sre_of_finiteConvexComb (n + 1) c' hc'_nn hc'_sum P' (fun i ↦ hP i.succ) with
        ⟨r, hr⟩
      refine ⟨r, ?_⟩
      ext u
      rw [← StochasticLanguage.apply_eq_prob, ← StochasticLanguage.apply_eq_prob,
        hr, finiteConvexComb_apply, finiteConvexComb_apply]
      conv_rhs => rw [Fin.sum_univ_succ, h0, zero_mul, zero_add]
    · by_cases h1 : coeff 0 = 1
      · rcases hP 0 with ⟨r, hr⟩
        refine ⟨r, ?_⟩
        ext u
        rw [← StochasticLanguage.apply_eq_prob, ← StochasticLanguage.apply_eq_prob,
          finiteConvexComb_apply, Fin.sum_univ_succ, h1, one_mul, hr]
        have htail_sum : ∑ i : Fin (n + 1), coeff i.succ = 0 := by
          rw [Fin.sum_univ_succ] at hsum; linarith
        have htail_zero : ∀ i : Fin (n + 1), coeff i.succ = 0 := fun i ↦
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hnn j.succ)).mp htail_sum i
            (Finset.mem_univ i)
        simp [htail_zero]
      · have hc0_pos : 0 < coeff 0 := lt_of_le_of_ne (hnn 0) (Ne.symm h0)
        have hrem_nn : 0 ≤ ∑ i : Fin (n + 1), coeff i.succ :=
          Finset.sum_nonneg fun i _ ↦ hnn i.succ
        have hc0_lt1 : coeff 0 < 1 := by
          rw [Fin.sum_univ_succ] at hsum
          have : coeff 0 ≤ 1 := by linarith
          exact lt_of_le_of_ne this h1
        have hrem_pos : 0 < 1 - coeff 0 := by linarith
        let P' : Fin (n + 1) → StochasticLanguage A := fun i ↦ P i.succ
        let c' : Fin (n + 1) → ℝ := fun i ↦ coeff i.succ / (1 - coeff 0)
        have hc'_nn : ∀ i, 0 ≤ c' i := fun i ↦ div_nonneg (hnn i.succ) hrem_pos.le
        have hc'_sum : ∑ i, c' i = 1 := by
          simp only [c', ← Finset.sum_div]
          rw [Fin.sum_univ_succ] at hsum
          have : ∑ i : Fin (n + 1), coeff i.succ = 1 - coeff 0 := by linarith
          rw [this, div_self hrem_pos.ne']
        rcases hP 0 with ⟨r₀, hr₀⟩
        rcases exists_sre_of_finiteConvexComb (n + 1) c' hc'_nn hc'_sum P' (fun i ↦ hP i.succ) with
          ⟨r', hr'⟩
        refine ⟨SRE.choice (coeff 0) hc0_pos hc0_lt1 r₀ r', ?_⟩
        ext u
        rw [← StochasticLanguage.apply_eq_prob, ← StochasticLanguage.apply_eq_prob,
          SRE.eval_choice, convexComb_apply, hr₀, hr', finiteConvexComb_apply,
          finiteConvexComb_apply]
        conv_rhs => rw [Fin.sum_univ_succ]
        congr 1
        simp only [c', P', Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hne : 1 - coeff 0 ≠ 0 := hrem_pos.ne'
        field_simp

/-- **Density of SREs in `ℓ₁` (`main.tex:623`)**: every stochastic language can be approximated
arbitrarily closely in `ℓ₁` distance by the semantics of a stochastic regular expression. -/
theorem sre_dense_l1 (P : StochasticLanguage A) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : SRE A, l1Dist P r.eval < ε := by
  rcases universal_approximation_l1 P hε with ⟨Q, hQ, hdist⟩
  rcases isFiniteConvexCombGeometric_iff.mp hQ with
    ⟨n, w, α, h0, h1, coeff, hnn, hsum, rfl⟩
  rcases exists_sre_of_finiteConvexComb n coeff hnn hsum
      (fun i ↦ geometricDist (w i) (α i) (h0 i) (h1 i))
      (fun i ↦ ⟨SRE.ofGeometric (w i) (α i) (h0 i) (h1 i),
        SRE.ofGeometric_eval (w i) (α i) (h0 i) (h1 i)⟩) with ⟨r, hr⟩
  exact ⟨r, by rwa [hr]⟩

/-- **Density of SREs in `ℓ_∞` (`main.tex:623`)**: every stochastic language can be approximated
arbitrarily closely in `ℓ_∞` distance by the semantics of a stochastic regular expression. -/
theorem sre_dense_linfty (P : StochasticLanguage A) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : SRE A, linftyDist P r.eval < ε := by
  rcases sre_dense_l1 P hε with ⟨r, hr⟩
  exact ⟨r, lt_of_le_of_lt (linftyDist_le_l1Dist P r.eval) hr⟩

end SREDensity

end

end Papers.arxiv_2508_03826
