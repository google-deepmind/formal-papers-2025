module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Zalinescu, "On the definition of
   "almost LUR (ALUR)" notion", arXiv:2502.11637, https://arxiv.org/abs/2502.11637. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.AlmostLUR.Basic
public import PaperLib.Analysis.NormedSpace.AlmostLUR.Duality

/-!
# Definitions A–D, Literature Proof-Gap Analysis, and Midpoint Rotundity Implications

This module formalizes the foundational definitions and proof-gap critique from Constantin
Zălinescu's preprint *On the definition of "almost LUR (ALUR)" notion* (`arXiv:2502.11637v2`).
Specifically, it formalizes:

1. **Definition A** (`iteratedLimit`): the row-convergent iterated limit
   $\lim_m \lim_n \gamma_{m,n} = \gamma$, together with the classical `[BaHuLiTr00]` definitions
   of ALUR, WALUR, and $w^*$-ALUR points (`isALURPointDefA`, `isWALURPointDefA`,
   `isWeakStarALURPointDefA`).
2. **Definition B** (`isALURPoint`, `isWALURPoint`, `isWeakStarALURPoint`): Zălinescu's proposed
   reformulation replacing $\lim_m \lim_n$ by $\lim_m \liminf_n$, together with proofs that
   Definition B strictly strengthens Definition A (`isALURPoint_implies_defA`,
   `isWALURPoint_implies_defA`, `isWeakStarALURPoint_implies_defA`).
3. **Definitions C and D** (`isUnboundedNestedBalls`, `isNormingSet`, `isAsymptoticallyNormed`),
   sphere-rotund points (`isSphereRotundPoint`), MLUR/WMLUR points (`isMLURPoint`, `isWMLURPoint`),
   nearly rotund points (`isNearlyRotundPoint`), CWALUR points (`isCWALURPoint`,
   `isCWALURPointDefA`), and the support functional set $D(x)$ (`supportFunctionals`).
4. **Proof-gap analyses**:
   - Validity of `[BaHuLiTr00, Theorem 6, (a) => (b)]` under Definition A
     (`baHuLiTr00_thm6_a_implies_b_defA`).
   - Failure of $\gamma_{m,n} \ge 1 + c/r_m$ ($n \ge m$, $r_m \to \infty$) to imply existence of
     the inner limit $\lim_n \gamma_{m,n}$ (`lower_bound_tail_not_implies_iteratedLimit` and the
     concrete Banach space counterexample `concrete_banach_tail_lower_bound_no_inner_limit`).
   - Complete proof of `ALUR => MLUR` (`alur_implies_mlur`) and `WALUR => WMLUR`
     (`walur_implies_wmlur`) via the normalized sequence
     $v_n = \max(1, \|x + x_n\|)^{-1}(x + x_n)$, together with a concrete witness showing the
     unnormalized sequence $x_n + x$ can leave $B_X$ (`unnormalized_sum_can_leave_unit_ball`).

## Main declarations

* `Papers.arxiv_2502_11637.iteratedLimit`: Definition A ($\lim_m \lim_n \gamma_{m,n} = \gamma$).
* `Papers.arxiv_2502_11637.isALURPoint`, `Papers.arxiv_2502_11637.isWALURPoint`,
  `Papers.arxiv_2502_11637.isWeakStarALURPoint`: Definition B via $\lim_m \liminf_n$.
* `Papers.arxiv_2502_11637.isUnboundedNestedBalls`: Definition C.
* `Papers.arxiv_2502_11637.isNormingSet`, `Papers.arxiv_2502_11637.isAsymptoticallyNormed`:
  Definition D(a) and Definition D(b).
* `Papers.arxiv_2502_11637.baHuLiTr00_thm6_a_implies_b_defA`: proof of `(a) => (b)` under
  Definition A.
* `Papers.arxiv_2502_11637.lower_bound_tail_not_implies_iteratedLimit`,
  `Papers.arxiv_2502_11637.concrete_banach_tail_lower_bound_no_inner_limit`: formalization of
  the inner-limit gap in `[BaHuLiTr00, Theorem 6 (b) => (c)]` and `[BaHuLi04, Proposition 2.5]`.
* `Papers.arxiv_2502_11637.alur_implies_mlur`, `Papers.arxiv_2502_11637.walur_implies_wmlur`,
  `Papers.arxiv_2502_11637.unnormalized_sum_can_leave_unit_ball`: normalized proof and unit-ball
  exit witness for `ALUR => MLUR` and `WALUR => WMLUR`.

## Source correspondence

- `main.tex` (`arXiv:2502.11637v2`):
  - Lines 85–125: `iteratedLimit` (Definition A), `isALURPointDefA`, `isWALURPointDefA`,
    `isWeakStarALURPointDefA`.
  - Lines 127–174: `baHuLiTr00_thm6_a_implies_b_defA` (`[BaHuLiTr00, Th. 6 (a) => (b)]`).
  - Lines 177–204 & 393–396: `lower_bound_tail_not_implies_iteratedLimit`,
    `concrete_banach_tail_lower_bound_no_inner_limit`.
  - Lines 290–333: `isMLURPoint`, `isWMLURPoint`, `alur_implies_mlur`, `walur_implies_wmlur`,
    `unnormalized_sum_can_leave_unit_ball`.
  - Lines 423–424: `supportFunctionals`.
  - Lines 907–912 & 1051–1054: `isNearlyRotundPoint`, `isCWALURPointDefA`, `isCWALURPoint`.
  - Lines 1171–1213: `isALURPoint`, `isWALURPoint`, `isWeakStarALURPoint` (Definition B),
    `isUnboundedNestedBalls` (Definition C), `isNormingSet` (Definition D(a)),
    `isAsymptoticallyNormed` (Definition D(b)).
-/

@[expose] public section

open Filter Metric Set Topology

namespace Papers.arxiv_2502_11637

section Definitions

/-- **Definition A** (`arXiv:2502.11637v2`, lines 113–116): for a real double sequence
`γ : ℕ → ℕ → ℝ` and `l : ℝ`, `iteratedLimit γ l` holds if for every `m : ℕ` there exists
`μ m := lim_n γ m n` in `ℝ` and `lim_m μ m = l`. -/
def iteratedLimit (γ : ℕ → ℕ → ℝ) (l : ℝ) : Prop :=
  Filter.IsLimLim γ l

/-- Characterization of `iteratedLimit` via `Filter.IsLimLim`. -/
theorem iteratedLimit_iff {γ : ℕ → ℕ → ℝ} {l : ℝ} :
    iteratedLimit γ l ↔
      ∃ μ : ℕ → ℝ, (∀ m : ℕ, Tendsto (γ m) atTop (𝓝 (μ m))) ∧ Tendsto μ atTop (𝓝 l) :=
  Filter.isLimLim_iff

/-- Every row-convergent iterated limit (`iteratedLimit`) satisfies the bounded iterated inferior
limit condition `Filter.IsLimLiminf`. -/
theorem iteratedLimit_implies_isLimLiminf {γ : ℕ → ℕ → ℝ} {l : ℝ} (h : iteratedLimit γ l) :
    Filter.IsLimLiminf γ l :=
  h.isLimLiminf

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Rotund point of the closed unit ball $B_X$ (`[BaHuLiTr00, Def. 2(a)]`, lines 131–133):
`x ∈ S_X` is a rotund point of `B_X` if `‖y‖ = ‖(x + y) / 2‖ = 1` implies `x = y`. -/
def isSphereRotundPoint (x : X) : Prop :=
  NormedSpace.IsSphereRotundPoint x

/-- Almost LUR (ALUR) point of $B_X$ under **Definition A** (`[BaHuLiTr00, Def. 2(c)]`,
lines 96–100): for any sequences `{x_n} ⊆ B_X` and `{x_m^*} ⊆ B_{X^*}`,
`lim_m lim_n x_m^*((x_n + x) / 2) = 1` implies `lim_n ‖x_n - x‖ = 0`. -/
def isALURPointDefA (x : X) : Prop :=
  ‖x‖ = 1 ∧ ∀ (u : ℕ → X) (f : ℕ → StrongDual ℝ X),
    (∀ n, ‖u n‖ ≤ 1) → (∀ m, ‖f m‖ ≤ 1) →
    iteratedLimit (fun m n ↦ f m ((1 / 2 : ℝ) • (u n + x))) 1 →
    Tendsto u atTop (𝓝 x)

/-- Weakly almost LUR (WALUR) point of $B_X$ under **Definition A** (`[BaHuLiTr00, Def. 2(c)]`,
lines 96–101): for any sequences `{x_n} ⊆ B_X` and `{x_m^*} ⊆ B_{X^*}`,
`lim_m lim_n x_m^*((x_n + x) / 2) = 1` implies weak convergence `x_n →^w x`. -/
def isWALURPointDefA (x : X) : Prop :=
  ‖x‖ = 1 ∧ ∀ (u : ℕ → X) (f : ℕ → StrongDual ℝ X),
    (∀ n, ‖u n‖ ≤ 1) → (∀ m, ‖f m‖ ≤ 1) →
    iteratedLimit (fun m n ↦ f m ((1 / 2 : ℝ) • (u n + x))) 1 →
    Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x))

/-- Weak-* almost LUR ($w^*$-ALUR) point of $B_{X^*}$ under **Definition A**
(`[BaHuLiTr00, Def. 5]`, lines 101–106): for any sequences `{x_n^*} ⊆ B_{X^*}` and `{x_m} ⊆ B_X`,
`lim_m lim_n ((x_n^* + x^*) / 2)(x_m) = 1` implies `w*-lim x_n^* = x^*`. -/
def isWeakStarALURPointDefA (x' : StrongDual ℝ X) : Prop :=
  ‖x'‖ = 1 ∧ ∀ (u' : ℕ → StrongDual ℝ X) (v : ℕ → X),
    (∀ n, ‖u' n‖ ≤ 1) → (∀ m, ‖v m‖ ≤ 1) →
    iteratedLimit (fun m n ↦ ((1 / 2 : ℝ) • (u' n + x')) (v m)) 1 →
    Tendsto (fun n ↦ StrongDual.toWeakDual (u' n)) atTop (𝓝 (StrongDual.toWeakDual x'))

/-- **Definition B(i) (ALUR)** (`arXiv:2502.11637v2`, lines 1178–1186): `x ∈ S_X` is an ALUR
point of `B_X` if for any `{x_n} ⊆ B_X` and `{x_m^*} ⊆ B_{X^*}`,
`lim_m liminf_n x_m^*((x_n + x) / 2) = 1` implies `lim_n ‖x_n - x‖ = 0`. -/
def isALURPoint (x : X) : Prop :=
  NormedSpace.IsAlmostLURPoint x

/-- **Definition B(i) (WALUR)** (`arXiv:2502.11637v2`, lines 1178–1186): `x ∈ S_X` is a WALUR
point of `B_X` if for any `{x_n} ⊆ B_X` and `{x_m^*} ⊆ B_{X^*}`,
`lim_m liminf_n x_m^*((x_n + x) / 2) = 1` implies weak convergence `x_n →^w x`. -/
def isWALURPoint (x : X) : Prop :=
  NormedSpace.IsWeaklyAlmostLURPoint x

/-- **Definition B(ii) ($w^*$-ALUR)** (`arXiv:2502.11637v2`, lines 1188–1194): `x^* ∈ S_{X^*}`
is a $w^*$-ALUR point of `B_{X^*}` if for any `{x_n^*} ⊆ B_{X^*}` and `{x_m} ⊆ B_X`,
`lim_m liminf_n ((x_n^* + x^*) / 2)(x_m) = 1` implies `w*-lim x_n^* = x^*`. -/
def isWeakStarALURPoint (x' : StrongDual ℝ X) : Prop :=
  NormedSpace.IsWeakStarAlmostLURPoint x'

/-- Midpoint LUR (MLUR) point of $B_X$ (`[BaHuLiTr00, Def. 2(d)]`, lines 292–295):
`x ∈ S_X` is MLUR if `lim_n ‖x ± x_n‖ = 1` implies `lim_n ‖x_n‖ = 0`. -/
def isMLURPoint (x : X) : Prop :=
  NormedSpace.IsMidpointLURPoint x

/-- Weakly midpoint LUR (WMLUR) point of $B_X$ (`[BaHuLiTr00, Def. 2(d)]`, lines 292–295):
`x ∈ S_X` is WMLUR if `lim_n ‖x ± x_n‖ = 1` implies `w-lim_n x_n = 0`. -/
def isWMLURPoint (x : X) : Prop :=
  NormedSpace.IsWeaklyMidpointLURPoint x

/-- Nearly rotund point of $B_{X^{**}}$ (`[ZhZhLi17, Def. 1.1(1')]`, lines 1051–1054):
`x ∈ S_X` is nearly rotund in `B_{X^{**}}` if every `x^{**} ∈ S_{X^{**}}` with
`‖(x + x^{**}) / 2‖ = 1` lies in the canonical image of `X`. -/
def isNearlyRotundPoint (x : X) : Prop :=
  NormedSpace.IsNearlyRotundPoint x

/-- CWALUR point of $B_X$ under **Definition A** (`[ZhZhLi17, Def. 1.1(2')]`, lines 907–912):
for any `{x_n} ⊆ B_X` and `{x_m^*} ⊆ B_{X^*}`, `lim_m lim_n x_m^*((x + x_n) / 2) = 1` implies
`{x_n}` has weakly compact closure in `X`. -/
def isCWALURPointDefA (x : X) : Prop :=
  ‖x‖ = 1 ∧ ∀ (u : ℕ → X) (f : ℕ → StrongDual ℝ X),
    (∀ n, ‖u n‖ ≤ 1) → (∀ m, ‖f m‖ ≤ 1) →
    iteratedLimit (fun m n ↦ f m ((1 / 2 : ℝ) • (x + u n))) 1 →
    IsCompact (closure (toWeakSpace ℝ X '' Set.range u))

/-- CWALUR point of $B_X$ under **Definition B** (`arXiv:2502.11637v2`, lines 1171–1173):
for any `{x_n} ⊆ B_X` and `{x_m^*} ⊆ B_{X^*}`, `lim_m liminf_n x_m^*((u_n + x) / 2) = 1` implies
`{u_n}` has weakly compact closure in `X`. -/
def isCWALURPoint (x : X) : Prop :=
  NormedSpace.IsWeaklyCompactAlmostLURPoint x

/-- **Definition C** (`arXiv:2502.11637v2`, lines 1201–1204): an unbounded nested sequence of
balls in `X` is an increasing sequence `{B(c_n, r_n)}` of open balls with `0 < r_n ↑ ∞`. -/
def isUnboundedNestedBalls (c : ℕ → X) (r : ℕ → ℝ) : Prop :=
  NormedSpace.IsUnboundedNestedBalls c r

/-- **Definition D(a)** (`arXiv:2502.11637v2`, lines 1205–1207): a subset `Φ ⊆ B_{X^*}` is a
norming set for `X` if `‖x‖ = sup_{x^* ∈ Φ} x^*(x)` for all `x ∈ X`. -/
def isNormingSet (Φ : Set (StrongDual ℝ X)) : Prop :=
  NormedSpace.IsNormingSet Φ

/-- **Definition D(b)** (`arXiv:2502.11637v2`, lines 1209–1212): a sequence `{u_n}` is
asymptotically normed by `Φ ⊆ X^*` if for every `ε > 0`, there exist `x^* ∈ Φ` and `N ∈ ℕ` such
that `x^*(u_n) > 1 - ε` for all `n ≥ N`. -/
def isAsymptoticallyNormed (u : ℕ → X) (Φ : Set (StrongDual ℝ X)) : Prop :=
  NormedSpace.IsAsymptoticallyNormed u Φ

/-- Support functional set $D(x) = \{x^* \in S_{X^*} : x^*(x) = 1\}$ (`[BaHuLi04, Def. 1.13(a)]`,
lines 423–424). -/
def supportFunctionals (x : X) : Set (StrongDual ℝ X) :=
  {f : StrongDual ℝ X | ‖f‖ = 1 ∧ f x = 1}

/-- Any ALUR point under Definition B (`lim_m liminf_n`) is also an ALUR point under Definition A
(`lim_m lim_n`). -/
theorem isALURPoint_implies_defA {x : X} (hx : isALURPoint x) : isALURPointDefA x := by
  obtain ⟨hx1, hx2⟩ := NormedSpace.isAlmostLURPoint_iff.1 hx
  exact ⟨hx1, fun u f hu hf hlim ↦ hx2 u f hu hf hlim.isLimLiminf⟩

/-- Any WALUR point under Definition B (`lim_m liminf_n`) is also a WALUR point under Definition A
(`lim_m lim_n`). -/
theorem isWALURPoint_implies_defA {x : X} (hx : isWALURPoint x) : isWALURPointDefA x := by
  obtain ⟨hx1, hx2⟩ := NormedSpace.isWeaklyAlmostLURPoint_iff.1 hx
  exact ⟨hx1, fun u f hu hf hlim ↦ hx2 u f hu hf hlim.isLimLiminf⟩

/-- Any $w^*$-ALUR point under Definition B (`lim_m liminf_n`) is also a $w^*$-ALUR point under
Definition A (`lim_m lim_n`). -/
theorem isWeakStarALURPoint_implies_defA {x' : StrongDual ℝ X} (hx' : isWeakStarALURPoint x') :
    isWeakStarALURPointDefA x' := by
  obtain ⟨hx1, hx2⟩ := NormedSpace.isWeakStarAlmostLURPoint_iff.1 hx'
  exact ⟨hx1, fun u' v hu' hv hlim ↦ hx2 u' v hu' hv hlim.isLimLiminf⟩

/-- Any CWALUR point under Definition B (`lim_m liminf_n`) is also a CWALUR point under Definition A
(`lim_m lim_n`). -/
theorem isCWALURPoint_implies_defA {x : X} (hx : isCWALURPoint x) : isCWALURPointDefA x := by
  obtain ⟨hx1, hx2⟩ := NormedSpace.isWeaklyCompactAlmostLURPoint_iff.1 hx
  exact ⟨hx1, fun u f hu hf hlim ↦ hx2 u f hu hf (by simpa [add_comm] using hlim.isLimLiminf)⟩

end Definitions

section LiteratureCritique

open scoped ENNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Validity of `[BaHuLiTr00, Theorem 6, (a) => (b)]` under Definition A** (`arXiv:2502.11637v2`,
lines 138–173): if `x^* ∈ S_{X^*}` is a sphere-rotund point of `B_{X^*}`, then `x^*` is a
$w^*$-ALUR point of `B_{X^*}` even under the stronger row-convergent Definition A. -/
theorem baHuLiTr00_thm6_a_implies_b_defA {x' : StrongDual ℝ X} (hx' : ‖x'‖ = 1)
    (hrot : isSphereRotundPoint x') : isWeakStarALURPointDefA x' :=
  isWeakStarALURPoint_implies_defA
    (((NormedSpace.tfae_isSphereRotundPoint_strongDual x' hx').out 1 2).mp hrot)

/-- **Proof-gap analysis for `[BaHuLiTr00, Th. 6 (b) => (c)]` and `[BaHuLi04, Prop. 2.5]`**
(`arXiv:2502.11637v2`, lines 200–203 & 393–396): knowing only `1 + c / r_m ≤ γ m n ≤ 1` for all
`n ≥ m` with `r_m → +∞` implies the bounded iterated inferior limit `Filter.IsLimLiminf γ 1`,
yet does **not** imply `iteratedLimit γ 1` because no inner row limit `lim_n γ m n` need exist. -/
theorem lower_bound_tail_not_implies_iteratedLimit :
    ∃ (γ : ℕ → ℕ → ℝ) (c : ℝ) (r : ℕ → ℝ),
      (∀ m : ℕ, 0 < r m) ∧ Tendsto r atTop atTop ∧
      (∀ m n : ℕ, m ≤ n → 1 + c / r m ≤ γ m n) ∧
      (∀ m n : ℕ, γ m n ≤ 1) ∧
      Filter.IsLimLiminf γ 1 ∧
      ¬ iteratedLimit γ 1 := by
  let γ : ℕ → ℕ → ℝ := fun m n ↦ if Even n then 1 else 1 - 1 / ((m : ℝ) + 1)
  let c : ℝ := -1
  let r : ℕ → ℝ := fun m ↦ (m : ℝ) + 1
  have hr_pos (m : ℕ) : 0 < r m := by positivity
  have hr_top : Tendsto r atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have hlow (m n : ℕ) (_ : m ≤ n) : 1 + c / r m ≤ γ m n := by
    dsimp only [γ, c, r]
    split_ifs
    · have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hdiv : 0 < 1 / ((m : ℝ) + 1) := one_div_pos.2 this
      linarith [show (-1 : ℝ) / ((m : ℝ) + 1) = -(1 / ((m : ℝ) + 1)) by ring]
    · ring_nf; exact le_rfl
  have hupp (m n : ℕ) : γ m n ≤ 1 := by
    dsimp only [γ]
    split_ifs
    · exact le_rfl
    · have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      linarith [one_div_pos.2 this]
  have hliminf : Filter.IsLimLiminf γ 1 := by
    refine Filter.isLimLiminf_of_eventually_ge_le
      (a := fun m ↦ 1 - 1 / ((m : ℝ) + 1)) (b := fun _ ↦ 1) ?_ tendsto_const_nhds
      (fun m ↦ eventually_atTop.2 ⟨m, fun n hn ↦ ?_⟩) (fun m ↦ Eventually.of_forall (hupp m))
    · simpa only [sub_zero, one_div] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · simpa [c, r, neg_div, ← sub_eq_add_neg] using hlow m n hn
  have hnot_lim : ¬ iteratedLimit γ 1 := by
    rw [iteratedLimit_iff]
    rintro ⟨μ, hrow, _⟩
    have h0 := hrow 0
    have heven_tend : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
      tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun b ↦ ⟨b, by omega⟩
    have hodd_tend : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
      tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun b ↦ ⟨b, by omega⟩
    have heven : Tendsto (fun k ↦ γ 0 (2 * k)) atTop (𝓝 (μ 0)) := h0.comp heven_tend
    have hodd : Tendsto (fun k ↦ γ 0 (2 * k + 1)) atTop (𝓝 (μ 0)) := h0.comp hodd_tend
    have heven_val : (fun k ↦ γ 0 (2 * k)) = fun _ ↦ (1 : ℝ) := by
      ext k; simp [γ]
    have hodd_val : (fun k ↦ γ 0 (2 * k + 1)) = fun _ ↦ (0 : ℝ) := by
      ext k
      have hnot : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.2 (odd_two_mul_add_one k)
      simp [γ, hnot]
    rw [heven_val] at heven
    rw [hodd_val] at hodd
    have hμ1 : (1 : ℝ) = μ 0 := tendsto_const_nhds_iff.1 heven
    have hμ0 : (0 : ℝ) = μ 0 := tendsto_const_nhds_iff.1 hodd
    linarith
  exact ⟨γ, c, r, hr_pos, hr_top, hlow, hupp, hliminf, hnot_lim⟩

/-- **Concrete Banach space realization of the inner-limit gap**: on `X = WithLp 1 (ℝ × ℝ)` with
unit functional `x^* = pr₁ + pr₂ ∈ S_{X^*}`, the unit-sphere functional sequence
`y_n^* = pr₁ + (-1)^n pr₂ ∈ S_{X^*}` and unit vectors `v_m = (m / (m + 1), 1 / (m + 1)) ∈ S_X`
satisfy `1 - 1 / (m + 1) ≤ ((x^* + y_n^*) / 2)(v_m) ≤ 1` for all `m, n`, so `Filter.IsLimLiminf`
holds with limit `1`, yet `iteratedLimit` fails because `lim_n ((x^* + y_n^*) / 2)(v_m)` does not
exist for any `m : ℕ`. -/
theorem concrete_banach_tail_lower_bound_no_inner_limit :
    ∃ (x' : StrongDual ℝ (WithLp 1 (ℝ × ℝ)))
      (y' : ℕ → StrongDual ℝ (WithLp 1 (ℝ × ℝ)))
      (v : ℕ → WithLp 1 (ℝ × ℝ)),
      ‖x'‖ = 1 ∧ (∀ n : ℕ, ‖y' n‖ = 1) ∧ (∀ m : ℕ, ‖v m‖ ≤ 1) ∧
      (∀ m n : ℕ, m ≤ n → 1 - 1 / ((m : ℝ) + 1) ≤ ((1 / 2 : ℝ) • (x' + y' n)) (v m)) ∧
      Filter.IsLimLiminf (fun m n ↦ ((1 / 2 : ℝ) • (x' + y' n)) (v m)) 1 ∧
      ¬ iteratedLimit (fun m n ↦ ((1 / 2 : ℝ) • (x' + y' n)) (v m)) 1 := by
  let f₁ : StrongDual ℝ (WithLp 1 (ℝ × ℝ)) := WithLp.fstL (1 : ℝ≥0∞) ℝ ℝ ℝ
  let f₂ : StrongDual ℝ (WithLp 1 (ℝ × ℝ)) := WithLp.sndL (1 : ℝ≥0∞) ℝ ℝ ℝ
  let x' : StrongDual ℝ (WithLp 1 (ℝ × ℝ)) := f₁ + f₂
  let y' : ℕ → StrongDual ℝ (WithLp 1 (ℝ × ℝ)) := fun n ↦ f₁ + ((-1 : ℝ) ^ n) • f₂
  let v : ℕ → WithLp 1 (ℝ × ℝ) := fun m ↦
    WithLp.toLp 1 ((m : ℝ) / ((m : ℝ) + 1), 1 / ((m : ℝ) + 1))
  have hnorm_lin (a b : ℝ) : ‖a • f₁ + b • f₂‖ = max |a| |b| := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
      have hval : (a • f₁ + b • f₂) z = a * z.fst + b * z.snd := by
        simp [f₁, f₂, smul_apply, add_apply]
      have hz1 : ‖z‖ = |z.fst| + |z.snd| := by
        simpa [Real.norm_eq_abs] using WithLp.prod_norm_eq_of_L1 z
      calc ‖(a • f₁ + b • f₂) z‖ = |a * z.fst + b * z.snd| := by rw [hval, Real.norm_eq_abs]
        _ ≤ |a| * |z.fst| + |b| * |z.snd| :=
            (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ max |a| |b| * |z.fst| + max |a| |b| * |z.snd| := by
            gcongr
            · exact le_max_left _ _
            · exact le_max_right _ _
        _ = max |a| |b| * ‖z‖ := by rw [hz1, mul_add]
    · refine max_le ?_ ?_
      · simpa [f₁, f₂, smul_apply, add_apply, Real.norm_eq_abs] using
          (a • f₁ + b • f₂).unit_le_opNorm (WithLp.toLp 1 (1, 0))
            (by rw [WithLp.prod_norm_eq_of_L1]; norm_num)
      · simpa [f₁, f₂, smul_apply, add_apply, Real.norm_eq_abs] using
          (a • f₁ + b • f₂).unit_le_opNorm (WithLp.toLp 1 (0, 1))
            (by rw [WithLp.prod_norm_eq_of_L1]; norm_num)
  have hx' : ‖x'‖ = 1 := by
    have heq : x' = (1 : ℝ) • f₁ + (1 : ℝ) • f₂ := by simp [x']
    rw [heq, hnorm_lin]; norm_num
  have hy' (n : ℕ) : ‖y' n‖ = 1 := by
    have heq : y' n = (1 : ℝ) • f₁ + ((-1 : ℝ) ^ n) • f₂ := by simp [y']
    rw [heq, hnorm_lin, abs_one, abs_pow, abs_neg, abs_one, one_pow, max_self]
  have hv (m : ℕ) : ‖v m‖ ≤ 1 := by
    rw [WithLp.prod_norm_eq_of_L1]
    simp only [v, WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs]
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have hsum : (m : ℝ) / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) = 1 := by
      field_simp [hm_pos.ne']
    linarith
  have heval (m n : ℕ) :
      ((1 / 2 : ℝ) • (x' + y' n)) (v m) =
        (m : ℝ) / ((m : ℝ) + 1) + ((1 + (-1 : ℝ) ^ n) / 2) * (1 / ((m : ℝ) + 1)) := by
    simp only [x', y', v, f₁, f₂, smul_apply, add_apply, WithLp.fstL_apply, WithLp.sndL_apply,
      WithLp.toLp_fst, WithLp.toLp_snd, smul_eq_mul]
    ring
  have hlow (m n : ℕ) (_ : m ≤ n) :
      1 - 1 / ((m : ℝ) + 1) ≤ ((1 / 2 : ℝ) • (x' + y' n)) (v m) := by
    rw [heval]
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h1 : 1 - 1 / ((m : ℝ) + 1) = (m : ℝ) / ((m : ℝ) + 1) := by
      field_simp [hm_pos.ne']; ring
    have hpow : 0 ≤ (1 + (-1 : ℝ) ^ n) / 2 := by
      rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] <;> norm_num
    have hterm : 0 ≤ ((1 + (-1 : ℝ) ^ n) / 2) * (1 / ((m : ℝ) + 1)) := by positivity
    linarith
  have hupp (m n : ℕ) : ((1 / 2 : ℝ) • (x' + y' n)) (v m) ≤ 1 := by
    calc ((1 / 2 : ℝ) • (x' + y' n)) (v m)
        ≤ ‖((1 / 2 : ℝ) • (x' + y' n)) (v m)‖ := le_abs_self _
      _ ≤ ‖(1 / 2 : ℝ) • (x' + y' n)‖ * ‖v m‖ := ((1 / 2 : ℝ) • (x' + y' n)).le_opNorm _
      _ ≤ ((1 / 2 : ℝ) * (‖x'‖ + ‖y' n‖)) * 1 := by
          gcongr
          · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
          · exact hv m
      _ = 1 := by rw [hx', hy' n]; norm_num
  have hliminf : Filter.IsLimLiminf (fun m n ↦ ((1 / 2 : ℝ) • (x' + y' n)) (v m)) 1 := by
    refine Filter.isLimLiminf_of_eventually_ge_le
      (a := fun m ↦ 1 - 1 / ((m : ℝ) + 1)) (b := fun _ ↦ 1) ?_ tendsto_const_nhds
      (fun m ↦ eventually_atTop.2 ⟨m, fun n hn ↦ hlow m n hn⟩)
      (fun m ↦ Eventually.of_forall (hupp m))
    simpa only [sub_zero, one_div] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hnot_lim : ¬ iteratedLimit (fun m n ↦ ((1 / 2 : ℝ) • (x' + y' n)) (v m)) 1 := by
    rw [iteratedLimit_iff]
    rintro ⟨μ, hrow, _⟩
    have h0 := hrow 0
    have heven_tend : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
      tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun b ↦ ⟨b, by omega⟩
    have hodd_tend : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
      tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun b ↦ ⟨b, by omega⟩
    have heven : Tendsto (fun k ↦ ((1 / 2 : ℝ) • (x' + y' (2 * k))) (v 0)) atTop (𝓝 (μ 0)) :=
      h0.comp heven_tend
    have hodd :
        Tendsto (fun k ↦ ((1 / 2 : ℝ) • (x' + y' (2 * k + 1))) (v 0)) atTop (𝓝 (μ 0)) :=
      h0.comp hodd_tend
    have heven_val :
        (fun k ↦ ((1 / 2 : ℝ) • (x' + y' (2 * k))) (v 0)) = fun _ ↦ (1 : ℝ) := by
      ext k; rw [heval]; norm_num
    have hodd_val :
        (fun k ↦ ((1 / 2 : ℝ) • (x' + y' (2 * k + 1))) (v 0)) = fun _ ↦ (0 : ℝ) := by
      ext k; rw [heval]; simp [pow_add]
    rw [heven_val] at heven
    rw [hodd_val] at hodd
    have hμ_one : (1 : ℝ) = μ 0 := tendsto_const_nhds_iff.1 heven
    have hμ_zero : (0 : ℝ) = μ 0 := tendsto_const_nhds_iff.1 hodd
    linarith
  exact ⟨x', y', v, hx', hy', hv, hlow, hliminf, hnot_lim⟩

/-- **Complete proof of `ALUR => MLUR`** (`arXiv:2502.11637v2`, lines 290–333): every ALUR point of
$B_X$ is an MLUR point of $B_X$ (rescaling $x + x_n$ by $\max(1, \|x + x_n\|)^{-1}$ so the
approximating sequence lies inside $B_X$). -/
theorem alur_implies_mlur {x : X} (hx : isALURPoint x) : isMLURPoint x :=
  hx.isMidpointLURPoint

/-- **Complete proof of `WALUR => WMLUR`** (`arXiv:2502.11637v2`, lines 290–333): every WALUR point
of $B_X$ is a WMLUR point of $B_X$. -/
theorem walur_implies_wmlur {x : X} (hx : isWALURPoint x) : isWMLURPoint x :=
  hx.isWeaklyMidpointLURPoint

/-- **Unit-ball exit phenomenon in `[BaHuLiTr00, p. 908]`** (`arXiv:2502.11637v2`, lines 324–333):
on `EuclideanSpace ℝ (Fin 2)` with `x = (1, 0) ∈ S_X`, the orthogonal sequence
`u_n = (0, 1 / (n + 1))` satisfies `‖x ± u_n‖ → 1`, yet `‖x + u_n‖ > 1` for every `n`, showing
why `x_n' := x_n + x` need not lie in `B_X` without normalization. -/
theorem unnormalized_sum_can_leave_unit_ball :
    ∃ (x : EuclideanSpace ℝ (Fin 2)) (u : ℕ → EuclideanSpace ℝ (Fin 2)),
      ‖x‖ = 1 ∧
      Tendsto (fun n ↦ ‖x + u n‖) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ ‖x - u n‖) atTop (𝓝 1) ∧
      ∀ n : ℕ, 1 < ‖x + u n‖ := by
  let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let u : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ !₂[0, 1 / ((n : ℝ) + 1)]
  have hx : ‖x‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [x]
  have hnorm_pm (s : ℝ) (hs : s ^ 2 = 1) (n : ℕ) :
      ‖x + s • u n‖ = Real.sqrt (1 + (1 / ((n : ℝ) + 1)) ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [x, u, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, mul_zero, add_zero, zero_add, Real.norm_eq_abs, sq_abs]
    congr 1
    calc (1 : ℝ) ^ 2 + (s * (1 / ((n : ℝ) + 1))) ^ 2
        = 1 + s ^ 2 * (1 / ((n : ℝ) + 1)) ^ 2 := by ring
      _ = 1 + (1 / ((n : ℝ) + 1)) ^ 2 := by rw [hs, one_mul]
  have hplus (n : ℕ) : ‖x + u n‖ = Real.sqrt (1 + (1 / ((n : ℝ) + 1)) ^ 2) := by
    simpa only [one_smul] using hnorm_pm 1 (by norm_num) n
  have hminus (n : ℕ) : ‖x - u n‖ = Real.sqrt (1 + (1 / ((n : ℝ) + 1)) ^ 2) := by
    simpa only [sub_eq_add_neg, neg_one_smul] using hnorm_pm (-1) (by norm_num) n
  have htend : Tendsto (fun n : ℕ ↦ Real.sqrt (1 + (1 / ((n : ℝ) + 1)) ^ 2)) atTop (𝓝 1) := by
    have hrad : Tendsto (fun n : ℕ ↦ 1 + (1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 (1 + 0 ^ 2)) :=
      tendsto_const_nhds.add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2)
    simpa only [zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_one] using hrad.sqrt
  refine ⟨x, u, hx, ?_, ?_, fun n ↦ ?_⟩
  · simp_rw [hplus]; exact htend
  · simp_rw [hminus]; exact htend
  · rw [hplus, Real.lt_sqrt (by positivity)]
    have hpos : (0 : ℝ) < (1 / ((n : ℝ) + 1)) ^ 2 := by positivity
    linarith

end LiteratureCritique

end Papers.arxiv_2502_11637
