module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Padraig Corcoran, Rhyd Lewis, "An Analysis
   of the Correctness and Computational Complexity of Path Planning in Payment Channel
   Networks", arXiv:2501.11419, https://arxiv.org/abs/2501.11419. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Digraph.Branching
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Order.WithBot
public import TauCeti.Combinatorics.Digraph.ArrowWalk
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Payment Channel Networks, Consistent Fee Maps, and Time-Dependent Networks

Core definitions and foundational theorems for `arXiv:2501.11419` (*An Analysis of the Correctness
and Computational Complexity of Path Planning in Payment Channel Networks*, Padraig Corcoran &
Rhyd Lewis):

- Lightning Network (LN) directed graphs with balances, base fees, and fee rates (§3,
  `main.tex:88-126`).
- Linear LN fee map `f_{br}(e, a) = f_b(e) + f_r(e) * a` (Eq. (1), `eq:f_br`) and barrier fee map
  `f_{br}^∞` (Eq. (5), `eq:f_br_infty`).
- Walk reversal between `G` and its transpose `G^T = G.reverse` (`Digraph.reverse` from
  `CslibFrontier` and `TauCeti.ArrowWalk` from `TauCeti`).
- **Theorem 1** (`thm:reverse_search`, `main.tex:159-164`): equivalence of lowest-fee paths in `G`
  from `s` to `t` and in `G^T` from `t` to `s`.
- **Definition 1** (`eq:consist`, `main.tex:197-202`): consistent fee maps, plus the Kaufman–Smith
  derivative characterization (`main.tex:209`).
- **Theorem 2** (`thm:fbr_consistent`, `main.tex:205-210`): `f_{br}` is consistent.
- **Lemma 3** (`thm:fbr_consistent_infty`, `main.tex:220-225`): `f_{br}^∞` is consistent.
- **Lemma 4** (`thm:tdtn_ln_equ`, `main.tex:230-235`): equivalence between LN lowest-fee path
  planning with `f_{br}^∞` and time-dependent network (TDN) minimum-time path planning on `G^T`.
- Concrete verification of the paper's worked examples (`fig:ln_eg_1` at `main.tex:98` and
  `fig:dijkstra_eg` at `main.tex:155`).
-/

public section

namespace Papers.arxiv_2501_11419

open TauCeti

/-! ## Walk reversal on `Digraph` and `Digraph.reverse` -/

section WalkReverse

variable {V : Type*}

/-- Reverse an edge `u ⟶ v` in `G.AdjHom` to an edge `v ⟶ u` in `G.reverse.AdjHom`. -/
@[expose] def adjHomReverse {G : Digraph V} {u v : V} (e : G.AdjHom u v) :
    G.reverse.AdjHom v u :=
  ⟨G.reverse_adj.mpr e.down⟩

/-- Reverse an `ArrowWalk` from `s` to `t` in `G` to an `ArrowWalk` from `t` to `s` in
`G.reverse`. -/
def walkReverse {G : Digraph V} {s : V} :
    ∀ {t : V}, ArrowWalk G.AdjHom s t → ArrowWalk G.reverse.AdjHom t s
  | _, @Quiver.Path.nil _ .(_) .(s) => ArrowWalk.nil s
  | _, @Quiver.Path.cons _ .(_) .(s) _ v p e =>
    ((ArrowWalk.nil v).cons (adjHomReverse e)).comp (walkReverse p)

@[simp]
theorem walkReverse_nil (G : Digraph V) (s : V) :
    walkReverse (ArrowWalk.nil s : ArrowWalk G.AdjHom s s) = ArrowWalk.nil s := by
  rfl

@[simp]
theorem walkReverse_cons {G : Digraph V} {s u v : V} (p : ArrowWalk G.AdjHom s u)
    (e : G.AdjHom u v) :
    walkReverse (p.cons e) = ((ArrowWalk.nil v).cons (adjHomReverse e)).comp (walkReverse p) := by
  rfl

/-- `walkReverse` reverses composition order. -/
theorem walkReverse_comp {G : Digraph V} {s u t : V} (p : ArrowWalk G.AdjHom s u)
    (q : ArrowWalk G.AdjHom u t) :
    walkReverse (p.comp q) = (walkReverse q).comp (walkReverse p) := by
  induction q with
  | nil =>
    change walkReverse (@Quiver.Path.comp V ⟨G.AdjHom⟩ _ _ _ p (@Quiver.Path.nil V ⟨G.AdjHom⟩ u)) =
      @Quiver.Path.comp V ⟨G.reverse.AdjHom⟩ _ _ _ (walkReverse (ArrowWalk.nil u)) (walkReverse p)
    rw [@Quiver.Path.comp_nil V ⟨G.AdjHom⟩, walkReverse_nil]
    exact (@Quiver.Path.nil_comp V ⟨G.reverse.AdjHom⟩ _ _ (walkReverse p)).symm
  | cons q e ih =>
    change walkReverse
        (@Quiver.Path.comp V ⟨G.AdjHom⟩ _ _ _ p (@Quiver.Path.cons V ⟨G.AdjHom⟩ _ _ _ q e)) =
      @Quiver.Path.comp V ⟨G.reverse.AdjHom⟩ _ _ _
        (walkReverse (ArrowWalk.cons q e)) (walkReverse p)
    rw [@Quiver.Path.comp_cons V ⟨G.AdjHom⟩]
    change walkReverse ((p.comp q).cons e) = _
    rw [walkReverse_cons, walkReverse_cons, ih]
    exact (@Quiver.Path.comp_assoc V ⟨G.reverse.AdjHom⟩ _ _ _ _ _ _ _).symm

/-- Reversing a walk reverses its vertex list. -/
theorem vertices_walkReverse {G : Digraph V} {s t : V} (p : ArrowWalk G.AdjHom s t) :
    (walkReverse p).vertices = p.vertices.reverse := by
  induction p with
  | nil => simp [walkReverse_nil]
  | cons p e ih =>
    change (walkReverse (ArrowWalk.cons p e)).vertices = (ArrowWalk.cons p e).vertices.reverse
    rw [walkReverse_cons, ArrowWalk.vertices_nil_cons_comp, ih, ArrowWalk.vertices_cons]
    simp

/-- Reversing a walk preserves its length. -/
theorem length_walkReverse {G : Digraph V} {s t : V} (p : ArrowWalk G.AdjHom s t) :
    (walkReverse p).length = p.length := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    change ArrowWalk.length (walkReverse (ArrowWalk.cons p e)) =
      ArrowWalk.length (ArrowWalk.cons p e)
    rw [walkReverse_cons]
    have hcomp := @Quiver.Path.length_comp V ⟨G.reverse.AdjHom⟩ _ _
      ((ArrowWalk.nil _).cons (adjHomReverse e)) _ (walkReverse p)
    exact hcomp.trans (by
      change 1 + ArrowWalk.length (walkReverse p) = ArrowWalk.length p + 1
      omega)

/-- Reversing a walk preserves simplicity (`ArrowWalk.IsPath`). -/
theorem isPath_walkReverse_iff {G : Digraph V} {s t : V} (p : ArrowWalk G.AdjHom s t) :
    (walkReverse p).IsPath ↔ p.IsPath := by
  rw [ArrowWalk.isPath_def, ArrowWalk.isPath_def, vertices_walkReverse, List.nodup_reverse]

/-- Transport an `ArrowWalk` along an equality of digraphs. -/
def walkCast {G H : Digraph V} (h : G = H) {s t : V}
    (p : ArrowWalk G.AdjHom s t) : ArrowWalk H.AdjHom s t :=
  h ▸ p

@[simp]
theorem vertices_walkCast {G H : Digraph V} (h : G = H) {s t : V}
    (p : ArrowWalk G.AdjHom s t) :
    (walkCast h p).vertices = p.vertices := by
  subst h; rfl

/-- Applying `walkReverse` twice recovers the original walk (up to `G.reverse.reverse = G`). -/
theorem walkReverse_walkReverse {G : Digraph V} {s t : V} (p : ArrowWalk G.AdjHom s t) :
    walkCast G.reverse_reverse (walkReverse (walkReverse p)) = p := by
  have : ∀ u v : V, Subsingleton (G.AdjHom u v) := fun _ _ => ⟨fun ⟨_⟩ ⟨_⟩ => rfl⟩
  apply ArrowWalk.vertices_injective
  rw [vertices_walkCast, vertices_walkReverse, vertices_walkReverse, List.reverse_reverse]

/-- Bijection between walks from `s` to `t` in `G` and walks from `t` to `s` in `G.reverse`. -/
def walkReverseEquiv (G : Digraph V) (s t : V) :
    ArrowWalk G.AdjHom s t ≃ ArrowWalk G.reverse.AdjHom t s where
  toFun := walkReverse
  invFun q := walkCast G.reverse_reverse (walkReverse q)
  left_inv := walkReverse_walkReverse
  right_inv q := by
    have : ∀ u v : V, Subsingleton (G.reverse.AdjHom u v) := fun _ _ => ⟨fun ⟨_⟩ ⟨_⟩ => rfl⟩
    apply ArrowWalk.vertices_injective
    rw [vertices_walkReverse, vertices_walkCast, vertices_walkReverse, List.reverse_reverse]

@[simp]
theorem walkReverseEquiv_apply (G : Digraph V) (s t : V) (p : ArrowWalk G.AdjHom s t) :
    walkReverseEquiv G s t p = walkReverse p := by
  rfl

end WalkReverse

/-! ## General fee maps, consistency, backward LN evaluation, and forward TDN evaluation -/

section GeneralWeights

variable {V W : Type*}

/-- Lift a finite fee map `f` and arc balance map `b` to an extended barrier fee map `f^∞`
returning `f u v a` when `a ≤ b u v` and `⊤` (`∞`) otherwise (generalizing Eq. (5),
`eq:f_br_infty`, `main.tex:213-218`). -/
def withBarrier [LE W] (b : V → V → W) (f : V → V → W → W)
    [∀ u v a, Decidable (a ≤ b u v)] (u v : V) (a : W) : WithTop W :=
  if a ≤ b u v then (f u v a : WithTop W) else ⊤

@[simp]
theorem withBarrier_of_le [LE W] {b : V → V → W} {f : V → V → W → W}
    [∀ u v a, Decidable (a ≤ b u v)] {u v : V} {a : W} (h : a ≤ b u v) :
    withBarrier b f u v a = (f u v a : WithTop W) := by
  exact ite_eq_left h

@[simp]
theorem withBarrier_of_not_le [LE W] {b : V → V → W} {f : V → V → W → W}
    [∀ u v a, Decidable (a ≤ b u v)] {u v : V} {a : W} (h : ¬ a ≤ b u v) :
    withBarrier b f u v a = ⊤ := by
  exact ite_eq_right h

/-- **Definition 1** (`eq:consist`, `main.tex:197-202`): a finite fee map `f` on `G` is
*consistent* if for every arc `(u, v)` of `G` and amounts `a ≤ a'`,
`a + f(u, v, a) ≤ a' + f(u, v, a')`. -/
def IsConsistentFee [LE W] [Add W] (G : Digraph V) (f : V → V → W → W) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → ∀ ⦃a a' : W⦄, a ≤ a' → a + f u v a ≤ a' + f u v a'

/-- Unfolded characterization of `IsConsistentFee`. -/
theorem isConsistentFee_iff [LE W] [Add W] {G : Digraph V} {f : V → V → W → W} :
    IsConsistentFee G f ↔
      ∀ ⦃u v : V⦄, G.Adj u v → ∀ ⦃a a' : W⦄, a ≤ a' → a + f u v a ≤ a' + f u v a' := by
  rfl

/-- Extended version of **Definition 1** (`eq:consist`, `main.tex:197-202`) for `WithTop W`-valued
fee maps (such as the barrier fee map `f_{br}^∞`). -/
def IsConsistentExtFee [LE W] [Add W] (G : Digraph V) (f : V → V → W → WithTop W) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → ∀ ⦃a a' : W⦄, a ≤ a' →
    (a : WithTop W) + f u v a ≤ (a' : WithTop W) + f u v a'

/-- Single-arc transition on `WithTop W` for an extended fee/travel-time map `f`: maps `⊤` to `⊤`
and finite `a` to `a + f u v a`. -/
def extArcStep [Add W] (f : V → V → W → WithTop W) (u v : V) : WithTop W → WithTop W
  | ⊤ => ⊤
  | (a : W) => (a : WithTop W) + f u v a

@[simp]
theorem extArcStep_top [Add W] (f : V → V → W → WithTop W) (u v : V) :
    extArcStep f u v ⊤ = ⊤ := by
  rfl

@[simp]
theorem extArcStep_coe [Add W] (f : V → V → W → WithTop W) (u v : V) (a : W) :
    extArcStep f u v (a : WithTop W) = (a : WithTop W) + f u v a := by
  rfl

/-- An extended fee map is consistent iff every arc transition `extArcStep f u v` is monotone on
`WithTop W`. -/
theorem isConsistentExtFee_iff_monotone [Preorder W] [Add W]
    {G : Digraph V} {f : V → V → W → WithTop W} :
    IsConsistentExtFee G f ↔ ∀ ⦃u v : V⦄, G.Adj u v → Monotone (extArcStep f u v) := by
  constructor
  · intro hcons u v huv x y hxy
    cases x with
    | top =>
      have hy : y = ⊤ := WithTop.top_le_iff.mp hxy
      subst hy; exact le_rfl
    | coe a =>
      cases y with
      | top => exact le_top
      | coe a' => exact hcons huv (WithTop.coe_le_coe.mp hxy)
  · intro hmono u v huv a a' haa'
    exact hmono huv (WithTop.coe_le_coe.mpr haa')

/-- General barrier consistency (generalizing **Lemma 3**, `thm:fbr_consistent_infty`):
if a finite fee map `f` is consistent, then its balance-barrier lift `withBarrier b f` is
consistent. -/
theorem withBarrier_isConsistent [LinearOrder W] [Add W] {G : Digraph V}
    {b : V → V → W} {f : V → V → W → W} [∀ u v a, Decidable (a ≤ b u v)]
    (hf : IsConsistentFee G f) :
    IsConsistentExtFee G (withBarrier b f) := by
  intro u v huv a a' haa'
  by_cases ha : a ≤ b u v
  · by_cases ha' : a' ≤ b u v
    · rw [withBarrier_of_le ha, withBarrier_of_le ha']
      exact WithTop.coe_le_coe.mpr (hf huv haa')
    · rw [withBarrier_of_le ha, withBarrier_of_not_le ha', WithTop.add_top]
      exact le_top
  · have ha' : ¬ a' ≤ b u v := fun h => ha (haa'.trans h)
    rw [withBarrier_of_not_le ha, withBarrier_of_not_le ha', WithTop.add_top, WithTop.add_top]

/-- Transpose of a fee map: swaps the endpoint arguments `(u, v)` to `(v, u)`. -/
def transposeFee {R : Type*} (f : V → V → W → R) (u v : V) (a : W) : R :=
  f v u a

/-- Transpose of a balance map: swaps the endpoint arguments `(u, v)` to `(v, u)`. -/
def transposeBalance (b : V → V → W) (u v : V) : W :=
  b v u

@[simp]
theorem transposeFee_apply {R : Type*} (f : V → V → W → R) (u v : V) (a : W) :
    transposeFee f u v a = f v u a := by
  rfl

@[simp]
theorem transposeBalance_apply (b : V → V → W) (u v : V) :
    transposeBalance b u v = b v u := by
  rfl

/-- Consistency is preserved under graph transposition. -/
theorem isConsistentExtFee_transpose [LE W] [Add W] {G : Digraph V}
    {f : V → V → W → WithTop W} (hf : IsConsistentExtFee G f) :
    IsConsistentExtFee G.reverse (transposeFee f) :=
  fun _ _ huv _ _ haa' => hf (G.reverse_adj.mp huv) haa'

/-- Backward LN amount required at `s` to deliver amount `a` to `t` along walk `p` in `G`
under fee map `f` (Section 3, Eq. (2), `main.tex:118-123`). -/
def lnRequiredAmount [Add W] {G : Digraph V} (f : V → V → W → W) {s : V} :
    ∀ {t : V}, ArrowWalk G.AdjHom s t → W → W
  | _, @Quiver.Path.nil _ .(_) .(s), a => a
  | _, @Quiver.Path.cons _ .(_) .(s) u v p _, a => lnRequiredAmount f p (a + f u v a)

@[simp]
theorem lnRequiredAmount_nil [Add W] {G : Digraph V} (f : V → V → W → W) (s : V) (a : W) :
    lnRequiredAmount f (ArrowWalk.nil s : ArrowWalk G.AdjHom s s) a = a := by
  rfl

@[simp]
theorem lnRequiredAmount_cons [Add W] {G : Digraph V} (f : V → V → W → W)
    {s u v : V} (p : ArrowWalk G.AdjHom s u) (e : G.AdjHom u v) (a : W) :
    lnRequiredAmount f (p.cons e) a = lnRequiredAmount f p (a + f u v a) := by
  rfl

/-- Backward amount along a composed walk `p.comp q` equals applying `q` then `p`. -/
theorem lnRequiredAmount_comp [Add W] {G : Digraph V} (f : V → V → W → W)
    {s u t : V} (p : ArrowWalk G.AdjHom s u) (q : ArrowWalk G.AdjHom u t) (a : W) :
    lnRequiredAmount f (p.comp q) a = lnRequiredAmount f p (lnRequiredAmount f q a) := by
  induction q generalizing a with
  | nil =>
    change lnRequiredAmount f
        (@Quiver.Path.comp V ⟨G.AdjHom⟩ _ _ _ p (@Quiver.Path.nil V ⟨G.AdjHom⟩ u)) a =
      lnRequiredAmount f p (lnRequiredAmount f (ArrowWalk.nil u) a)
    rw [@Quiver.Path.comp_nil V ⟨G.AdjHom⟩, lnRequiredAmount_nil]
  | cons q e ih =>
    change lnRequiredAmount f
        (@Quiver.Path.comp V ⟨G.AdjHom⟩ _ _ _ p (@Quiver.Path.cons V ⟨G.AdjHom⟩ _ _ _ q e)) a =
      lnRequiredAmount f p (lnRequiredAmount f (ArrowWalk.cons q e) a)
    rw [@Quiver.Path.comp_cons V ⟨G.AdjHom⟩]
    change lnRequiredAmount f ((p.comp q).cons e) a = _
    rw [lnRequiredAmount_cons, lnRequiredAmount_cons, ih]

/-- Feasibility of delivering amount `a` to `t` along walk `p` in `G` under fee map `f` and
arc balances `b`: every arc `(u, v)` along `p` has balance at least the amount arriving at `v`
(`main.tex:118`). -/
def lnWalkFeasible [LE W] [Add W] {G : Digraph V} (f : V → V → W → W) (b : V → V → W) {s : V} :
    ∀ {t : V}, ArrowWalk G.AdjHom s t → W → Prop
  | _, @Quiver.Path.nil _ .(_) .(s), _ => True
  | _, @Quiver.Path.cons _ .(_) .(s) u v p _, a =>
    a ≤ b u v ∧ lnWalkFeasible f b p (a + f u v a)

@[simp]
theorem lnWalkFeasible_nil [LE W] [Add W] {G : Digraph V} (f : V → V → W → W)
    (b : V → V → W) (s : V) (a : W) :
    lnWalkFeasible f b (ArrowWalk.nil s : ArrowWalk G.AdjHom s s) a ↔ True := by
  rfl

@[simp]
theorem lnWalkFeasible_cons [LE W] [Add W] {G : Digraph V} (f : V → V → W → W)
    (b : V → V → W) {s u v : V} (p : ArrowWalk G.AdjHom s u) (e : G.AdjHom u v) (a : W) :
    lnWalkFeasible f b (p.cons e) a ↔ a ≤ b u v ∧ lnWalkFeasible f b p (a + f u v a) := by
  rfl

/-- Composition law for LN walk feasibility. -/
theorem lnWalkFeasible_comp [LE W] [Add W] {G : Digraph V} (f : V → V → W → W) (b : V → V → W)
    {s u t : V} (p : ArrowWalk G.AdjHom s u) (q : ArrowWalk G.AdjHom u t) (a : W) :
    lnWalkFeasible f b (p.comp q) a ↔
      lnWalkFeasible f b q a ∧ lnWalkFeasible f b p (lnRequiredAmount f q a) := by
  induction q generalizing a with
  | nil =>
    change lnWalkFeasible f b
        (@Quiver.Path.comp V ⟨G.AdjHom⟩ _ _ _ p (@Quiver.Path.nil V ⟨G.AdjHom⟩ u)) a ↔
      lnWalkFeasible f b (ArrowWalk.nil u) a ∧
        lnWalkFeasible f b p (lnRequiredAmount f (ArrowWalk.nil u) a)
    rw [@Quiver.Path.comp_nil V ⟨G.AdjHom⟩, lnWalkFeasible_nil, lnRequiredAmount_nil, true_and]
  | cons q e ih =>
    change lnWalkFeasible f b
        (@Quiver.Path.comp V ⟨G.AdjHom⟩ _ _ _ p (@Quiver.Path.cons V ⟨G.AdjHom⟩ _ _ _ q e)) a ↔
      lnWalkFeasible f b (ArrowWalk.cons q e) a ∧
        lnWalkFeasible f b p (lnRequiredAmount f (ArrowWalk.cons q e) a)
    rw [@Quiver.Path.comp_cons V ⟨G.AdjHom⟩]
    change lnWalkFeasible f b ((p.comp q).cons e) a ↔ _
    rw [lnWalkFeasible_cons, lnWalkFeasible_cons, lnRequiredAmount_cons, ih, and_assoc]

/-- Extended backward amount along `p` under an extended fee map `f : V → V → W → WithTop W`. -/
def lnExtAmount [Add W] {G : Digraph V} (f : V → V → W → WithTop W) {s : V} :
    ∀ {t : V}, ArrowWalk G.AdjHom s t → WithTop W → WithTop W
  | _, @Quiver.Path.nil _ .(_) .(s), x => x
  | _, @Quiver.Path.cons _ .(_) .(s) u v p _, x => lnExtAmount f p (extArcStep f u v x)

@[simp]
theorem lnExtAmount_nil [Add W] {G : Digraph V} (f : V → V → W → WithTop W)
    (s : V) (x : WithTop W) :
    lnExtAmount f (ArrowWalk.nil s : ArrowWalk G.AdjHom s s) x = x := by
  rfl

@[simp]
theorem lnExtAmount_cons [Add W] {G : Digraph V} (f : V → V → W → WithTop W)
    {s u v : V} (p : ArrowWalk G.AdjHom s u) (e : G.AdjHom u v) (x : WithTop W) :
    lnExtAmount f (p.cons e) x = lnExtAmount f p (extArcStep f u v x) := by
  rfl

@[simp]
theorem lnExtAmount_top [Add W] {G : Digraph V} (f : V → V → W → WithTop W)
    {s t : V} (p : ArrowWalk G.AdjHom s t) :
    lnExtAmount f p ⊤ = ⊤ := by
  induction p with
  | nil => exact lnExtAmount_nil f s ⊤
  | cons p e ih =>
    change lnExtAmount f (ArrowWalk.cons p e) ⊤ = ⊤
    rw [lnExtAmount_cons, extArcStep_top, ih]

/-- Exact characterization of `lnExtAmount (withBarrier b f)`: finite iff feasible, in which case
it equals `lnRequiredAmount f p a`. -/
theorem lnExtAmount_withBarrier [LE W] [Add W] {G : Digraph V}
    (b : V → V → W) (f : V → V → W → W) [∀ u v a, Decidable (a ≤ b u v)]
    {s t : V} (p : ArrowWalk G.AdjHom s t) (a : W) :
    (lnWalkFeasible f b p a →
      lnExtAmount (withBarrier b f) p (a : WithTop W) =
        ((lnRequiredAmount f p a : W) : WithTop W)) ∧
    (¬ lnWalkFeasible f b p a →
      lnExtAmount (withBarrier b f) p (a : WithTop W) = ⊤) := by
  induction p generalizing a with
  | nil =>
    change (lnWalkFeasible f b (ArrowWalk.nil s) a → _) ∧ _
    simp
  | @cons u v p e ih =>
    change (lnWalkFeasible f b (ArrowWalk.cons p e) a →
        lnExtAmount (withBarrier b f) (ArrowWalk.cons p e) (a : WithTop W) =
          ((lnRequiredAmount f (ArrowWalk.cons p e) a : W) : WithTop W)) ∧
      (¬ lnWalkFeasible f b (ArrowWalk.cons p e) a →
        lnExtAmount (withBarrier b f) (ArrowWalk.cons p e) (a : WithTop W) = ⊤)
    by_cases ha : a ≤ b u v
    · simp only [lnWalkFeasible_cons, ha, true_and, lnExtAmount_cons, extArcStep_coe,
        withBarrier_of_le ha, lnRequiredAmount_cons]
      have hcoe : (a : WithTop W) + (f u v a : WithTop W) = ((a + f u v a : W) : WithTop W) :=
        rfl
      rw [hcoe]
      exact ih (a + f u v a)
    · simp [lnWalkFeasible_cons, ha]

/-- Forward arrival amount (or time) along a walk `q` in `G'` starting from initial amount (or
departure time) `a` under finite fee/travel-time map `f'`. -/
def forwardAmount [Add W] {G' : Digraph V} (f' : V → V → W → W) {t : V} :
    ∀ {s : V}, ArrowWalk G'.AdjHom t s → W → W
  | _, @Quiver.Path.nil _ .(_) .(t), a => a
  | _, @Quiver.Path.cons _ .(_) .(t) u v q _, a =>
    let x := forwardAmount f' q a
    x + f' u v x

@[simp]
theorem forwardAmount_nil [Add W] {G' : Digraph V} (f' : V → V → W → W) (t : V) (a : W) :
    forwardAmount f' (ArrowWalk.nil t : ArrowWalk G'.AdjHom t t) a = a := by
  rfl

@[simp]
theorem forwardAmount_cons [Add W] {G' : Digraph V} (f' : V → V → W → W)
    {t u v : V} (q : ArrowWalk G'.AdjHom t u) (e : G'.AdjHom u v) (a : W) :
    forwardAmount f' (q.cons e) a =
      forwardAmount f' q a + f' u v (forwardAmount f' q a) := by
  rfl

/-- Composition law for forward walk evaluation. -/
theorem forwardAmount_comp [Add W] {G' : Digraph V} (f' : V → V → W → W)
    {t u s : V} (q₁ : ArrowWalk G'.AdjHom t u) (q₂ : ArrowWalk G'.AdjHom u s) (a : W) :
    forwardAmount f' (q₁.comp q₂) a = forwardAmount f' q₂ (forwardAmount f' q₁ a) := by
  induction q₂ with
  | nil =>
    change forwardAmount f'
        (@Quiver.Path.comp V ⟨G'.AdjHom⟩ _ _ _ q₁ (@Quiver.Path.nil V ⟨G'.AdjHom⟩ u)) a =
      forwardAmount f' (ArrowWalk.nil u) (forwardAmount f' q₁ a)
    rw [@Quiver.Path.comp_nil V ⟨G'.AdjHom⟩, forwardAmount_nil]
  | cons q₂ e ih =>
    change forwardAmount f'
        (@Quiver.Path.comp V ⟨G'.AdjHom⟩ _ _ _ q₁ (@Quiver.Path.cons V ⟨G'.AdjHom⟩ _ _ _ q₂ e)) a =
      forwardAmount f' (ArrowWalk.cons q₂ e) (forwardAmount f' q₁ a)
    rw [@Quiver.Path.comp_cons V ⟨G'.AdjHom⟩]
    change forwardAmount f' ((q₁.comp q₂).cons e) a = _
    rw [forwardAmount_cons, forwardAmount_cons, ih]

/-- Forward feasibility of walk `q` in `G'` starting at `a` under fee map `f'` and balances `b'`. -/
def forwardFeasible [LE W] [Add W] {G' : Digraph V} (f' : V → V → W → W) (b' : V → V → W) {t : V} :
    ∀ {s : V}, ArrowWalk G'.AdjHom t s → W → Prop
  | _, @Quiver.Path.nil _ .(_) .(t), _ => True
  | _, @Quiver.Path.cons _ .(_) .(t) u v q _, a =>
    forwardFeasible f' b' q a ∧ forwardAmount f' q a ≤ b' u v

@[simp]
theorem forwardFeasible_nil [LE W] [Add W] {G' : Digraph V} (f' : V → V → W → W)
    (b' : V → V → W) (t : V) (a : W) :
    forwardFeasible f' b' (ArrowWalk.nil t : ArrowWalk G'.AdjHom t t) a ↔ True := by
  rfl

@[simp]
theorem forwardFeasible_cons [LE W] [Add W] {G' : Digraph V} (f' : V → V → W → W)
    (b' : V → V → W) {t u v : V} (q : ArrowWalk G'.AdjHom t u) (e : G'.AdjHom u v) (a : W) :
    forwardFeasible f' b' (q.cons e) a ↔
      forwardFeasible f' b' q a ∧ forwardAmount f' q a ≤ b' u v := by
  rfl

/-- Composition law for forward feasibility. -/
theorem forwardFeasible_comp [LE W] [Add W] {G' : Digraph V} (f' : V → V → W → W)
    (b' : V → V → W) {t u s : V} (q₁ : ArrowWalk G'.AdjHom t u)
    (q₂ : ArrowWalk G'.AdjHom u s) (a : W) :
    forwardFeasible f' b' (q₁.comp q₂) a ↔
      forwardFeasible f' b' q₁ a ∧ forwardFeasible f' b' q₂ (forwardAmount f' q₁ a) := by
  induction q₂ with
  | nil =>
    change forwardFeasible f' b'
        (@Quiver.Path.comp V ⟨G'.AdjHom⟩ _ _ _ q₁ (@Quiver.Path.nil V ⟨G'.AdjHom⟩ u)) a ↔
      forwardFeasible f' b' q₁ a ∧
        forwardFeasible f' b' (ArrowWalk.nil u) (forwardAmount f' q₁ a)
    rw [@Quiver.Path.comp_nil V ⟨G'.AdjHom⟩, forwardFeasible_nil, and_true]
  | cons q₂ e ih =>
    change forwardFeasible f' b'
        (@Quiver.Path.comp V ⟨G'.AdjHom⟩ _ _ _ q₁
          (@Quiver.Path.cons V ⟨G'.AdjHom⟩ _ _ _ q₂ e)) a ↔
      forwardFeasible f' b' q₁ a ∧
        forwardFeasible f' b' (ArrowWalk.cons q₂ e) (forwardAmount f' q₁ a)
    rw [@Quiver.Path.comp_cons V ⟨G'.AdjHom⟩]
    change forwardFeasible f' b' ((q₁.comp q₂).cons e) a ↔ _
    rw [forwardFeasible_cons, forwardFeasible_cons, forwardAmount_comp, ih, and_assoc]

/-- Forward arrival amount along `walkReverse p` in `G^T` equals backward required amount along
`p` in `G`. -/
theorem forwardAmount_walkReverse [Add W] {G : Digraph V} (f : V → V → W → W)
    {s t : V} (p : ArrowWalk G.AdjHom s t) (a : W) :
    forwardAmount (transposeFee f) (walkReverse p) a = lnRequiredAmount f p a := by
  induction p generalizing a with
  | nil => rfl
  | cons p e ih =>
    change forwardAmount (transposeFee f) (walkReverse (ArrowWalk.cons p e)) a =
      lnRequiredAmount f (ArrowWalk.cons p e) a
    rw [walkReverse_cons, forwardAmount_comp, lnRequiredAmount_cons]
    simp [ih]

/-- Forward feasibility of `walkReverse p` in `G^T` is equivalent to backward feasibility of `p`
in `G`. -/
theorem forwardFeasible_walkReverse_iff [LE W] [Add W] {G : Digraph V}
    (f : V → V → W → W) (b : V → V → W) {s t : V} (p : ArrowWalk G.AdjHom s t) (a : W) :
    forwardFeasible (transposeFee f) (transposeBalance b) (walkReverse p) a ↔
      lnWalkFeasible f b p a := by
  induction p generalizing a with
  | nil =>
    change forwardFeasible _ _ (walkReverse (ArrowWalk.nil s)) a ↔
      lnWalkFeasible f b (ArrowWalk.nil s) a
    simp
  | cons p e ih =>
    change forwardFeasible _ _ (walkReverse (ArrowWalk.cons p e)) a ↔
      lnWalkFeasible f b (ArrowWalk.cons p e) a
    rw [walkReverse_cons, forwardFeasible_comp, lnWalkFeasible_cons]
    simp [ih]

/-- Total fee of a walk `p` in `G` delivering amount `a` to `t`, for weight types with
subtraction (such as `ℝ≥0` or `ℕ`). -/
def lnWalkFee [Add W] [Sub W] {G : Digraph V} (f : V → V → W → W)
    {s t : V} (p : ArrowWalk G.AdjHom s t) (a : W) : W :=
  lnRequiredAmount f p a - a

/-- Total fee of a walk equals the excess of required amount over delivered amount. -/
theorem lnWalkFee_eq_sub [Add W] [Sub W] {G : Digraph V} (f : V → V → W → W)
    {s t : V} (p : ArrowWalk G.AdjHom s t) (a : W) :
    lnWalkFee f p a = lnRequiredAmount f p a - a := by
  rfl

/-- Forward total fee along a walk `q` in `G^T` starting with amount `a`. -/
def forwardFee [Add W] [Sub W] {G' : Digraph V} (f' : V → V → W → W)
    {t s : V} (q : ArrowWalk G'.AdjHom t s) (a : W) : W :=
  forwardAmount f' q a - a

/-- Forward total fee along a walk equals the excess of arrival amount over initial amount. -/
theorem forwardFee_eq_sub [Add W] [Sub W] {G' : Digraph V} (f' : V → V → W → W)
    {t s : V} (q : ArrowWalk G'.AdjHom t s) (a : W) :
    forwardFee f' q a = forwardAmount f' q a - a := by
  rfl

/-- Reversing `p` preserves the total fee (`forwardFee` in `G^T` equals `lnWalkFee` in `G`). -/
theorem forwardFee_walkReverse [Add W] [Sub W] {G : Digraph V} (f : V → V → W → W)
    {s t : V} (p : ArrowWalk G.AdjHom s t) (a : W) :
    forwardFee (transposeFee f) (walkReverse p) a = lnWalkFee f p a := by
  simp only [forwardFee, lnWalkFee, forwardAmount_walkReverse]

/-- Backward required amount is always at least the delivered amount `a` when fees are
nonnegative (captured by `[CanonicallyOrderedAdd W]`). -/
theorem le_lnRequiredAmount [Preorder W] [AddCommMonoid W] [CanonicallyOrderedAdd W]
    {G : Digraph V} (f : V → V → W → W) {s t : V} (p : ArrowWalk G.AdjHom s t) (a : W) :
    a ≤ lnRequiredAmount f p a := by
  induction p generalizing a with
  | nil => exact le_rfl
  | cons p e ih =>
    change a ≤ lnRequiredAmount f (ArrowWalk.cons p e) a
    rw [lnRequiredAmount_cons]
    exact (le_self_add (a := a)).trans (ih _)

/-- Forward arrival amount is always at least the initial amount `a`. -/
theorem le_forwardAmount [Preorder W] [AddCommMonoid W] [CanonicallyOrderedAdd W]
    {G' : Digraph V} (f' : V → V → W → W) {t s : V} (q : ArrowWalk G'.AdjHom t s) (a : W) :
    a ≤ forwardAmount f' q a := by
  induction q with
  | nil => exact le_rfl
  | cons q e ih =>
    change a ≤ forwardAmount f' (ArrowWalk.cons q e) a
    rw [forwardAmount_cons]
    exact ih.trans (le_self_add (a := forwardAmount f' q a))

/-- A walk `p` from `s` to `t` in `G` is a *lowest-fee feasible path* (for delivered amount `a`)
if `p` is feasible and minimizes `lnRequiredAmount` (equivalently `lnWalkFee`) over all feasible
walks from `s` to `t`. -/
def IsLowestFeeLNPath [LE W] [Add W] (G : Digraph V) (f : V → V → W → W)
    (b : V → V → W) (s t : V) (a : W) (p : ArrowWalk G.AdjHom s t) : Prop :=
  lnWalkFeasible f b p a ∧
    ∀ q : ArrowWalk G.AdjHom s t, lnWalkFeasible f b q a →
      lnRequiredAmount f p a ≤ lnRequiredAmount f q a

/-- A walk `q` from `t` to `s` in `G^T` is a *lowest-fee feasible forward path* (for initial
amount `a` at `t`) if `q` is forward-feasible and minimizes `forwardAmount` over all
forward-feasible walks from `t` to `s`. -/
def IsLowestFeeTransposePath [LE W] [Add W] (G : Digraph V) (f : V → V → W → W)
    (b : V → V → W) (t s : V) (a : W) (q : ArrowWalk G.reverse.AdjHom t s) : Prop :=
  forwardFeasible (transposeFee f) (transposeBalance b) q a ∧
    ∀ q' : ArrowWalk G.reverse.AdjHom t s,
      forwardFeasible (transposeFee f) (transposeBalance b) q' a →
      forwardAmount (transposeFee f) q a ≤ forwardAmount (transposeFee f) q' a

/-- **Theorem 1** (`thm:reverse_search`, `main.tex:159-164`): a path `q` from `t` to `s` in the
transpose graph `G^T` is a lowest-fee feasible path (for amount `a` transferred to `t`) if and only
if its reversed path `p` from `s` to `t` in `G` is a lowest-fee feasible path. -/
theorem reverse_search_iff [LE W] [Add W] (G : Digraph V) (f : V → V → W → W)
    (b : V → V → W) (s t : V) (a : W) (p : ArrowWalk G.AdjHom s t) :
    IsLowestFeeTransposePath G f b t s a (walkReverse p) ↔
      IsLowestFeeLNPath G f b s t a p := by
  constructor
  · rintro ⟨hfeas, hmin⟩
    refine ⟨(forwardFeasible_walkReverse_iff f b p a).mp hfeas, fun p' hp' => ?_⟩
    have h1 := hmin (walkReverse p') ((forwardFeasible_walkReverse_iff f b p' a).mpr hp')
    rwa [forwardAmount_walkReverse, forwardAmount_walkReverse] at h1
  · rintro ⟨hfeas, hmin⟩
    refine ⟨(forwardFeasible_walkReverse_iff f b p a).mpr hfeas, fun q' hq' => ?_⟩
    let p' : ArrowWalk G.AdjHom s t := (walkReverseEquiv G s t).symm q'
    have hrev : walkReverse p' = q' := (walkReverseEquiv G s t).apply_symm_apply q'
    rw [← hrev] at hq' ⊢
    rw [forwardAmount_walkReverse, forwardAmount_walkReverse]
    exact hmin p' ((forwardFeasible_walkReverse_iff f b p' a).mp hq')

/-- Forward statement of **Theorem 1** (`thm:reverse_search`, `main.tex:159-164`) directly taking a
path `q` in `G^T` and yielding its transpose path in `G`. -/
theorem reverse_search [LE W] [Add W] (G : Digraph V) (f : V → V → W → W)
    (b : V → V → W) (s t : V) (a : W) (q : ArrowWalk G.reverse.AdjHom t s)
    (hq : IsLowestFeeTransposePath G f b t s a q) :
    IsLowestFeeLNPath G f b s t a ((walkReverseEquiv G s t).symm q) := by
  have hrev : walkReverse ((walkReverseEquiv G s t).symm q) = q :=
    (walkReverseEquiv G s t).apply_symm_apply q
  rw [← hrev] at hq
  exact (reverse_search_iff G f b s t a _).mp hq

/-! ## Time-Dependent Networks (TDNs) and Equivalence with LN Path Planning -/

/-- A time-dependent network (TDN) (`main.tex:227-235`): a directed graph `graph` together with a
travel-time map `travelTime : V → V → W → WithTop W` giving the time to traverse arc `(u, v)`
when departing `u` at time `a` (with `⊤` modeling forbidden/infeasible traversal). -/
@[ext]
structure TimeDependentNetwork (V W : Type*) where
  /-- Underlying directed graph `G' = (V', E')`. -/
  graph : Digraph V
  /-- Travel time `f_d(e, a)` when departing along arc `e = (u, v)` at time `a`. -/
  travelTime : V → V → W → WithTop W

/-- Arrival time at `s` when departing `t` at time `a` and following walk `q` in a TDN `T`
(`main.tex:227`). -/
def tdnArrivalTime [Add W] (T : TimeDependentNetwork V W) {t : V} :
    ∀ {s : V}, ArrowWalk T.graph.AdjHom t s → WithTop W → WithTop W
  | _, @Quiver.Path.nil _ .(_) .(t), x => x
  | _, @Quiver.Path.cons _ .(_) .(t) u v q _, x =>
    extArcStep T.travelTime u v (tdnArrivalTime T q x)

@[simp]
theorem tdnArrivalTime_nil [Add W] (T : TimeDependentNetwork V W) (t : V) (x : WithTop W) :
    tdnArrivalTime T (ArrowWalk.nil t : ArrowWalk T.graph.AdjHom t t) x = x := by rfl

@[simp]
theorem tdnArrivalTime_cons [Add W] (T : TimeDependentNetwork V W)
    {t u v : V} (q : ArrowWalk T.graph.AdjHom t u) (e : T.graph.AdjHom u v) (x : WithTop W) :
    tdnArrivalTime T (q.cons e) x = extArcStep T.travelTime u v (tdnArrivalTime T q x) := by rfl

@[simp]
theorem tdnArrivalTime_top [Add W] (T : TimeDependentNetwork V W)
    {t s : V} (q : ArrowWalk T.graph.AdjHom t s) :
    tdnArrivalTime T q ⊤ = ⊤ := by
  induction q with
  | nil => exact tdnArrivalTime_nil T t ⊤
  | cons q e ih =>
    change tdnArrivalTime T (ArrowWalk.cons q e) ⊤ = ⊤
    rw [tdnArrivalTime_cons, ih, extArcStep_top]

/-- Composition law for TDN arrival times. -/
theorem tdnArrivalTime_comp [Add W] (T : TimeDependentNetwork V W)
    {t u s : V} (q₁ : ArrowWalk T.graph.AdjHom t u)
    (q₂ : ArrowWalk T.graph.AdjHom u s) (x : WithTop W) :
    tdnArrivalTime T (q₁.comp q₂) x = tdnArrivalTime T q₂ (tdnArrivalTime T q₁ x) := by
  induction q₂ with
  | nil =>
    change tdnArrivalTime T
        (@Quiver.Path.comp V ⟨T.graph.AdjHom⟩ _ _ _ q₁ (@Quiver.Path.nil V ⟨T.graph.AdjHom⟩ u)) x =
      tdnArrivalTime T (ArrowWalk.nil u) (tdnArrivalTime T q₁ x)
    rw [@Quiver.Path.comp_nil V ⟨T.graph.AdjHom⟩, tdnArrivalTime_nil]
  | cons q₂ e ih =>
    change tdnArrivalTime T
        (@Quiver.Path.comp V ⟨T.graph.AdjHom⟩ _ _ _ q₁
          (@Quiver.Path.cons V ⟨T.graph.AdjHom⟩ _ _ _ q₂ e)) x =
      tdnArrivalTime T (ArrowWalk.cons q₂ e) (tdnArrivalTime T q₁ x)
    rw [@Quiver.Path.comp_cons V ⟨T.graph.AdjHom⟩]
    change tdnArrivalTime T ((q₁.comp q₂).cons e) x = _
    rw [tdnArrivalTime_cons, tdnArrivalTime_cons, ih]

/-- Monotonicity of TDN arrival time along any walk when the travel-time map is consistent. -/
theorem tdnArrivalTime_mono [Preorder W] [Add W] {T : TimeDependentNetwork V W}
    (hcons : IsConsistentExtFee T.graph T.travelTime)
    {t s : V} (q : ArrowWalk T.graph.AdjHom t s) :
    Monotone (tdnArrivalTime T q) := by
  induction q with
  | nil => exact monotone_id
  | cons q e ih =>
    intro x y hxy
    change tdnArrivalTime T (ArrowWalk.cons q e) x ≤ tdnArrivalTime T (ArrowWalk.cons q e) y
    rw [tdnArrivalTime_cons, tdnArrivalTime_cons]
    exact (isConsistentExtFee_iff_monotone.mp hcons e.down) (ih hxy)

/-- Nonnegativity of travel times: arrival time is never less than departure time. -/
theorem le_tdnArrivalTime [Preorder W] [AddCommMonoid W] [CanonicallyOrderedAdd W]
    (T : TimeDependentNetwork V W) {t s : V} (q : ArrowWalk T.graph.AdjHom t s)
    (x : WithTop W) : x ≤ tdnArrivalTime T q x := by
  induction q with
  | nil => exact le_rfl
  | cons q e ih =>
    change x ≤ tdnArrivalTime T (ArrowWalk.cons q e) x
    rw [tdnArrivalTime_cons]
    refine ih.trans ?_
    cases h : tdnArrivalTime T q x with
    | top => exact le_rfl
    | coe w =>
      rw [extArcStep_coe]
      cases hf : T.travelTime _ _ w with
      | top => rw [WithTop.add_top]; exact le_top
      | coe d => exact WithTop.coe_le_coe.mpr (le_self_add (a := w))

/-- A walk `q` from `t` to `s` in a TDN `T` is a *minimum-time path* for departure time `a` if
its arrival time is at most that of every walk from `t` to `s`. -/
def IsMinTimeTDNPath [LE W] [Add W] (T : TimeDependentNetwork V W) (t s : V) (a : W)
    (q : ArrowWalk T.graph.AdjHom t s) : Prop :=
  ∀ q' : ArrowWalk T.graph.AdjHom t s,
    tdnArrivalTime T q (a : WithTop W) ≤ tdnArrivalTime T q' (a : WithTop W)

/-- Characterization of `IsMinTimeTDNPath`. -/
theorem isMinTimeTDNPath_iff [LE W] [Add W] {T : TimeDependentNetwork V W} {t s : V} {a : W}
    {q : ArrowWalk T.graph.AdjHom t s} :
    IsMinTimeTDNPath T t s a q ↔
      ∀ q' : ArrowWalk T.graph.AdjHom t s,
        tdnArrivalTime T q (a : WithTop W) ≤ tdnArrivalTime T q' (a : WithTop W) := by
  rfl

/-- Transpose TDN associated with a directed graph `G` and extended fee map `fExt`. -/
abbrev transposeTDN (G : Digraph V) (fExt : V → V → W → WithTop W) :
    TimeDependentNetwork V W where
  graph := G.reverse
  travelTime := transposeFee fExt

/-- Arrival time in `transposeTDN G fExt` along `walkReverse p` equals backward extended LN
amount in `G` along `p`. -/
theorem tdnArrivalTime_transposeTDN_walkReverse [Add W] (G : Digraph V)
    (fExt : V → V → W → WithTop W) {s t : V} (p : ArrowWalk G.AdjHom s t) (x : WithTop W) :
    tdnArrivalTime (transposeTDN G fExt) (walkReverse p) x = lnExtAmount fExt p x := by
  induction p generalizing x with
  | nil => rfl
  | cons p e ih =>
    change tdnArrivalTime (transposeTDN G fExt) (walkReverse (ArrowWalk.cons p e)) x =
      lnExtAmount fExt (ArrowWalk.cons p e) x
    rw [walkReverse_cons, tdnArrivalTime_comp, lnExtAmount_cons]
    cases x <;> simp [ih]

/-- General **Lemma 4** (`thm:tdtn_ln_equ`, `main.tex:230-235`): for any LN graph `G` with
fee map `f` and balance map `b`, the problem of finding a lowest-fee feasible path in `G` from
`s` to `t` (with delivered amount `a`) is equivalent to finding a finite-arrival minimum-time path
in the transpose TDN `G' = G^T` with travel-time map `f_d = (withBarrier b f)^T` from `t` to `s`
departing at time `a`. -/
theorem tdn_ln_equivalence_general [LE W] [Add W] (G : Digraph V)
    (f : V → V → W → W) (b : V → V → W) [∀ u v a, Decidable (a ≤ b u v)]
    (s t : V) (a : W) (p : ArrowWalk G.AdjHom s t) :
    IsLowestFeeLNPath G f b s t a p ↔
      (tdnArrivalTime (transposeTDN G (withBarrier b f)) (walkReverse p) (a : WithTop W) ≠ ⊤ ∧
        IsMinTimeTDNPath (transposeTDN G (withBarrier b f)) t s a (walkReverse p)) := by
  have hbridge : ∀ p' : ArrowWalk G.AdjHom s t,
      (lnWalkFeasible f b p' a →
        tdnArrivalTime (transposeTDN G (withBarrier b f)) (walkReverse p') (a : WithTop W) =
          ((lnRequiredAmount f p' a : W) : WithTop W)) ∧
      (¬ lnWalkFeasible f b p' a →
        tdnArrivalTime (transposeTDN G (withBarrier b f)) (walkReverse p') (a : WithTop W) = ⊤) :=
    fun p' => by
      rw [tdnArrivalTime_transposeTDN_walkReverse]
      exact lnExtAmount_withBarrier b f p' a
  constructor
  · rintro ⟨hfeas, hmin⟩
    have hp := (hbridge p).1 hfeas
    refine ⟨by rw [hp]; exact WithTop.coe_ne_top, fun q' => ?_⟩
    let p' : ArrowWalk G.AdjHom s t := (walkReverseEquiv G s t).symm q'
    have hrev : walkReverse p' = q' := (walkReverseEquiv G s t).apply_symm_apply q'
    rw [← hrev, hp]
    by_cases hp' : lnWalkFeasible f b p' a
    · rw [(hbridge p').1 hp']
      exact WithTop.coe_le_coe.mpr (hmin p' hp')
    · rw [(hbridge p').2 hp']
      exact le_top
  · rintro ⟨hne, hmin⟩
    have hfeas : lnWalkFeasible f b p a := by
      by_contra hnf
      exact hne ((hbridge p).2 hnf)
    refine ⟨hfeas, fun p' hp' => ?_⟩
    have hle := hmin (walkReverse p')
    rw [(hbridge p).1 hfeas, (hbridge p').1 hp'] at hle
    exact WithTop.coe_le_coe.mp hle

end GeneralWeights

/-! ## Lightning Network (LN) graphs, `f_{br}`, `f_{br}^∞`, Theorem 2, Lemma 3, Lemma 4 -/

/-- A snapshot of a Lightning Network (LN) (`main.tex:90-97`): a directed graph `G = (V, E)`
equipped with nonnegative arc balances `b`, base fees `f_b`, and fee rates `f_r`.
Using `ℝ≥0` faithfully subsumes integer balances/base fees (`ℕ ↪ ℝ≥0`) together with nonnegative
real fee rates (`f_r : E → ℝ^≥`, `main.tex:94`) and real intermediate amounts (`17.6` at
`main.tex:155`, `3.4` in Appendix A). -/
@[ext]
structure LNNetwork (V : Type*) where
  /-- Underlying directed graph `G = (V, E)`. -/
  graph : Digraph V
  /-- Arc balance `b(u, v) ≥ 0`. -/
  balance : V → V → NNReal
  /-- Arc base fee `f_b(u, v) ≥ 0`. -/
  baseFee : V → V → NNReal
  /-- Arc proportional fee rate `f_r(u, v) ≥ 0`. -/
  feeRate : V → V → NNReal

namespace LNNetwork

variable {V : Type*} (N : LNNetwork V)

/-- Equation (1) (`eq:f_br`, `main.tex:95-97`): the Lightning Network fee map
`f_{br}(e, a) = f_b(e) + f_r(e) * a`. -/
def linearFee (u v : V) (a : NNReal) : NNReal :=
  N.baseFee u v + N.feeRate u v * a

/-- Formula for `linearFee` on an arc `(u, v)` and amount `a`. -/
theorem linearFee_eq (u v : V) (a : NNReal) :
    N.linearFee u v a = N.baseFee u v + N.feeRate u v * a := by
  rfl

/-- Real coercion of `linearFee`. -/
@[norm_cast]
theorem coe_linearFee (u v : V) (a : NNReal) :
    (N.linearFee u v a : ℝ) = (N.baseFee u v : ℝ) + (N.feeRate u v : ℝ) * (a : ℝ) := by
  simp [linearFee]

/-- Equation (5) (`eq:f_br_infty`, `main.tex:213-218`): the barrier fee map `f_{br}^∞(e, a)`,
equal to `f_{br}(e, a)` when `a ≤ b(e)` and `∞` (`⊤`) otherwise. -/
noncomputable def barrierFee (u v : V) (a : NNReal) : WithTop NNReal := by
  classical
  exact withBarrier N.balance N.linearFee u v a

/-- `N.barrierFee` agrees with `withBarrier N.balance N.linearFee` for any decidability instance. -/
theorem barrierFee_eq_withBarrier [∀ u v a, Decidable (a ≤ N.balance u v)] (u v : V) (a : NNReal) :
    N.barrierFee u v a = withBarrier N.balance N.linearFee u v a := by
  unfold barrierFee withBarrier
  split_ifs <;> rfl

/-- `N.barrierFee` equals `N.linearFee` when the balance suffices. -/
theorem barrierFee_of_le {u v : V} {a : NNReal} (h : a ≤ N.balance u v) :
    N.barrierFee u v a = (N.linearFee u v a : WithTop NNReal) := by
  classical
  rw [N.barrierFee_eq_withBarrier, withBarrier_of_le h]

/-- `N.barrierFee` equals `⊤` when the amount exceeds the channel balance. -/
theorem barrierFee_of_not_le {u v : V} {a : NNReal} (h : ¬ a ≤ N.balance u v) :
    N.barrierFee u v a = ⊤ := by
  classical
  rw [N.barrierFee_eq_withBarrier, withBarrier_of_not_le h]

/-- The transpose LN graph `G^T` (`main.tex:157`) with reversed arcs and preserved channel
parameters. -/
@[expose] def transpose : LNNetwork V where
  graph := N.graph.reverse
  balance := transposeBalance N.balance
  baseFee := transposeBalance N.baseFee
  feeRate := transposeBalance N.feeRate

/-- The transpose TDN associated with LN `N` and barrier fee map `f_{br}^∞`
(`main.tex:230-235`). -/
noncomputable abbrev toTransposeTDN : TimeDependentNetwork V NNReal :=
  transposeTDN N.graph N.barrierFee

/-- The zero-fee-at-source transformed LN from Section 6 (`main.tex:311`), which sets
`f_b(s, v) = 0` and `f_r(s, v) = 0` for all outgoing arcs `(s, v)` from `s` while leaving all
balances and all other arc fees unchanged. -/
@[expose] def zeroSourceFees [DecidableEq V] (s : V) : LNNetwork V where
  graph := N.graph
  balance := N.balance
  baseFee u v := if u = s then 0 else N.baseFee u v
  feeRate u v := if u = s then 0 else N.feeRate u v

@[simp]
theorem zeroSourceFees_balance [DecidableEq V] (s : V) :
    (N.zeroSourceFees s).balance = N.balance := by
  rfl

@[simp]
theorem linearFee_zeroSourceFees_of_eq [DecidableEq V] (s v : V) (a : NNReal) :
    (N.zeroSourceFees s).linearFee s v a = 0 := by
  simp [linearFee, zeroSourceFees]

@[simp]
theorem linearFee_zeroSourceFees_of_ne [DecidableEq V] {s u : V} (h : u ≠ s) (v : V) (a : NNReal) :
    (N.zeroSourceFees s).linearFee u v a = N.linearFee u v a := by
  simp [linearFee, zeroSourceFees, h]

/-- **Theorem 2** (`thm:fbr_consistent`, `main.tex:205-210`): the LN fee map `f_{br}` defined in
Equation (1) is a consistent fee map. -/
theorem linearFee_isConsistent : IsConsistentFee N.graph N.linearFee := by
  intro u v _ a a' haa'
  simp only [linearFee]
  have hmul : N.feeRate u v * a ≤ N.feeRate u v * a' := mul_le_mul_right haa' _
  calc
    a + (N.baseFee u v + N.feeRate u v * a)
      ≤ a' + (N.baseFee u v + N.feeRate u v * a) := add_le_add_left haa' _
    _ ≤ a' + (N.baseFee u v + N.feeRate u v * a') :=
      add_le_add_right (add_le_add_right hmul _) _

/-- **Lemma 3** (`thm:fbr_consistent_infty`, `main.tex:220-225`): the barrier fee map `f_{br}^∞`
defined in Equation (5) is a consistent fee map. -/
theorem barrierFee_isConsistent : IsConsistentExtFee N.graph N.barrierFee := by
  classical
  exact withBarrier_isConsistent N.linearFee_isConsistent

/-- **Lemma 4** (`thm:tdtn_ln_equ`, `main.tex:230-235`): determining a lowest-fee feasible path in
the LN `N` from `s` to `t` (with amount `a` delivered to `t`) is equivalent to determining a
finite-arrival minimum-time path in the transpose TDN `N.toTransposeTDN` from `t` to `s`
departing at time `a`. -/
theorem tdn_ln_equivalence (s t : V) (a : NNReal) (p : ArrowWalk N.graph.AdjHom s t) :
    IsLowestFeeLNPath N.graph N.linearFee N.balance s t a p ↔
      (tdnArrivalTime N.toTransposeTDN (walkReverse p) (a : WithTop NNReal) ≠ ⊤ ∧
        IsMinTimeTDNPath N.toTransposeTDN t s a (walkReverse p)) := by
  classical
  exact tdn_ln_equivalence_general N.graph N.linearFee N.balance s t a p

end LNNetwork

/-! ## Derivative characterization of consistency (Kaufman–Smith, `main.tex:209`) -/

/-- Kaufman–Smith derivative characterization cited in the proof of **Theorem 2**
(`main.tex:209`): a differentiable real fee function `g : ℝ → ℝ` satisfies the consistency
condition `Monotone (fun a ↦ a + g a)` if and only if its derivative is everywhere at least `-1`. -/
theorem consistent_iff_deriv_ge_neg_one {g : ℝ → ℝ} (hg : Differentiable ℝ g) :
    Monotone (fun a : ℝ ↦ a + g a) ↔ ∀ a : ℝ, -1 ≤ deriv g a := by
  have hdiff : Differentiable ℝ (fun a : ℝ ↦ a + g a) := differentiable_id.add hg
  have hderiv : ∀ a : ℝ, deriv (fun x : ℝ ↦ x + g x) a = 1 + deriv g a := fun a =>
    ((hasDerivAt_id' a).add (hg a).hasDerivAt).deriv
  constructor
  · intro hmono a
    have h0 : 0 ≤ deriv (fun x : ℝ ↦ x + g x) a := hmono.deriv_nonneg
    rw [hderiv a] at h0
    linarith
  · intro h
    refine monotone_of_deriv_nonneg hdiff fun a => ?_
    rw [hderiv a]
    linarith [h a]

/-! ## Verification of worked examples from Sections 3–4 (`main.tex:98, 155`) -/

/-- Verification of the single-arc example in Figure 1 (`fig:ln_eg_1`, `main.tex:98`):
base fee `2`, fee rate `0.1`, balance `20`, amount `10` yields fee `3` and required input `13`. -/
theorem example_fig1_ln_eg_1 :
    let G : Digraph (Fin 2) := ⟨fun u v => u = 0 ∧ v = 1⟩
    let N : LNNetwork (Fin 2) :=
      { graph := G
        balance := fun _ _ => 20
        baseFee := fun _ _ => 2
        feeRate := fun _ _ => (1 / 10 : NNReal) }
    let p : ArrowWalk N.graph.AdjHom 0 1 :=
      (ArrowWalk.nil 0).cons ⟨⟨rfl, rfl⟩⟩
    lnWalkFeasible N.linearFee N.balance p (10 : NNReal) ∧
      lnRequiredAmount N.linearFee p (10 : NNReal) = (13 : NNReal) ∧
      lnWalkFee N.linearFee p (10 : NNReal) = (3 : NNReal) := by
  intro G N p
  have hreq : lnRequiredAmount N.linearFee p (10 : NNReal) = (13 : NNReal) := by
    apply NNReal.coe_injective
    simp only [p, lnRequiredAmount_cons, lnRequiredAmount_nil, LNNetwork.linearFee, N,
      NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_div, NNReal.coe_one]
    norm_num
  refine ⟨?_, hreq, ?_⟩
  · simp only [p, lnWalkFeasible_cons, lnWalkFeasible_nil, N, and_true]
    norm_num
  · simp only [lnWalkFee, hreq]
    apply NNReal.coe_injective
    norm_num

/-- Verification of the 4-vertex example in Figure 3 (`fig:dijkstra_eg`, `main.tex:155`):
with `s = 0, i = 1, j = 2, t = 3` and `a = 10`, path `s → i → t` requires `17.6` (fee `7.6`)
while path `s → j → t` requires `35` (fee `25`), so `s → i → t` is strictly cheaper. -/
theorem example_fig3_dijkstra_eg :
    let G : Digraph (Fin 4) :=
      ⟨fun u v => (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3)⟩
    let N : LNNetwork (Fin 4) :=
      { graph := G
        balance := fun _ _ => 100
        baseFee := fun u v =>
          if u = 2 ∧ v = 3 then 15 else 2
        feeRate := fun u v =>
          if u = 0 ∧ v = 1 then (2 / 10 : NNReal)
          else if u = 2 ∧ v = 3 then (5 / 10 : NNReal)
          else (1 / 10 : NNReal) }
    let p₁ : ArrowWalk N.graph.AdjHom 0 3 :=
      ((ArrowWalk.nil 0).cons ⟨Or.inl ⟨rfl, rfl⟩⟩).cons ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    let p₂ : ArrowWalk N.graph.AdjHom 0 3 :=
      ((ArrowWalk.nil 0).cons ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩).cons
        ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
    ((lnRequiredAmount (W := NNReal) N.linearFee p₁ 10 : NNReal) : ℝ) = (88 / 5 : ℝ) ∧
      ((lnRequiredAmount (W := NNReal) N.linearFee p₂ 10 : NNReal) : ℝ) = 35 := by
  intro G N p₁ p₂
  constructor
  · simp [p₁, lnRequiredAmount_cons, lnRequiredAmount_nil, LNNetwork.linearFee, N]
    norm_num
  · simp [p₂, lnRequiredAmount_cons, lnRequiredAmount_nil, LNNetwork.linearFee, N]
    norm_num

attribute [nolint defsWithUnderscore] adjHomReverse walkReverse walkCast walkReverseEquiv
  withBarrier IsConsistentFee IsConsistentExtFee extArcStep transposeFee transposeBalance
  lnRequiredAmount lnWalkFeasible lnExtAmount forwardAmount forwardFeasible lnWalkFee forwardFee
  IsLowestFeeLNPath IsLowestFeeTransposePath TimeDependentNetwork.graph
  TimeDependentNetwork.travelTime tdnArrivalTime IsMinTimeTDNPath transposeTDN LNNetwork.graph
  LNNetwork.balance LNNetwork.baseFee LNNetwork.feeRate LNNetwork.linearFee LNNetwork.barrierFee
  LNNetwork.transpose LNNetwork.toTransposeTDN LNNetwork.zeroSourceFees

end Papers.arxiv_2501_11419
