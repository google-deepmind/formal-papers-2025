module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Arnault, Philippe Gaborit, Nicolas
   Saussay, "(2,2)-GB Codes: Classification and Comparison With Weight-4 Surface Codes",
   arXiv:2507.21237, https://arxiv.org/abs/2507.21237v1, DOI:
   https://doi.org/10.1109/tit.2026.3691161. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21237.GBCodes
import PaperLib.Combinatorics.Grid.BoundaryConnectivity

/-!
# Minimum Distance Lower Bound for `(2,2)`-GB Codes via Toric Lattice Lifting

This module formalizes Section 2 (`L525–558`) and Section 3 (`L560–846`) of Arnault, Gaborit,
and Saussay (`arXiv:2507.21237v1`), establishing the fundamental Manhattan-norm lower bound on
the minimum distance of weight-four Generalized Bicycle codes:

- Lifting walks in the Cayley multigraph `cayleyMultigraph (ZMod n) 1 α` to walks in the integer
  grid `SimpleGraph.intLatticeGraph 2` starting at the origin (`liftCayleyWalk`), tracking net
  step counts and proving `prop_link_between_connected_cycle_and_L` (`L695–736`);
- Projecting walks in `SimpleGraph.intLatticeGraph 2` back to Cayley walks (`projLatticeWalk`)
  and proving `lemma_key_lemma` (`L783–831`), showing via unit-square cycle decomposition
  (`Combinatorics.Grid.exists_unitSquare_symmDiff_of_even_edges`) that every closed $\mathbb{Z}^2$
  walk projects to a sum of faces in `(cayleyHZ (ZMod n) 1 α).generatedBy`;
- `corollary_of_key_lemma` (`L838–845`), proving by contrapositive that any closed Cayley walk
  whose $\mathbb{F}_2$-edge chain is not a sum of faces lifts to a non-zero $\mathbb{Z}^2$
  endpoint;
- `main_thm_minDist_ge` (`THM:MAIN_THM`, `L528–539`), establishing
  $d_{\min}(GB(1 + X, 1 + X^\alpha, n)) \ge \lambda(\mathcal{L})$ for $n \ge 6$ and
  $1 \le \alpha \le n - 1$, via shift reduction to $1 \le \alpha \le n / 2$, direct handling of
  the boundary cases $\alpha = 1$ and $2 \alpha = n$, and cycle-matroid circuit extraction for
  $1 < \alpha < n / 2$;
- `corollary_of_main_thm` (`corollary: corollary of main thm`, `L545–557`), extending the lower
  bound to $GB(1 + X^u, 1 + X^v, n)$ for $\gcd(u, n) = 1$ and $n > \max(6, u, v)$.
-/

namespace Papers.arxiv_2507_21237

public section

open Polynomial
open scoped Matrix symmDiff Graph

/-! ### 1. From Cayley Walks to $\mathbb{Z}^2$ Walks (`L641–737`) -/

/-- Unit displacement vector in $\mathbb{Z}^2$ (`Fin 2 → ℤ`) for a single step starting at vertex
`u` along edge `e` in `cayleyMultigraph (ZMod n) 1 α` (`L665–680`). -/
def cayleyStepVec {n : ℕ} (e : ZMod n ⊕ ZMod n) (u : ZMod n) : Fin 2 → ℤ :=
  match e with
  | Sum.inl g => if u = g then vec2 1 0 else vec2 (-1) 0
  | Sum.inr g => if u = g then vec2 0 1 else vec2 0 (-1)

lemma cayleyStepVec_inl {n : ℕ} (g u : ZMod n) :
    cayleyStepVec (Sum.inl g) u = if u = g then vec2 1 0 else vec2 (-1) 0 := by
  simp only [cayleyStepVec]

lemma cayleyStepVec_inr {n : ℕ} (g u : ZMod n) :
    cayleyStepVec (Sum.inr g) u = if u = g then vec2 0 1 else vec2 0 (-1) := by
  simp only [cayleyStepVec]

/-- Number $n_{\bar{1}}(\mathcal{C})$ of $+\bar{1}$-steps traversed by a Cayley walk (`L703`). -/
def cayleyPosOneCount {n α : ℕ} :
    ∀ {u v : ZMod n}, (cayleyMultigraph (ZMod n) 1 (α : ZMod n)).Walk u v → ℕ
  | _, _, .nil => 0
  | u, _, .cons (Sum.inl g) _ q => (if u = g then 1 else 0) + cayleyPosOneCount q
  | _, _, .cons (Sum.inr _) _ q => cayleyPosOneCount q

/-- Number $n_{-\bar{1}}(\mathcal{C})$ of $-\bar{1}$-steps traversed by a Cayley walk (`L703`). -/
def cayleyNegOneCount {n α : ℕ} :
    ∀ {u v : ZMod n}, (cayleyMultigraph (ZMod n) 1 (α : ZMod n)).Walk u v → ℕ
  | _, _, .nil => 0
  | u, _, .cons (Sum.inl g) _ q => (if u = g then 0 else 1) + cayleyNegOneCount q
  | _, _, .cons (Sum.inr _) _ q => cayleyNegOneCount q

/-- Number $n_{\bar{\alpha}}(\mathcal{C})$ of $+\bar{\alpha}$-steps traversed by a Cayley walk
(`L703`). -/
def cayleyPosAlphaCount {n α : ℕ} :
    ∀ {u v : ZMod n}, (cayleyMultigraph (ZMod n) 1 (α : ZMod n)).Walk u v → ℕ
  | _, _, .nil => 0
  | _, _, .cons (Sum.inl _) _ q => cayleyPosAlphaCount q
  | u, _, .cons (Sum.inr g) _ q => (if u = g then 1 else 0) + cayleyPosAlphaCount q

/-- Number $n_{-\bar{\alpha}}(\mathcal{C})$ of $-\bar{\alpha}$-steps traversed by a Cayley walk
(`L703`). -/
def cayleyNegAlphaCount {n α : ℕ} :
    ∀ {u v : ZMod n}, (cayleyMultigraph (ZMod n) 1 (α : ZMod n)).Walk u v → ℕ
  | _, _, .nil => 0
  | _, _, .cons (Sum.inl _) _ q => cayleyNegAlphaCount q
  | u, _, .cons (Sum.inr g) _ q => (if u = g then 0 else 1) + cayleyNegAlphaCount q

/-- Net displacement endpoint $\mathbf{P}_r \in \mathbb{Z}^2$ of the lifted walk
$\gamma_\mathcal{C}$ starting at the origin (`L660–680`, `L698–703`). -/
def cayleyWalkEndpoint {n α : ℕ} :
    ∀ {u v : ZMod n}, (cayleyMultigraph (ZMod n) 1 (α : ZMod n)).Walk u v → (Fin 2 → ℤ)
  | _, _, .nil => 0
  | u, _, .cons e _ q => cayleyStepVec e u + cayleyWalkEndpoint q

lemma cayleyWalkEndpoint_nil {n α : ℕ} (u : ZMod n) :
    cayleyWalkEndpoint (n := n) (α := α) (Graph.Walk.nil :
      (cayleyMultigraph (ZMod n) 1 (α : ZMod n)).Walk u u) = 0 := by
  simp only [cayleyWalkEndpoint]

lemma cayleyWalkEndpoint_cons {n α : ℕ} {u w v : ZMod n} {e : ZMod n ⊕ ZMod n}
    (h : (cayleyMultigraph (ZMod n) 1 (α : ZMod n)).IsLink e u w)
    (q : (cayleyMultigraph (ZMod n) 1 (α : ZMod n)).Walk w v) :
    cayleyWalkEndpoint (Graph.Walk.cons e h q) = cayleyStepVec e u + cayleyWalkEndpoint q := by
  simp only [cayleyWalkEndpoint]

private lemma cayleyStepVec_adj {n : ℕ} (x : Fin 2 → ℤ) (e : ZMod n ⊕ ZMod n) (u : ZMod n) :
    (SimpleGraph.intLatticeGraph 2).Adj x (x + cayleyStepVec e u) := by
  rw [SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one,
    Combinatorics.Grid.intL1Dist_def, sub_add_cancel_left,
    Combinatorics.Grid.intL1Norm_neg]
  rcases e with g | g <;> by_cases h : u = g <;> simp [cayleyStepVec, h, intL1Norm_vec2]

private def liftCayleyWalkFrom {n α : ℕ} (x : Fin 2 → ℤ) :
    ∀ {u v : ZMod n} (p : (cayleyMultigraph (ZMod n) 1 (α : ZMod n)).Walk u v),
      (SimpleGraph.intLatticeGraph 2).Walk x (x + cayleyWalkEndpoint p)
  | _, _, .nil => SimpleGraph.Walk.nil.copy rfl (add_zero x).symm
  | u, _, .cons e _ q =>
    (SimpleGraph.Walk.cons (cayleyStepVec_adj x e u)
      (liftCayleyWalkFrom (x + cayleyStepVec e u) q)).copy rfl
      (add_assoc x (cayleyStepVec e u) (cayleyWalkEndpoint q))

/-- Associated $\mathbb{Z}^2$-walk $\gamma_\mathcal{C}$ in `SimpleGraph.intLatticeGraph 2` starting
at $0$ (`L658–680`). -/
def liftCayleyWalk {n α : ℕ} {u v : ZMod n}
    (p : (cayleyMultigraph (ZMod n) 1 (α : ZMod n)).Walk u v) :
    (SimpleGraph.intLatticeGraph 2).Walk 0 (cayleyWalkEndpoint p) :=
  (liftCayleyWalkFrom 0 p).copy rfl (zero_add _)

private lemma gbPhi_cayleyStepVec {n α : ℕ} {e : ZMod n ⊕ ZMod n} {u w : ZMod n}
    (h : (cayleyMultigraph (ZMod n) 1 (α : ZMod n)).IsLink e u w) :
    gbPhi n 1 α (cayleyStepVec e u) = w - u := by
  rcases e with g | g
  · rw [cayleyMultigraph_isLink_inl, Sym2.eq_iff] at h
    by_cases hug : u = g
    · rcases h with ⟨_, rfl⟩ | ⟨hg1, rfl⟩
      · subst hug; simp [cayleyStepVec]
      · subst hug
        have h10 : (1 : ZMod n) = 0 := by
          have := sub_eq_zero.mpr hg1.symm
          simpa using this
        simp [cayleyStepVec, h10]
    · rcases h with ⟨hcontra, _⟩ | ⟨rfl, rfl⟩
      · exact False.elim (hug hcontra)
      · simp [cayleyStepVec, hug]
  · rw [cayleyMultigraph_isLink_inr, Sym2.eq_iff] at h
    by_cases hug : u = g
    · rcases h with ⟨_, rfl⟩ | ⟨hga, rfl⟩
      · subst hug; simp [cayleyStepVec]
      · subst hug
        have ha0 : (α : ZMod n) = 0 := by
          have := sub_eq_zero.mpr hga.symm
          simpa using this
        simp [cayleyStepVec, ha0]
    · rcases h with ⟨hcontra, _⟩ | ⟨rfl, rfl⟩
      · exact False.elim (hug hcontra)
      · simp [cayleyStepVec, hug]

private lemma gbPhi_cayleyWalkEndpoint {n α : ℕ} {u v : ZMod n}
    (p : (cayleyMultigraph (ZMod n) 1 (α : ZMod n)).Walk u v) :
    gbPhi n 1 α (cayleyWalkEndpoint p) = v - u := by
  induction p with
  | nil => simp [cayleyWalkEndpoint]
  | @cons u w v e h q ih =>
    rw [cayleyWalkEndpoint, map_add, gbPhi_cayleyStepVec h, ih]
    abel

private lemma cayleyWalkEndpoint_eq_vec2 {n α : ℕ} {u v : ZMod n}
    (p : (cayleyMultigraph (ZMod n) 1 (α : ZMod n)).Walk u v) :
    cayleyWalkEndpoint p =
      vec2 ((cayleyPosOneCount p : ℤ) - (cayleyNegOneCount p : ℤ))
        ((cayleyPosAlphaCount p : ℤ) - (cayleyNegAlphaCount p : ℤ)) := by
  induction p with
  | nil =>
    simp [cayleyWalkEndpoint, cayleyPosOneCount, cayleyNegOneCount,
      cayleyPosAlphaCount, cayleyNegAlphaCount]
  | @cons u w v e _ q ih =>
    rcases e with g | g <;> by_cases hug : u = g
    · simp only [cayleyWalkEndpoint, cayleyStepVec, hug, ↓reduceIte, ih, vec2_add,
        cayleyPosOneCount, cayleyNegOneCount, cayleyPosAlphaCount, cayleyNegAlphaCount]
      congr 1 <;> push_cast <;> ring
    · simp only [cayleyWalkEndpoint, cayleyStepVec, hug, ↓reduceIte, ih, vec2_add,
        cayleyPosOneCount, cayleyNegOneCount, cayleyPosAlphaCount, cayleyNegAlphaCount]
      congr 1 <;> push_cast <;> ring
    · simp only [cayleyWalkEndpoint, cayleyStepVec, hug, ↓reduceIte, ih, vec2_add,
        cayleyPosOneCount, cayleyNegOneCount, cayleyPosAlphaCount, cayleyNegAlphaCount]
      congr 1 <;> push_cast <;> ring
    · simp only [cayleyWalkEndpoint, cayleyStepVec, hug, ↓reduceIte, ih, vec2_add,
        cayleyPosOneCount, cayleyNegOneCount, cayleyPosAlphaCount, cayleyNegAlphaCount]
      congr 1 <;> push_cast <;> ring

private lemma cayleyWalk_length_eq_sum_counts {n α : ℕ} {u v : ZMod n}
    (p : (cayleyMultigraph (ZMod n) 1 (α : ZMod n)).Walk u v) :
    p.length =
      cayleyPosOneCount p + cayleyNegOneCount p +
        cayleyPosAlphaCount p + cayleyNegAlphaCount p := by
  induction p with
  | nil =>
    simp [cayleyPosOneCount, cayleyNegOneCount, cayleyPosAlphaCount, cayleyNegAlphaCount]
  | @cons u _ _ e _ q ih =>
    rcases e with g | g <;> by_cases hug : u = g <;>
      simp only [Graph.Walk.length_cons, ih, cayleyPosOneCount, cayleyNegOneCount,
        cayleyPosAlphaCount, cayleyNegAlphaCount, hug, ↓reduceIte] <;> omega

/-- **Proposition 3.1** (`prop:link_between__connected_cycle_and_L`, `L695–713`): for any walk
$\mathcal{C}$ in `cayleyMultigraph (ZMod n) 1 α`, the lifted $\mathbb{Z}^2$ endpoint $\mathbf{P}_r$
satisfies $\|\mathbf{P}_r\|_1 \le |\mathcal{C}|$, has coordinates
$(n_{\bar{1}} - n_{-\bar{1}}, n_{\bar{\alpha}} - n_{-\bar{\alpha}})$, and whenever the walk is
closed ($u = v$) belongs to $\mathcal{L} = \mathbb{Z}(n, 0) \oplus \mathbb{Z}(\alpha, -1)$. -/
theorem prop_link_between_connected_cycle_and_L {n α : ℕ} {u v : ZMod n}
    (p : (cayleyMultigraph (ZMod n) 1 (α : ZMod n)).Walk u v) :
    Combinatorics.Grid.intL1Norm (cayleyWalkEndpoint p) ≤ p.length ∧
    cayleyWalkEndpoint p =
      vec2 ((cayleyPosOneCount p : ℤ) - (cayleyNegOneCount p : ℤ))
        ((cayleyPosAlphaCount p : ℤ) - (cayleyNegAlphaCount p : ℤ)) ∧
    (u = v → cayleyWalkEndpoint p ∈ latticeSpan (vec2 n 0) (vec2 α (-1))) := by
  refine ⟨?_, cayleyWalkEndpoint_eq_vec2 p, fun huv ↦ ?_⟩
  · rw [cayleyWalkEndpoint_eq_vec2 p, intL1Norm_vec2, cayleyWalk_length_eq_sum_counts p]
    omega
  · rw [← ker_gbPhi_one_eq_latticeSpan, AddMonoidHom.mem_ker, gbPhi_cayleyWalkEndpoint p, huv,
      sub_self]

/-! ### 2. From $\mathbb{Z}^2$ Walks to Cayley Walks and the Key Lemma (`L750–846`) -/

private lemma intLatticeGraph2_adj_cases {x y : Fin 2 → ℤ}
    (hadj : (SimpleGraph.intLatticeGraph 2).Adj x y) :
    y = x + vec2 1 0 ∨ y = x - vec2 1 0 ∨ y = x + vec2 0 1 ∨ y = x - vec2 0 1 := by
  rw [SimpleGraph.intLatticeGraph_adj, Fin.sum_univ_two] at hadj
  have h0 := abs_nonneg (x 0 - y 0)
  have h1 := abs_nonneg (x 1 - y 1)
  by_cases hx : x 0 = y 0
  · have hy : |x 1 - y 1| = 1 := by simpa [hx] using hadj
    rcases eq_or_eq_neg_of_abs_eq hy with hy1 | hy1
    · right; right; right
      ext i; fin_cases i <;> simp <;> omega
    · right; right; left
      ext i; fin_cases i <;> simp <;> omega
  · have hxabs : |x 0 - y 0| = 1 := by
      have hpos : 0 < |x 0 - y 0| := abs_pos.mpr (sub_ne_zero.mpr hx)
      omega
    have hy0 : x 1 = y 1 := by
      have : |x 1 - y 1| = 0 := by omega
      exact sub_eq_zero.mp (abs_eq_zero.mp this)
    rcases eq_or_eq_neg_of_abs_eq hxabs with hx1 | hx1
    · right; left
      ext i; fin_cases i <;> simp <;> omega
    · left
      ext i; fin_cases i <;> simp <;> omega

private def projLatticeStep {n α : ℕ} (t : ZMod n) {x y : Fin 2 → ℤ}
    (hadj : (SimpleGraph.intLatticeGraph 2).Adj x y) :
    (cayleyMultigraph (ZMod n) 1 (α : ZMod n)).Walk t (t + gbPhi n 1 α (y - x)) :=
  if h1 : y = x + vec2 1 0 then
    ((cayleyMultigraph_isLink_inl 1 (α : ZMod n) t t (t + 1)).mpr rfl).toWalk.copy rfl
      (by rw [h1, add_sub_cancel_left]; simp)
  else if h2 : y = x - vec2 1 0 then
    ((cayleyMultigraph_isLink_inl 1 (α : ZMod n) (t - 1) t (t - 1)).mpr
      (by rw [sub_add_cancel, Sym2.eq_swap])).toWalk.copy rfl
      (by rw [h2, sub_sub_cancel_left]; simp; abel)
  else if h3 : y = x + vec2 0 1 then
    ((cayleyMultigraph_isLink_inr 1 (α : ZMod n) t t (t + (α : ZMod n))).mpr rfl).toWalk.copy rfl
      (by rw [h3, add_sub_cancel_left]; simp)
  else
    have h4 : y = x - vec2 0 1 := by
      rcases intLatticeGraph2_adj_cases hadj with h | h | h | h
      · exact False.elim (h1 h)
      · exact False.elim (h2 h)
      · exact False.elim (h3 h)
      · exact h
    ((cayleyMultigraph_isLink_inr 1 (α : ZMod n) (t - (α : ZMod n)) t
      (t - (α : ZMod n))).mpr (by rw [sub_add_cancel, Sym2.eq_swap])).toWalk.copy rfl
      (by rw [h4, sub_sub_cancel_left]; simp; abel)

/-- The associated Cayley walk $(C_\gamma)_t$ in `cayleyMultigraph (ZMod n) 1 α` starting at
$t \in \mathbb{Z}/n\mathbb{Z}$ that replicates the steps of a $\mathbb{Z}^2$-walk $\gamma$
(`L758–776`). -/
def projLatticeWalk {n α : ℕ} (t : ZMod n) :
    ∀ {x y : Fin 2 → ℤ}, (SimpleGraph.intLatticeGraph 2).Walk x y →
      (cayleyMultigraph (ZMod n) 1 (α : ZMod n)).Walk t (t + gbPhi n 1 α (y - x))
  | _, _, .nil => Graph.Walk.nil.copy rfl (by simp)
  | x, z, @SimpleGraph.Walk.cons _ _ _ y _ hadj rest =>
    ((projLatticeStep (n := n) (α := α) t hadj).append
      (projLatticeWalk (t + gbPhi n 1 α (y - x)) rest)).copy rfl (by
        have hsub : z - x = (y - x) + (z - y) := by abel
        rw [hsub, map_add, add_assoc])

/-- The $\mathbb{F}_2$-characteristic edge chain of a walk in `cayleyMultigraph`, recording the
parity of traversals of each edge (`L595`, `L785`). -/
def cayleyWalkChain {G : Type*} [AddCommGroup G] [DecidableEq G] {g₁ g₂ u v : G}
    (p : (cayleyMultigraph G g₁ g₂).Walk u v) : G ⊕ G → ZMod 2 :=
  fun e ↦ (p.edges.count e : ZMod 2)

lemma cayleyWalkChain_def {G : Type*} [AddCommGroup G] [DecidableEq G] {g₁ g₂ u v : G}
    (p : (cayleyMultigraph G g₁ g₂).Walk u v) :
    cayleyWalkChain p = fun e ↦ (p.edges.count e : ZMod 2) := by
  rfl

lemma cayleyWalkChain_apply {G : Type*} [AddCommGroup G] [DecidableEq G] {g₁ g₂ u v : G}
    (p : (cayleyMultigraph G g₁ g₂).Walk u v) (e : G ⊕ G) :
    cayleyWalkChain p e = (p.edges.count e : ZMod 2) := by
  simp only [cayleyWalkChain]

private lemma module_zmod2_add_self {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (v : V) :
    v + v = 0 := by
  calc
    v + v = (1 : ZMod 2) • v + (1 : ZMod 2) • v := by simp
    _ = ((1 : ZMod 2) + 1) • v := (add_smul 1 1 v).symm
    _ = 0 := by
      have h2 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h2, zero_smul]

private lemma sum_symmDiff_zmod2 {α V : Type*} [DecidableEq α] [AddCommGroup V]
    [Module (ZMod 2) V] (A B : Finset α) (f : α → V) :
    ∑ a ∈ A ∆ B, f a = ∑ a ∈ A, f a + ∑ a ∈ B, f a := by
  have hdisjAB : Disjoint (A \ B) (B \ A) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  rw [Finset.symmDiff_def, Finset.sum_union hdisjAB]
  have hA : ∑ a ∈ A, f a = ∑ a ∈ A \ B, f a + ∑ a ∈ A ∩ B, f a := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  have hB : ∑ a ∈ B, f a = ∑ a ∈ B \ A, f a + ∑ a ∈ A ∩ B, f a := by
    rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter B A),
      Finset.sdiff_union_inter]
  rw [hA, hB]
  calc
    ∑ a ∈ A \ B, f a + ∑ a ∈ B \ A, f a =
        ∑ a ∈ A \ B, f a + ∑ a ∈ B \ A, f a +
          (∑ a ∈ A ∩ B, f a + ∑ a ∈ A ∩ B, f a) := by
      rw [module_zmod2_add_self, add_zero]
    _ = (∑ a ∈ A \ B, f a + ∑ a ∈ A ∩ B, f a) +
          (∑ a ∈ B \ A, f a + ∑ a ∈ A ∩ B, f a) := by abel

private def gridPairChain (n α : ℕ) (s : ZMod n) (u v : Fin 2 → ℤ) :
    ZMod n ⊕ ZMod n → ZMod 2 :=
  let w : Fin 2 → ℤ := fun i ↦ min (u i) (v i)
  if (u 0 - v 0).natAbs = 1 ∧ u 1 = v 1 then
    Pi.single (Sum.inl (s + gbPhi n 1 α w)) 1
  else if u 0 = v 0 ∧ (u 1 - v 1).natAbs = 1 then
    Pi.single (Sum.inr (s + gbPhi n 1 α w)) 1
  else 0

private lemma gridPairChain_symm (n α : ℕ) (s : ZMod n) (u v : Fin 2 → ℤ) :
    gridPairChain n α s u v = gridPairChain n α s v u := by
  have hw : (fun i : Fin 2 ↦ min (u i) (v i)) = fun i ↦ min (v i) (u i) := by
    ext i; exact min_comm (u i) (v i)
  have h0 : (u 0 - v 0).natAbs = (v 0 - u 0).natAbs := by
    rw [← neg_sub, Int.natAbs_neg]
  have h1 : (u 1 - v 1).natAbs = (v 1 - u 1).natAbs := by
    rw [← neg_sub, Int.natAbs_neg]
  simp only [gridPairChain, hw, h0, h1, eq_comm (a := u 0) (b := v 0),
    eq_comm (a := u 1) (b := v 1)]

private def gridEdgeChain (n α : ℕ) (s : ZMod n) :
    Sym2 (Fin 2 → ℤ) → (ZMod n ⊕ ZMod n → ZMod 2) :=
  Sym2.lift ⟨gridPairChain n α s, gridPairChain_symm n α s⟩

private lemma gridEdgeChain_add_e0 (n α : ℕ) (s : ZMod n) (x : Fin 2 → ℤ) :
    gridEdgeChain n α s s(x, x + vec2 1 0) =
      Pi.single (Sum.inl (s + gbPhi n 1 α x)) 1 := by
  change gridPairChain n α s x (x + vec2 1 0) = _
  have hw : (fun i : Fin 2 ↦ min (x i) ((x + vec2 1 0) i)) = x := by
    ext i; fin_cases i <;> simp
  have hc : (x 0 - (x + vec2 1 0) 0).natAbs = 1 ∧ x 1 = (x + vec2 1 0) 1 := by simp
  simp only [gridPairChain, hw, hc, and_self, ↓reduceIte]

private lemma gridEdgeChain_add_e1 (n α : ℕ) (s : ZMod n) (x : Fin 2 → ℤ) :
    gridEdgeChain n α s s(x, x + vec2 0 1) =
      Pi.single (Sum.inr (s + gbPhi n 1 α x)) 1 := by
  change gridPairChain n α s x (x + vec2 0 1) = _
  have hw : (fun i : Fin 2 ↦ min (x i) ((x + vec2 0 1) i)) = x := by
    ext i; fin_cases i <;> simp
  simp only [gridPairChain, hw]
  split_ifs with h1 h2
  · exfalso; simp at h1
  · rfl
  · exfalso; apply h2; simp

private lemma cayleyWalkChain_append {G : Type*} [AddCommGroup G] [DecidableEq G]
    {g₁ g₂ u v w : G} (p : (cayleyMultigraph G g₁ g₂).Walk u v)
    (q : (cayleyMultigraph G g₁ g₂).Walk v w) :
    cayleyWalkChain (p.append q) = cayleyWalkChain p + cayleyWalkChain q := by
  ext e
  simp [cayleyWalkChain, Graph.Walk.edges_append, List.count_append]

private lemma cayleyWalkChain_copy {G : Type*} [AddCommGroup G] [DecidableEq G]
    {g₁ g₂ u v u' v' : G} (p : (cayleyMultigraph G g₁ g₂).Walk u v)
    (hu : u = u') (hv : v = v') :
    cayleyWalkChain (p.copy hu hv) = cayleyWalkChain p := by
  ext e
  simp [cayleyWalkChain, Graph.Walk.edges_copy]

private lemma cayleyWalkChain_toWalk {G : Type*} [AddCommGroup G] [DecidableEq G]
    {g₁ g₂ u v : G} {e : G ⊕ G} (h : (cayleyMultigraph G g₁ g₂).IsLink e u v) :
    cayleyWalkChain h.toWalk = Pi.single e 1 := by
  ext e'
  by_cases he : e' = e
  · subst he; simp [cayleyWalkChain, Graph.IsLink.edges_toWalk]
  · simp [cayleyWalkChain, Graph.IsLink.edges_toWalk, he, Ne.symm he]

private lemma cayleyWalkChain_projLatticeStep (n α : ℕ) (t : ZMod n) {x y : Fin 2 → ℤ}
    (hadj : (SimpleGraph.intLatticeGraph 2).Adj x y) :
    cayleyWalkChain (projLatticeStep (n := n) (α := α) t hadj) =
      gridEdgeChain n α (t - gbPhi n 1 α x) s(x, y) := by
  rw [projLatticeStep]
  split_ifs with h1 h2 h3
  · rw [cayleyWalkChain_copy, cayleyWalkChain_toWalk, h1, gridEdgeChain_add_e0, sub_add_cancel]
  · have hxy : x = y + vec2 1 0 := by rw [h2]; abel
    have hs : s(x, y) = s(y, y + vec2 1 0) := by
      conv_lhs => rw [hxy]
      exact Sym2.eq_swap
    have ht : t - gbPhi n 1 α x + gbPhi n 1 α y = t - 1 := by
      rw [h2, map_sub]; simp
    rw [cayleyWalkChain_copy, cayleyWalkChain_toWalk, hs, gridEdgeChain_add_e0, ht]
  · rw [cayleyWalkChain_copy, cayleyWalkChain_toWalk, h3, gridEdgeChain_add_e1, sub_add_cancel]
  · have h4 : y = x - vec2 0 1 := by
      rcases intLatticeGraph2_adj_cases hadj with h | h | h | h
      · exact False.elim (h1 h)
      · exact False.elim (h2 h)
      · exact False.elim (h3 h)
      · exact h
    have hxy : x = y + vec2 0 1 := by rw [h4]; abel
    have hs : s(x, y) = s(y, y + vec2 0 1) := by
      conv_lhs => rw [hxy]
      exact Sym2.eq_swap
    have ht : t - gbPhi n 1 α x + gbPhi n 1 α y = t - (α : ZMod n) := by
      rw [h4, map_sub]; simp
    rw [cayleyWalkChain_copy, cayleyWalkChain_toWalk, hs, gridEdgeChain_add_e1, ht]

private def latticeWalkEdgeXor :
    ∀ {u v : Fin 2 → ℤ}, (SimpleGraph.intLatticeGraph 2).Walk u v → Finset (Sym2 (Fin 2 → ℤ))
  | _, _, .nil => ∅
  | u, _, @SimpleGraph.Walk.cons _ _ _ w _ _ p => {s(u, w)} ∆ latticeWalkEdgeXor p

private lemma latticeWalkEdgeXor_subset_edgeSet {u v : Fin 2 → ℤ}
    (γ : (SimpleGraph.intLatticeGraph 2).Walk u v) :
    ∀ e ∈ latticeWalkEdgeXor γ, e ∈ (SimpleGraph.intLatticeGraph 2).edgeSet := by
  induction γ with
  | nil => intro _ he; simp [latticeWalkEdgeXor] at he
  | @cons a b _ hadj rest ih =>
    intro e he
    simp only [latticeWalkEdgeXor, Finset.mem_symmDiff, Finset.mem_singleton] at he
    rcases he with ⟨rfl, _⟩ | ⟨he', _⟩
    · exact hadj
    · exact ih e he'

private lemma even_card_filter_symmDiff_local {α : Type*} [DecidableEq α] (A B : Finset α)
    (P : α → Prop) [DecidablePred P] :
    Even ((A ∆ B).filter P).card ↔
      (Even (A.filter P).card ↔ Even (B.filter P).card) := by
  have hfilt : (A ∆ B).filter P = (A.filter P) ∆ (B.filter P) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_symmDiff]; tauto
  rw [hfilt]
  set X := A.filter P
  set Y := B.filter P
  have hdisj : Disjoint (X \ Y) (Y \ X) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hcard : (X ∆ Y).card + 2 * (X ∩ Y).card = X.card + Y.card := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hdisj]
    have h1 := Finset.card_sdiff_add_card_inter X Y
    have h2 := Finset.card_sdiff_add_card_inter Y X
    rw [Finset.inter_comm] at h2
    omega
  rw [Nat.even_iff, Nat.even_iff, Nat.even_iff]
  omega

private lemma even_card_filter_latticeWalkEdgeXor {u v : Fin 2 → ℤ}
    (γ : (SimpleGraph.intLatticeGraph 2).Walk u v) (w : Fin 2 → ℤ) :
    Even ((latticeWalkEdgeXor γ).filter (w ∈ ·)).card ↔ (w = u ↔ w = v) := by
  induction γ with
  | nil => simp [latticeWalkEdgeXor]
  | @cons a b c hadj rest ih =>
    have hab : a ≠ b := hadj.ne
    rw [latticeWalkEdgeXor, even_card_filter_symmDiff_local, ih]
    have hsing : (({s(a, b)} : Finset (Sym2 (Fin 2 → ℤ))).filter (w ∈ ·)).card =
        if w = a ∨ w = b then 1 else 0 := by
      by_cases h : w = a ∨ w = b
      · simp only [h, ↓reduceIte]
        rw [Finset.filter_true_of_mem]
        · simp
        · intro e he; rw [Finset.mem_singleton.mp he, Sym2.mem_iff]; exact h
      · simp only [h, ↓reduceIte]
        rw [Finset.filter_false_of_mem]
        · simp
        · intro e he; rw [Finset.mem_singleton.mp he, Sym2.mem_iff]; exact h
    rw [hsing]
    by_cases hwa : w = a
    · subst hwa; simp [hab]
    · by_cases hwb : w = b
      · subst hwb; simp [Ne.symm hab]
      · simp [hwa, hwb]

private lemma cayleyWalkChain_projLatticeWalk_eq_sum (n α : ℕ) {x y : Fin 2 → ℤ}
    (γ : (SimpleGraph.intLatticeGraph 2).Walk x y) (t : ZMod n) :
    cayleyWalkChain (projLatticeWalk (n := n) (α := α) t γ) =
      ∑ e ∈ latticeWalkEdgeXor γ, gridEdgeChain n α (t - gbPhi n 1 α x) e := by
  induction γ generalizing t with
  | nil =>
    rw [projLatticeWalk, cayleyWalkChain_copy, latticeWalkEdgeXor, Finset.sum_empty]
    ext e
    simp [cayleyWalkChain]
  | @cons a b c hadj rest ih =>
    simp only [projLatticeWalk, cayleyWalkChain_copy, cayleyWalkChain_append,
      cayleyWalkChain_projLatticeStep, latticeWalkEdgeXor]
    rw [sum_symmDiff_zmod2, Finset.sum_singleton, ih (t + gbPhi n 1 α (b - a))]
    have hoff : t + gbPhi n 1 α (b - a) - gbPhi n 1 α b = t - gbPhi n 1 α a := by
      rw [map_sub]; abel
    rw [hoff]

private lemma intAxisPoint2_zero : Combinatorics.Grid.intAxisPoint 2 0 1 = vec2 1 0 := by
  ext i; fin_cases i <;> simp

private lemma intAxisPoint2_one : Combinatorics.Grid.intAxisPoint 2 1 1 = vec2 0 1 := by
  ext i; fin_cases i <;> simp

private lemma unitSquareEdges_swap (x : Fin 2 → ℤ) (i j : Fin 2) (hij : i ≠ j) :
    Combinatorics.Grid.unitSquareEdges x i j hij =
      Combinatorics.Grid.unitSquareEdges x j i hij.symm := by
  rw [Combinatorics.Grid.unitSquareEdges_def, Combinatorics.Grid.unitSquareEdges_def,
    add_right_comm x (Combinatorics.Grid.intAxisPoint 2 j 1)
      (Combinatorics.Grid.intAxisPoint 2 i 1)]
  ext e
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have hs1 : s(x + Combinatorics.Grid.intAxisPoint 2 i 1, x) =
      s(x, x + Combinatorics.Grid.intAxisPoint 2 i 1) := Sym2.eq_swap
  have hs2 : s(x + Combinatorics.Grid.intAxisPoint 2 i 1 + Combinatorics.Grid.intAxisPoint 2 j 1,
      x + Combinatorics.Grid.intAxisPoint 2 i 1) =
      s(x + Combinatorics.Grid.intAxisPoint 2 i 1,
        x + Combinatorics.Grid.intAxisPoint 2 i 1 + Combinatorics.Grid.intAxisPoint 2 j 1) :=
    Sym2.eq_swap
  have hs3 : s(x + Combinatorics.Grid.intAxisPoint 2 j 1,
      x + Combinatorics.Grid.intAxisPoint 2 i 1 + Combinatorics.Grid.intAxisPoint 2 j 1) =
      s(x + Combinatorics.Grid.intAxisPoint 2 i 1 + Combinatorics.Grid.intAxisPoint 2 j 1,
        x + Combinatorics.Grid.intAxisPoint 2 j 1) := Sym2.eq_swap
  have hs4 : s(x, x + Combinatorics.Grid.intAxisPoint 2 j 1) =
      s(x + Combinatorics.Grid.intAxisPoint 2 j 1, x) := Sym2.eq_swap
  rw [hs1, hs2, hs3, hs4]
  tauto

private lemma sum_unitSquareEdges_zero_one (n α : ℕ) (s : ZMod n) (x : Fin 2 → ℤ)
    (h01 : (0 : Fin 2) ≠ 1) :
    ∑ e ∈ Combinatorics.Grid.unitSquareEdges x 0 1 h01, gridEdgeChain n α s e =
      (cayleyHZ (ZMod n) (1 : ZMod n) (α : ZMod n)).row (s + gbPhi n 1 α x) := by
  rw [Combinatorics.Grid.unitSquareEdges_def, intAxisPoint2_zero, intAxisPoint2_one]
  set e1 : Sym2 (Fin 2 → ℤ) := s(x, x + vec2 1 0)
  set e2 : Sym2 (Fin 2 → ℤ) := s(x + vec2 1 0, x + vec2 1 0 + vec2 0 1)
  set e3 : Sym2 (Fin 2 → ℤ) := s(x + vec2 1 0 + vec2 0 1, x + vec2 0 1)
  set e4 : Sym2 (Fin 2 → ℤ) := s(x + vec2 0 1, x)
  have hne12 : e1 ≠ e2 := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h', _⟩ | ⟨h', _⟩
    · have := congrFun h' 0; simp at this
    · have := congrFun h' 1; simp at this
  have hne13 : e1 ≠ e3 := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h', _⟩ | ⟨h', _⟩ <;> (have := congrFun h' 1; simp at this)
  have hne14 : e1 ≠ e4 := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h', _⟩ | ⟨_, h'⟩
    · have := congrFun h' 1; simp at this
    · have := congrFun h' 0; simp at this
  have hne23 : e2 ≠ e3 := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h', _⟩ | ⟨h', _⟩
    · have := congrFun h' 1; simp at this
    · have := congrFun h' 0; simp at this
  have hne24 : e2 ≠ e4 := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h', _⟩ | ⟨h', _⟩ <;> (have := congrFun h' 0; simp at this)
  have hne34 : e3 ≠ e4 := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h'⟩ | ⟨h', _⟩
    · have := congrFun h' 1; simp at this
    · have := congrFun h' 0; simp at this
  have hsum4 : ∑ e ∈ ({e1, e2, e3, e4} : Finset (Sym2 (Fin 2 → ℤ))), gridEdgeChain n α s e =
      gridEdgeChain n α s e1 + gridEdgeChain n α s e2 +
        gridEdgeChain n α s e3 + gridEdgeChain n α s e4 := by
    rw [Finset.sum_insert (by simp [hne12, hne13, hne14]),
      Finset.sum_insert (by simp [hne23, hne24]),
      Finset.sum_insert (by simp [hne34]), Finset.sum_singleton]
    abel
  rw [hsum4]
  have he3_eq : e3 = s(x + vec2 0 1, x + vec2 0 1 + vec2 1 0) := by
    dsimp only [e3]
    rw [add_right_comm x (vec2 1 0) (vec2 0 1), Sym2.eq_swap]
  have he4_eq : e4 = s(x, x + vec2 0 1) := Sym2.eq_swap
  rw [show gridEdgeChain n α s e1 = Pi.single (Sum.inl (s + gbPhi n 1 α x)) 1 from
      gridEdgeChain_add_e0 n α s x,
    show gridEdgeChain n α s e2 = Pi.single (Sum.inr (s + gbPhi n 1 α (x + vec2 1 0))) 1 from
      gridEdgeChain_add_e1 n α s (x + vec2 1 0),
    he3_eq, gridEdgeChain_add_e0 n α s (x + vec2 0 1),
    he4_eq, gridEdgeChain_add_e1 n α s x]
  set p : ZMod n := s + gbPhi n 1 α x
  have hp1 : s + gbPhi n 1 α (x + vec2 1 0) = p + 1 := by
    dsimp only [p]; rw [map_add]; simp; abel
  have hpa : s + gbPhi n 1 α (x + vec2 0 1) = p + (α : ZMod n) := by
    dsimp only [p]; rw [map_add]; simp; abel
  rw [hp1, hpa]
  ext e
  rcases e with h | h
  · simp only [Pi.add_apply, Matrix.row_apply, cayleyHZ_apply_inl, Pi.single_apply]
    have h1 : (if Sum.inl h = (Sum.inl p : ZMod n ⊕ ZMod n) then (1 : ZMod 2) else 0) =
        if h = p then 1 else 0 := by simp
    have h2 : (if Sum.inl h = (Sum.inr (p + 1) : ZMod n ⊕ ZMod n) then (1 : ZMod 2) else 0) =
        0 := by simp
    have h3 : (if Sum.inl h = (Sum.inl (p + (α : ZMod n)) : ZMod n ⊕ ZMod n) then
        (1 : ZMod 2) else 0) = if h = p + (α : ZMod n) then 1 else 0 := by simp
    have h4 : (if Sum.inl h = (Sum.inr p : ZMod n ⊕ ZMod n) then (1 : ZMod 2) else 0) = 0 := by
      simp
    rw [h1, h2, h3, h4]
    ring
  · simp only [Pi.add_apply, Matrix.row_apply, cayleyHZ_apply_inr, Pi.single_apply]
    have h1 : (if Sum.inr h = (Sum.inl p : ZMod n ⊕ ZMod n) then (1 : ZMod 2) else 0) = 0 := by
      simp
    have h2 : (if Sum.inr h = (Sum.inr (p + 1) : ZMod n ⊕ ZMod n) then (1 : ZMod 2) else 0) =
        if h = p + 1 then 1 else 0 := by simp
    have h3 : (if Sum.inr h = (Sum.inl (p + (α : ZMod n)) : ZMod n ⊕ ZMod n) then
        (1 : ZMod 2) else 0) = 0 := by simp
    have h4 : (if Sum.inr h = (Sum.inr p : ZMod n ⊕ ZMod n) then (1 : ZMod 2) else 0) =
        if h = p then 1 else 0 := by simp
    rw [h1, h2, h3, h4]
    ring

private lemma sum_unitSquareEdges_mem_generatedBy (n α : ℕ) [NeZero n] (s : ZMod n)
    (x : Fin 2 → ℤ) (i j : Fin 2) (hij : i ≠ j) :
    ∑ e ∈ Combinatorics.Grid.unitSquareEdges x i j hij, gridEdgeChain n α s e ∈
      (cayleyHZ (ZMod n) (1 : ZMod n) (α : ZMod n)).generatedBy := by
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · change ∑ e ∈ Combinatorics.Grid.unitSquareEdges x 0 1 hij, gridEdgeChain n α s e ∈ _
    rw [sum_unitSquareEdges_zero_one]
    exact Matrix.row_mem_generatedBy _ _
  · change ∑ e ∈ Combinatorics.Grid.unitSquareEdges x 1 0 hij, gridEdgeChain n α s e ∈ _
    rw [unitSquareEdges_swap x 1 0 hij, sum_unitSquareEdges_zero_one]
    exact Matrix.row_mem_generatedBy _ _
  · exact False.elim (hij rfl)

/-- **Key Lemma** (`lemma:key_lemma` / `lemma: Z^2 cycles are sum of faces`, `L783–831`): for any
closed walk $\gamma$ in `SimpleGraph.intLatticeGraph 2` and any starting vertex
$t \in \mathbb{Z}/n\mathbb{Z}$, the $\mathbb{F}_2$-edge chain of the projected Cayley walk
$(C_\gamma)_t$ belongs to the face row-space `(cayleyHZ (ZMod n) 1 α).generatedBy`. -/
theorem lemma_key_lemma {n α : ℕ} [NeZero n] {x₀ : Fin 2 → ℤ}
    (γ : (SimpleGraph.intLatticeGraph 2).Walk x₀ x₀) (t : ZMod n) :
    cayleyWalkChain (projLatticeWalk (n := n) (α := α) t γ) ∈
      (cayleyHZ (ZMod n) (1 : ZMod n) (α : ZMod n)).generatedBy := by
  rw [cayleyWalkChain_projLatticeWalk_eq_sum]
  obtain ⟨L, hLsq, hCeq⟩ :=
    Combinatorics.Grid.exists_unitSquare_symmDiff_of_even_edges (latticeWalkEdgeXor γ)
      (latticeWalkEdgeXor_subset_edgeSet γ)
      (fun v ↦ (even_card_filter_latticeWalkEdgeXor γ v).mpr Iff.rfl)
  rw [hCeq]
  clear hCeq
  induction L with
  | nil => simp
  | cons S L ih =>
    rw [List.foldr_cons, sum_symmDiff_zmod2]
    obtain ⟨x, i, j, hij, rfl⟩ := hLsq S List.mem_cons_self
    exact Submodule.add_mem _
      (sum_unitSquareEdges_mem_generatedBy n α (t - gbPhi n 1 α x₀) x i j hij)
      (ih fun T hT ↦ hLsq T (List.mem_cons_of_mem _ hT))

private lemma edges_projLatticeWalk_copy {n α : ℕ} {x y x' y' : Fin 2 → ℤ}
    (γ : (SimpleGraph.intLatticeGraph 2).Walk x y) (hx : x = x') (hy : y = y') (t : ZMod n) :
    (projLatticeWalk (n := n) (α := α) t (γ.copy hx hy)).edges =
      (projLatticeWalk (n := n) (α := α) t γ).edges := by
  subst hx; subst hy; rfl

private lemma edges_projLatticeStep_cayleyStepVec {n α : ℕ} (x : Fin 2 → ℤ)
    {e : ZMod n ⊕ ZMod n} {u w : ZMod n}
    (h : (cayleyMultigraph (ZMod n) 1 (α : ZMod n)).IsLink e u w) :
    (projLatticeStep (n := n) (α := α) u (cayleyStepVec_adj x e u)).edges = [e] := by
  rw [projLatticeStep]
  split_ifs with g1 g2 g3
  · rw [Graph.Walk.edges_copy, Graph.IsLink.edges_toWalk]
    rcases e with g | g
    · by_cases hug : u = g
      · simp [hug]
      · exfalso
        have := congrFun (add_left_cancel g1) 0
        simp [cayleyStepVec, hug] at this
    · exfalso
      by_cases hug : u = g <;>
        (have := congrFun (add_left_cancel g1) 0; simp [cayleyStepVec, hug] at this)
  · rw [Graph.Walk.edges_copy, Graph.IsLink.edges_toWalk]
    rcases e with g | g
    · rw [cayleyMultigraph_isLink_inl, Sym2.eq_iff] at h
      by_cases hug : u = g
      · exfalso; exact g1 (by simp [cayleyStepVec, hug])
      · rcases h with ⟨hc, _⟩ | ⟨hu, _⟩
        · exact False.elim (hug hc)
        · simp [hu]
    · exfalso
      by_cases hug : u = g <;>
        (have := congrFun g2 0; simp [cayleyStepVec, hug] at this; omega)
  · rw [Graph.Walk.edges_copy, Graph.IsLink.edges_toWalk]
    rcases e with g | g
    · exfalso
      by_cases hug : u = g
      · exact g1 (by simp [cayleyStepVec, hug])
      · apply g2
        ext i; fin_cases i
        · simp [cayleyStepVec, hug]; ring
        · simp [cayleyStepVec, hug]
    · by_cases hug : u = g
      · simp [hug]
      · exfalso
        have := congrFun (add_left_cancel g3) 1
        simp [cayleyStepVec, hug] at this
  · rw [Graph.Walk.edges_copy, Graph.IsLink.edges_toWalk]
    rcases e with g | g
    · exfalso
      by_cases hug : u = g
      · exact g1 (by simp [cayleyStepVec, hug])
      · apply g2
        ext i; fin_cases i
        · simp [cayleyStepVec, hug]; ring
        · simp [cayleyStepVec, hug]
    · rw [cayleyMultigraph_isLink_inr, Sym2.eq_iff] at h
      by_cases hug : u = g
      · exfalso; exact g3 (by simp [cayleyStepVec, hug])
      · rcases h with ⟨hc, _⟩ | ⟨hu, _⟩
        · exact False.elim (hug hc)
        · simp [hu]

private lemma edges_projLatticeWalk_liftCayleyWalkFrom {n α : ℕ} (x : Fin 2 → ℤ) {u v : ZMod n}
    (p : (cayleyMultigraph (ZMod n) 1 (α : ZMod n)).Walk u v) :
    (projLatticeWalk (n := n) (α := α) u (liftCayleyWalkFrom x p)).edges = p.edges := by
  induction p generalizing x with
  | nil =>
    dsimp only [liftCayleyWalkFrom, cayleyWalkEndpoint]
    rw [edges_projLatticeWalk_copy]
    simp [projLatticeWalk]
  | @cons u w v e h q ih =>
    dsimp only [liftCayleyWalkFrom, cayleyWalkEndpoint]
    rw [edges_projLatticeWalk_copy]
    simp only [projLatticeWalk, Graph.Walk.edges_copy, Graph.Walk.edges_append,
      edges_projLatticeStep_cayleyStepVec x h, List.singleton_append, Graph.Walk.edges_cons]
    have hw : u + gbPhi n 1 α (x + cayleyStepVec e u - x) = w := by
      rw [add_sub_cancel_left, gbPhi_cayleyStepVec h, add_sub_cancel]
    rw [hw, ih (x + cayleyStepVec e u)]

private lemma cayleyWalkChain_projLatticeWalk_liftCayleyWalk {n α : ℕ} {u v : ZMod n}
    (p : (cayleyMultigraph (ZMod n) 1 (α : ZMod n)).Walk u v) :
    cayleyWalkChain (projLatticeWalk (n := n) (α := α) u (liftCayleyWalk p)) =
      cayleyWalkChain p := by
  ext e
  simp only [cayleyWalkChain, liftCayleyWalk, edges_projLatticeWalk_copy,
    edges_projLatticeWalk_liftCayleyWalkFrom]

/-- **Corollary of the Key Lemma** (`corollary:corolloraly_of_key_lemma`, `L838–845`): if a closed
walk $\mathcal{C}$ (in particular any simple cycle) in `cayleyMultigraph (ZMod n) 1 α` has
$\mathbb{F}_2$-edge chain outside `(cayleyHZ (ZMod n) 1 α).generatedBy`, then at least one net
step difference $n_{\bar{1}}(\mathcal{C}) - n_{-\bar{1}}(\mathcal{C})$ or
$n_{\bar{\alpha}}(\mathcal{C}) - n_{-\bar{\alpha}}(\mathcal{C})$ is non-zero, so its lifted
endpoint $\mathbf{P}_r$ is non-zero. -/
theorem corollary_of_key_lemma {n α : ℕ} [NeZero n] {u : ZMod n}
    (p : (cayleyMultigraph (ZMod n) 1 (α : ZMod n)).Walk u u)
    (hnot : cayleyWalkChain p ∉ (cayleyHZ (ZMod n) (1 : ZMod n) (α : ZMod n)).generatedBy) :
    ((cayleyPosOneCount p : ℤ) - (cayleyNegOneCount p : ℤ) ≠ 0 ∨
      (cayleyPosAlphaCount p : ℤ) - (cayleyNegAlphaCount p : ℤ) ≠ 0) ∧
    cayleyWalkEndpoint p ≠ 0 := by
  have hdisp_ne : cayleyWalkEndpoint p ≠ 0 := by
    intro h0
    let γ : (SimpleGraph.intLatticeGraph 2).Walk 0 0 := (liftCayleyWalk p).copy rfl h0
    have hmem := lemma_key_lemma (n := n) (α := α) γ u
    have heq : cayleyWalkChain (projLatticeWalk (n := n) (α := α) u γ) = cayleyWalkChain p := by
      ext e
      simp only [cayleyWalkChain, γ, edges_projLatticeWalk_copy]
      exact congrFun (cayleyWalkChain_projLatticeWalk_liftCayleyWalk p) e
    exact hnot (heq ▸ hmem)
  refine ⟨?_, hdisp_ne⟩
  by_contra hboth
  push Not at hboth
  apply hdisp_ne
  rw [cayleyWalkEndpoint_eq_vec2 p, hboth.1, hboth.2, vec2_zero_eq]

/-! ### 3. Proof of the Main Distance Theorem and Corollary (`L528–583`) -/

private lemma X_sub_one_eq_one_add_X :
    (X - 1 : (ZMod 2)[X]) = 1 + X := by
  have hneg : (-1 : (ZMod 2)[X]) = 1 := by
    rw [← map_one C, ← map_neg C]
    have : (-1 : ZMod 2) = 1 := by decide
    rw [this]
  rw [sub_eq_add_neg, hneg, add_comm]

private lemma one_add_X_dvd_one_add_X_pow (m : ℕ) :
    (1 + X : (ZMod 2)[X]) ∣ (1 + X ^ m) := by
  have h1 : (X - 1 : (ZMod 2)[X]) ∣ (X ^ m - 1) := by
    simpa using sub_dvd_pow_sub_pow (X : (ZMod 2)[X]) 1 m
  have hneg : (-1 : (ZMod 2)[X]) = 1 := by
    rw [← map_one C, ← map_neg C]
    have : (-1 : ZMod 2) = 1 := by decide
    rw [this]
  have hrhs : (X ^ m - 1 : (ZMod 2)[X]) = 1 + X ^ m := by
    rw [sub_eq_add_neg, hneg, add_comm]
  rwa [X_sub_one_eq_one_add_X, hrhs] at h1

private lemma gbCSSCode_logicalDim_pos {n u v : ℕ} (hn : 1 ≤ n) :
    0 < (gbCSSCode n (1 + X ^ u) (1 + X ^ v)).logicalDim := by
  have : NeZero n := ⟨by omega⟩
  rw [gbCSSCode_logicalDim_eq_two_mul_natDegree_gcd]
  set G : (ZMod 2)[X] := EuclideanDomain.gcd (EuclideanDomain.gcd (1 + X ^ u) (1 + X ^ v))
    (X ^ n - 1)
  have hdvd : (1 + X : (ZMod 2)[X]) ∣ G := by
    refine EuclideanDomain.dvd_gcd (EuclideanDomain.dvd_gcd ?_ ?_) ?_
    · exact one_add_X_dvd_one_add_X_pow u
    · exact one_add_X_dvd_one_add_X_pow v
    · rw [← X_sub_one_eq_one_add_X]
      simpa using sub_dvd_pow_sub_pow (X : (ZMod 2)[X]) 1 n
  have hXn_ne : (X ^ n - 1 : (ZMod 2)[X]) ≠ 0 := by
    rw [sub_eq_add_neg, ← map_one C, ← map_neg C]
    exact (Polynomial.monic_X_pow_add_C (-1 : ZMod 2) (by omega)).ne_zero
  have hG_ne : G ≠ 0 := by
    intro h0
    exact hXn_ne (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right _ _))
  have hdeg1 : (1 + X : (ZMod 2)[X]).natDegree = 1 := by
    rw [add_comm, ← map_one C]
    exact Polynomial.natDegree_X_add_C 1
  have hle : 1 ≤ G.natDegree := by
    rw [← hdeg1]
    exact Polynomial.natDegree_le_of_dvd hdvd hG_ne
  omega

private lemma natCast_zmod_ne_zero {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < n) :
    (k : ZMod n) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hk1 hk2

private lemma two_le_hammingNorm_cayley {n α : ℕ} [NeZero n] (hn : 6 ≤ n) (hα1 : 1 ≤ α)
    (hα2 : α ≤ n - 1) {c : ZMod n ⊕ ZMod n → ZMod 2}
    (hcX : c ∈ (cayleyHX (ZMod n) 1 (α : ZMod n)).checkedBy)
    (hcZ : c ∉ (cayleyHZ (ZMod n) 1 (α : ZMod n)).generatedBy) :
    2 ≤ hammingNorm c := by
  have h1_ne : (1 : ZMod n) ≠ 0 := by
    simpa using natCast_zmod_ne_zero (n := n) (k := 1) le_rfl (by omega)
  have ha_ne : (α : ZMod n) ≠ 0 := natCast_zmod_ne_zero hα1 (by omega)
  by_contra hlt
  have hne0 : hammingNorm c ≠ 0 := by
    rw [hammingNorm_ne_zero_iff]
    rintro rfl
    exact hcZ (Submodule.zero_mem _)
  have hnorm1 : hammingNorm c = 1 := by omega
  have hcard1 : (Finset.univ.filter fun e : ZMod n ⊕ ZMod n ↦ c e ≠ 0).card = 1 := hnorm1
  obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hcard1
  have hce₀ : c e₀ = 1 := by
    have hmem : e₀ ∈ Finset.univ.filter fun e ↦ c e ≠ 0 := he₀ ▸ Finset.mem_singleton_self e₀
    exact (zmod2_cases (c e₀)).resolve_left (Finset.mem_filter.mp hmem).2
  have hc_other : ∀ e ≠ e₀, c e = 0 := by
    intro e hene
    by_contra hnz
    have hmem : e ∈ ({e₀} : Finset (ZMod n ⊕ ZMod n)) :=
      he₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ e, hnz⟩
    exact hene (Finset.mem_singleton.mp hmem)
  have hmul0 := (Matrix.mem_checkedBy_iff.mp hcX)
  rcases e₀ with g | g
  · have hrow := congrFun hmul0 g
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
    rw [Finset.sum_eq_single (Sum.inl g)
      (fun e _ he ↦ by simp [hc_other e he])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))] at hrow
    have hg1 : g ≠ g + 1 := fun h ↦ h1_ne (by simpa using (sub_eq_zero.mpr h.symm))
    simp [hce₀, hg1] at hrow
  · have hrow := congrFun hmul0 g
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
    rw [Finset.sum_eq_single (Sum.inr g)
      (fun e _ he ↦ by simp [hc_other e he])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))] at hrow
    have hga : g ≠ g + (α : ZMod n) := fun h ↦ ha_ne (by simpa using (sub_eq_zero.mpr h.symm))
    simp [hce₀, hga] at hrow

private lemma minManhattanNorm_symm_sub {n α : ℕ} (hα : α ≤ n) :
    minManhattanNorm (latticeSpan (vec2 n 0) (vec2 α (-1))) =
      minManhattanNorm (latticeSpan (vec2 n 0) (vec2 ((n - α : ℕ) : ℤ) (-1))) := by
  let flipY : (Fin 2 → ℤ) → (Fin 2 → ℤ) := fun w ↦ vec2 (w 0) (-w 1)
  have hflip_inv : ∀ w, flipY (flipY w) = w := by
    intro w; ext i; fin_cases i <;> simp [flipY]
  have hflip_zero : ∀ w, flipY w = 0 ↔ w = 0 := by
    intro w
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, flipY]⟩
    rw [← hflip_inv w, h]
    simp [flipY]
  have hflip_norm : ∀ w, Combinatorics.Grid.intL1Norm (flipY w) =
      Combinatorics.Grid.intL1Norm w := by
    intro w
    rw [Combinatorics.Grid.intL1Norm_def, Combinatorics.Grid.intL1Norm_def,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [flipY]
  have hna : ((n - α : ℕ) : ℤ) = (n : ℤ) - (α : ℤ) := Int.ofNat_sub hα
  have hmem_iff : ∀ w, w ∈ latticeSpan (vec2 n 0) (vec2 α (-1)) ↔
      flipY w ∈ latticeSpan (vec2 n 0) (vec2 ((n - α : ℕ) : ℤ) (-1)) := by
    intro w
    rw [mem_latticeSpan_iff, mem_latticeSpan_iff, hna]
    constructor
    · rintro ⟨x, y, rfl⟩
      refine ⟨x + y, -y, ?_⟩
      ext i; fin_cases i
      · simp [flipY]; ring
      · simp [flipY]
    · rintro ⟨x, y, hfw⟩
      have hw := congrArg flipY hfw
      rw [hflip_inv] at hw
      refine ⟨x + y, -y, ?_⟩
      rw [← hw]
      ext i; fin_cases i
      · simp [flipY]; ring
      · simp [flipY]
  have hne1 : ∃ u ∈ latticeSpan (vec2 n 0) (vec2 α (-1)), u ≠ 0 :=
    ⟨vec2 α (-1), (mem_latticeSpan_iff _ _ _).mpr ⟨0, 1, by simp⟩,
      fun h ↦ by have := congrFun h 1; simp at this⟩
  have hne2 : ∃ u ∈ latticeSpan (vec2 n 0) (vec2 ((n - α : ℕ) : ℤ) (-1)), u ≠ 0 :=
    ⟨vec2 ((n - α : ℕ) : ℤ) (-1), (mem_latticeSpan_iff _ _ _).mpr ⟨0, 1, by simp⟩,
      fun h ↦ by have := congrFun h 1; simp at this⟩
  refine le_antisymm ?_ ?_
  · refine (le_minManhattanNorm_iff hne2).mpr fun v hvL hv0 ↦ ?_
    rw [← hflip_norm v]
    refine minManhattanNorm_le ((hmem_iff (flipY v)).mpr (by rwa [hflip_inv])) ?_
    intro hc
    exact hv0 (by rw [← hflip_inv v, hc]; simp [flipY])
  · refine (le_minManhattanNorm_iff hne1).mpr fun u huL hu0 ↦ ?_
    rw [← hflip_norm u]
    exact minManhattanNorm_le ((hmem_iff u).mp huL) ((hflip_zero u).not.mpr hu0)

private lemma gbCSSCode_dist_symm_sub {n α : ℕ} (hn : 1 ≤ n) (hα : α ≤ n) :
    (gbCSSCode n (1 + X) (1 + X ^ α)).dist =
      (gbCSSCode n (1 + X) (1 + X ^ (n - α))).dist := by
  have : NeZero n := ⟨by omega⟩
  have hshift := (prop_equivalent_GB_codes_shift (n := n) (1 + X) (1 + X ^ α) 0 (n - α)).2
  rw [pow_zero, mul_one] at hshift
  have hcirc : circulantPoly n ((1 + X ^ α) * X ^ (n - α)) =
      circulantPoly n (1 + X ^ (n - α)) := by
    rw [circulantPoly_mul, circulantPoly_add, circulantPoly_one, circulantPoly_pow,
      circulantPoly_pow, circulantPoly_X, add_mul, one_mul, ← pow_add,
      Nat.add_sub_of_le hα, circulantShift_pow_self, add_comm,
      circulantPoly_add, circulantPoly_one, circulantPoly_pow, circulantPoly_X]
  have hcode : gbCSSCode n (1 + X) ((1 + X ^ α) * X ^ (n - α)) =
      gbCSSCode n (1 + X) (1 + X ^ (n - α)) := by
    rw [gbCSSCode_def, gbCSSCode_def, gbHX_def, gbHX_def, gbHZ_def, gbHZ_def, hcirc]
  rw [hcode] at hshift
  exact hshift.symm

private lemma cayleyHX_mulVec_walkChain {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (g₁ g₂ : G) {u w : G} (p : (cayleyMultigraph G g₁ g₂).Walk u w) (v : G) :
    (cayleyHX G g₁ g₂ *ᵥ cayleyWalkChain p) v =
      (if v = u then 1 else 0) + (if v = w then 1 else 0) := by
  induction p with
  | @nil x =>
    have h0 : cayleyWalkChain (Graph.Walk.nil : (cayleyMultigraph G g₁ g₂).Walk x x) = 0 := by
      ext e; simp [cayleyWalkChain]
    rw [h0, Matrix.mulVec_zero, Pi.zero_apply, zmod2_add_self]
  | @cons u x w e h q ih =>
    have hcons : cayleyWalkChain (Graph.Walk.cons e h q) = Pi.single e 1 + cayleyWalkChain q := by
      ext e'
      by_cases he : e' = e
      · subst he; simp [cayleyWalkChain, add_comm]
      · simp [cayleyWalkChain, he, Ne.symm he]
    rw [hcons, Matrix.mulVec_add, Pi.add_apply, ih]
    have hsingle : (cayleyHX G g₁ g₂ *ᵥ Pi.single e 1) v = cayleyHX G g₁ g₂ v e := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single e
        (fun y _ hy ↦ by simp [Pi.single_eq_of_ne hy])
        (fun he ↦ False.elim (he (Finset.mem_univ e)))]
      simp
    have hinc : cayleyHX G g₁ g₂ v e =
        (if v = u then (1 : ZMod 2) else 0) + (if v = x then 1 else 0) := by
      rcases e with g | g
      · rw [cayleyMultigraph_isLink_inl, Sym2.eq_iff] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact cayleyHX_apply_inl g₁ g₂ v u
        · rw [cayleyHX_apply_inl, add_comm]
      · rw [cayleyMultigraph_isLink_inr, Sym2.eq_iff] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact cayleyHX_apply_inr g₁ g₂ v u
        · rw [cayleyHX_apply_inr, add_comm]
    rw [hsingle, hinc]
    have hcancel : (if v = u then (1 : ZMod 2) else 0) + (if v = x then 1 else 0) +
        ((if v = x then 1 else 0) + (if v = w then 1 else 0)) =
        (if v = u then 1 else 0) + (if v = w then 1 else 0) +
          ((if v = x then 1 else 0) + (if v = x then 1 else 0)) := by
      abel
    rw [hcancel, zmod2_add_self, add_zero]

private lemma cayleyWalkChain_mem_checkedBy {G : Type*} [AddCommGroup G] [DecidableEq G]
    [Fintype G] (g₁ g₂ : G) {u : G} (p : (cayleyMultigraph G g₁ g₂).Walk u u) :
    cayleyWalkChain p ∈ (cayleyHX G g₁ g₂).checkedBy := by
  rw [Matrix.mem_checkedBy_iff]
  ext v
  rw [cayleyHX_mulVec_walkChain g₁ g₂ p v, zmod2_add_self, Pi.zero_apply]

private lemma cayleyWalkChain_apply_of_isTrail {G : Type*} [AddCommGroup G] [DecidableEq G]
    {g₁ g₂ u w : G} {p : (cayleyMultigraph G g₁ g₂).Walk u w} (hp : p.IsTrail) (e : G ⊕ G) :
    cayleyWalkChain p e = if e ∈ p.edges then 1 else 0 := by
  have hnodup : p.edges.Nodup := (Graph.Walk.isTrail_def p).mp hp
  by_cases he : e ∈ p.edges
  · simp only [he, ↓reduceIte, cayleyWalkChain, List.count_eq_one_of_mem hnodup he, Nat.cast_one]
  · simp only [he, ↓reduceIte, cayleyWalkChain, List.count_eq_zero.mpr he, Nat.cast_zero]

private lemma hammingNorm_cayleyWalkChain_of_isTrail {G : Type*} [AddCommGroup G]
    [DecidableEq G] [Fintype G] {g₁ g₂ u w : G} {p : (cayleyMultigraph G g₁ g₂).Walk u w}
    (hp : p.IsTrail) :
    hammingNorm (cayleyWalkChain p) = p.length := by
  have hnodup : p.edges.Nodup := (Graph.Walk.isTrail_def p).mp hp
  have hfilt : (Finset.univ.filter fun e : G ⊕ G ↦ cayleyWalkChain p e ≠ 0) =
      p.edges.toFinset := by
    ext e
    simp [cayleyWalkChain_apply_of_isTrail hp]
  change (Finset.univ.filter fun e : G ⊕ G ↦ cayleyWalkChain p e ≠ 0).card = p.length
  rw [hfilt, List.toFinset_card_of_nodup hnodup, Graph.Walk.length_edges]

private lemma cayley_cycle_bound {n α : ℕ} [NeZero n]
    {c : ZMod n ⊕ ZMod n → ZMod 2}
    (hcX : c ∈ (cayleyHX (ZMod n) 1 (α : ZMod n)).checkedBy)
    (hcZ : c ∉ (cayleyHZ (ZMod n) 1 (α : ZMod n)).generatedBy) :
    minManhattanNorm (latticeSpan (vec2 n 0) (vec2 α (-1))) ≤ hammingNorm c := by
  classical
  let G_gr := cayleyMultigraph (ZMod n) (1 : ZMod n) (α : ZMod n)
  suffices h : ∀ k : ℕ, ∀ c : ZMod n ⊕ ZMod n → ZMod 2, hammingNorm c = k →
      c ∈ (cayleyHX (ZMod n) 1 (α : ZMod n)).checkedBy →
      c ∉ (cayleyHZ (ZMod n) 1 (α : ZMod n)).generatedBy →
      minManhattanNorm (latticeSpan (vec2 n 0) (vec2 α (-1))) ≤ k from
    h (hammingNorm c) c rfl hcX hcZ
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro c hck hcX hcZ
    have hc_ne : c ≠ 0 := fun h0 ↦ hcZ (h0 ▸ Submodule.zero_mem _)
    obtain ⟨e₀, he₀⟩ := Function.ne_iff.mp hc_ne
    let S : Set (ZMod n ⊕ ZMod n) := {e | c e ≠ 0}
    have hSE : S ⊆ E(G_gr) := fun _ _ ↦ by simp [G_gr]
    have hdep : G_gr.cycleMatroid.Dep S := by
      rw [Matroid.dep_iff]
      refine ⟨fun hind ↦ ?_, by simpa [Graph.cycleMatroid_ground] using hSE⟩
      rw [Matroid.cycleMatroid_eq_vectorMatroid_zmod_two G_gr,
        Matroid.vectorMatroid_indep_iff] at hind
      have hli := Fintype.linearIndependent_iff.mp hind.2
      have hsum0 : ∑ x : S, (1 : ZMod 2) • Matroid.graphIncVec G_gr x.1 = 0 := by
        ext v
        simp only [Finset.sum_apply, one_smul, Pi.zero_apply]
        have hmul0 := congrFun (Matrix.mem_checkedBy_iff.mp hcX) v
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hmul0
        have hfilt : ∑ x : S, Matroid.graphIncVec G_gr x.1 v =
            ∑ e ∈ Finset.univ.filter (fun e ↦ c e ≠ 0), Matroid.graphIncVec G_gr e v := by
          refine Finset.sum_bij (fun x _ ↦ x.1)
            (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun e he ↦ ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
        rw [hfilt]
        have heq_sum : ∑ e ∈ Finset.univ.filter (fun e ↦ c e ≠ 0), Matroid.graphIncVec G_gr e v =
            ∑ e, cayleyHX (ZMod n) 1 (α : ZMod n) v e * c e := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e ↦ c e ≠ 0)]
          have hrest : ∑ e ∈ Finset.univ.filter (fun e ↦ ¬ c e ≠ 0),
              cayleyHX (ZMod n) 1 (α : ZMod n) v e * c e = 0 :=
            Finset.sum_eq_zero fun e he ↦ by
              rw [not_not.mp (Finset.mem_filter.mp he).2, mul_zero]
          rw [hrest, add_zero]
          refine Finset.sum_congr rfl fun e he ↦ ?_
          have hce1 : c e = 1 :=
            (zmod2_cases (c e)).resolve_left (Finset.mem_filter.mp he).2
          rw [hce1, mul_one, cayleyHX_eq_graphIncVec]
        rw [heq_sum]
        exact hmul0
      exact one_ne_zero (hli (fun _ ↦ 1) hsum0 ⟨e₀, he₀⟩)
    obtain ⟨C, hCS, hCcirc⟩ := hdep.exists_isCircuit_subset
    obtain ⟨u, _, p, hp, hpC⟩ := G_gr.cycleMatroid_isCircuit_iff.mp hCcirc
    let c₁ : ZMod n ⊕ ZMod n → ZMod 2 := cayleyWalkChain p
    have hc₁X : c₁ ∈ (cayleyHX (ZMod n) 1 (α : ZMod n)).checkedBy :=
      cayleyWalkChain_mem_checkedBy 1 (α : ZMod n) p
    have hp_pos : 0 < p.length :=
      Nat.pos_of_ne_zero fun hz ↦ hp.not_nil (Graph.Walk.length_eq_zero_iff.mp hz)
    have hc₁_norm : hammingNorm c₁ = p.length :=
      hammingNorm_cayleyWalkChain_of_isTrail hp.isTrail
    have hdisj : Disjoint (Function.support c₁) (Function.support (c + c₁)) := by
      rw [Set.disjoint_left]
      intro e he1 he2
      dsimp only [c₁] at he1
      rw [Function.mem_support, cayleyWalkChain_apply_of_isTrail hp.isTrail] at he1
      have hep : e ∈ p.edges := by by_contra hnp; simp [hnp] at he1
      have heS : e ∈ S := hCS (hpC ▸ hep)
      have hce1 : c e = 1 := (zmod2_cases (c e)).resolve_left heS
      have hc1e1 : c₁ e = 1 := by simp [c₁, cayleyWalkChain_apply_of_isTrail hp.isTrail, hep]
      apply he2
      change c e + c₁ e = 0
      rw [hce1, hc1e1]
      decide
    have hsum_c : c₁ + (c + c₁) = c := by
      ext e
      change c₁ e + (c e + c₁ e) = c e
      have : c₁ e + (c e + c₁ e) = c e + (c₁ e + c₁ e) := by abel
      rw [this, zmod2_add_self, add_zero]
    have hnorm_split : k = p.length + hammingNorm (c + c₁) := by
      have h1 := TauCeti.hammingNorm_add_of_disjoint hdisj
      rw [hsum_c, hck, hc₁_norm] at h1
      exact h1
    by_cases hc₁Z : c₁ ∈ (cayleyHZ (ZMod n) 1 (α : ZMod n)).generatedBy
    · have hcc₁Z : c + c₁ ∉ (cayleyHZ (ZMod n) 1 (α : ZMod n)).generatedBy := fun hmem ↦
        hcZ (hsum_c ▸ Submodule.add_mem _ hc₁Z hmem)
      have hcc₁X : c + c₁ ∈ (cayleyHX (ZMod n) 1 (α : ZMod n)).checkedBy :=
        Submodule.add_mem _ hcX hc₁X
      have hlt : hammingNorm (c + c₁) < k := by omega
      exact (ih (hammingNorm (c + c₁)) hlt (c + c₁) rfl hcc₁X hcc₁Z).trans (by omega)
    · have hne0 : cayleyWalkEndpoint p ≠ 0 := (corollary_of_key_lemma p hc₁Z).2
      obtain ⟨hnorm_le, _, hmemL⟩ := prop_link_between_connected_cycle_and_L p
      calc
        minManhattanNorm (latticeSpan (vec2 n 0) (vec2 α (-1)))
          ≤ Combinatorics.Grid.intL1Norm (cayleyWalkEndpoint p) :=
            minManhattanNorm_le (hmemL rfl) hne0
        _ ≤ p.length := hnorm_le
        _ ≤ k := by omega

private lemma main_thm_minDist_ge_half {n α : ℕ} (hn : 6 ≤ n) (hα1 : 1 ≤ α)
    (hα2 : α ≤ n / 2) :
    minManhattanNorm (latticeSpan (vec2 n 0) (vec2 α (-1))) ≤
      (gbCSSCode n (1 + X) (1 + X ^ α)).dist := by
  have : NeZero n := ⟨by omega⟩
  have h1X : (1 + X : (ZMod 2)[X]) = 1 + X ^ 1 := by rw [pow_one]
  rw [h1X, gbTwoTerm_dist_eq_cayley, Nat.cast_one]
  have hdim_pos : 0 < (cayleyCSSCode (ZMod n) (1 : ZMod n) (α : ZMod n)).logicalDim := by
    rw [← Nat.cast_one (R := ZMod n), ← gbTwoTerm_logicalDim_eq_cayley n 1 α]
    exact gbCSSCode_logicalDim_pos (by omega)
  have hsym : (cayleyCSSCode (ZMod n) (1 : ZMod n) (α : ZMod n)).dist =
      (cayleyCSSCode (ZMod n) (1 : ZMod n) (α : ZMod n)).zDist := by
    rw [← Nat.cast_one (R := ZMod n), ← gbTwoTerm_dist_eq_cayley n 1 α,
      ← gbTwoTerm_zDist_eq_cayley n 1 α, gbCSSCode_dist_eq_zDist]
  rw [hsym, le_zDist_iff hdim_pos]
  intro c hcX hcZ
  rw [QuantumCoding.CSSCode.zNormalizerCode_def, cayleyCSSCode_def, cssCode_hX] at hcX
  rw [QuantumCoding.CSSCode.zStabilizerCode_def, cayleyCSSCode_def, cssCode_hZ] at hcZ
  by_cases ha1 : α = 1
  · subst ha1
    have huL : vec2 1 (-1) ∈ latticeSpan (vec2 n 0) (vec2 (1 : ℕ) (-1)) := by
      rw [mem_latticeSpan_iff]
      exact ⟨0, 1, by simp⟩
    have hu0 : vec2 1 (-1) ≠ 0 := by
      intro h; have := congrFun h 0; simp at this
    calc
      minManhattanNorm (latticeSpan (vec2 n 0) (vec2 (1 : ℕ) (-1)))
        ≤ Combinatorics.Grid.intL1Norm (vec2 1 (-1)) := minManhattanNorm_le huL hu0
      _ = 2 := by rw [intL1Norm_vec2]; decide
      _ ≤ hammingNorm c := two_le_hammingNorm_cayley hn le_rfl (by omega) hcX hcZ
  · by_cases ha_half : 2 * α = n
    · have huL : vec2 0 (-2) ∈ latticeSpan (vec2 n 0) (vec2 α (-1)) := by
        rw [mem_latticeSpan_iff]
        refine ⟨-1, 2, ?_⟩
        ext i; fin_cases i
        · simp; omega
        · simp
      have hu0 : vec2 0 (-2) ≠ 0 := by
        intro h; have := congrFun h 1; simp at this
      calc
        minManhattanNorm (latticeSpan (vec2 n 0) (vec2 α (-1)))
          ≤ Combinatorics.Grid.intL1Norm (vec2 0 (-2)) := minManhattanNorm_le huL hu0
        _ = 2 := by rw [intL1Norm_vec2]; decide
        _ ≤ hammingNorm c := two_le_hammingNorm_cayley hn hα1 (by omega) hcX hcZ
    · exact cayley_cycle_bound hcX hcZ

/-- **Theorem 2.2** (`THM:MAIN_THM`, `L528–539`): for $n \ge 6$ and $1 \le \alpha \le n - 1$,
the minimum distance of the Generalized Bicycle code $GB(1 + X, 1 + X^\alpha, n)$ is bounded
below by the shortest non-zero Manhattan norm $\lambda(\mathcal{L})$ of
$\mathcal{L} = \mathbb{Z}(n, 0) \oplus \mathbb{Z}(\alpha, -1)$. -/
theorem main_thm_minDist_ge {n α : ℕ} (hn : 6 ≤ n) (hα1 : 1 ≤ α) (hα2 : α ≤ n - 1) :
    minManhattanNorm (latticeSpan (vec2 n 0) (vec2 α (-1))) ≤
      (gbCSSCode n (1 + X) (1 + X ^ α)).dist := by
  by_cases hle : α ≤ n / 2
  · exact main_thm_minDist_ge_half hn hα1 hle
  · rw [minManhattanNorm_symm_sub (by omega), gbCSSCode_dist_symm_sub (by omega) (by omega)]
    exact main_thm_minDist_ge_half hn (by omega) (by omega)

/-- **Corollary 2.3** (`corollary: corollary of main thm`, `L545–557`): for $n > \max(6, u, v)$
with $\gcd(u, n) = 1$, the minimum distance of $GB(1 + X^u, 1 + X^v, n)$ is at least
$\lambda(\mathbb{Z}(n, 0) \oplus \mathbb{Z}(\alpha, -1))$ where
$\alpha = (u \bmod n)^{-1} (v \bmod n) \in \{0, \dots, n - 1\}$. -/
theorem corollary_of_main_thm {n u v : ℕ} (hn : max 6 (max u v) < n) (hu : Nat.Coprime u n) :
    minManhattanNorm
      (latticeSpan (vec2 n 0)
        (vec2 (((ZMod.unitOfCoprime u hu)⁻¹ * (v : ZMod n)).val) (-1))) ≤
      (gbCSSCode n (1 + X ^ u) (1 + X ^ v)).dist := by
  have hn6 : 6 < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hv_lt : v < n :=
    lt_of_le_of_lt ((le_max_right u v).trans (le_max_right 6 (max u v))) hn
  have : NeZero n := ⟨by omega⟩
  set α : ℕ := ((ZMod.unitOfCoprime u hu)⁻¹ * (v : ZMod n)).val
  rcases Nat.eq_zero_or_pos v with rfl | hv_pos
  · have hα0 : α = 0 := by simp [α]
    rw [hα0]
    have huL : vec2 0 (-1) ∈ latticeSpan (vec2 n 0) (vec2 (0 : ℕ) (-1)) := by
      rw [mem_latticeSpan_iff]
      exact ⟨0, 1, by simp⟩
    have hu0 : vec2 0 (-1) ≠ 0 := by
      intro h; have := congrFun h 1; simp at this
    have hle1 : minManhattanNorm (latticeSpan (vec2 n 0) (vec2 (0 : ℕ) (-1))) ≤ 1 := by
      calc
        minManhattanNorm (latticeSpan (vec2 n 0) (vec2 (0 : ℕ) (-1)))
          ≤ Combinatorics.Grid.intL1Norm (vec2 0 (-1)) := minManhattanNorm_le huL hu0
        _ = 1 := by rw [intL1Norm_vec2]; decide
    exact hle1.trans (Nat.succ_le_of_lt
      (QuantumCoding.CSSCode.dist_pos_of_logicalDim_pos (gbCSSCode_logicalDim_pos (by omega))))
  · have hv_zmod_ne : (v : ZMod n) ≠ 0 := natCast_zmod_ne_zero hv_pos hv_lt
    have hprod_ne : (((ZMod.unitOfCoprime u hu)⁻¹ : (ZMod n)ˣ) : ZMod n) * (v : ZMod n) ≠ 0 := by
      intro h0
      have h1 := congrArg ((ZMod.unitOfCoprime u hu : ZMod n) * ·) h0
      rw [Units.mul_inv_cancel_left, mul_zero] at h1
      exact hv_zmod_ne h1
    have hα_pos : 1 ≤ α := by
      by_contra h0
      have hval0 : α = 0 := by omega
      exact hprod_ne ((ZMod.val_eq_zero _).mp hval0)
    have hα_le : α ≤ n - 1 := by
      have hlt : α < n := ZMod.val_lt _
      omega
    have hfrob := (prop_equivalent_GB_codes_frobenius (n := n) (1 + X) (1 + X ^ α) u hu).2
    have hcompA : (1 + X : (ZMod 2)[X]).comp (X ^ u) = 1 + X ^ u := by
      rw [Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp]
    have hcompB : (1 + X ^ α : (ZMod 2)[X]).comp (X ^ u) = 1 + X ^ (u * α) := by
      rw [Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_pow_comp, ← pow_mul]
    have huα_mod : (u * α) % n = v := by
      have hz : ((u * α : ℕ) : ZMod n) = (v : ZMod n) := by
        calc
          ((u * α : ℕ) : ZMod n) = (u : ZMod n) * (α : ZMod n) := Nat.cast_mul u α
          _ = (ZMod.unitOfCoprime u hu : ZMod n) *
                ((((ZMod.unitOfCoprime u hu)⁻¹ : (ZMod n)ˣ) : ZMod n) * (v : ZMod n)) := by
              rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
          _ = (v : ZMod n) := Units.mul_inv_cancel_left (ZMod.unitOfCoprime u hu) (v : ZMod n)
      have hval := congrArg ZMod.val hz
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hv_lt] at hval
    have hcircB : circulantPoly n (1 + X ^ (u * α)) = circulantPoly n (1 + X ^ v) := by
      rw [circulantPoly_add, circulantPoly_one, circulantPoly_pow, circulantPoly_X,
        circulantShift_pow_eq_mod n (u * α), huα_mod,
        circulantPoly_add, circulantPoly_one, circulantPoly_pow, circulantPoly_X]
    have hcode : gbCSSCode n ((1 + X).comp (X ^ u)) ((1 + X ^ α).comp (X ^ u)) =
        gbCSSCode n (1 + X ^ u) (1 + X ^ v) := by
      rw [hcompA, hcompB, gbCSSCode_def, gbCSSCode_def,
        gbHX_def, gbHX_def, gbHZ_def, gbHZ_def, hcircB]
    rw [hcode] at hfrob
    rw [hfrob]
    exact main_thm_minDist_ge (by omega) hα_pos hα_le

end

end Papers.arxiv_2507_21237
