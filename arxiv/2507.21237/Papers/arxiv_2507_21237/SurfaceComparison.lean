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

public import Papers.arxiv_2507_21237.Equivalence
public import Papers.arxiv_2507_21237.Connectivity

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparison of Optimal `(2,2)`-GB Codes With Weight-4 2D Surface Codes

This module formalizes the CGP-equivalence invariance properties (`L1123`) and the surface-code
comparison results of Section 5 (`L1765–2342`) of Arnault, Gaborit, and Saussay, *"(2,2)-GB
Codes: Classification and Comparison With Weight-4 Surface Codes"* (`arXiv:2507.21237v1`):

1. **Stabilizer conjugation and Hilbert-space dimension invariance (`L1123`)**:
   `qubitPermOp_conj_pauliOp` and `IsHilbertCGPEquiv.finrank_eq`.
2. **Graph-to-group rigidity and non-CGP-equivalence (`L1765–2056`)**:
   - `addEquiv_of_cayley_torus_graphIso`: every multigraph isomorphism between
     `cayleyMultigraph (ZMod N) 1 α` and `torusCayleyGraph L` under the non-degeneracy conditions
     induces an additive group isomorphism `ZMod N ≃+ ((Fin 2 → ℤ) ⧸ L)`.
   - `prop_kitaev_pair_not_cgp_equiv_gb` (`prop: kitaev pair pas eq a un GB`, `L1765–1772`): for
     every $r \ge 3$, the optimal even-distance 2D surface code on
     $\mathbb{Z}(r, r) \oplus \mathbb{Z}(r, -r)$ and $GB(1 + X, 1 + X^{2r - 1}, 2r^2)$ are not
     CGP-equivalent.
   - `prop_kitaev_standard_not_cgp_equiv_gb` (`prop: kitaev standard pas eq a un GB`, `L2020–2027`)
     and `kitaev_standard_not_cgp_equiv_gb_of_three_le` (`L2763`): for every $n \ge 3$, the standard
     Kitaev toric code on $\mathbb{Z}(n, 0) \oplus \mathbb{Z}(0, n)$ and $GB(1 + X, 1 + X^n, n^2)$
     are not CGP-equivalent.
3. **Odd-distance 2D surface-code equivalence (`L2059–2342`)**:
   - `prop_kitaev_impair_cgp_equiv_gb` (`prop: kitaev_impair eq a un GB`, `L2059–2066`),
     `prop_kitaev_impair_std_cgp_equiv_gb`, and `cor_kitaev_impair_quantum_equiv_gb`: for every
     $t \ge 1$, the optimal odd-distance 2D surface code and
     $GB(1 + X, 1 + X^{2t + 1}, t^2 + (t + 1)^2)$ are CGP-equivalent, Hilbert-space
     CGP-equivalent, and general unitary quantum-code equivalent.
-/

namespace Papers.arxiv_2507_21237

public section

open QuantumInformation Matrix Polynomial
open scoped Graph

/-! ### 1. Pauli Conjugation and Hilbert-Space Dimension Invariance (`L1123`) -/

section CGPEquivInvariance

/-- Conjugating $i^m X^{\mathbf{u}} Z^{\mathbf{v}}$ by $\mathbf{P}_\phi$ permutes the Pauli
supports to $i^m X^{\mathbf{u} \circ \phi} Z^{\mathbf{v} \circ \phi}$ (`L1123`). -/
theorem qubitPermOp_conj_pauliOp {n : ℕ} (φ : Equiv.Perm (Fin n)) (m : ZMod 4)
    (u v : Fin n → ZMod 2) :
    (qubitPermOp φ).toLinearMap ∘ₗ pauliOp m u v ∘ₗ (qubitPermOp φ).symm.toLinearMap =
      pauliOp m (u ∘ φ) (v ∘ φ) := by
  rw [pauliOp_def, pauliOp_def, LinearMap.smul_comp, LinearMap.comp_smul]
  congr 1
  have hid : (qubitPermOp φ).symm.toLinearMap ∘ₗ (qubitPermOp φ).toLinearMap = LinearMap.id :=
    LinearMap.ext (qubitPermOp φ).symm_apply_apply
  calc
    (qubitPermOp φ).toLinearMap ∘ₗ (pauliXProd u ∘ₗ pauliZProd v) ∘ₗ
        (qubitPermOp φ).symm.toLinearMap
        = (qubitPermOp φ).toLinearMap ∘ₗ
            (pauliXProd u ∘ₗ (LinearMap.id ∘ₗ pauliZProd v)) ∘ₗ
            (qubitPermOp φ).symm.toLinearMap := by
          rw [LinearMap.id_comp]
    _ = (qubitPermOp φ).toLinearMap ∘ₗ
            (pauliXProd u ∘ₗ
              (((qubitPermOp φ).symm.toLinearMap ∘ₗ (qubitPermOp φ).toLinearMap) ∘ₗ
                pauliZProd v)) ∘ₗ (qubitPermOp φ).symm.toLinearMap := by
          rw [← hid]
    _ = ((qubitPermOp φ).toLinearMap ∘ₗ pauliXProd u ∘ₗ (qubitPermOp φ).symm.toLinearMap) ∘ₗ
          ((qubitPermOp φ).toLinearMap ∘ₗ pauliZProd v ∘ₗ (qubitPermOp φ).symm.toLinearMap) := by
        simp only [LinearMap.comp_assoc]
    _ = pauliXProd (u ∘ φ) ∘ₗ pauliZProd (v ∘ φ) := by
        rw [qubitPermOp_conj_pauliXProd, qubitPermOp_conj_pauliZProd]

/-- Hilbert-space CGP equivalence preserves complex Hilbert-space dimension (`L1123`). -/
theorem IsHilbertCGPEquiv.finrank_eq {n : ℕ} {Q₁ Q₂ : Submodule ℂ (QubitSpace n)}
    (h : IsHilbertCGPEquiv Q₁ Q₂) : Module.finrank ℂ Q₁ = Module.finrank ℂ Q₂ :=
  h.isGeneralQuantumEquiv.finrank_eq

end CGPEquivInvariance

/-! ### 2. Graph-to-Group Rigidity and Non-CGP-Equivalence (`L1765–1970`, `L2020–2056`) -/

section NonEquivalence

private lemma natCast_zmod_ne_zero {N k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < N) :
    (k : ZMod N) ≠ 0 := fun h0 ↦ by
  have hv := congrArg ZMod.val h0
  rw [ZMod.val_natCast_of_lt hk2, ZMod.val_zero] at hv
  omega

private lemma not_nonempty_addEquiv_zmod_of_nsmul_zero {N m : ℕ}
    {Q : Type*} [AddCommGroup Q] (hm1 : 1 ≤ m) (hmN : m < N) (hann : ∀ q : Q, m • q = 0) :
    ¬ Nonempty (ZMod N ≃+ Q) := by
  rintro ⟨φ⟩
  have hφ : φ ((m : ZMod N)) = φ 0 := by rw [map_zero, ← nsmul_one m, map_nsmul, hann (φ 1)]
  exact natCast_zmod_ne_zero hm1 hmN (φ.injective hφ)

private lemma cayley_graphIso_adj_iff {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {g₁ g₂ : G} {h₁ h₂ : H}
    (iso : Graph.Iso (cayleyMultigraph G g₁ g₂) (cayleyMultigraph H h₁ h₂)) (x y : G) :
    (cayleyMultigraph G g₁ g₂).Adj x y ↔
      (cayleyMultigraph H h₁ h₂).Adj (iso.vertexEquiv ⟨x, Set.mem_univ x⟩).1
        (iso.vertexEquiv ⟨y, Set.mem_univ y⟩).1 := by
  refine ⟨fun ⟨e, he⟩ ↦ ⟨(iso.edgeEquiv ⟨e, he.edge_mem⟩).1,
      (iso.map_isLink_iff ⟨e, he.edge_mem⟩ ⟨x, Set.mem_univ x⟩ ⟨y, Set.mem_univ y⟩).mpr he⟩, ?_⟩
  rintro ⟨e', he'⟩
  let c := iso.edgeEquiv.symm ⟨e', he'.edge_mem⟩
  have hc' : (cayleyMultigraph H h₁ h₂).IsLink (iso.edgeEquiv c).1
      (iso.vertexEquiv ⟨x, Set.mem_univ x⟩).1 (iso.vertexEquiv ⟨y, Set.mem_univ y⟩).1 := by
    rw [Equiv.apply_symm_apply]; exact he'
  exact ⟨c.1, (iso.map_isLink_iff c ⟨x, Set.mem_univ x⟩ ⟨y, Set.mem_univ y⟩).mp hc'⟩

private lemma torus_cgp_equiv_cayley_graph_iso {G : Type*} [AddCommGroup G] [Finite G]
    [DecidableEq G] {g₁ g₂ : G} {L : AddSubgroup (Fin 2 → ℤ)}
    (hconnL : (torusCayleyGraph L).IsLooplessThreeConn)
    (hconnG : (cayleyMultigraph G g₁ g₂).IsLooplessThreeConn)
    (hcgp : IsCGPEquiv (torusHX L) (torusHZ L) (cayleyHX G g₁ g₂) (cayleyHZ G g₁ g₂)) :
    Nonempty (Graph.Iso (cayleyMultigraph G g₁ g₂) (torusCayleyGraph L)) := by
  classical
  have hcard := hconnL.four_le_ncard_vertexSet
  change 4 ≤ V(cayleyMultigraph ((Fin 2 → ℤ) ⧸ L) (torusGen1 L) (torusGen2 L)).ncard at hcard
  rw [vertexSet_cayleyMultigraph] at hcard
  have : Finite ((Fin 2 → ℤ) ⧸ L) :=
    Set.finite_univ_iff.mp (Set.finite_of_ncard_ne_zero (by omega))
  rw [torusHX_eq_cayleyHX L, torusHZ_eq_cayleyHZ L] at hcgp
  exact cayley_cgp_equiv_graph_iso hconnG hconnL hcgp.symm

/-- **First Step of Proposition 5.2 / 5.3** (`L1794–1949`): under the non-degeneracy conditions on
the torus lattice $L \subseteq \mathbb{Z}^2$ and the cyclic generator
$\alpha \in \mathbb{Z}/N\mathbb{Z}$, every multigraph isomorphism between
`cayleyMultigraph (ZMod N) 1 α` and `torusCayleyGraph L` induces an additive group isomorphism
`ZMod N ≃+ ((Fin 2 → ℤ) ⧸ L)`. -/
theorem addEquiv_of_cayley_torus_graphIso {N : ℕ} [NeZero N] {α : ZMod N}
    {L : AddSubgroup (Fin 2 → ℤ)} (hL1 : vec2 1 1 ∉ L) (hL2 : vec2 1 (-1) ∉ L)
    (h2 : (2 : ZMod N) ≠ 0) (h4 : (4 : ZMod N) ≠ 0)
    (hαm3 : α - 3 ≠ 0) (hαp3 : α + 3 ≠ 0) (h2αm2 : 2 * α - 2 ≠ 0) (h2αp2 : 2 * α + 2 ≠ 0)
    (iso : Graph.Iso (cayleyMultigraph (ZMod N) 1 α) (torusCayleyGraph L)) :
    Nonempty (ZMod N ≃+ ((Fin 2 → ℤ) ⧸ L)) := by
  set Q := (Fin 2 → ℤ) ⧸ L
  let h : ZMod N ≃ Q :=
    (Equiv.Set.univ (ZMod N)).symm.trans (iso.vertexEquiv.trans (Equiv.Set.univ Q))
  have hadj_h : ∀ x y : ZMod N,
      (cayleyMultigraph (ZMod N) 1 α).Adj x y ↔ (torusCayleyGraph L).Adj (h x) (h y) :=
    cayley_graphIso_adj_iff iso
  let ψ : ZMod N ≃ Q :=
    { toFun := fun x ↦ h x - h 0, invFun := fun q ↦ h.symm (q + h 0)
      left_inv := fun x ↦ by simp, right_inv := fun q ↦ by simp }
  have hψ0 : ψ 0 = 0 := sub_self (h 0)
  have hadj_ψ : ∀ x y : ZMod N,
      (cayleyMultigraph (ZMod N) 1 α).Adj x y ↔ (torusCayleyGraph L).Adj (ψ x) (ψ y) := by
    intro x y; rw [hadj_h x y]
    change (cayleyMultigraph Q (torusGen1 L) (torusGen2 L)).Adj (h x) (h y) ↔
      (cayleyMultigraph Q (torusGen1 L) (torusGen2 L)).Adj (h x - h 0) (h y - h 0)
    rw [cayleyMultigraph_adj_iff, cayleyMultigraph_adj_iff]
    have htr : ∀ g : Q, (h y = h x + g ↔ h y - h 0 = (h x - h 0) + g) ∧
        (h y = h x - g ↔ h y - h 0 = (h x - h 0) - g) := fun g ↦
      ⟨⟨fun heq ↦ by rw [heq]; abel,
          fun heq ↦ by rw [show h y = (h y - h 0) + h 0 by abel, heq]; abel⟩,
        ⟨fun heq ↦ by rw [heq]; abel,
          fun heq ↦ by rw [show h y = (h y - h 0) + h 0 by abel, heq]; abel⟩⟩
    rw [(htr (torusGen1 L)).1, (htr (torusGen1 L)).2,
      (htr (torusGen2 L)).1, (htr (torusGen2 L)).2]
  let e₁ : Q := torusGen1 L; let e₂ : Q := torusGen2 L
  have he1_ne_e2 : e₁ ≠ e₂ := fun hEq ↦ hL2 (by simpa using QuotientAddGroup.eq.mp hEq.symm)
  have he1_ne_nege2 : e₁ ≠ -e₂ := fun hEq ↦ hL1 (by simpa using QuotientAddGroup.eq.mp hEq.symm)
  let U : Q := ψ 1
  have hU_cases : U = e₁ ∨ U = -e₁ ∨ U = e₂ ∨ U = -e₂ := by
    have hadjU := (hadj_ψ 0 1).mp ((cayleyMultigraph_adj_iff ..).mpr (Or.inl (zero_add 1).symm))
    change (cayleyMultigraph Q e₁ e₂).Adj (ψ 0) U at hadjU
    rw [hψ0, cayleyMultigraph_adj_iff] at hadjU; simpa using hadjU
  obtain ⟨V, hUV_ne, hUV_neg_ne, hadj_UV⟩ :
      ∃ V : Q, U ≠ V ∧ U ≠ -V ∧ ∀ q₁ q₂ : Q,
        (torusCayleyGraph L).Adj q₁ q₂ ↔
          q₂ = q₁ + U ∨ q₂ = q₁ - U ∨ q₂ = q₁ + V ∨ q₂ = q₁ - V := by
    rcases hU_cases with hU | hU | hU | hU
    · refine ⟨e₂, hU ▸ he1_ne_e2, hU ▸ he1_ne_nege2, fun q₁ q₂ ↦ ?_⟩
      change (cayleyMultigraph Q e₁ e₂).Adj q₁ q₂ ↔ _; rw [cayleyMultigraph_adj_iff, hU]
    · refine ⟨e₂, fun hEq ↦ he1_ne_nege2 (neg_eq_iff_eq_neg.mp (hU ▸ hEq)),
        fun hEq ↦ he1_ne_e2 (neg_inj.mp (hU ▸ hEq)), fun q₁ q₂ ↦ ?_⟩
      change (cayleyMultigraph Q e₁ e₂).Adj q₁ q₂ ↔ _
      rw [cayleyMultigraph_adj_iff, hU, sub_neg_eq_add]; tauto
    · refine ⟨e₁, hU ▸ he1_ne_e2.symm,
        fun hEq ↦ he1_ne_nege2 (neg_eq_iff_eq_neg.mp (hU ▸ hEq).symm), fun q₁ q₂ ↦ ?_⟩
      change (cayleyMultigraph Q e₁ e₂).Adj q₁ q₂ ↔ _; rw [cayleyMultigraph_adj_iff, hU]; tauto
    · refine ⟨e₁, fun hEq ↦ he1_ne_nege2 (hU ▸ hEq).symm,
        fun hEq ↦ he1_ne_e2.symm (neg_inj.mp (hU ▸ hEq)), fun q₁ q₂ ↦ ?_⟩
      change (cayleyMultigraph Q e₁ e₂).Adj q₁ q₂ ↔ _
      rw [cayleyMultigraph_adj_iff, hU, sub_neg_eq_add]; tauto
  have hind : ∀ k : ℕ, ψ (k : ZMod N) = k • U := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | n
      · simpa using hψ0
      · simp [U]
      · set k₀ : ℕ := n + 1
        have ih_k : ψ (k₀ : ZMod N) = k₀ • U := ih k₀ (Nat.lt_succ_self k₀)
        have ih_prev : ψ (n : ZMod N) = n • U := ih n (by omega)
        have hadj_step : (cayleyMultigraph (ZMod N) 1 α).Adj (k₀ : ZMod N)
            ((k₀ + 1 : ℕ) : ZMod N) :=
          (cayleyMultigraph_adj_iff ..).mpr (Or.inl (by push_cast; rfl))
        have hadj_img := (hadj_UV _ _).mp ((hadj_ψ _ _).mp hadj_step)
        rw [ih_k] at hadj_img
        have not_V_step : ∀ W₀ : Q, W₀ = V ∨ W₀ = -V →
            ψ ((k₀ + 1 : ℕ) : ZMod N) ≠ k₀ • U + W₀ := by
          intro W₀ hW₀ hEq
          let W : Q := n • U + W₀; let T : ZMod N := ψ.symm W
          have hψT : ψ T = W := ψ.apply_symm_apply W
          have hadj_prev_W : (torusCayleyGraph L).Adj (ψ (n : ZMod N)) (ψ T) := by
            rw [ih_prev, hψT, hadj_UV]
            rcases hW₀ with rfl | rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (sub_eq_add_neg _ _).symm))
          have hadj_next_W : (torusCayleyGraph L).Adj (ψ ((k₀ + 1 : ℕ) : ZMod N)) (ψ T) := by
            rw [hEq, hψT, hadj_UV]; right; left
            change n • U + W₀ = ((n + 1) • U + W₀) - U; rw [add_nsmul, one_nsmul]; abel
          have hT_prev := (cayleyMultigraph_adj_iff ..).mp ((hadj_ψ _ _).mpr hadj_prev_W)
          have hT_next := (cayleyMultigraph_adj_iff ..).mp ((hadj_ψ _ _).mpr hadj_next_W)
          have hn_cast : (n : ZMod N) = (k₀ : ZMod N) - 1 := by
            change (n : ZMod N) = ((n + 1 : ℕ) : ZMod N) - 1; push_cast; ring
          rw [hn_cast] at hT_prev
          rw [show ((k₀ + 1 : ℕ) : ZMod N) = (k₀ : ZMod N) + 1 by push_cast; rfl] at hT_next
          have hT_ne_k : T ≠ (k₀ : ZMod N) := fun hTk ↦ by
            have hEqQ : n • U + W₀ = (n + 1) • U := hψT.symm.trans ((congrArg ψ hTk).trans ih_k)
            rw [add_nsmul, one_nsmul] at hEqQ
            have hWU : W₀ = U := add_left_cancel hEqQ
            rcases hW₀ with rfl | rfl
            · exact hUV_ne hWU.symm
            · exact hUV_neg_ne hWU.symm
          rcases hT_prev with h1 | h1 | h1 | h1
          · exact hT_ne_k (by rw [h1]; abel)
          · rcases hT_next with h2' | h2' | h2' | h2'
            · exact h4 (by linear_combination h1 - h2')
            · exact hT_ne_k (by rw [h2']; abel)
            · exact hαp3 (by linear_combination h1 - h2')
            · exact hαm3 (by linear_combination h2' - h1)
          · rcases hT_next with h2' | h2' | h2' | h2'
            · exact hαm3 (by linear_combination h2' - h1)
            · exact hT_ne_k (by rw [h2']; abel)
            · exact h2 (by linear_combination h1 - h2')
            · exact h2αm2 (by linear_combination h2' - h1)
          · rcases hT_next with h2' | h2' | h2' | h2'
            · exact hαp3 (by linear_combination h1 - h2')
            · exact hT_ne_k (by rw [h2']; abel)
            · exact h2αp2 (by linear_combination h1 - h2')
            · exact h2 (by linear_combination h1 - h2')
        rcases hadj_img with h1 | h1 | h1 | h1
        · rw [h1, add_nsmul U k₀ 1, one_nsmul]
        · exfalso
          have hsub_U : k₀ • U - U = n • U := by
            change (n + 1) • U - U = n • U; rw [add_nsmul, one_nsmul, add_sub_cancel_right]
          rw [hsub_U, ← ih_prev] at h1
          have heq_z : ((n + 2 : ℕ) : ZMod N) = (n : ZMod N) := ψ.injective h1
          exact h2 (by push_cast at heq_z; linear_combination heq_z)
        · exact False.elim (not_V_step V (Or.inl rfl) h1)
        · exact False.elim (not_V_step (-V) (Or.inr rfl) (by rwa [← sub_eq_add_neg]))
  have hmod_U : ∀ a b : ℕ, (a : ZMod N) = (b : ZMod N) → a • U = b • U := fun a b hab ↦ by
    have h1 := hind a; rw [hab] at h1; exact h1.symm.trans (hind b)
  refine ⟨{ ψ with
    map_add' := fun x y ↦ by
      have hx : (x.val : ZMod N) = x := ZMod.natCast_zmod_val x
      have hy : (y.val : ZMod N) = y := ZMod.natCast_zmod_val y
      calc
        ψ (x + y) = ((x + y).val) • U := by
          conv_lhs => rw [← ZMod.natCast_zmod_val (x + y)]
          exact hind (x + y).val
        _ = (x.val + y.val) • U := hmod_U _ _ (by rw [ZMod.natCast_zmod_val, Nat.cast_add, hx, hy])
        _ = x.val • U + y.val • U := add_nsmul U x.val y.val
        _ = ψ x + ψ y := by rw [← hind x.val, ← hind y.val, hx, hy] }⟩

/-- **Second Step of Proposition 5.2** (`L1950–1964`): for $r \ge 2$, every element of
$\mathbb{Z}^2 / \Lambda_{\mathrm{even}}(r)$ has additive order dividing $2r < 2r^2$, so
$\mathbb{Z}/2r^2\mathbb{Z}$ is not isomorphic to $\mathbb{Z}^2 / \Lambda_{\mathrm{even}}(r)$. -/
theorem not_nonempty_addEquiv_ZMod_bd07EvenLattice {r : ℕ} (hr : 2 ≤ r) :
    ¬ Nonempty (ZMod (2 * r ^ 2) ≃+ ((Fin 2 → ℤ) ⧸ bd07EvenLattice r)) := by
  refine not_nonempty_addEquiv_zmod_of_nsmul_zero (m := 2 * r) (by omega) (by nlinarith) fun q ↦ ?_
  refine QuotientAddGroup.induction_on q fun w ↦ ?_
  change QuotientAddGroup.mk ((2 * r) • w) = QuotientAddGroup.mk 0
  apply QuotientAddGroup.eq.mpr; rw [add_zero, AddSubgroup.neg_mem_iff]
  change (2 * r) • w ∈ latticeSpan (vec2 r r) (vec2 r (-r))
  refine (mem_latticeSpan_iff _ _ _).mpr ⟨w 0 + w 1, w 0 - w 1, ?_⟩
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Pi.smul_apply, nsmul_eq_mul, vec2_zsmul, vec2_add,
      vec2_zero_idx, vec2_one_idx] <;> push_cast <;> ring

theorem prop_kitaev_pair_not_cgp_equiv_cayley {r : ℕ} (hr : 3 ≤ r) :
    ¬ IsCGPEquiv (torusHX (bd07EvenLattice r)) (torusHZ (bd07EvenLattice r))
      (cayleyHX (ZMod (2 * r ^ 2)) 1 ((2 * r - 1 : ℕ) : ZMod (2 * r ^ 2)))
      (cayleyHZ (ZMod (2 * r ^ 2)) 1 ((2 * r - 1 : ℕ) : ZMod (2 * r ^ 2))) := by
  intro hcgp
  have hr2 : 4 * r < 2 * r ^ 2 := by nlinarith
  have : NeZero (2 * r ^ 2) := ⟨by omega⟩
  obtain ⟨iso⟩ := torus_cgp_equiv_cayley_graph_iso
    (lemma_2D_surface_pair_three_connected hr) (lemma_ZMod_2r2_three_connected hr) hcgp
  have hnotL : ∀ s : ℤ, vec2 1 s ∉ bd07EvenLattice r := fun s hmem ↦ by
    change vec2 1 s ∈ latticeSpan (vec2 r r) (vec2 r (-r)) at hmem
    rcases (mem_latticeSpan_iff _ _ _).mp hmem with ⟨x, y, hxy⟩
    have h0 := congrFun hxy 0; simp only [vec2_zsmul, vec2_add, vec2_zero_idx] at h0
    have hle : (r : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one ⟨x + y, by linarith⟩
    omega
  let α : ZMod (2 * r ^ 2) := ((2 * r - 1 : ℕ) : ZMod (2 * r ^ 2))
  have hαm3 : α - 3 = ((2 * r - 4 : ℕ) : ZMod (2 * r ^ 2)) := by
    rw [show α = (((2 * r - 4) + 3 : ℕ) : ZMod (2 * r ^ 2)) from congrArg Nat.cast (by omega)]
    push_cast; ring
  have hαp3 : α + 3 = ((2 * r + 2 : ℕ) : ZMod (2 * r ^ 2)) := by
    rw [← congrArg (Nat.cast : ℕ → ZMod (2 * r ^ 2)) (show (2 * r - 1) + 3 = 2 * r + 2 by omega)]
    dsimp only [α]; push_cast; ring
  have h2αm2 : 2 * α - 2 = ((4 * r - 4 : ℕ) : ZMod (2 * r ^ 2)) := by
    have hmul : 2 * α = (((4 * r - 4) + 2 : ℕ) : ZMod (2 * r ^ 2)) := by
      rw [← congrArg (Nat.cast : ℕ → ZMod (2 * r ^ 2))
        (show 2 * (2 * r - 1) = (4 * r - 4) + 2 by omega)]
      dsimp only [α]; push_cast; ring
    rw [hmul]; push_cast; ring
  have h2αp2 : 2 * α + 2 = ((4 * r : ℕ) : ZMod (2 * r ^ 2)) := by
    rw [← congrArg (Nat.cast : ℕ → ZMod (2 * r ^ 2)) (show 2 * (2 * r - 1) + 2 = 4 * r by omega)]
    dsimp only [α]; push_cast; ring
  exact not_nonempty_addEquiv_ZMod_bd07EvenLattice (by omega)
    (addEquiv_of_cayley_torus_graphIso (hnotL 1) (hnotL (-1))
      (by exact_mod_cast natCast_zmod_ne_zero (N := 2 * r ^ 2) (k := 2) (by omega) (by omega))
      (by exact_mod_cast natCast_zmod_ne_zero (N := 2 * r ^ 2) (k := 4) (by omega) (by omega))
      (hαm3 ▸ natCast_zmod_ne_zero (by omega) (by omega))
      (hαp3 ▸ natCast_zmod_ne_zero (by omega) (by omega))
      (h2αm2 ▸ natCast_zmod_ne_zero (by omega) (by omega))
      (h2αp2 ▸ natCast_zmod_ne_zero (by omega) (by omega)) iso)

/-- **Proposition 5.2** (`L1765–1772`, ): for every
$r \ge 3$, the optimal even-distance 2D surface code on $\mathbb{Z}(r, r) \oplus \mathbb{Z}(r, -r)$
and $GB(1 + X, 1 + X^{2r - 1}, 2r^2)$ are not CGP-equivalent. -/
theorem prop_kitaev_pair_not_cgp_equiv_gb {r : ℕ} (hr : 3 ≤ r) :
    ¬ IsCGPEquiv (torusHX (bd07EvenLattice r)) (torusHZ (bd07EvenLattice r))
      (gbHX (2 * r ^ 2) (1 + X) (1 + X ^ (2 * r - 1)))
      (gbHZ (2 * r ^ 2) (1 + X) (1 + X ^ (2 * r - 1))) := by
  have : NeZero (2 * r ^ 2) := ⟨by nlinarith⟩
  exact fun h ↦ prop_kitaev_pair_not_cgp_equiv_cayley hr
    (h.trans (gbOnePlusX_isCGPEquiv_cayley (2 * r ^ 2) (2 * r - 1)))

/-- **Second Step of Proposition 5.3** (`L2044–2054`): for $n \ge 2$, every element of
$\mathbb{Z}^2 / \Lambda_{\mathrm{Kitaev}}(n)$ has additive order dividing $n < n^2$, so
$\mathbb{Z}/n^2\mathbb{Z}$ is not isomorphic to $\mathbb{Z}^2 / \Lambda_{\mathrm{Kitaev}}(n)$. -/
theorem not_nonempty_addEquiv_ZMod_kitaevLattice {n : ℕ} (hn : 2 ≤ n) :
    ¬ Nonempty (ZMod (n ^ 2) ≃+ ((Fin 2 → ℤ) ⧸ kitaevLattice n)) := by
  refine not_nonempty_addEquiv_zmod_of_nsmul_zero (m := n) (by omega) (by nlinarith) fun q ↦ ?_
  refine QuotientAddGroup.induction_on q fun w ↦ ?_
  change QuotientAddGroup.mk (n • w) = QuotientAddGroup.mk 0
  apply QuotientAddGroup.eq.mpr; rw [add_zero, AddSubgroup.neg_mem_iff]
  change n • w ∈ latticeSpan (vec2 n 0) (vec2 0 n)
  refine (mem_latticeSpan_iff _ _ _).mpr ⟨w 0, w 1, ?_⟩
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Pi.smul_apply, nsmul_eq_mul, vec2_zsmul, vec2_add,
      vec2_zero_idx, vec2_one_idx, mul_zero, add_zero, zero_add] <;> ring

theorem prop_kitaev_standard_not_cgp_equiv_cayley {n : ℕ} (hn : 4 ≤ n) :
    ¬ IsCGPEquiv (torusHX (kitaevLattice n)) (torusHZ (kitaevLattice n))
      (cayleyHX (ZMod (n ^ 2)) 1 (n : ZMod (n ^ 2)))
      (cayleyHZ (ZMod (n ^ 2)) 1 (n : ZMod (n ^ 2))) := by
  intro hcgp
  have hn2 : 2 * n + 2 < n ^ 2 := by nlinarith
  have : NeZero (n ^ 2) := ⟨by omega⟩
  obtain ⟨iso⟩ := torus_cgp_equiv_cayley_graph_iso
    (lemma_kita_standard_three_connected (by omega)) (lemma_ZMod_n2_three_connected (by omega)) hcgp
  have hnotL : ∀ s : ℤ, vec2 1 s ∉ kitaevLattice n := fun s hmem ↦ by
    change vec2 1 s ∈ latticeSpan (vec2 n 0) (vec2 0 n) at hmem
    rcases (mem_latticeSpan_iff _ _ _).mp hmem with ⟨x, _, hxy⟩
    have h0 := congrFun hxy 0
    simp only [vec2_zsmul, vec2_add, vec2_zero_idx, mul_zero, add_zero] at h0
    have : (n : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one ⟨x, by linarith⟩; omega
  let α : ZMod (n ^ 2) := (n : ZMod (n ^ 2))
  have hαm3 : α - 3 = ((n - 3 : ℕ) : ZMod (n ^ 2)) := by
    rw [show α = (((n - 3) + 3 : ℕ) : ZMod (n ^ 2)) from congrArg Nat.cast (by omega)]
    push_cast; ring
  have hαp3 : α + 3 = ((n + 3 : ℕ) : ZMod (n ^ 2)) := by dsimp only [α]; push_cast; ring
  have h2αm2 : 2 * α - 2 = ((2 * n - 2 : ℕ) : ZMod (n ^ 2)) := by
    rw [show 2 * α = (((2 * n - 2) + 2 : ℕ) : ZMod (n ^ 2)) from by
      rw [← congrArg (Nat.cast : ℕ → ZMod (n ^ 2)) (show 2 * n = (2 * n - 2) + 2 by omega)]
      dsimp only [α]; push_cast; ring]; push_cast; ring
  have h2αp2 : 2 * α + 2 = ((2 * n + 2 : ℕ) : ZMod (n ^ 2)) := by dsimp only [α]; push_cast; ring
  exact not_nonempty_addEquiv_ZMod_kitaevLattice (by omega) (addEquiv_of_cayley_torus_graphIso
    (hnotL 1) (hnotL (-1))
    (by exact_mod_cast natCast_zmod_ne_zero (N := n ^ 2) (k := 2) (by omega) (by omega))
    (by exact_mod_cast natCast_zmod_ne_zero (N := n ^ 2) (k := 4) (by omega) (by omega))
    (hαm3 ▸ natCast_zmod_ne_zero (by omega) (by omega))
    (hαp3 ▸ natCast_zmod_ne_zero (by omega) (by omega))
    (h2αm2 ▸ natCast_zmod_ne_zero (by omega) (by omega))
    (h2αp2 ▸ natCast_zmod_ne_zero (by omega) (by omega)) iso)

/-- **Proposition 5.3** (`L2020–2027`, ): for every
$n \ge 4$, the standard Kitaev toric code on $\mathbb{Z}(n, 0) \oplus \mathbb{Z}(0, n)$ and
$GB(1 + X, 1 + X^n, n^2)$ are not CGP-equivalent. -/
theorem prop_kitaev_standard_not_cgp_equiv_gb {n : ℕ} (hn : 4 ≤ n) :
    ¬ IsCGPEquiv (torusHX (kitaevLattice n)) (torusHZ (kitaevLattice n))
      (gbHX (n ^ 2) (1 + X) (1 + X ^ n)) (gbHZ (n ^ 2) (1 + X) (1 + X ^ n)) := by
  have : NeZero (n ^ 2) := ⟨by nlinarith⟩
  exact fun h ↦ prop_kitaev_standard_not_cgp_equiv_cayley hn
    (h.trans (gbOnePlusX_isCGPEquiv_cayley (n ^ 2) n))

/-- At $n = 3$ ($N = 9$, Table 2 `L2763`), the standard Kitaev toric code and
$GB(1 + X, 1 + X^3, 9)$ are also not CGP-equivalent: every edge of
`torusCayleyGraph (kitaevLattice 3)` lies in a triangle, whereas $+1$ edges in
`cayleyMultigraph (ZMod 9) 1 3` lie in no triangle. -/
theorem prop_kitaev_standard_not_cgp_equiv_gb_three :
    ¬ IsCGPEquiv (torusHX (kitaevLattice 3)) (torusHZ (kitaevLattice 3))
      (gbHX 9 (1 + X) (1 + X ^ 3)) (gbHZ 9 (1 + X) (1 + X ^ 3)) := by
  intro h
  obtain ⟨iso⟩ := torus_cgp_equiv_cayley_graph_iso
    (lemma_kita_standard_three_connected (n := 3) (by decide))
    (lemma_ZMod_n2_three_connected (n := 3) (by decide))
    (h.trans (gbOnePlusX_isCGPEquiv_cayley 9 3))
  set L := kitaevLattice 3
  let f : ZMod 9 ≃ ((Fin 2 → ℤ) ⧸ L) :=
    (Equiv.Set.univ (ZMod 9)).symm.trans (iso.vertexEquiv.trans (Equiv.Set.univ _))
  have hadj : ∀ x y : ZMod 9,
      (cayleyMultigraph (ZMod 9) 1 3).Adj x y ↔ (torusCayleyGraph L).Adj (f x) (f y) :=
    cayley_graphIso_adj_iff iso
  have h3gen : ∀ g : (Fin 2 → ℤ) ⧸ L, 3 • g = 0 → ∀ q : (Fin 2 → ℤ) ⧸ L,
      q - g = (q + g) + g ∧ q + g = (q - g) - g := fun g hg q ↦ by
    have h3 : g + g + g = 0 := by simpa [succ_nsmul, two_nsmul] using hg
    exact ⟨by rw [show q - g = ((q + g) + g) - (g + g + g) by abel, h3, sub_zero],
      by rw [show q + g = ((q - g) - g) + (g + g + g) by abel, h3, add_zero]⟩
  have h3e1 : 3 • torusGen1 L = 0 := QuotientAddGroup.eq.mpr (by
    rw [add_zero, AddSubgroup.neg_mem_iff]
    exact (mem_latticeSpan_iff _ _ _).mpr ⟨1, 0, by ext i; fin_cases i <;> simp⟩)
  have h3e2 : 3 • torusGen2 L = 0 := QuotientAddGroup.eq.mpr (by
    rw [add_zero, AddSubgroup.neg_mem_iff]
    exact (mem_latticeSpan_iff _ _ _).mpr ⟨0, 1, by ext i; fin_cases i <;> simp⟩)
  have hadj01 : (torusCayleyGraph L).Adj (f 0) (f 1) :=
    (hadj 0 1).mp ((cayleyMultigraph_adj_iff ..).mpr (Or.inl (zero_add 1).symm))
  obtain ⟨q, hq0, hq1⟩ : ∃ q : (Fin 2 → ℤ) ⧸ L,
      (torusCayleyGraph L).Adj (f 0) q ∧ (torusCayleyGraph L).Adj (f 1) q := by
    change (cayleyMultigraph _ (torusGen1 L) (torusGen2 L)).Adj (f 0) (f 1) at hadj01
    rcases (cayleyMultigraph_adj_iff ..).mp hadj01 with hEq | hEq | hEq | hEq
    · exact ⟨f 0 - torusGen1 L, (cayleyMultigraph_adj_iff ..).mpr (Or.inr (Or.inl rfl)),
        (cayleyMultigraph_adj_iff ..).mpr (Or.inl (hEq ▸ (h3gen _ h3e1 (f 0)).1))⟩
    · exact ⟨f 0 + torusGen1 L, (cayleyMultigraph_adj_iff ..).mpr (Or.inl rfl),
        (cayleyMultigraph_adj_iff ..).mpr (Or.inr (Or.inl (hEq ▸ (h3gen _ h3e1 (f 0)).2)))⟩
    · exact ⟨f 0 - torusGen2 L, (cayleyMultigraph_adj_iff ..).mpr (Or.inr (Or.inr (Or.inr rfl))),
        (cayleyMultigraph_adj_iff ..).mpr (Or.inr (Or.inr (Or.inl (hEq ▸ (h3gen _ h3e2 (f 0)).1))))⟩
    · exact ⟨f 0 + torusGen2 L, (cayleyMultigraph_adj_iff ..).mpr (Or.inr (Or.inr (Or.inl rfl))),
        (cayleyMultigraph_adj_iff ..).mpr (Or.inr (Or.inr (Or.inr (hEq ▸ (h3gen _ h3e2 (f 0)).2))))⟩
  obtain ⟨z, hz0, hz1⟩ : ∃ z : ZMod 9,
      (cayleyMultigraph (ZMod 9) 1 3).Adj 0 z ∧ (cayleyMultigraph (ZMod 9) 1 3).Adj 1 z :=
    ⟨f.symm q, (hadj 0 (f.symm q)).mpr (by simpa using hq0),
      (hadj 1 (f.symm q)).mpr (by simpa using hq1)⟩
  rw [cayleyMultigraph_adj_iff] at hz0 hz1
  revert z hz0 hz1; decide

theorem kitaev_standard_not_cgp_equiv_gb_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsCGPEquiv (torusHX (kitaevLattice n)) (torusHZ (kitaevLattice n))
      (gbHX (n ^ 2) (1 + X) (1 + X ^ n)) (gbHZ (n ^ 2) (1 + X) (1 + X ^ n)) := by
  rcases eq_or_lt_of_le hn with rfl | hn4
  · exact prop_kitaev_standard_not_cgp_equiv_gb_three
  · exact prop_kitaev_standard_not_cgp_equiv_gb hn4

end NonEquivalence

/-! ### 3. Odd-Distance Surface-Code Equivalence (`L2059–2342`) -/

section OddDistanceEquivalence

private def cayleyNegEdgeEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (η : G ≃+ H) (h₂ : H) : G ⊕ G ≃ H ⊕ H where
  toFun | Sum.inl g => Sum.inl (η g) | Sum.inr g => Sum.inr (η g - h₂)
  invFun | Sum.inl y => Sum.inl (η.symm y) | Sum.inr y => Sum.inr (η.symm (y + h₂))
  left_inv | Sum.inl _ => by simp | Sum.inr _ => by simp
  right_inv | Sum.inl _ => by simp | Sum.inr _ => by simp

private def cayleyGraphIsoOfAddEquivNeg {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {g₁ g₂ : G} {h₁ h₂ : H} (η : G ≃+ H) (hη1 : η g₁ = h₁) (hη2 : η g₂ = -h₂) :
    Graph.Iso (cayleyMultigraph G g₁ g₂) (cayleyMultigraph H h₁ h₂) where
  vertexEquiv := (Equiv.Set.univ G).trans (η.toEquiv.trans (Equiv.Set.univ H).symm)
  edgeEquiv :=
    (Equiv.Set.univ (G ⊕ G)).trans ((cayleyNegEdgeEquiv η h₂).trans (Equiv.Set.univ (H ⊕ H)).symm)
  map_isLink_iff := by
    rintro ⟨e, _⟩ ⟨x, _⟩ ⟨y, _⟩; cases e with
    | inl g =>
      change (cayleyMultigraph H h₁ h₂).IsLink (Sum.inl (η g)) (η x) (η y) ↔
        (cayleyMultigraph G g₁ g₂).IsLink (Sum.inl g) x y
      rw [cayleyMultigraph_isLink_inl, cayleyMultigraph_isLink_inl, ← hη1, ← map_add,
        Sym2.eq_iff, Sym2.eq_iff]
      simp only [η.injective.eq_iff]
    | inr g =>
      change (cayleyMultigraph H h₁ h₂).IsLink (Sum.inr (η g - h₂)) (η x) (η y) ↔
        (cayleyMultigraph G g₁ g₂).IsLink (Sum.inr g) x y
      rw [cayleyMultigraph_isLink_inr, cayleyMultigraph_isLink_inr, sub_add_cancel,
        show η g - h₂ = η (g + g₂) by rw [map_add, hη2, sub_eq_add_neg],
        Sym2.eq_swap (a := η (g + g₂)) (b := η g), Sym2.eq_iff, Sym2.eq_iff]
      simp only [η.injective.eq_iff]

private lemma cayley_submatrix_of_addEquiv_neg {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [DecidableEq G] [DecidableEq H] {g₁ g₂ : G} {h₁ h₂ : H}
    (η : G ≃+ H) (hη1 : η g₁ = h₁) (hη2 : η g₂ = -h₂) :
    let eFace : G ≃ H :=
      { toFun := fun p ↦ η p - h₂, invFun := fun q ↦ η.symm (q + h₂)
        left_inv := fun p ↦ by simp, right_inv := fun q ↦ by simp }
    (cayleyHX H h₁ h₂).submatrix η.toEquiv (cayleyNegEdgeEquiv η h₂) = cayleyHX G g₁ g₂ ∧
      (cayleyHZ H h₁ h₂).submatrix eFace (cayleyNegEdgeEquiv η h₂) = cayleyHZ G g₁ g₂ := by
  dsimp only
  have hg2 : ∀ g : G, η g - h₂ = η (g + g₂) := fun g ↦ by rw [map_add, hη2, sub_eq_add_neg]
  refine ⟨?_, ?_⟩
  · ext v e; cases e with
    | inl g =>
      change cayleyHX H h₁ h₂ (η v) (Sum.inl (η g)) = cayleyHX G g₁ g₂ v (Sum.inl g)
      rw [cayleyHX_apply_inl, cayleyHX_apply_inl, ← hη1, ← map_add]; simp only [η.injective.eq_iff]
    | inr g =>
      change cayleyHX H h₁ h₂ (η v) (Sum.inr (η g - h₂)) = cayleyHX G g₁ g₂ v (Sum.inr g)
      rw [cayleyHX_apply_inr, cayleyHX_apply_inr, sub_add_cancel, hg2 g]
      simp only [η.injective.eq_iff]; exact add_comm _ _
  · ext p e; cases e with
    | inl g =>
      change cayleyHZ H h₁ h₂ (η p - h₂) (Sum.inl (η g)) = cayleyHZ G g₁ g₂ p (Sum.inl g)
      rw [cayleyHZ_apply_inl, cayleyHZ_apply_inl, sub_add_cancel, hg2 p]
      simp only [η.injective.eq_iff]; exact add_comm _ _
    | inr g =>
      change cayleyHZ H h₁ h₂ (η p - h₂) (Sum.inr (η g - h₂)) = cayleyHZ G g₁ g₂ p (Sum.inr g)
      have hshift : η g - h₂ = (η p - h₂) + h₁ ↔ g = p + g₁ := by
        rw [show (η p - h₂) + h₁ = (η p + h₁) - h₂ by abel, sub_left_inj, ← hη1, ← map_add,
          η.injective.eq_iff]
      rw [cayleyHZ_apply_inr, cayleyHZ_apply_inr]
      simp only [sub_left_inj, η.injective.eq_iff, hshift]

private lemma cayley_isCGPEquiv_of_addEquiv_pos {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [DecidableEq G] [DecidableEq H] {g₁ g₂ : G} {h₁ h₂ : H}
    (η : G ≃+ H) (hη1 : η g₁ = h₁) (hη2 : η g₂ = h₂) :
    IsCGPEquiv (cayleyHX G g₁ g₂) (cayleyHZ G g₁ g₂) (cayleyHX H h₁ h₂) (cayleyHZ H h₁ h₂) := by
  let ePos : G ⊕ G ≃ H ⊕ H := Equiv.sumCongr η.toEquiv η.toEquiv
  have hX : (cayleyHX H h₁ h₂).submatrix η.toEquiv ePos = cayleyHX G g₁ g₂ := by
    ext v e; cases e <;> simp [ePos, ← hη1, ← hη2, ← map_add, η.injective.eq_iff]
  have hZ : (cayleyHZ H h₁ h₂).submatrix η.toEquiv ePos = cayleyHZ G g₁ g₂ := by
    ext p e; cases e <;> simp [ePos, ← hη1, ← hη2, ← map_add, η.injective.eq_iff]
  rw [← hX, ← hZ]; exact IsCGPEquiv.submatrix_equiv _ _ η.toEquiv η.toEquiv ePos

/-- **Step 1 of Proposition 5.4** (`L2108–2180`): explicit additive group isomorphism
$\eta : \mathbb{Z}/(t^2 + (t + 1)^2)\mathbb{Z} \xrightarrow{\sim}
\mathbb{Z}^2 / (\mathbb{Z}(t, t + 1) \oplus \mathbb{Z}(t + 1, -t))$ sending
$\bar{T} \mapsto (T, 0) \bmod \Lambda$. -/
@[expose]
def bd07OddAltQuotEquiv (t : ℕ) :
    ZMod (t ^ 2 + (t + 1) ^ 2) ≃+ ((Fin 2 → ℤ) ⧸ bd07OddLatticeAlt t) :=
  let N := t ^ 2 + (t + 1) ^ 2; have : NeZero N := ⟨by positivity⟩
  let L := bd07OddLatticeAlt t
  let f₀ : (Fin 2 → ℤ) →+ ZMod N :=
    { toFun := fun w ↦ ((w 0 - (2 * (t : ℤ) + 1) * w 1 : ℤ) : ZMod N), map_zero' := by simp
      map_add' := fun u v ↦ by simp only [Pi.add_apply]; push_cast; ring }
  have hker : ∀ w ∈ L, f₀ w = 0 := fun w hw ↦ by
    change w ∈ latticeSpan (vec2 t (t + 1)) (vec2 (t + 1) (-t)) at hw
    rcases (mem_latticeSpan_iff _ _ _).mp hw with ⟨x, y, rfl⟩
    simp only [f₀, AddMonoidHom.coe_mk, ZeroHom.coe_mk, vec2_zsmul, vec2_add,
      vec2_zero_idx, vec2_one_idx]
    rw [show (x * (t : ℤ) + y * ((t : ℤ) + 1)) -
        (2 * (t : ℤ) + 1) * (x * ((t : ℤ) + 1) + y * -(t : ℤ)) = (N : ℤ) * (y - x) by
      dsimp only [N]; push_cast; ring]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr ⟨y - x, rfl⟩
  ({ QuotientAddGroup.lift L f₀ hker with
    invFun := fun T ↦ QuotientAddGroup.mk (vec2 (T.val : ℤ) 0)
    left_inv := fun q ↦ QuotientAddGroup.induction_on q fun w ↦ by
      apply QuotientAddGroup.eq.mpr
      change -vec2 ((f₀ w).val : ℤ) 0 + w ∈ latticeSpan (vec2 t (t + 1)) (vec2 (t + 1) (-t))
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp
        (by simp [f₀] : (((w 0 - (2 * (t : ℤ) + 1) * w 1) - ((f₀ w).val : ℤ) : ℤ) : ZMod N) = 0)
      refine (mem_latticeSpan_iff _ _ _).mpr ⟨w 1 + k * (t : ℤ), w 1 + k * ((t : ℤ) + 1), ?_⟩
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Pi.add_apply, Pi.neg_apply, vec2_zsmul, vec2_zero_idx]
        rw [show (N : ℤ) = (t : ℤ) ^ 2 + ((t : ℤ) + 1) ^ 2 by dsimp only [N]; push_cast; rfl] at hk
        nlinarith
      · simp only [Fin.mk_one, Pi.add_apply, Pi.neg_apply, vec2_zsmul, vec2_one_idx]; ring
    right_inv := fun T ↦ by
      change (((vec2 (T.val : ℤ) 0 0 - (2 * (t : ℤ) + 1) * vec2 (T.val : ℤ) 0 1 : ℤ) : ZMod N) = T)
      simp } : ((Fin 2 → ℤ) ⧸ L) ≃+ ZMod N).symm

@[simp] lemma bd07OddAltQuotEquiv_apply (t : ℕ) (T : ZMod (t ^ 2 + (t + 1) ^ 2)) :
    bd07OddAltQuotEquiv t T = QuotientAddGroup.mk (vec2 (T.val : ℤ) 0) := rfl

theorem bd07OddAltQuotEquiv_one (t : ℕ) :
    bd07OddAltQuotEquiv t 1 = torusGen1 (bd07OddLatticeAlt t) := by
  apply (bd07OddAltQuotEquiv t).symm.injective; rw [AddEquiv.symm_apply_apply]
  change (((1 - (2 * (t : ℤ) + 1) * 0 : ℤ) : ZMod (t ^ 2 + (t + 1) ^ 2)) = 1); simp

theorem bd07OddAltQuotEquiv_two_mul_add_one (t : ℕ) :
    bd07OddAltQuotEquiv t ((2 * t + 1 : ℕ) : ZMod (t ^ 2 + (t + 1) ^ 2)) =
      -torusGen2 (bd07OddLatticeAlt t) := by
  apply (bd07OddAltQuotEquiv t).symm.injective; rw [AddEquiv.symm_apply_apply, map_neg]
  change (((2 * t + 1 : ℕ) : ZMod (t ^ 2 + (t + 1) ^ 2)) =
    -(((0 - (2 * (t : ℤ) + 1) * 1 : ℤ) : ZMod (t ^ 2 + (t + 1) ^ 2)))); push_cast; ring

/-- **Step 2 of Proposition 5.4** (`L2182–2210`): explicit multigraph isomorphism between
`cayleyMultigraph (ZMod (t ^ 2 + (t + 1) ^ 2)) 1 (2 * t + 1)` and
`torusCayleyGraph (bd07OddLatticeAlt t)`. -/
def bd07OddAltGraphIso (t : ℕ) :
    Graph.Iso (cayleyMultigraph (ZMod (t ^ 2 + (t + 1) ^ 2)) 1
      ((2 * t + 1 : ℕ) : ZMod (t ^ 2 + (t + 1) ^ 2))) (torusCayleyGraph (bd07OddLatticeAlt t)) :=
  cayleyGraphIsoOfAddEquivNeg (bd07OddAltQuotEquiv t)
    (bd07OddAltQuotEquiv_one t) (bd07OddAltQuotEquiv_two_mul_add_one t)

theorem prop_kitaev_impair_cgp_equiv_cayley (t : ℕ) :
    IsCGPEquiv (torusHX (bd07OddLatticeAlt t)) (torusHZ (bd07OddLatticeAlt t))
      (cayleyHX (ZMod (t ^ 2 + (t + 1) ^ 2)) 1 ((2 * t + 1 : ℕ) : ZMod (t ^ 2 + (t + 1) ^ 2)))
      (cayleyHZ (ZMod (t ^ 2 + (t + 1) ^ 2)) 1 ((2 * t + 1 : ℕ) : ZMod (t ^ 2 + (t + 1) ^ 2))) := by
  classical
  set L := bd07OddLatticeAlt t
  rcases cayley_submatrix_of_addEquiv_neg (bd07OddAltQuotEquiv t)
      (bd07OddAltQuotEquiv_one t) (bd07OddAltQuotEquiv_two_mul_add_one t) with ⟨hX, hZ⟩
  have hcgp : IsCGPEquiv
      (cayleyHX (ZMod (t ^ 2 + (t + 1) ^ 2)) 1 ((2 * t + 1 : ℕ) : ZMod (t ^ 2 + (t + 1) ^ 2)))
      (cayleyHZ (ZMod (t ^ 2 + (t + 1) ^ 2)) 1 ((2 * t + 1 : ℕ) : ZMod (t ^ 2 + (t + 1) ^ 2)))
      (cayleyHX ((Fin 2 → ℤ) ⧸ L) (torusGen1 L) (torusGen2 L))
      (cayleyHZ ((Fin 2 → ℤ) ⧸ L) (torusGen1 L) (torusGen2 L)) := by
    rw [← hX, ← hZ]; exact IsCGPEquiv.submatrix_equiv _ _ _ _ _
  rw [torusHX_eq_cayleyHX L, torusHZ_eq_cayleyHZ L]
  exact hcgp.symm

/-- **Proposition 5.4** (`L2059–2066`, ): for $t \ge 1$,
the optimal odd-distance 2D surface code on $\mathbb{Z}(t, t + 1) \oplus \mathbb{Z}(t + 1, -t)$
and the Generalized Bicycle code $GB(1 + X, 1 + X^{2t + 1}, t^2 + (t + 1)^2)$ are CGP-equivalent. -/
theorem prop_kitaev_impair_cgp_equiv_gb {t : ℕ} (ht : 1 ≤ t) :
    IsCGPEquiv (torusHX (bd07OddLatticeAlt t)) (torusHZ (bd07OddLatticeAlt t))
      (gbHX (t ^ 2 + (t + 1) ^ 2) (1 + X) (1 + X ^ (2 * t + 1)))
      (gbHZ (t ^ 2 + (t + 1) ^ 2) (1 + X) (1 + X ^ (2 * t + 1))) := by
  have : NeZero (t ^ 2 + (t + 1) ^ 2) :=
    ⟨Nat.ne_of_gt (Nat.add_pos_left (Nat.pow_pos ht) ((t + 1) ^ 2))⟩
  exact (prop_kitaev_impair_cgp_equiv_cayley t).trans
    (gbOnePlusX_isCGPEquiv_cayley (t ^ 2 + (t + 1) ^ 2) (2 * t + 1)).symm

private def negYAddHom : (Fin 2 → ℤ) →+ (Fin 2 → ℤ) where
  toFun w := vec2 (w 0) (-w 1)
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' u v := by ext i; fin_cases i <;> simp [add_comm]

private lemma negYAddHom_involutive (w : Fin 2 → ℤ) : negYAddHom (negYAddHom w) = w := by
  ext i; fin_cases i <;> simp [negYAddHom]

private def bd07OddAltToStdEquiv (t : ℕ) :
    ((Fin 2 → ℤ) ⧸ bd07OddLatticeAlt t) ≃+ ((Fin 2 → ℤ) ⧸ bd07OddLattice t) :=
  have h1 : ∀ w ∈ bd07OddLatticeAlt t, negYAddHom w ∈ bd07OddLattice t := fun w hw ↦ by
    change w ∈ latticeSpan (vec2 t (t + 1)) (vec2 (t + 1) (-t)) at hw
    rcases (mem_latticeSpan_iff _ _ _).mp hw with ⟨x, y, rfl⟩
    change negYAddHom _ ∈ latticeSpan (vec2 (t + 1) t) (vec2 (-t) (t + 1))
    exact (mem_latticeSpan_iff _ _ _).mpr ⟨y, -x, by ext i; fin_cases i <;> simp [negYAddHom]; ring⟩
  have h2 : ∀ w ∈ bd07OddLattice t, negYAddHom w ∈ bd07OddLatticeAlt t := fun w hw ↦ by
    change w ∈ latticeSpan (vec2 (t + 1) t) (vec2 (-t) (t + 1)) at hw
    rcases (mem_latticeSpan_iff _ _ _).mp hw with ⟨a, b, rfl⟩
    change negYAddHom _ ∈ latticeSpan (vec2 t (t + 1)) (vec2 (t + 1) (-t))
    exact (mem_latticeSpan_iff _ _ _).mpr ⟨-b, a, by ext i; fin_cases i <;> simp [negYAddHom]; ring⟩
  { QuotientAddGroup.map (bd07OddLatticeAlt t) (bd07OddLattice t) negYAddHom h1 with
    invFun := QuotientAddGroup.map (bd07OddLattice t) (bd07OddLatticeAlt t) negYAddHom h2
    left_inv := fun q ↦ QuotientAddGroup.induction_on q fun w ↦
      congrArg QuotientAddGroup.mk (negYAddHom_involutive w)
    right_inv := fun q ↦ QuotientAddGroup.induction_on q fun w ↦
      congrArg QuotientAddGroup.mk (negYAddHom_involutive w) }

/-- Companion explicit additive group isomorphism for the standard Bombin–Delgado odd-distance
lattice $\mathbb{Z}(t + 1, t) \oplus \mathbb{Z}(-t, t + 1)$, sending $\bar{1} \mapsto e_1$ and
$\overline{2t + 1} \mapsto +e_2$. -/
def bd07OddQuotEquiv (t : ℕ) :
    ZMod (t ^ 2 + (t + 1) ^ 2) ≃+ ((Fin 2 → ℤ) ⧸ bd07OddLattice t) :=
  (bd07OddAltQuotEquiv t).trans (bd07OddAltToStdEquiv t)

@[simp] theorem bd07OddQuotEquiv_one (t : ℕ) :
    bd07OddQuotEquiv t 1 = torusGen1 (bd07OddLattice t) := by
  simp only [bd07OddQuotEquiv, AddEquiv.trans_apply, bd07OddAltQuotEquiv_one,
    bd07OddAltToStdEquiv, torusGen1_def, AddEquiv.coe_mk, Equiv.coe_fn_mk]
  exact congrArg QuotientAddGroup.mk (by ext i; fin_cases i <;> simp [negYAddHom])

theorem bd07OddQuotEquiv_two_mul_add_one (t : ℕ) :
    bd07OddQuotEquiv t ((2 * t + 1 : ℕ) : ZMod (t ^ 2 + (t + 1) ^ 2)) =
      torusGen2 (bd07OddLattice t) := by
  rw [bd07OddQuotEquiv, AddEquiv.trans_apply, bd07OddAltQuotEquiv_two_mul_add_one, map_neg]
  have h2 : bd07OddAltToStdEquiv t (torusGen2 (bd07OddLatticeAlt t)) =
      -torusGen2 (bd07OddLattice t) := by
    simp only [bd07OddAltToStdEquiv, torusGen2_def, AddEquiv.coe_mk, Equiv.coe_fn_mk,
      ← QuotientAddGroup.mk_neg]
    exact congrArg QuotientAddGroup.mk (by ext i; fin_cases i <;> simp [negYAddHom])
  rw [h2, neg_neg]

/-- Companion CGP-equivalence theorem for the standard Bombin–Delgado odd-distance lattice
`bd07OddLattice t`. -/
theorem prop_kitaev_impair_std_cgp_equiv_gb {t : ℕ} (ht : 1 ≤ t) :
    IsCGPEquiv (torusHX (bd07OddLattice t)) (torusHZ (bd07OddLattice t))
      (gbHX (t ^ 2 + (t + 1) ^ 2) (1 + X) (1 + X ^ (2 * t + 1)))
      (gbHZ (t ^ 2 + (t + 1) ^ 2) (1 + X) (1 + X ^ (2 * t + 1))) := by
  classical
  have : NeZero (t ^ 2 + (t + 1) ^ 2) :=
    ⟨Nat.ne_of_gt (Nat.add_pos_left (Nat.pow_pos ht) ((t + 1) ^ 2))⟩
  set L := bd07OddLattice t
  have hcay := cayley_isCGPEquiv_of_addEquiv_pos (bd07OddQuotEquiv t)
    (bd07OddQuotEquiv_one t) (bd07OddQuotEquiv_two_mul_add_one t)
  have htorus : IsCGPEquiv (torusHX L) (torusHZ L)
      (cayleyHX (ZMod (t ^ 2 + (t + 1) ^ 2)) 1 ((2 * t + 1 : ℕ) : ZMod (t ^ 2 + (t + 1) ^ 2)))
      (cayleyHZ (ZMod (t ^ 2 + (t + 1) ^ 2)) 1 ((2 * t + 1 : ℕ) : ZMod (t ^ 2 + (t + 1) ^ 2))) := by
    rw [torusHX_eq_cayleyHX L, torusHZ_eq_cayleyHZ L]
    exact hcay.symm
  exact htorus.trans (gbOnePlusX_isCGPEquiv_cayley (t ^ 2 + (t + 1) ^ 2) (2 * t + 1)).symm

/-- Explicit physical-qubit numbering `Fin (2 * (t ^ 2 + (t + 1) ^ 2))` for the edges of
`torusCayleyGraph (bd07OddLatticeAlt t)`. -/
def bd07OddAltQubitEquiv (t : ℕ) :
    Fin (2 * (t ^ 2 + (t + 1) ^ 2)) ≃
      (((Fin 2 → ℤ) ⧸ bd07OddLatticeAlt t) ⊕ ((Fin 2 → ℤ) ⧸ bd07OddLatticeAlt t)) :=
  have : NeZero (t ^ 2 + (t + 1) ^ 2) := ⟨by positivity⟩
  let eV : Fin (t ^ 2 + (t + 1) ^ 2) ≃ ((Fin 2 → ℤ) ⧸ bd07OddLatticeAlt t) :=
    (finEquivZMod (t ^ 2 + (t + 1) ^ 2)).trans (bd07OddAltQuotEquiv t).toEquiv
  (gbQubitEquiv (t ^ 2 + (t + 1) ^ 2)).trans (Equiv.sumCongr eV eV)

/-- **Hilbert-space quantum code equivalence corollary** (`L2065`, `L2337–2341`): on
`QubitSpace (2 * (t ^ 2 + (t + 1) ^ 2))`, the CSS codespace of the odd-distance 2D surface code on
`bd07OddLatticeAlt t` and that of $GB(1 + X, 1 + X^{2t + 1}, t^2 + (t + 1)^2)$ are both
Hilbert-space CGP-equivalent and general unitary quantum-code equivalent. -/
theorem cor_kitaev_impair_quantum_equiv_gb {t : ℕ} (ht : 1 ≤ t) :
    IsHilbertCGPEquiv
      (cssCode ((torusHX (bd07OddLatticeAlt t)).submatrix id (bd07OddAltQubitEquiv t))
        ((torusHZ (bd07OddLatticeAlt t)).submatrix id (bd07OddAltQubitEquiv t))).cssCodespace
      (cssCode ((gbHX (t ^ 2 + (t + 1) ^ 2) (1 + X) (1 + X ^ (2 * t + 1))).submatrix id
          (gbQubitEquiv (t ^ 2 + (t + 1) ^ 2)))
        ((gbHZ (t ^ 2 + (t + 1) ^ 2) (1 + X) (1 + X ^ (2 * t + 1))).submatrix id
          (gbQubitEquiv (t ^ 2 + (t + 1) ^ 2)))).cssCodespace ∧
    IsGeneralQuantumEquiv
      (cssCode ((torusHX (bd07OddLatticeAlt t)).submatrix id (bd07OddAltQubitEquiv t))
        ((torusHZ (bd07OddLatticeAlt t)).submatrix id (bd07OddAltQubitEquiv t))).cssCodespace
      (cssCode ((gbHX (t ^ 2 + (t + 1) ^ 2) (1 + X) (1 + X ^ (2 * t + 1))).submatrix id
          (gbQubitEquiv (t ^ 2 + (t + 1) ^ 2)))
        ((gbHZ (t ^ 2 + (t + 1) ^ 2) (1 + X) (1 + X ^ (2 * t + 1))).submatrix id
          (gbQubitEquiv (t ^ 2 + (t + 1) ^ 2)))).cssCodespace := by
  have : Finite ((Fin 2 → ℤ) ⧸ bd07OddLatticeAlt t) :=
    Finite.of_equiv (ZMod (t ^ 2 + (t + 1) ^ 2)) (bd07OddAltQuotEquiv t).toEquiv
  have hhilb := (prop_kitaev_impair_cgp_equiv_gb ht).isHilbertCGPEquiv_submatrix
    (bd07OddAltQubitEquiv t) (gbQubitEquiv (t ^ 2 + (t + 1) ^ 2))
  exact ⟨hhilb, hhilb.isGeneralQuantumEquiv⟩

end OddDistanceEquivalence

end

end Papers.arxiv_2507_21237
