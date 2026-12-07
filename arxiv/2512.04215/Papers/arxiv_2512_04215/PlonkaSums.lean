module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marzia Mazzotta, Paola Stefanelli,
   Magdalena Wiertel, "Quasi racks, quasi bijective and quasi non-degenerate set-theoretic
   solutions of the Yang-Baxter equation", arXiv:2512.04215 (v2),
   https://arxiv.org/abs/2512.04215, DOI: https://doi.org/10.1142/s0219498827501982. Original
   paper copyright (c) 2026 Marzia Mazzotta, Paola Stefanelli, Magdalena Wiertel, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quandle.Constructions
public import PaperLib.GroupTheory.Semigroup.Stability
public import Papers.arxiv_2512_04215.DrinfeldTwists
public import Papers.arxiv_2512_04215.QuasiBijectiveDerived

/-!
# Płonka Sums of Racks and Strong Semilattices of Derived Solutions

This module formalizes Section 5 (lines 2308–2480) of Mazzotta, Stefanelli,
and Wiertel, *Quasi racks, quasi bijective and quasi non-degenerate set-theoretic solutions of the
Yang--Baxter equation* (`arXiv:2512.04215v2`).

## Main declarations

- `Papers.arxiv_2512_04215.plonkaSum_proj_surjective`: surjectivity of the projection
  `Shelf.PlonkaSum.proj` when every fiber is nonempty.
- `Papers.arxiv_2512_04215.instQuasiRackPlonkaSum`,
  `Papers.arxiv_2512_04215.plonkaSum_leftMulIdem`,
  `Papers.arxiv_2512_04215.plonkaSum_condTripleStar`,
  `Papers.arxiv_2512_04215.plonkaSum_condStar`,
  `Papers.arxiv_2512_04215.plonkaSum_isQuasiBijective_derivedMap`,
  `Papers.arxiv_2512_04215.plonkaSum_isQuasiNondegenerate_derivedMap`: every Płonka sum of racks
  is a quasi rack satisfying ($\ast\ast\ast$) and ($\ast$), and its derived map is quasi bijective
  and quasi non-degenerate (Theorem 5.2).
- `Papers.arxiv_2512_04215.instQuasiQuandlePlonkaSum`: quandle specialization (Remark 5.3).
- `Papers.arxiv_2512_04215.PlonkaIndex`, `Papers.arxiv_2512_04215.PlonkaFiber`,
  `Papers.arxiv_2512_04215.plonkaDecompBundle`,
  `Papers.arxiv_2512_04215.plonkaDecompEquiv`,
  `Papers.arxiv_2512_04215.exists_plonkaSum_of_condStar_condTripleStar`: every quasi rack
  satisfying ($\ast$) and ($\ast\ast\ast$) is isomorphic (`≃◃`) to a Płonka sum of racks
  (Theorem 5.4).
- `Papers.arxiv_2512_04215.conjPlonkaBundle`,
  `Papers.arxiv_2512_04215.corePlonkaBundle`,
  `Papers.arxiv_2512_04215.conjPlonkaEquiv`,
  `Papers.arxiv_2512_04215.corePlonkaEquiv`,
  `Papers.arxiv_2512_04215.CliffordConjQuasiQuandle.condStar`,
  `Papers.arxiv_2512_04215.CliffordCoreQuasiQuandle.condStar`: equivalence of conjugation and
  core Płonka sums of quandles (`Quandle.ConjN (-1)` and `Quandle.Core`) over a strong semilattice
  of groups (`Semigroup.StrongSemilatticeBundle` / `Semigroup.StrongSemilattice`) with Clifford
  quasi quandles, and the converse for arbitrary Clifford semigroups (Example 5.5).
- `Papers.arxiv_2512_04215.not_exists_plonkaSum_of_not_condTripleStar`,
  `Papers.arxiv_2512_04215.not_exists_plonkaSum_of_not_condStar`,
  `Papers.arxiv_2512_04215.not_exists_plonkaSum_idemMapQuasiRack`,
  `Papers.arxiv_2512_04215.not_exists_plonkaSum_cliffordDeformed`,
  `Papers.arxiv_2512_04215.not_exists_plonkaSum_rem218Three`: non-representability of
  `IdemMapQuasiRack`, `CliffordDeformedQuasiRack`, and `Rem218Three` as Płonka sums of racks
  (Remark 5.6).
- `Papers.arxiv_2512_04215.plonkaDerivedSolBundle`,
  `Papers.arxiv_2512_04215.plonkaSumEquivStrongSemilatticeSol`,
  `Papers.arxiv_2512_04215.plonkaSum_derivedMap_eq_strongSemilatticeSol`,
  `Papers.arxiv_2512_04215.plonkaSum_derivedMap_formula`: identification of the derived solution
  of a Płonka sum of racks with the strong semilattice of fiber derived solutions (Theorem 5.7).

## Source correspondence

- `arXiv:2512.04215v2`, Section 5 (lines 2308–2480):
  - Definition 5.1 (lines 2314–2326) & line 2331: `Shelf.PlonkaBundle`,
    `Shelf.PlonkaSum`, `Shelf.PlonkaSum.proj_act`, `plonkaSum_proj_surjective`.
  - Theorem 5.2 (lines 2337–2392):
    `instQuasiRackPlonkaSum`, `plonkaSum_leftMulIdem`, `plonkaSum_condTripleStar`,
    `plonkaSum_condStar`, `plonkaSum_isQuasiBijective_derivedMap`,
    `plonkaSum_isQuasiNondegenerate_derivedMap`.
  - Remark 5.3 (lines 2401–2403): `instQuasiQuandlePlonkaSum`.
  - Theorem 5.4 (lines 2407–2444): `PlonkaIndex`, `PlonkaFiber`, `plonkaDecompBundle`,
    `plonkaDecompEquiv`, `exists_plonkaSum_of_condStar_condTripleStar`.
  - Example 5.5 (lines 2452–2455): `conjPlonkaBundle`, `corePlonkaBundle`, `conjPlonkaEquiv`,
    `corePlonkaEquiv`, `CliffordConjQuasiQuandle.condStar`, `CliffordCoreQuasiQuandle.condStar`,
    `CliffordConjQuasiQuandle.exists_plonkaSum_quandles`,
    `CliffordCoreQuasiQuandle.exists_plonkaSum_quandles`.
  - Remark 5.6 (lines 2459–2462): `not_exists_plonkaSum_of_not_condTripleStar`,
    `not_exists_plonkaSum_of_not_condStar`, `not_exists_plonkaSum_idemMapQuasiRack`,
    `not_exists_plonkaSum_cliffordDeformed`, `not_exists_plonkaSum_rem218Three`.
  - Theorem 5.7 (lines 2470–2479): `plonkaDerivedSolBundle`,
    `plonkaSumEquivStrongSemilatticeSol`, `plonkaSum_derivedMap_eq_strongSemilatticeSol`,
    `plonkaSum_derivedMap_formula`.

## Formalization Notes

None.
-/

public section

open scoped Quandles

namespace Papers.arxiv_2512_04215

open YangBaxter

/-! ### 1. Theorem 5.2 and Remark 5.3: Płonka Sums of Racks and Quandles -/

section PlonkaRacks
variable {Y : Type*} [SemilatticeInf Y] {X : Y → Type*}

/-- Every shelf homomorphism between racks automatically preserves the inverse rack action. -/
theorem shelfHom_map_invAct {A B : Type*} [Rack A] [Rack B] (f : A →◃ B) (a b : A) :
    f (a ◃⁻¹ b) = f a ◃⁻¹ f b := by
  apply (Rack.left_cancel (f a)).mp
  rw [← ShelfHom.map_act, Rack.act_invAct_eq, Rack.act_invAct_eq]

/-- Line 2331: when every fiber $X_\alpha$ is nonempty, `Shelf.PlonkaSum.proj` is surjective. -/
theorem plonkaSum_proj_surjective [∀ α, Shelf (X α)] [∀ α, Nonempty (X α)]
    (B : Shelf.PlonkaBundle Y X) : Function.Surjective (Shelf.PlonkaSum.proj (B := B)) :=
  fun α ↦ ⟨⟨α, Classical.arbitrary (X α)⟩, rfl⟩

private lemma map_heq_plonka [∀ α, Shelf (X α)] {B : Shelf.PlonkaBundle Y X}
    {α β γ : Y} (h₁ : β ≤ α) (h₂ : γ ≤ α) (h : β = γ) (x : X α) :
    HEq (B.map h₁ x) (B.map h₂ x) := by subst h; rfl

omit [SemilatticeInf Y] in
private lemma act_heq_plonka [∀ α, Shelf (X α)] {α β : Y} (h : α = β)
    {a₁ a₂ : X α} {b₁ b₂ : X β} (h₁ : HEq a₁ b₁) (h₂ : HEq a₂ b₂) :
    HEq (a₁ ◃ a₂) (b₁ ◃ b₂) := by subst h; cases h₁; cases h₂; rfl

omit [SemilatticeInf Y] in
private lemma invAct_heq_plonka [∀ α, Rack (X α)] {α β : Y} (h : α = β)
    {a₁ a₂ : X α} {b₁ b₂ : X β} (h₁ : HEq a₁ b₁) (h₂ : HEq a₂ b₂) :
    HEq (a₁ ◃⁻¹ a₂) (b₁ ◃⁻¹ b₂) := by subst h; cases h₁; cases h₂; rfl

/-- Theorem 5.2: a Płonka sum of racks is a quasi rack with
$L_a^-(b) = \langle \alpha \sqcap \beta,\, \phi_{\alpha,\alpha\beta}(a)
\triangleright_{\alpha\beta}^{-1} \phi_{\beta,\alpha\beta}(b) \rangle$. -/
instance instQuasiRackPlonkaSum [∀ α, Rack (X α)] (B : Shelf.PlonkaBundle Y X) :
    QuasiRack (Shelf.PlonkaSum B) where
  leftMulInv a b := ⟨a.idx ⊓ b.idx, B.map inf_le_left a.val ◃⁻¹ B.map inf_le_right b.val⟩
  isRelInv_leftMul a := by
    have hcomp1 : ∀ b : Shelf.PlonkaSum B,
        a ◃ ⟨a.idx ⊓ b.idx, B.map inf_le_left a.val ◃⁻¹ B.map inf_le_right b.val⟩ =
          ⟨a.idx ⊓ b.idx, B.map inf_le_right b.val⟩ := fun b ↦ by
      have hidx : a.idx ⊓ (a.idx ⊓ b.idx) = a.idx ⊓ b.idx := by rw [← inf_assoc, inf_idem]
      refine Shelf.PlonkaSum.ext hidx ?_
      change HEq
        (B.map inf_le_left a.val ◃
          B.map inf_le_right (B.map inf_le_left a.val ◃⁻¹ B.map inf_le_right b.val))
        (B.map inf_le_right b.val)
      rw [shelfHom_map_invAct, B.map_comp, B.map_comp]
      have hsame : B.map (inf_le_left (a := a.idx) (b := a.idx ⊓ b.idx)) a.val =
          B.map (inf_le_right.trans inf_le_left) a.val := rfl
      rw [hsame, Rack.act_invAct_eq]
      exact map_heq_plonka _ _ hidx b.val
    have hcomp2 : ∀ b : Shelf.PlonkaSum B,
        (⟨a.idx ⊓ (a ◃ b).idx,
            B.map inf_le_left a.val ◃⁻¹ B.map inf_le_right (a ◃ b).val⟩ : Shelf.PlonkaSum B) =
          ⟨a.idx ⊓ b.idx, B.map inf_le_right b.val⟩ := fun b ↦ by
      have hidx : a.idx ⊓ (a.idx ⊓ b.idx) = a.idx ⊓ b.idx := by rw [← inf_assoc, inf_idem]
      refine Shelf.PlonkaSum.ext hidx ?_
      change HEq
        (B.map inf_le_left a.val ◃⁻¹
          B.map inf_le_right (B.map inf_le_left a.val ◃ B.map inf_le_right b.val))
        (B.map inf_le_right b.val)
      rw [ShelfHom.map_act, B.map_comp, B.map_comp]
      have hsame : B.map (inf_le_left (a := a.idx) (b := a.idx ⊓ b.idx)) a.val =
          B.map (inf_le_right.trans inf_le_left) a.val := rfl
      rw [hsame, Rack.invAct_act_eq]
      exact map_heq_plonka _ _ hidx b.val
    refine ⟨funext fun b ↦ ?_, funext fun b ↦ ?_, funext fun b ↦ ?_⟩
    · change a ◃ ⟨a.idx ⊓ (a ◃ b).idx,
        B.map inf_le_left a.val ◃⁻¹ B.map inf_le_right (a ◃ b).val⟩ = a ◃ b
      rw [hcomp2 b]
      have hidx : a.idx ⊓ (a.idx ⊓ b.idx) = a.idx ⊓ b.idx := by rw [← inf_assoc, inf_idem]
      refine Shelf.PlonkaSum.ext hidx ?_
      change HEq
        (B.map inf_le_left a.val ◃ B.map inf_le_right (B.map inf_le_right b.val))
        (B.map inf_le_left a.val ◃ B.map inf_le_right b.val)
      rw [B.map_comp]
      exact act_heq_plonka hidx (map_heq_plonka _ _ hidx a.val) (map_heq_plonka _ _ hidx b.val)
    · change (⟨a.idx ⊓ (a ◃ ⟨a.idx ⊓ b.idx,
          B.map inf_le_left a.val ◃⁻¹ B.map inf_le_right b.val⟩).idx,
        B.map inf_le_left a.val ◃⁻¹
          B.map inf_le_right (a ◃ ⟨a.idx ⊓ b.idx,
            B.map inf_le_left a.val ◃⁻¹ B.map inf_le_right b.val⟩).val⟩ : Shelf.PlonkaSum B) =
        ⟨a.idx ⊓ b.idx, B.map inf_le_left a.val ◃⁻¹ B.map inf_le_right b.val⟩
      rw [hcomp1 b]
      have hidx : a.idx ⊓ (a.idx ⊓ b.idx) = a.idx ⊓ b.idx := by rw [← inf_assoc, inf_idem]
      refine Shelf.PlonkaSum.ext hidx ?_
      change HEq
        (B.map inf_le_left a.val ◃⁻¹ B.map inf_le_right (B.map inf_le_right b.val))
        (B.map inf_le_left a.val ◃⁻¹ B.map inf_le_right b.val)
      rw [B.map_comp]
      exact invAct_heq_plonka hidx (map_heq_plonka _ _ hidx a.val) (map_heq_plonka _ _ hidx b.val)
    · change a ◃ ⟨a.idx ⊓ b.idx, B.map inf_le_left a.val ◃⁻¹ B.map inf_le_right b.val⟩ =
        ⟨a.idx ⊓ (a ◃ b).idx, B.map inf_le_left a.val ◃⁻¹ B.map inf_le_right (a ◃ b).val⟩
      exact (hcomp1 b).trans (hcomp2 b).symm
  leftMulIdem_comm a x := funext fun b ↦ by
    have hidem : ∀ c : Shelf.PlonkaSum B,
        a ◃ ⟨a.idx ⊓ c.idx, B.map inf_le_left a.val ◃⁻¹ B.map inf_le_right c.val⟩ =
          ⟨a.idx ⊓ c.idx, B.map inf_le_right c.val⟩ := fun c ↦ by
      have hidx : a.idx ⊓ (a.idx ⊓ c.idx) = a.idx ⊓ c.idx := by rw [← inf_assoc, inf_idem]
      refine Shelf.PlonkaSum.ext hidx ?_
      change HEq
        (B.map inf_le_left a.val ◃
          B.map inf_le_right (B.map inf_le_left a.val ◃⁻¹ B.map inf_le_right c.val))
        (B.map inf_le_right c.val)
      rw [shelfHom_map_invAct, B.map_comp, B.map_comp]
      have hsame : B.map (inf_le_left (a := a.idx) (b := a.idx ⊓ c.idx)) a.val =
          B.map (inf_le_right.trans inf_le_left) a.val := rfl
      rw [hsame, Rack.act_invAct_eq]
      exact map_heq_plonka _ _ hidx c.val
    change a ◃ ⟨a.idx ⊓ (x ◃ b).idx,
        B.map inf_le_left a.val ◃⁻¹ B.map inf_le_right (x ◃ b).val⟩ =
      x ◃ (a ◃ ⟨a.idx ⊓ b.idx, B.map inf_le_left a.val ◃⁻¹ B.map inf_le_right b.val⟩)
    rw [hidem (x ◃ b), hidem b]
    have hidx : a.idx ⊓ (x.idx ⊓ b.idx) = x.idx ⊓ (a.idx ⊓ b.idx) := by
      rw [← inf_assoc, inf_comm a.idx x.idx, inf_assoc]
    refine Shelf.PlonkaSum.ext hidx ?_
    change HEq
      (B.map inf_le_right (B.map inf_le_left x.val ◃ B.map inf_le_right b.val))
      (B.map inf_le_left x.val ◃ B.map inf_le_right (B.map inf_le_right b.val))
    rw [ShelfHom.map_act, B.map_comp, B.map_comp, B.map_comp]
    exact act_heq_plonka hidx (map_heq_plonka _ _ hidx x.val) (map_heq_plonka _ _ hidx b.val)

/-- Explicit formula for $L_a^-(b)$ in a Płonka sum of racks. -/
@[simp, grind =] theorem plonkaSum_leftMulInv [∀ α, Rack (X α)] (B : Shelf.PlonkaBundle Y X)
    (a b : Shelf.PlonkaSum B) :
    QuasiRack.leftMulInv a b =
      ⟨a.idx ⊓ b.idx, B.map inf_le_left a.val ◃⁻¹ B.map inf_le_right b.val⟩ := by rfl

/-- Explicit formula $L_a^0(b) = \langle \alpha \sqcap \beta, \phi_{\beta,\alpha\beta}(b) \rangle$
in a Płonka sum of racks (line 2366). -/
theorem plonkaSum_leftMulIdem [∀ α, Rack (X α)] (B : Shelf.PlonkaBundle Y X)
    (a b : Shelf.PlonkaSum B) :
    QuasiRack.leftMulIdem a b = ⟨a.idx ⊓ b.idx, B.map inf_le_right b.val⟩ := by
  have hidx : a.idx ⊓ (a.idx ⊓ b.idx) = a.idx ⊓ b.idx := by rw [← inf_assoc, inf_idem]
  rw [QuasiRack.leftMulIdem_apply, plonkaSum_leftMulInv]
  refine Shelf.PlonkaSum.ext hidx ?_
  change HEq
    (B.map inf_le_left a.val ◃
      B.map inf_le_right (B.map inf_le_left a.val ◃⁻¹ B.map inf_le_right b.val))
    (B.map inf_le_right b.val)
  rw [shelfHom_map_invAct, B.map_comp, B.map_comp]
  have hsame : B.map (inf_le_left (a := a.idx) (b := a.idx ⊓ b.idx)) a.val =
      B.map (inf_le_right.trans inf_le_left) a.val := rfl
  rw [hsame, Rack.act_invAct_eq]
  exact map_heq_plonka _ _ hidx b.val

/-- Theorem 5.2: every Płonka sum of racks satisfies
($\ast\ast\ast$). -/
theorem plonkaSum_condTripleStar [∀ α, Rack (X α)] (B : Shelf.PlonkaBundle Y X) :
    QuasiRack.CondTripleStar (Shelf.PlonkaSum B) := by
  rw [QuasiRack.condTripleStar_iff]
  intro a
  rw [plonkaSum_leftMulIdem]
  have hidx : a.idx ⊓ a.idx = a.idx := inf_idem _
  refine Shelf.PlonkaSum.ext hidx ?_
  simpa only [B.map_refl] using map_heq_plonka (B := B) inf_le_right le_rfl hidx a.val

/-- Theorem 5.2: every Płonka sum of racks satisfies ($\ast$). -/
theorem plonkaSum_condStar [∀ α, Rack (X α)] (B : Shelf.PlonkaBundle Y X) :
    QuasiRack.CondStar (Shelf.PlonkaSum B) := by
  rw [QuasiRack.condStar_iff]
  intro a b; apply funext; intro c
  simp only [Function.comp_apply, plonkaSum_leftMulIdem, Shelf.PlonkaSum.act_idx]
  have hidx : (a.idx ⊓ b.idx) ⊓ c.idx = a.idx ⊓ (b.idx ⊓ c.idx) := inf_assoc _ _ _
  refine Shelf.PlonkaSum.ext hidx ?_
  change HEq (B.map inf_le_right c.val) (B.map inf_le_right (B.map inf_le_right c.val))
  rw [B.map_comp]
  exact map_heq_plonka _ _ hidx c.val

/-- Theorem 5.2: the derived map of a Płonka sum of racks is quasi
bijective. -/
theorem plonkaSum_isQuasiBijective_derivedMap [∀ α, Rack (X α)] (B : Shelf.PlonkaBundle Y X) :
    IsQuasiBijective (QuasiRack.derivedMap (Shelf.PlonkaSum B)) :=
  QuasiRack.isQuasiBijective_derivedMap_of_condTripleStar (plonkaSum_condTripleStar B)

/-- Theorem 5.2: the derived map of a Płonka sum of racks is quasi
non-degenerate. -/
theorem plonkaSum_isQuasiNondegenerate_derivedMap [∀ α, Rack (X α)] (B : Shelf.PlonkaBundle Y X) :
    IsQuasiNondegenerate (QuasiRack.derivedMap (Shelf.PlonkaSum B)) :=
  QuasiRack.isQuasiNondegenerate_derivedMap_of_condTripleStar (plonkaSum_condTripleStar B)

/-- Remark 5.3: a Płonka sum of quandles is a quasi quandle. -/
instance instQuasiQuandlePlonkaSum [∀ α, Quandle (X α)] (B : Shelf.PlonkaBundle Y X) :
    QuasiQuandle (Shelf.PlonkaSum B) where
  fix a := by
    have hidx : a.idx ⊓ a.idx = a.idx := inf_idem _
    refine Shelf.PlonkaSum.ext hidx ?_
    change HEq (B.map inf_le_left a.val ◃ B.map inf_le_right a.val) a.val
    have ha : HEq (B.map (inf_le_left (a := a.idx) (b := a.idx)) a.val) a.val := by
      simpa only [B.map_refl] using map_heq_plonka (B := B) inf_le_left le_rfl hidx a.val
    have hb : HEq (B.map (inf_le_right (a := a.idx) (b := a.idx)) a.val) a.val := by
      simpa only [B.map_refl] using map_heq_plonka (B := B) inf_le_right le_rfl hidx a.val
    exact (act_heq_plonka hidx ha hb).trans (heq_of_eq (Quandle.fix (x := a.val)))

end PlonkaRacks

/-! ### 2. Theorem 5.4: Characterization of Quasi Racks That Are Płonka Sums of Racks -/

/-- Semilattice of left idempotents $Y = \{L_a^0 \mid a \in X\}$ of a quasi rack (Theorem 5.4). -/
@[ext] structure PlonkaIndex (X : Type*) [QuasiRack X] where
  /-- The idempotent endofunction $L_a^0 : X \to X$. -/
  fn : X → X
  /-- Witness that `fn` lies in the range of `QuasiRack.leftMulIdem`. -/
  mem : ∃ a : X, QuasiRack.leftMulIdem a = fn

namespace PlonkaIndex
section Ops
variable {X : Type*} [QuasiRack X]

/-- Canonical projection $\pi : X \to Y$, $a \mapsto L_a^0$. -/
def ofElem (a : X) : PlonkaIndex X := ⟨QuasiRack.leftMulIdem a, ⟨a, rfl⟩⟩

@[simp, grind =] lemma ofElem_fn (a : X) : (ofElem a).fn = QuasiRack.leftMulIdem a := by rfl

/-- Every element of `PlonkaIndex X` is idempotent. -/
theorem fn_idem (α : PlonkaIndex X) : α.fn ∘ α.fn = α.fn := by
  obtain ⟨a, ha⟩ := α.mem; rw [← ha]; exact QuasiRack.leftMulIdem_idem a

/-- Any two elements of `PlonkaIndex X` commute under composition. -/
theorem fn_comm (α β : PlonkaIndex X) : α.fn ∘ β.fn = β.fn ∘ α.fn := by
  obtain ⟨a, ha⟩ := α.mem; obtain ⟨b, hb⟩ := β.mem
  rw [← ha, ← hb]; exact QuasiRack.leftMulIdem_comm_idem a b

/-- Under ($\ast$), `PlonkaIndex X` is a meet-semilattice with meet $\alpha \sqcap \beta =
\alpha \circ \beta$ and order $\alpha \le \beta \iff \alpha \circ \beta = \alpha$. -/
@[instance_reducible] def semilatticeInf (hStar : QuasiRack.CondStar X) :
    SemilatticeInf (PlonkaIndex X) where
  le α β := α.fn ∘ β.fn = α.fn
  le_refl α := α.fn_idem
  le_trans α β γ h₁ h₂ := by rw [← h₁, Function.comp_assoc, h₂]
  le_antisymm α β h₁ h₂ := PlonkaIndex.ext (h₁.symm.trans ((α.fn_comm β).trans h₂))
  inf α β := ⟨α.fn ∘ β.fn, by
    obtain ⟨a, ha⟩ := α.mem; obtain ⟨b, hb⟩ := β.mem
    exact ⟨a ◃ b, by rw [(QuasiRack.condStar_iff X).mp hStar a b, ha, hb]⟩⟩
  inf_le_left α β := by
    change (α.fn ∘ β.fn) ∘ α.fn = α.fn ∘ β.fn
    rw [Function.comp_assoc, β.fn_comm α, ← Function.comp_assoc, α.fn_idem]
  inf_le_right α β := by
    change (α.fn ∘ β.fn) ∘ β.fn = α.fn ∘ β.fn
    rw [Function.comp_assoc, β.fn_idem]
  le_inf α β γ h₁ h₂ := by
    change α.fn ∘ (β.fn ∘ γ.fn) = α.fn
    rw [← Function.comp_assoc, h₁, h₂]

/-- Under ($\ast$), `ofElem` is a homomorphism into the meet-semilattice `PlonkaIndex X`. -/
theorem ofElem_act (hStar : QuasiRack.CondStar X) (a b : X) :
    let _ := semilatticeInf hStar
    ofElem (a ◃ b) = ofElem a ⊓ ofElem b := by
  let _ := semilatticeInf hStar
  exact PlonkaIndex.ext ((QuasiRack.condStar_iff X).mp hStar a b)

end Ops
end PlonkaIndex

/-- Fiber $X_\alpha = \{x \in X \mid L_x^0 = \alpha\}$ of the Płonka decomposition (Theorem 5.4). -/
@[ext] structure PlonkaFiber (X : Type*) [QuasiRack X] (α : PlonkaIndex X) where
  /-- Underlying element of `X`. -/
  val : X
  /-- Membership condition $L_x^0 = \alpha$. -/
  eq_idx : QuasiRack.leftMulIdem val = α.fn

namespace PlonkaFiber
section Ops
variable {X : Type*} [QuasiRack X]

private lemma leftMulInv_mem (hStar : QuasiRack.CondStar X) {α : PlonkaIndex X}
    (x y : PlonkaFiber X α) :
    QuasiRack.leftMulIdem (QuasiRack.leftMulInv x.val y.val) = α.fn := by
  have h1 : QuasiRack.leftMulInv x.val y.val =
      x.val ◃ QuasiRack.leftMulInv x.val (QuasiRack.leftMulInv x.val y.val) := by
    rw [← QuasiRack.leftMulIdem_apply]
    exact (congrFun (QuasiRack.idem_comp_leftMulInv x.val) y.val).symm
  calc QuasiRack.leftMulIdem (QuasiRack.leftMulInv x.val y.val)
      = QuasiRack.leftMulIdem
          (x.val ◃ QuasiRack.leftMulInv x.val (QuasiRack.leftMulInv x.val y.val)) := by rw [← h1]
    _ = QuasiRack.leftMulIdem x.val ∘
          QuasiRack.leftMulIdem (QuasiRack.leftMulInv x.val (QuasiRack.leftMulInv x.val y.val)) :=
        (QuasiRack.condStar_iff X).mp hStar _ _
    _ = QuasiRack.leftMulIdem x.val ∘
          QuasiRack.leftMulIdem (QuasiRack.leftMulInv x.val y.val) :=
        QuasiRack.leftMulIdem_comp_leftMulIdem_inv x.val _
    _ = QuasiRack.leftMulIdem x.val ∘ QuasiRack.leftMulIdem y.val :=
        QuasiRack.leftMulIdem_comp_leftMulIdem_inv x.val y.val
    _ = α.fn := by rw [x.eq_idx, y.eq_idx, α.fn_idem]

/-- Under ($\ast$) and ($\ast\ast\ast$), each fiber `PlonkaFiber X α` is a rack (Theorem 5.4). -/
@[instance_reducible] def rack (hStar : QuasiRack.CondStar X)
    (hTriple : QuasiRack.CondTripleStar X) (α : PlonkaIndex X) :
    Rack (PlonkaFiber X α) where
  act x y := ⟨x.val ◃ y.val, by
    rw [(QuasiRack.condStar_iff X).mp hStar x.val y.val, x.eq_idx, y.eq_idx, α.fn_idem]⟩
  self_distrib := PlonkaFiber.ext Shelf.self_distrib
  invAct x y := ⟨QuasiRack.leftMulInv x.val y.val, leftMulInv_mem hStar x y⟩
  left_inv x y := PlonkaFiber.ext <| by
    change (QuasiRack.leftMulInv x.val ∘ Shelf.leftMul x.val) y.val = y.val
    rw [← QuasiRack.leftMulIdem_eq_inv_comp, x.eq_idx, ← y.eq_idx]
    exact (QuasiRack.condTripleStar_iff X).mp hTriple y.val
  right_inv x y := PlonkaFiber.ext <| by
    change x.val ◃ QuasiRack.leftMulInv x.val y.val = y.val
    rw [← QuasiRack.leftMulIdem_apply, x.eq_idx, ← y.eq_idx]
    exact (QuasiRack.condTripleStar_iff X).mp hTriple y.val

end Ops

/-- Under ($\ast$), each fiber of a `QuasiQuandle` is a quandle. -/
@[instance_reducible] def quandle {Q : Type*} [QuasiQuandle Q] (hStar : QuasiRack.CondStar Q)
    (α : PlonkaIndex Q) : Quandle (PlonkaFiber Q α) :=
  { toRack := rack hStar QuasiQuandle.condTripleStar α
    fix := fun {x} ↦ PlonkaFiber.ext (QuasiQuandle.fix x.val) }

end PlonkaFiber

section PlonkaConverse
variable {X : Type*} [QuasiRack X]

/-- The Płonka bundle of rack fibers constructed from a quasi rack satisfying ($\ast$) and
($\ast\ast\ast$) (Theorem 5.4). -/
def plonkaDecompBundle (hStar : QuasiRack.CondStar X) (hTriple : QuasiRack.CondTripleStar X) :
    @Shelf.PlonkaBundle (PlonkaIndex X) (PlonkaIndex.semilatticeInf hStar) (PlonkaFiber X)
      (fun α ↦ (PlonkaFiber.rack hStar hTriple α).toShelf) :=
  let _ := PlonkaIndex.semilatticeInf hStar
  let _ := fun α ↦ PlonkaFiber.rack hStar hTriple α
  { map := fun {α β} hle ↦
      { toFun := fun x ↦ ⟨β.fn x.val, by
          obtain ⟨b, hb⟩ := β.mem
          change β.fn ∘ α.fn = β.fn at hle
          rw [← hb] at hle ⊢
          calc QuasiRack.leftMulIdem (QuasiRack.leftMulIdem b x.val)
              = QuasiRack.leftMulIdem (b ◃ QuasiRack.leftMulInv b x.val) := by
                rw [QuasiRack.leftMulIdem_apply]
            _ = QuasiRack.leftMulIdem b ∘ QuasiRack.leftMulIdem (QuasiRack.leftMulInv b x.val) :=
                (QuasiRack.condStar_iff X).mp hStar b _
            _ = QuasiRack.leftMulIdem b ∘ QuasiRack.leftMulIdem x.val :=
                QuasiRack.leftMulIdem_comp_leftMulIdem_inv b x.val
            _ = QuasiRack.leftMulIdem b := by rw [x.eq_idx]; exact hle⟩
        map_act' := fun {x y} ↦ PlonkaFiber.ext <| by
          obtain ⟨b, hb⟩ := β.mem
          change β.fn (x.val ◃ y.val) = β.fn x.val ◃ β.fn y.val
          rw [← hb]
          calc QuasiRack.leftMulIdem b (x.val ◃ y.val)
              = QuasiRack.leftMulIdem b (QuasiRack.leftMulIdem b x.val ◃ y.val) :=
                congrFun (QuasiRack.leftMulIdem_comp_leftMul_eq b x.val) y.val
            _ = QuasiRack.leftMulIdem b x.val ◃ QuasiRack.leftMulIdem b y.val :=
                congrFun (QuasiRack.leftMulIdem_comm_leftMul b _) y.val }
    map_refl := fun α x ↦ PlonkaFiber.ext <| by
      change α.fn x.val = x.val
      rw [← x.eq_idx]
      exact (QuasiRack.condTripleStar_iff X).mp hTriple x.val
    map_comp := fun {α β γ} _ h₂ x ↦ PlonkaFiber.ext <| by
      change (γ.fn ∘ β.fn) x.val = γ.fn x.val
      change γ.fn ∘ β.fn = γ.fn at h₂
      rw [h₂] }

/-- Explicit shelf isomorphism `X ≃◃ Shelf.PlonkaSum (plonkaDecompBundle hStar hTriple)`
(Theorem 5.4). -/
def plonkaDecompEquiv (hStar : QuasiRack.CondStar X) (hTriple : QuasiRack.CondTripleStar X) :
    @ShelfEquiv X
      (@Shelf.PlonkaSum (PlonkaIndex X) (PlonkaIndex.semilatticeInf hStar) (PlonkaFiber X)
        (fun α ↦ (PlonkaFiber.rack hStar hTriple α).toShelf) (plonkaDecompBundle hStar hTriple))
      ‹QuasiRack X›.toShelf
      (@Shelf.PlonkaSum.instShelf (PlonkaIndex X) (PlonkaIndex.semilatticeInf hStar)
        (PlonkaFiber X) (fun α ↦ (PlonkaFiber.rack hStar hTriple α).toShelf)
        (plonkaDecompBundle hStar hTriple)) :=
  let _ := PlonkaIndex.semilatticeInf hStar
  let _ := fun α ↦ PlonkaFiber.rack hStar hTriple α
  { toFun := fun x ↦ ⟨PlonkaIndex.ofElem x, ⟨x, rfl⟩⟩
    invFun := fun p ↦ p.val.val
    left_inv := fun _ ↦ rfl
    right_inv := fun ⟨α, ⟨x, hx⟩⟩ ↦ by
      have hidx : PlonkaIndex.ofElem x = α := PlonkaIndex.ext hx
      refine Shelf.PlonkaSum.ext hidx ?_
      cases hidx; rfl
    map_act' := fun {x y} ↦ by
      have hidx : PlonkaIndex.ofElem (x ◃ y) = PlonkaIndex.ofElem x ⊓ PlonkaIndex.ofElem y :=
        PlonkaIndex.ofElem_act hStar x y
      refine Shelf.PlonkaSum.ext hidx ?_
      have hval : x ◃ y =
          (PlonkaIndex.ofElem x ⊓ PlonkaIndex.ofElem y).fn x ◃
            (PlonkaIndex.ofElem x ⊓ PlonkaIndex.ofElem y).fn y := by
        change x ◃ y = (QuasiRack.leftMulIdem x ∘ QuasiRack.leftMulIdem y) x ◃
          (QuasiRack.leftMulIdem x ∘ QuasiRack.leftMulIdem y) y
        rw [← (QuasiRack.condStar_iff X).mp hStar x y]
        calc x ◃ y = x ◃ QuasiRack.leftMulIdem y y := by
              rw [(QuasiRack.condTripleStar_iff X).mp hTriple y]
          _ = x ◃ QuasiRack.leftMulIdem x (QuasiRack.leftMulIdem y y) :=
              (congrFun (QuasiRack.leftMul_comp_idem x) (QuasiRack.leftMulIdem y y)).symm
          _ = x ◃ QuasiRack.leftMulIdem (x ◃ y) y := by
              have hc := congrFun ((QuasiRack.condStar_iff X).mp hStar x y) y
              simp only [Function.comp_apply] at hc
              rw [hc]
          _ = QuasiRack.leftMulIdem (x ◃ y) (x ◃ y) :=
              (congrFun (QuasiRack.leftMulIdem_comm_leftMul (x ◃ y) x) y).symm
          _ = QuasiRack.leftMulIdem (x ◃ y) (QuasiRack.leftMulIdem (x ◃ y) x ◃ y) :=
              congrFun (QuasiRack.leftMulIdem_comp_leftMul_eq (x ◃ y) x) y
          _ = QuasiRack.leftMulIdem (x ◃ y) x ◃ QuasiRack.leftMulIdem (x ◃ y) y :=
              congrFun (QuasiRack.leftMulIdem_comm_leftMul (x ◃ y) _) y
      have hheq : ∀ {α β : PlonkaIndex X} (h : α = β) (u : PlonkaFiber X α) (v : PlonkaFiber X β),
          u.val = v.val → HEq u v := by
        intro α β h u v huv; subst h; exact heq_of_eq (PlonkaFiber.ext huv)
      exact hheq hidx _ _ hval }

end PlonkaConverse

/-- Theorem 5.4: every quasi rack satisfying ($\ast$) and ($\ast\ast\ast$) is isomorphic (`≃◃`)
to a Płonka sum of racks. -/
theorem exists_plonkaSum_of_condStar_condTripleStar.{u} {X : Type u} [QuasiRack X]
    (hStar : QuasiRack.CondStar X) (hTriple : QuasiRack.CondTripleStar X) :
    ∃ (Y : Type u) (_ : SemilatticeInf Y) (F : Y → Type u) (_ : ∀ α, Rack (F α))
      (B : Shelf.PlonkaBundle Y F), Nonempty (X ≃◃ Shelf.PlonkaSum B) :=
  let _ := PlonkaIndex.semilatticeInf hStar
  let _ := fun α ↦ PlonkaFiber.rack hStar hTriple α
  ⟨PlonkaIndex X, PlonkaIndex.semilatticeInf hStar, PlonkaFiber X,
    fun α ↦ PlonkaFiber.rack hStar hTriple α, plonkaDecompBundle hStar hTriple,
    ⟨plonkaDecompEquiv hStar hTriple⟩⟩

/-! ### 3. Example 5.5: Strong Semilattices of Groups and Clifford Quasi Quandles -/

section StrongSemilatticeClifford
variable {Y : Type*} [SemilatticeInf Y] {G : Y → Type*} [∀ α, Group (G α)]

private def mulHomToMonoidHom {H K : Type*} [Group H] [Group K] (f : H →ₙ* K) : H →* K :=
  MonoidHom.mk' f (map_mul f)

private lemma map_inv_mulHom {H K : Type*} [Group H] [Group K] (f : H →ₙ* K) (x : H) :
    f x⁻¹ = (f x)⁻¹ :=
  map_inv (mulHomToMonoidHom f) x

private lemma groupInv_map_heq {B : Semigroup.StrongSemilatticeBundle Y G} {α β γ : Y}
    (h₁ : β ≤ α) (h₂ : γ ≤ α) (h : β = γ) (x : G α) :
    HEq (B.map h₁ x) (B.map h₂ x) := by subst h; rfl

omit [SemilatticeInf Y] in
private lemma groupInv_mul_heq {α β : Y} (h : α = β) {a₁ a₂ : G α} {b₁ b₂ : G β}
    (h₁ : HEq a₁ b₁) (h₂ : HEq a₂ b₂) : HEq (a₁ * a₂) (b₁ * b₂) := by
  subst h; cases h₁; cases h₂; rfl

omit [SemilatticeInf Y] in
private lemma groupInv_inv_heq {α β : Y} (h : α = β) {a : G α} {b : G β} (h₁ : HEq a b) :
    HEq a⁻¹ b⁻¹ := by subst h; cases h₁; rfl

omit [SemilatticeInf Y] [∀ α, Group (G α)] in
private lemma groupAsInv_heq {α β : Y} (h : α = β) {a : G α} {b : G β} (h₁ : HEq a b) :
    HEq (Semigroup.GroupAsInverseSemigroup.mk a) (Semigroup.GroupAsInverseSemigroup.mk b) := by
  subst h; cases h₁; rfl

/-- Płonka bundle of right-conjugation quandles `Quandle.ConjN (-1) (G α)` ($x \triangleright y =
x^{-1} y x$) induced by a strong semilattice bundle of groups (Example 5.5). -/
def conjPlonkaBundle (B : Semigroup.StrongSemilatticeBundle Y G) :
    Shelf.PlonkaBundle Y (fun α ↦ Quandle.ConjN (-1) (G α)) where
  map _ _ h := Quandle.ConjN.map (-1) (mulHomToMonoidHom (B.map h))
  map_refl α x := Quandle.ConjN.ext (B.map_refl α x.val)
  map_comp _ _ _ h₁ h₂ x := Quandle.ConjN.ext (B.map_comp h₁ h₂ x.val)

/-- Płonka bundle of core quandles `Quandle.Core (G α)` ($x \triangleright y = x y^{-1} x$)
induced by a strong semilattice bundle of groups (Example 5.5). -/
def corePlonkaBundle (B : Semigroup.StrongSemilatticeBundle Y G) :
    Shelf.PlonkaBundle Y (fun α ↦ Quandle.Core (G α)) where
  map _ _ h := Quandle.Core.map (mulHomToMonoidHom (B.map h))
  map_refl α x := Quandle.Core.ext (B.map_refl α x.val)
  map_comp _ _ _ h₁ h₂ x := Quandle.Core.ext (B.map_comp h₁ h₂ x.val)

/-- Example 5.5 (conjugation case): the Płonka sum of right-conjugation quandles
`Quandle.ConjN (-1) (G α)` of a strong semilattice of groups is shelf-isomorphic (`≃◃`) to
`CliffordConjQuasiQuandle (Semigroup.StrongSemilattice B.toGroupInverse)`. -/
def conjPlonkaEquiv (B : Semigroup.StrongSemilatticeBundle Y G) :
    @ShelfEquiv (Shelf.PlonkaSum (conjPlonkaBundle B))
      (CliffordConjQuasiQuandle (Semigroup.StrongSemilattice B.toGroupInverse))
      inferInstance
      (CliffordConjQuasiQuandle.quasiQuandle
        (Semigroup.StrongSemilattice.isCliffordSemigroup_of_group B)).toShelf :=
  let hC := Semigroup.StrongSemilattice.isCliffordSemigroup_of_group B
  let _ := CliffordConjQuasiQuandle.quasiQuandle hC
  { toFun := fun p ↦ ⟨⟨p.idx, ⟨p.val.val⟩⟩⟩
    invFun := fun q ↦ ⟨q.val.idx, Quandle.ConjN.ofVal q.val.val.val⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_act' := fun {a b} ↦ by
      apply CliffordConjQuasiQuandle.ext
      rw [CliffordConjQuasiQuandle.act_val hC]
      have hidx : a.idx ⊓ b.idx = (a.idx ⊓ b.idx) ⊓ a.idx := by
        rw [inf_assoc, inf_comm b.idx a.idx, ← inf_assoc, inf_idem]
      refine Semigroup.StrongSemilattice.ext hidx (groupAsInv_heq hidx ?_)
      have hl : HEq ((a ◃ b).val.val)
          ((B.map (inf_le_left (a := a.idx) (b := b.idx)) a.val.val)⁻¹ *
            B.map inf_le_right b.val.val * B.map inf_le_left a.val.val) := by
        rw [Shelf.PlonkaSum.act_val]
        simp only [conjPlonkaBundle, Quandle.ConjN.act_eq, Quandle.ConjN.map_apply,
          Quandle.ConjN.val_ofVal, zpow_neg_one, neg_neg, zpow_one]
        rfl
      refine hl.trans ?_
      change HEq _
        (B.map inf_le_left (B.map inf_le_left a.val.val⁻¹ * B.map inf_le_right b.val.val) *
          B.map inf_le_right a.val.val)
      rw [map_mul, map_inv_mulHom, map_inv_mulHom, B.map_comp, B.map_comp]
      exact groupInv_mul_heq hidx
        (groupInv_mul_heq hidx (groupInv_inv_heq hidx (groupInv_map_heq _ _ hidx a.val.val))
          (groupInv_map_heq _ _ hidx b.val.val))
        (groupInv_map_heq _ _ hidx a.val.val) }

/-- Example 5.5 (core case): the Płonka sum of core quandles `Quandle.Core (G α)` of a strong
semilattice of groups is shelf-isomorphic (`≃◃`) to
`CliffordCoreQuasiQuandle (Semigroup.StrongSemilattice B.toGroupInverse)`. -/
def corePlonkaEquiv (B : Semigroup.StrongSemilatticeBundle Y G) :
    @ShelfEquiv (Shelf.PlonkaSum (corePlonkaBundle B))
      (CliffordCoreQuasiQuandle (Semigroup.StrongSemilattice B.toGroupInverse))
      inferInstance
      (CliffordCoreQuasiQuandle.quasiQuandle
        (Semigroup.StrongSemilattice.isCliffordSemigroup_of_group B)).toShelf :=
  let hC := Semigroup.StrongSemilattice.isCliffordSemigroup_of_group B
  let _ := CliffordCoreQuasiQuandle.quasiQuandle hC
  { toFun := fun p ↦ ⟨⟨p.idx, ⟨p.val.val⟩⟩⟩
    invFun := fun q ↦ ⟨q.val.idx, Quandle.Core.ofVal q.val.val.val⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_act' := fun {a b} ↦ by
      apply CliffordCoreQuasiQuandle.ext
      rw [CliffordCoreQuasiQuandle.act_val hC]
      have hidx : a.idx ⊓ b.idx = (a.idx ⊓ b.idx) ⊓ a.idx := by
        rw [inf_assoc, inf_comm b.idx a.idx, ← inf_assoc, inf_idem]
      refine Semigroup.StrongSemilattice.ext hidx (groupAsInv_heq hidx ?_)
      have hl : HEq ((a ◃ b).val.val)
          (B.map (inf_le_left (a := a.idx) (b := b.idx)) a.val.val *
            (B.map inf_le_right b.val.val)⁻¹ * B.map inf_le_left a.val.val) := by
        rw [Shelf.PlonkaSum.act_val]
        simp only [corePlonkaBundle, Quandle.Core.act_eq, Quandle.Core.map_apply,
          Quandle.Core.val_ofVal]
        rfl
      refine hl.trans ?_
      change HEq _
        (B.map inf_le_left (B.map inf_le_left a.val.val * B.map inf_le_right b.val.val⁻¹) *
          B.map inf_le_right a.val.val)
      rw [map_mul, map_inv_mulHom, map_inv_mulHom, B.map_comp, B.map_comp]
      exact groupInv_mul_heq hidx
        (groupInv_mul_heq hidx (groupInv_map_heq _ _ hidx a.val.val)
          (groupInv_inv_heq hidx (groupInv_map_heq _ _ hidx b.val.val)))
        (groupInv_map_heq _ _ hidx a.val.val) }

end StrongSemilatticeClifford

section CliffordConverse

/-- Example 5.5 (converse, conjugation): `CliffordConjQuasiQuandle X` satisfies ($\ast$). -/
theorem CliffordConjQuasiQuandle.condStar {X : Type*} [InverseSemigroup X]
    (hC : Semigroup.IsCliffordSemigroup X) :
    @QuasiRack.CondStar _ (CliffordConjQuasiQuandle.quasiQuandle hC).toQuasiRack := by
  let _ := CliffordConjQuasiQuandle.quasiQuandle hC
  rw [QuasiRack.condStar_iff]
  intro x y; apply funext; intro z; apply CliffordConjQuasiQuandle.ext
  rw [CliffordConjQuasiQuandle.leftMulIdem_val hC, CliffordConjQuasiQuandle.act_val hC,
    Function.comp_apply, CliffordConjQuasiQuandle.leftMulIdem_val hC,
    CliffordConjQuasiQuandle.leftMulIdem_val hC]
  have hex : IsIdempotentElem (x.val * star x.val) :=
    InverseSemigroup.mul_star_self_mem_idempotents x.val
  have hey : IsIdempotentElem (y.val * star y.val) :=
    InverseSemigroup.mul_star_self_mem_idempotents y.val
  rw [hC.mul_star_mul, hC.mul_star_mul, star_star, ← hC.mul_star_eq_star_mul x.val,
    mul_assoc (x.val * star x.val), hC _ hey (x.val * star x.val),
    ← mul_assoc (x.val * star x.val), hex.eq, mul_assoc]

/-- Example 5.5 (converse, core): `CliffordCoreQuasiQuandle X` satisfies ($\ast$). -/
theorem CliffordCoreQuasiQuandle.condStar {X : Type*} [InverseSemigroup X]
    (hC : Semigroup.IsCliffordSemigroup X) :
    @QuasiRack.CondStar _ (CliffordCoreQuasiQuandle.quasiQuandle hC).toQuasiRack := by
  let _ := CliffordCoreQuasiQuandle.quasiQuandle hC
  rw [QuasiRack.condStar_iff]
  intro x y; apply funext; intro z; apply CliffordCoreQuasiQuandle.ext
  rw [CliffordCoreQuasiQuandle.leftMulIdem_val hC, CliffordCoreQuasiQuandle.act_val hC,
    Function.comp_apply, CliffordCoreQuasiQuandle.leftMulIdem_val hC,
    CliffordCoreQuasiQuandle.leftMulIdem_val hC]
  have hex : IsIdempotentElem (x.val * star x.val) :=
    InverseSemigroup.mul_star_self_mem_idempotents x.val
  have hey : IsIdempotentElem (y.val * star y.val) :=
    InverseSemigroup.mul_star_self_mem_idempotents y.val
  rw [hC.mul_star_mul, hC.mul_star_mul, star_star, ← hC.mul_star_eq_star_mul y.val,
    mul_assoc (x.val * star x.val), hC _ hey (x.val * star x.val),
    ← mul_assoc (x.val * star x.val), hex.eq, mul_assoc]

/-- Example 5.5 (converse): every Clifford conjugation quasi quandle is a Płonka sum of quandles. -/
theorem CliffordConjQuasiQuandle.exists_plonkaSum_quandles.{u} {X : Type u} [InverseSemigroup X]
    (hC : Semigroup.IsCliffordSemigroup X) :
    let _ := CliffordConjQuasiQuandle.quasiQuandle hC
    ∃ (Y : Type u) (_ : SemilatticeInf Y) (F : Y → Type u) (_ : ∀ α, Quandle (F α))
      (B : Shelf.PlonkaBundle Y F),
      Nonempty (CliffordConjQuasiQuandle X ≃◃ Shelf.PlonkaSum B) := by
  let _ := CliffordConjQuasiQuandle.quasiQuandle hC
  let hS := CliffordConjQuasiQuandle.condStar hC
  let _ := PlonkaIndex.semilatticeInf hS
  let _ := fun α ↦ PlonkaFiber.quandle hS α
  refine ⟨PlonkaIndex (CliffordConjQuasiQuandle X), PlonkaIndex.semilatticeInf hS,
    PlonkaFiber (CliffordConjQuasiQuandle X), fun α ↦ PlonkaFiber.quandle hS α, ?_, ?_⟩
  · exact plonkaDecompBundle hS QuasiQuandle.condTripleStar
  · exact ⟨plonkaDecompEquiv hS QuasiQuandle.condTripleStar⟩

/-- Example 5.5 (converse): every Clifford core quasi quandle is a Płonka sum of quandles. -/
theorem CliffordCoreQuasiQuandle.exists_plonkaSum_quandles.{u} {X : Type u} [InverseSemigroup X]
    (hC : Semigroup.IsCliffordSemigroup X) :
    let _ := CliffordCoreQuasiQuandle.quasiQuandle hC
    ∃ (Y : Type u) (_ : SemilatticeInf Y) (F : Y → Type u) (_ : ∀ α, Quandle (F α))
      (B : Shelf.PlonkaBundle Y F),
      Nonempty (CliffordCoreQuasiQuandle X ≃◃ Shelf.PlonkaSum B) := by
  let _ := CliffordCoreQuasiQuandle.quasiQuandle hC
  let hS := CliffordCoreQuasiQuandle.condStar hC
  let _ := PlonkaIndex.semilatticeInf hS
  let _ := fun α ↦ PlonkaFiber.quandle hS α
  refine ⟨PlonkaIndex (CliffordCoreQuasiQuandle X), PlonkaIndex.semilatticeInf hS,
    PlonkaFiber (CliffordCoreQuasiQuandle X), fun α ↦ PlonkaFiber.quandle hS α, ?_, ?_⟩
  · exact plonkaDecompBundle hS QuasiQuandle.condTripleStar
  · exact ⟨plonkaDecompEquiv hS QuasiQuandle.condTripleStar⟩

end CliffordConverse

/-! ### 4. Remark 5.6: Quasi Racks That Are Not Płonka Sums of Racks -/

section NonPlonka

private lemma shelfEquiv_leftMulInv {A B : Type*} [QuasiRack A] [QuasiRack B]
    (e : A ≃◃ B) (x y : A) :
    e (QuasiRack.leftMulInv x y) = QuasiRack.leftMulInv (e x) (e y) := by
  have hrel : Function.IsRelInv (Shelf.leftMul (e x)) (e ∘ QuasiRack.leftMulInv x ∘ e.symm) := by
    have hL : Shelf.leftMul (e x) = e ∘ Shelf.leftMul x ∘ e.symm := funext fun z ↦ by
      rw [Function.comp_apply, Function.comp_apply, Shelf.leftMul_apply, Shelf.leftMul_apply,
        e.map_act, e.apply_symm_apply]
    have hx := QuasiRack.isRelInv_leftMul x
    refine ⟨funext fun z ↦ ?_, funext fun z ↦ ?_, funext fun z ↦ ?_⟩
    · simp only [Function.comp_apply, hL, e.symm_apply_apply]
      exact congrArg e (congrFun hx.1 (e.symm z))
    · simp only [Function.comp_apply, hL, e.symm_apply_apply]
      exact congrArg e (congrFun hx.2.1 (e.symm z))
    · simp only [Function.comp_apply, hL, e.symm_apply_apply]
      exact congrArg e (congrFun hx.2.2 (e.symm z))
  have heq := (QuasiRack.isRelInv_leftMul (e x)).unique hrel
  simpa only [Function.comp_apply, e.symm_apply_apply] using (congrFun heq (e y)).symm

private lemma shelfEquiv_leftMulIdem {A B : Type*} [QuasiRack A] [QuasiRack B]
    (e : A ≃◃ B) (x y : A) :
    e (QuasiRack.leftMulIdem x y) = QuasiRack.leftMulIdem (e x) (e y) := by
  rw [QuasiRack.leftMulIdem_apply, QuasiRack.leftMulIdem_apply, e.map_act,
    shelfEquiv_leftMulInv e x y]

/-- Any quasi rack shelf-isomorphic (`≃◃`) to a Płonka sum of racks must satisfy
($\ast\ast\ast$). -/
theorem not_exists_plonkaSum_of_not_condTripleStar {X : Type*} [QuasiRack X]
    (h : ¬ QuasiRack.CondTripleStar X) :
    ¬ ∃ (Y : Type*) (_ : SemilatticeInf Y) (F : Y → Type*) (_ : ∀ α, Rack (F α))
      (B : Shelf.PlonkaBundle Y F), Nonempty (X ≃◃ Shelf.PlonkaSum B) := by
  rintro ⟨Y, _, F, _, B, ⟨e⟩⟩
  apply h
  rw [QuasiRack.condTripleStar_iff]
  intro x
  apply e.injective
  rw [shelfEquiv_leftMulIdem e x x]
  exact (QuasiRack.condTripleStar_iff _).mp (plonkaSum_condTripleStar B) (e x)

/-- Any quasi rack shelf-isomorphic (`≃◃`) to a Płonka sum of racks must satisfy ($\ast$). -/
theorem not_exists_plonkaSum_of_not_condStar {X : Type*} [QuasiRack X]
    (h : ¬ QuasiRack.CondStar X) :
    ¬ ∃ (Y : Type*) (_ : SemilatticeInf Y) (F : Y → Type*) (_ : ∀ α, Rack (F α))
      (B : Shelf.PlonkaBundle Y F), Nonempty (X ≃◃ Shelf.PlonkaSum B) := by
  rintro ⟨Y, _, F, _, B, ⟨e⟩⟩
  apply h
  rw [QuasiRack.condStar_iff]
  intro x y; apply funext; intro z
  apply e.injective
  simp only [Function.comp_apply]
  rw [shelfEquiv_leftMulIdem e (x ◃ y) z, e.map_act, shelfEquiv_leftMulIdem e x,
    shelfEquiv_leftMulIdem e y]
  exact congrFun ((QuasiRack.condStar_iff _).mp (plonkaSum_condStar B) (e x) (e y)) (e z)

/-- Remark 5.6: `IdemMapQuasiRack f hf` with $f \neq \mathrm{id}$ cannot be a Płonka sum of
racks. -/
theorem not_exists_plonkaSum_idemMapQuasiRack {X : Type*} {f : X → X} (hf : f ∘ f = f)
    (hne : f ≠ id) :
    ¬ ∃ (Y : Type*) (_ : SemilatticeInf Y) (F : Y → Type*) (_ : ∀ α, Rack (F α))
      (B : Shelf.PlonkaBundle Y F), Nonempty (IdemMapQuasiRack f hf ≃◃ Shelf.PlonkaSum B) := by
  apply not_exists_plonkaSum_of_not_condTripleStar
  rw [QuasiRack.condTripleStar_iff]
  intro h
  apply hne
  funext x
  have hx := congrArg IdemMapQuasiRack.val (h ⟨x⟩)
  rwa [IdemMapQuasiRack.leftMulIdem_val] at hx

/-- Remark 5.6: `CliffordDeformedQuasiRack (Semigroup.InfSemigroup Bool) ⟨false⟩` cannot be a
Płonka sum of racks. -/
theorem not_exists_plonkaSum_cliffordDeformed :
    let _ := CliffordDeformedQuasiRack.quasiRack (isCliffordSemigroup_infSemigroup Bool)
      (Semigroup.InfSemigroup.isIdempotentElem (⟨false⟩ : Semigroup.InfSemigroup Bool))
    ¬ ∃ (Y : Type*) (_ : SemilatticeInf Y) (F : Y → Type*) (_ : ∀ α, Rack (F α))
      (B : Shelf.PlonkaBundle Y F),
      Nonempty (CliffordDeformedQuasiRack (Semigroup.InfSemigroup Bool) ⟨false⟩ ≃◃
        Shelf.PlonkaSum B) :=
  let _ := CliffordDeformedQuasiRack.quasiRack (isCliffordSemigroup_infSemigroup Bool)
    (Semigroup.InfSemigroup.isIdempotentElem (⟨false⟩ : Semigroup.InfSemigroup Bool))
  not_exists_plonkaSum_of_not_condTripleStar not_condTripleStar_deformed_infSemigroup_bool

/-- Remark 5.6: `Rem218Three` satisfies ($\ast\ast\ast$) yet fails ($\ast$), hence cannot be a
Płonka sum of racks. -/
theorem not_exists_plonkaSum_rem218Three :
    QuasiRack.CondTripleStar Rem218Three ∧
    ¬ ∃ (Y : Type*) (_ : SemilatticeInf Y) (F : Y → Type*) (_ : ∀ α, Rack (F α))
      (B : Shelf.PlonkaBundle Y F), Nonempty (Rem218Three ≃◃ Shelf.PlonkaSum B) :=
  ⟨Rem218Three.condTripleStar, not_exists_plonkaSum_of_not_condStar Rem218Three.not_condStar⟩

end NonPlonka

/-! ### 5. Theorem 5.7: Strong Semilattice of Fiber Derived Solutions -/

section StrongSemilatticeDerived
variable {Y : Type*} [SemilatticeInf Y] {X : Y → Type*} [∀ α, Rack (X α)]

/-- The strong semilattice bundle of fiber derived solutions `(X α, shelfDerivedSol (X α))`
associated with a Płonka bundle of racks (Theorem 5.7). -/
def plonkaDerivedSolBundle (B : Shelf.PlonkaBundle Y X) :
    StrongSemilatticeSolBundle Y X (fun α ↦ shelfDerivedSol (X α)) where
  isSol α := isYBESolution_shelfDerivedSol (X := X α)
  map _ _ h := B.map h
  map_sol _ _ h x y := by
    simp only [shelfDerivedSol_apply, ShelfHom.map_act]
  map_refl α x := B.map_refl α x
  map_comp _ _ _ h₁ h₂ x := B.map_comp h₁ h₂ x

/-- Canonical bijection between `Shelf.PlonkaSum B` and
`StrongSemilatticeSol (plonkaDerivedSolBundle B)` (Theorem 5.7). -/
def plonkaSumEquivStrongSemilatticeSol (B : Shelf.PlonkaBundle Y X) :
    Shelf.PlonkaSum B ≃ StrongSemilatticeSol (plonkaDerivedSolBundle B) where
  toFun p := ⟨p.idx, p.val⟩
  invFun q := ⟨q.idx, q.val⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Theorem 5.7: under `plonkaSumEquivStrongSemilatticeSol B`, the derived solution
`QuasiRack.derivedMap (Shelf.PlonkaSum B)` coincides with the strong semilattice solution
`StrongSemilatticeSol.sol (plonkaDerivedSolBundle B)`. -/
theorem plonkaSum_derivedMap_eq_strongSemilatticeSol (B : Shelf.PlonkaBundle Y X)
    (a b : Shelf.PlonkaSum B) :
    let e := plonkaSumEquivStrongSemilatticeSol B
    let p := QuasiRack.derivedMap (Shelf.PlonkaSum B) (a, b)
    (e p.1, e p.2) = StrongSemilatticeSol.sol (plonkaDerivedSolBundle B) (e a, e b) := by
  dsimp only
  rw [QuasiRack.derivedMap_apply, plonkaSum_leftMulIdem, StrongSemilatticeSol.sol_apply]
  have hcomm : b.idx ⊓ a.idx = a.idx ⊓ b.idx := inf_comm _ _
  have hsol : ∀ {α : Y} (u v : X α),
      (shelfDerivedSol (X α) (u, v)).1 = v ∧ (shelfDerivedSol (X α) (u, v)).2 = v ◃ u := by
    intro α u v; rw [shelfDerivedSol_apply]; exact ⟨rfl, rfl⟩
  refine Prod.ext ?_ ?_
  · refine StrongSemilatticeSol.ext rfl ?_
    change HEq (B.map inf_le_right b.val)
      (shelfDerivedSol (X (a.idx ⊓ b.idx))
        (B.map inf_le_left a.val, B.map inf_le_right b.val)).1
    rw [(hsol _ _).1]
  · refine StrongSemilatticeSol.ext (by
      change (b ◃ a).idx = a.idx ⊓ b.idx; rw [Shelf.PlonkaSum.act_idx, hcomm]) ?_
    change HEq (b ◃ a).val
      (shelfDerivedSol (X (a.idx ⊓ b.idx))
        (B.map inf_le_left a.val, B.map inf_le_right b.val)).2
    rw [(hsol _ _).2, Shelf.PlonkaSum.act_val]
    exact act_heq_plonka hcomm (map_heq_plonka _ _ hcomm b.val) (map_heq_plonka _ _ hcomm a.val)

/-- Theorem 5.7 explicit formula:
$r_\triangleright(a, b) = r_{\alpha\beta}(\phi_{\alpha,\alpha\beta}(a),
\phi_{\beta,\alpha\beta}(b))$ for $a \in X_\alpha$, $b \in X_\beta$. -/
theorem plonkaSum_derivedMap_formula (B : Shelf.PlonkaBundle Y X)
    {α β : Y} (a : X α) (b : X β) :
    QuasiRack.derivedMap (Shelf.PlonkaSum B) (⟨α, a⟩, ⟨β, b⟩) =
      (⟨α ⊓ β, (shelfDerivedSol (X (α ⊓ β)) (B.map inf_le_left a, B.map inf_le_right b)).1⟩,
       ⟨α ⊓ β, (shelfDerivedSol (X (α ⊓ β)) (B.map inf_le_left a, B.map inf_le_right b)).2⟩) := by
  have h := plonkaSum_derivedMap_eq_strongSemilatticeSol B ⟨α, a⟩ ⟨β, b⟩
  refine Prod.ext ?_ ?_
  · exact (plonkaSumEquivStrongSemilatticeSol B).injective (congrArg Prod.fst h)
  · exact (plonkaSumEquivStrongSemilatticeSol B).injective (congrArg Prod.snd h)

end StrongSemilatticeDerived

end Papers.arxiv_2512_04215
