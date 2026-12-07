# Cylindric Quasi-Implication Algebras (`arXiv:2511.16968v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Joseph McDonald, *"Cylindric quasi-implication algebras"* (`arXiv:2511.16968v1`).

## Formalization Notes

All main definitions, lemmas, propositions, and theorems in Joseph McDonald, *"Cylindric quasi-implication algebras"* (`arXiv:2511.16968v1`, `main.tex`) hold as stated and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The following minor proof-level boundary cases and notation typos in the preprint are recorded for precision:

1. **Zero-element boundary case in `Lemma 4.6(2)` (MacLaren frame representation lemma, `main.tex:376–396`) and `Lemma 4.11(2)` (Goldblatt frame representation lemma, `main.tex:469–493`)**:
   - **Source statement**: Both lemmas state $\psi(x \cdot 0) = \psi(x)^\perp$ (for the MacLaren frame on $A \setminus \{0\}$) and $\phi(x \cdot 0) = \phi(x)^\perp$ (for the Goldblatt frame on $\mathfrak{F}(A)$) for all $x \in A$.
   - **Discrepancy in proof**: The proof of `Lemma 4.6(2)` (`main.tex:393`) evaluates $y \cdot (x \cdot 0) = 1$ by instantiating $z = x \in \psi(x) \subseteq A \setminus \{0\}$, and the proof of `Lemma 4.11(2)` (`main.tex:484`) forms the principal proper filter $\beta = {\uparrow}x \in \phi(x) \subseteq \mathfrak{F}(A)$. When $x = 0$, neither $0 \in A \setminus \{0\}$ nor ${\uparrow}0 \in \mathfrak{F}(A)$ holds (since $0 \in {\uparrow}0$).
   - **Resolution**: Both stated identities $\psi(0 \cdot 0) = \psi(0)^\perp$ and $\phi(0 \cdot 0) = \phi(0)^\perp$ remain true at $x = 0$, because $\psi(0) = \emptyset$ and $\phi(0) = \emptyset$, so $\psi(0)^\perp = A \setminus \{0\} = \psi(1) = \psi(0 \cdot 0)$ and $\phi(0)^\perp = \mathfrak{F}(A) = \phi(1) = \phi(0 \cdot 0)$. In `MacLarenFrame.psi_compl` and `GoldblattFrame.phi_compl`, the proof splits on `x = 0` versus `x ≠ 0`.

2. **Minor notation typos in the preprint text**:
   - `main.tex:190`: writes $\langle A; p_s \rangle$ instead of $\langle A; \pi_s \rangle$ for the Sasaki hook operation.
   - `main.tex:259`: refers to "condition 3 of Definition 3.13" where item 4 of Definition 3.13 ($I$-dimensional cylindric quasi-implication algebra) is intended.
   - `main.tex:377`: states "Let $X$ be an $I$-dimensional cylindric quasi-implication algebra" instead of $A$.
   - `main.tex:408`: writes $\psi(\delta^M_{i,k})$ instead of $\psi(d_{i,k})$.
   - `main.tex:515–519`: omits the trailing $\cdot 0$ in $\Diamond_k(((d_{i,k} \cdot d_{k,l}) \cdot (d_{i,k} \cdot 0)) \cdot 0) = d_{i,l}$ inside Equation `(4.16)`.

## Source & Attribution

- **Title**: *Cylindric quasi-implication algebras*
- **Author(s)**: Joseph McDonald
- **Copyright**: Copyright © 2025 Joseph McDonald (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.16968 (`arXiv:2511.16968v1`); arXiv math.RA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, and theorem in `main.tex` (Sections 2–4) is formalized and proved completely in Lean 4 on canonical `Mathlib` and `PaperLib` carriers, with zero `sorry`s. All cited background results (Hardegree's equivalence between bounded quasi-implication algebras and orthomodular lattices, Kalmbach's equational characterization of orthomodular lattices, and McDonald's monadic quasi-implication and orthoframe lemmas) are proved directly from `Mathlib`, `TauCeti`, and `PaperLib`.

## Module Overview

- `PaperLib/Logic/QuantumAlgebra/QuasiImplication.lean`: reusable formalization of Hardegree's quasi-implication algebras (`QuasiImplicationAlgebra`), bounded quasi-implication algebras (`BoundedQuasiImplicationAlgebra`), their induced partial order and meet formula, and the bidirectional equivalence with orthomodular lattices (`ComplOrthomodularLattice`) via the Sasaki hook.
- `PaperLib/Logic/NonClassical/QuantumMonadicAlgebra.lean` & `PaperLib/Order/Lattice/Orthoframe.lean` & `PaperLib/Order/Ortholattice/Basic.lean`: canonical `Subortholattice`, `QuantumLogic.MonadicOrtholattice`, `QuantumLogic.QuantumMonadicAlgebra`, `Ortholattice.Orthoframe`, and `QuantumLogic.MonadicOrthoframe` structures reused directly across the paper modules.
- `Papers/arxiv_2511_16968/QuantumCylindric.lean` (Section 2): Kalmbach's equational characterization of orthomodular lattices (`orthomodular_tfae_equational`), closure of orthomodular lattices under binary/indexed products, surjective ortholattice homomorphic images, and `Subortholattice`, monadic ortholattice recalls (`existsOp_eq_self_iff_compl`, `monadicClosedSubortholattice`), diagonal-free and full `I`-dimensional cylindric ortholattices and quantum cylindric algebras (`DiagFreeCylindricOrtholattice`, `DiagFreeQuantumCylindricAlgebra`, `CylindricOrtholattice`, `QuantumCylindricAlgebra`), and the embedding from `CylindricBooleanAlgebra`.
- `Papers/arxiv_2511_16968/CylindricQuasiImplication.lean` (Section 3): monadic quasi-implication algebras (`MonadicQuasiImplicationAlgebra`), idempotence and monotonicity of `◇` (`diaOp_idem`, `diaOp_mono`), `I`-dimensional cylindric quasi-implication algebras (`CylindricQuasiImplicationAlgebra`), Sasaki-hook meet recovery (`useful_lemma`), mutual inverse conversions between `QuantumCylindricAlgebra` and `CylindricQuasiImplicationAlgebra`, homomorphisms (`QuantumCylindricHom`, `CylindricQuasiImplicationHom`), and the category isomorphism `qcaIsoCqia : Cat.of (QCACat.{u, v} I) ≅ Cat.of (CQIACat.{u, v} I)` (`qcaEquivCqia`).
- `Papers/arxiv_2511_16968/Orthoframe.lean` (Section 4): canonical recalls for `Ortholattice.Orthoframe` and `QuantumLogic.MonadicOrthoframe` (including `R[R[{x}]^⊥] = R[{x}]^⊥`), `I`-dimensional cylindric orthoframes (`CylindricOrthoframe`), and concrete witnesses on `Bool` and `I → Bool`.
- `Papers/arxiv_2511_16968/MacLarenFrame.lean` (Section 4.1): nonzero elements `NonzeroElem A`, principal upper-set maps `ψ`, polar lemmas (`macLaren_polar_rel_singleton`, `macLaren_mem_rel_polar_rel_singleton`, `psi_inter`, `psi_compl`), bridge equality with `Ortholattice.macLarenOrthoframe`, and the MacLaren cylindric orthoframe `macLarenFrame I A` (`X^M_A`).
- `Papers/arxiv_2511_16968/GoldblattFrame.lean` (Section 4.2): filters (`QIAFilter`) and proper filters (`ProperQIAFilter`), canonical order-isomorphism with `Order.PFilter` (`QIAFilter.equivPFilter`), representation identities on `φ(x)` (`phi_inter`, `phi_compl`), the Goldblatt cylindric orthoframe `goldblattFrame I A` (`X^G_A`), and non-Boolean nontrivial-diagonal witnesses (`exists_nonBoolean_cqia_and_frames`, `exists_nonBoolean_cqia_nontrivial_diag_and_frames`).
- `Papers/arxiv_2511_16968.lean`: top-level export module importing all five paper modules.
- `## Formalization Notes`: formalization notes and minor typesetting discrepancies in the source preprint.
