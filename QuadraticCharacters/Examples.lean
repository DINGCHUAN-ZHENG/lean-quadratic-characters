/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import QuadraticCharacters.Basic

/-!
# Examples of Quadratic Characters and Quadratic Subextensions

This file demonstrates how to instantiate the main equivalence of `QuadraticCharacters.Basic`
for the absolute Galois group of `ℚ` (`K = ℚ`, `Ω = AlgebraicClosure ℚ`), as well as for an
arbitrary finite Galois extension.

## Main definitions

* `QuadraticCharacters.Examples.ratAbsoluteQuadraticEquiv`: specialization of
  `InfiniteGalois.quadraticCharacterEquivQuadraticSubextension` to `ℚ` and `AlgebraicClosure ℚ`.
* `QuadraticCharacters.Examples.ratCharacterOfQuadraticField`: the unique nontrivial continuous
  quadratic character of `Gal(ℚ̄ / ℚ)` attached to a quadratic intermediate field in
  `AlgebraicClosure ℚ`.
-/

@[expose] public section

noncomputable section

namespace QuadraticCharacters.Examples

open IntermediateField

/-- The canonical bijection between nontrivial continuous quadratic characters of the absolute
Galois group `Gal(ℚ̄ / ℚ)` and quadratic number fields inside `AlgebraicClosure ℚ`. -/
def ratAbsoluteQuadraticEquiv :
    {χ : InfiniteGalois.QuadraticCharacter ℚ (AlgebraicClosure ℚ) // χ ≠ 1} ≃
      {E : IntermediateField ℚ (AlgebraicClosure ℚ) // Module.finrank ℚ E = 2} :=
  InfiniteGalois.quadraticCharacterEquivQuadraticSubextension ℚ (AlgebraicClosure ℚ)

/-- Given any quadratic intermediate field `E` of `AlgebraicClosure ℚ / ℚ`, extract the unique
nontrivial continuous quadratic character of `Gal(ℚ̄ / ℚ)` whose kernel fixes `E`. -/
def ratCharacterOfQuadraticField (E : IntermediateField ℚ (AlgebraicClosure ℚ))
    (hE : Module.finrank ℚ E = 2) :
    InfiniteGalois.QuadraticCharacter ℚ (AlgebraicClosure ℚ) :=
  (ratAbsoluteQuadraticEquiv.symm ⟨E, hE⟩).1

/-- The kernel of `ratCharacterOfQuadraticField E hE` equals `E.fixingSubgroup`. -/
theorem ker_ratCharacterOfQuadraticField (E : IntermediateField ℚ (AlgebraicClosure ℚ))
    (hE : Module.finrank ℚ E = 2) :
    (ratCharacterOfQuadraticField E hE).toMonoidHom.ker = E.fixingSubgroup :=
  InfiniteGalois.ker_quadraticCharacterEquivQuadraticSubextension_symm ℚ (AlgebraicClosure ℚ)
    ⟨E, hE⟩

/-- The fixed field of the kernel of `ratCharacterOfQuadraticField E hE` is `E`. -/
theorem fixedField_ratCharacterOfQuadraticField (E : IntermediateField ℚ (AlgebraicClosure ℚ))
    (hE : Module.finrank ℚ E = 2) :
    InfiniteGalois.quadraticCharacterFixedField ℚ (AlgebraicClosure ℚ)
      (ratCharacterOfQuadraticField E hE) = E :=
  InfiniteGalois.quadraticCharacterFixedField_symm_apply ℚ (AlgebraicClosure ℚ) ⟨E, hE⟩

/-- Example specialization to a finite Galois extension `L / K` using abstract group
homomorphisms. -/
def finiteGaloisQuadraticEquiv (K L : Type*) [Field K] [Field L] [Algebra K L]
    [IsGalois K L] [FiniteDimensional K L] :
    {χ : (L ≃ₐ[K] L) →* Multiplicative (ZMod 2) // χ ≠ 1} ≃
      {E : IntermediateField K L // Module.finrank K E = 2} :=
  IsGalois.quadraticCharacterEquivQuadraticSubextension K L

end QuadraticCharacters.Examples
