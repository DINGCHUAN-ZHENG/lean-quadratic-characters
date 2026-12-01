/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.GroupTheory.IndexNormal
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Instances.ZMod

/-!
# Continuous Quadratic Characters and Quadratic Subextensions

This file establishes the canonical bijection between nontrivial continuous quadratic characters
of the Galois group of an arbitrary (possibly infinite) Galois extension `Ω / K`, equipped with
the Krull topology, and quadratic intermediate fields of `Ω / K`.

## Main definitions

* `InfiniteGalois.QuadraticCharacter`: continuous group homomorphisms
  `(Ω ≃ₐ[K] Ω) →ₜ* Multiplicative (ZMod 2)` with respect to the Krull topology.
* `InfiniteGalois.quadraticCharacterFixedField`: the intermediate field fixed by the kernel of a
  continuous quadratic character.
* `InfiniteGalois.quadraticCharacterEquivQuadraticSubextension`: the bijection between nontrivial
  continuous quadratic characters of `Ω / K` and intermediate fields of degree `2` over `K`.
* `IsGalois.quadraticCharacterEquivQuadraticSubextension`: the finite Galois specialization using
  ordinary group homomorphisms `(Ω ≃ₐ[K] Ω) →* Multiplicative (ZMod 2)`.

## Main statements

* `ContinuousMonoidHom.surjective_of_ne_one_zmod2`: every nontrivial continuous homomorphism into
  `Multiplicative (ZMod 2)` is surjective.
* `ContinuousMonoidHom.ext_of_ker_eq_zmod2`: a continuous homomorphism into
  `Multiplicative (ZMod 2)` is uniquely determined by its kernel.
* `InfiniteGalois.fixingSubgroup_quadraticCharacterFixedField`: the fixing subgroup of
  `quadraticCharacterFixedField K Ω χ` equals `χ.toMonoidHom.ker`.
* `InfiniteGalois.finrank_quadraticCharacterFixedField`: the fixed field of the kernel of a
  nontrivial continuous quadratic character has degree `2` over `K`.
* `InfiniteGalois.exists_quadraticCharacter_fixedField_eq`: every quadratic intermediate field
  arises as the fixed field of the kernel of a nontrivial continuous quadratic character.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter IV, §1 (Infinite Galois Theory).
* L. Ribes and P. Zalesskii, *Profinite Groups*, Chapter 2.
-/

@[expose] public section

noncomputable section

private theorem eq_of_ne_one_zmod2 {a b : Multiplicative (ZMod 2)} (ha : a ≠ 1) (hb : b ≠ 1) :
    a = b := by
  revert a b ha hb
  decide

private theorem natCard_multiplicative_zmod2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
  change Nat.card (ZMod 2) = 2
  simp

/-! ### General lemmas for `Multiplicative (ZMod 2)`-valued characters -/

namespace MonoidHom

/-- Every nontrivial group homomorphism `G →* Multiplicative (ZMod 2)` is surjective. -/
theorem surjective_of_ne_one_zmod2 {G : Type*} [Group G]
    {χ : G →* Multiplicative (ZMod 2)} (hχ : χ ≠ 1) : Function.Surjective χ := by
  have hex : ∃ g : G, χ g ≠ 1 := by
    by_contra! h
    exact hχ (MonoidHom.ext h)
  obtain ⟨g, hg⟩ := hex
  intro z
  by_cases hz : z = 1
  · exact ⟨1, (map_one χ).trans hz.symm⟩
  · exact ⟨g, eq_of_ne_one_zmod2 hg hz⟩

/-- Two group homomorphisms `G →* Multiplicative (ZMod 2)` with the same kernel are equal. -/
theorem ext_of_ker_eq_zmod2 {G : Type*} [Group G]
    {χ ψ : G →* Multiplicative (ZMod 2)} (h : χ.ker = ψ.ker) : χ = ψ := by
  ext g
  have hiff : χ g = 1 ↔ ψ g = 1 := SetLike.ext_iff.mp h g
  by_cases hg : χ g = 1
  · exact hg.trans (hiff.mp hg).symm
  · exact eq_of_ne_one_zmod2 hg (mt hiff.mpr hg)

end MonoidHom

namespace ContinuousMonoidHom

/-- Every nontrivial continuous homomorphism `G →ₜ* Multiplicative (ZMod 2)` on a topological group
is surjective. -/
theorem surjective_of_ne_one_zmod2 {G : Type*} [Group G] [TopologicalSpace G]
    {χ : G →ₜ* Multiplicative (ZMod 2)} (hχ : χ ≠ 1) : Function.Surjective χ := by
  have hχ' : χ.toMonoidHom ≠ 1 := fun h => hχ (by ext g; exact DFunLike.congr_fun h g)
  exact MonoidHom.surjective_of_ne_one_zmod2 hχ'

/-- Two continuous homomorphisms `G →ₜ* Multiplicative (ZMod 2)` with the same kernel are equal. -/
theorem ext_of_ker_eq_zmod2 {G : Type*} [Group G] [TopologicalSpace G]
    {χ ψ : G →ₜ* Multiplicative (ZMod 2)} (h : χ.toMonoidHom.ker = ψ.toMonoidHom.ker) : χ = ψ := by
  ext g
  exact DFunLike.congr_fun (MonoidHom.ext_of_ker_eq_zmod2 h) g

/-- The kernel of a continuous homomorphism `G →ₜ* Multiplicative (ZMod 2)` is closed. -/
theorem isClosed_ker_zmod2 {G : Type*} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* Multiplicative (ZMod 2)) : IsClosed (χ.toMonoidHom.ker : Set G) :=
  isClosed_singleton.preimage χ.continuous

/-- The kernel of a continuous homomorphism `G →ₜ* Multiplicative (ZMod 2)` is open. -/
theorem isOpen_ker_zmod2 {G : Type*} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* Multiplicative (ZMod 2)) : IsOpen (χ.toMonoidHom.ker : Set G) :=
  (isOpen_discrete ({1} : Set (Multiplicative (ZMod 2)))).preimage χ.continuous

end ContinuousMonoidHom

/-! ### Continuous quadratic characters of an arbitrary Galois extension -/

namespace InfiniteGalois

open IntermediateField

/-- A continuous quadratic character of a Galois extension `Ω / K`, i.e., a continuous group
homomorphism `(Ω ≃ₐ[K] Ω) →ₜ* Multiplicative (ZMod 2)` for the Krull topology. -/
abbrev QuadraticCharacter (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω] :=
  (Ω ≃ₐ[K] Ω) →ₜ* Multiplicative (ZMod 2)

variable (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]

/-- The intermediate field of `Ω / K` fixed by the kernel of a continuous quadratic character. -/
def quadraticCharacterFixedField (χ : QuadraticCharacter K Ω) : IntermediateField K Ω :=
  fixedField χ.toMonoidHom.ker

/-- The fixing subgroup of `quadraticCharacterFixedField K Ω χ` is the kernel of `χ`. -/
@[simp]
theorem fixingSubgroup_quadraticCharacterFixedField (χ : QuadraticCharacter K Ω) :
    (quadraticCharacterFixedField K Ω χ).fixingSubgroup = χ.toMonoidHom.ker :=
  fixingSubgroup_fixedField ⟨χ.toMonoidHom.ker, χ.isClosed_ker_zmod2⟩

/-- The fixed field of the kernel of a nontrivial continuous quadratic character has degree `2`
over `K`. -/
theorem finrank_quadraticCharacterFixedField (χ : QuadraticCharacter K Ω) (hχ : χ ≠ 1) :
    Module.finrank K (quadraticCharacterFixedField K Ω χ) = 2 := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index,
    fixingSubgroup_quadraticCharacterFixedField, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr (ContinuousMonoidHom.surjective_of_ne_one_zmod2 hχ)]
  exact (Nat.card_congr Subgroup.topEquiv.toEquiv).trans natCard_multiplicative_zmod2

/-- Different continuous quadratic characters determine different fixed fields. -/
theorem quadraticCharacterFixedField_injective :
    Function.Injective (quadraticCharacterFixedField K Ω) := by
  intro χ ψ h
  apply ContinuousMonoidHom.ext_of_ker_eq_zmod2
  rw [← fixingSubgroup_quadraticCharacterFixedField K Ω χ,
    ← fixingSubgroup_quadraticCharacterFixedField K Ω ψ, h]

/-- Every intermediate field `E` of degree `2` over `K` is the fixed field of the kernel of a
nontrivial continuous quadratic character of `Ω / K`. -/
theorem exists_quadraticCharacter_fixedField_eq (E : IntermediateField K Ω)
    (hE : Module.finrank K E = 2) :
    ∃ χ : QuadraticCharacter K Ω, χ ≠ 1 ∧ quadraticCharacterFixedField K Ω χ = E := by
  let H := E.fixingSubgroup
  have hindex : H.index = 2 := E.finrank_eq_fixingSubgroup_index.symm.trans hE
  have : H.Normal := Subgroup.normal_of_index_eq_two hindex
  have : FiniteDimensional K E := Module.finite_of_finrank_eq_succ hE
  have : DiscreteTopology ((Ω ≃ₐ[K] Ω) ⧸ H) :=
    QuotientGroup.discreteTopology_iff.mpr (IntermediateField.fixingSubgroup_isOpen E)
  let e : ((Ω ≃ₐ[K] Ω) ⧸ H) ≃* Multiplicative (ZMod 2) :=
    mulEquivOfPrimeCardEq hindex natCard_multiplicative_zmod2
  let f := e.toMonoidHom.comp (QuotientGroup.mk' H)
  let χ : QuadraticCharacter K Ω :=
    { f with
      continuous_toFun :=
        (continuous_of_discreteTopology (f := e)).comp continuous_quotient_mk' }
  have hker : χ.toMonoidHom.ker = H := by
    ext g
    change e ((QuotientGroup.mk' H) g) = 1 ↔ g ∈ H
    rw [← e.map_one, e.injective.eq_iff]
    exact QuotientGroup.eq_one_iff g
  have hfix : quadraticCharacterFixedField K Ω χ = E := by
    rw [quadraticCharacterFixedField, hker]
    exact fixedField_fixingSubgroup E
  refine ⟨χ, ?_, hfix⟩
  intro htriv
  have htop : H = ⊤ := by
    rw [← hker, htriv]
    ext g
    simp
  rw [htop, Subgroup.index_top] at hindex
  omega

/-- The canonical bijection between nontrivial continuous quadratic characters of an arbitrary
Galois extension `Ω / K` (with the Krull topology) and quadratic intermediate fields of `Ω / K`,
given by taking the fixed field of the kernel. -/
def quadraticCharacterEquivQuadraticSubextension :
    {χ : QuadraticCharacter K Ω // χ ≠ 1} ≃
      {E : IntermediateField K Ω // Module.finrank K E = 2} :=
  Equiv.ofBijective
    (fun χ => ⟨quadraticCharacterFixedField K Ω χ.1,
      finrank_quadraticCharacterFixedField K Ω χ.1 χ.2⟩)
    ⟨fun _ _ h => Subtype.ext (quadraticCharacterFixedField_injective K Ω (congrArg Subtype.val h)),
      fun E => by
        obtain ⟨χ, hχ, hfix⟩ := exists_quadraticCharacter_fixedField_eq K Ω E.1 E.2
        exact ⟨⟨χ, hχ⟩, Subtype.ext hfix⟩⟩

/-- Applying `quadraticCharacterEquivQuadraticSubextension` sends a nontrivial character to the
fixed field of its kernel. -/
@[simp]
theorem quadraticCharacterEquivQuadraticSubextension_apply
    (χ : {χ : QuadraticCharacter K Ω // χ ≠ 1}) :
    (quadraticCharacterEquivQuadraticSubextension K Ω χ).1 =
      quadraticCharacterFixedField K Ω χ.1 :=
  rfl

/-- The fixed field of the kernel of the character associated to a quadratic subextension `E` is
`E` itself. -/
@[simp]
theorem quadraticCharacterFixedField_symm_apply
    (E : {E : IntermediateField K Ω // Module.finrank K E = 2}) :
    quadraticCharacterFixedField K Ω
        ((quadraticCharacterEquivQuadraticSubextension K Ω).symm E).1 = E.1 :=
  congrArg Subtype.val ((quadraticCharacterEquivQuadraticSubextension K Ω).apply_symm_apply E)

/-- The kernel of the character associated to a quadratic subextension `E` is `E.fixingSubgroup`. -/
@[simp]
theorem ker_quadraticCharacterEquivQuadraticSubextension_symm
    (E : {E : IntermediateField K Ω // Module.finrank K E = 2}) :
    ((quadraticCharacterEquivQuadraticSubextension K Ω).symm E).1.toMonoidHom.ker =
      E.1.fixingSubgroup := by
  rw [← fixingSubgroup_quadraticCharacterFixedField K Ω, quadraticCharacterFixedField_symm_apply]

end InfiniteGalois

/-! ### Finite Galois corollary -/

namespace IsGalois

section Finite

variable (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω] [FiniteDimensional K Ω]

/-- For a finite extension `Ω / K`, the Krull topology is discrete, so continuous quadratic
characters coincide with ordinary group homomorphisms `(Ω ≃ₐ[K] Ω) →* Multiplicative (ZMod 2)`. -/
def continuousQuadraticCharacterEquivMonoidHom :
    InfiniteGalois.QuadraticCharacter K Ω ≃ ((Ω ≃ₐ[K] Ω) →* Multiplicative (ZMod 2)) where
  toFun χ := χ.toMonoidHom
  invFun χ := { χ with continuous_toFun := continuous_of_discreteTopology }
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

/-- Evaluating `continuousQuadraticCharacterEquivMonoidHom` forgets continuity. -/
@[simp]
theorem continuousQuadraticCharacterEquivMonoidHom_apply
    (χ : InfiniteGalois.QuadraticCharacter K Ω) :
    continuousQuadraticCharacterEquivMonoidHom K Ω χ = χ.toMonoidHom :=
  rfl

/-- Evaluating the inverse of `continuousQuadraticCharacterEquivMonoidHom` preserves the underlying
group homomorphism. -/
@[simp]
theorem continuousQuadraticCharacterEquivMonoidHom_symm_toMonoidHom
    (χ : (Ω ≃ₐ[K] Ω) →* Multiplicative (ZMod 2)) :
    ((continuousQuadraticCharacterEquivMonoidHom K Ω).symm χ).toMonoidHom = χ :=
  rfl

end Finite

section FiniteGalois

variable (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω] [FiniteDimensional K Ω]

/-- For a finite Galois extension `Ω / K`, nontrivial group homomorphisms
`(Ω ≃ₐ[K] Ω) →* Multiplicative (ZMod 2)` are in canonical bijection with quadratic intermediate
fields of `Ω / K`, given by taking the fixed field of the kernel. -/
def quadraticCharacterEquivQuadraticSubextension :
    {χ : (Ω ≃ₐ[K] Ω) →* Multiplicative (ZMod 2) // χ ≠ 1} ≃
      {E : _root_.IntermediateField K Ω // Module.finrank K E = 2} :=
  (Equiv.subtypeEquiv (continuousQuadraticCharacterEquivMonoidHom K Ω).symm (by
    intro χ
    constructor <;> intro h htriv <;> apply h <;> ext g
    · exact DFunLike.congr_fun htriv g
    · exact DFunLike.congr_fun htriv g)).trans
    (InfiniteGalois.quadraticCharacterEquivQuadraticSubextension K Ω)

/-- Applying `IsGalois.quadraticCharacterEquivQuadraticSubextension` sends a nontrivial homomorphism
to the fixed field of its kernel. -/
@[simp]
theorem quadraticCharacterEquivQuadraticSubextension_apply
    (χ : {χ : (Ω ≃ₐ[K] Ω) →* Multiplicative (ZMod 2) // χ ≠ 1}) :
    (quadraticCharacterEquivQuadraticSubextension K Ω χ).1 =
      _root_.IntermediateField.fixedField χ.1.ker :=
  rfl

/-- The fixed field of the kernel of the homomorphism associated to a quadratic subextension `E` is
`E` itself. -/
@[simp]
theorem fixedField_ker_quadraticCharacterEquivQuadraticSubextension_symm
    (E : {E : _root_.IntermediateField K Ω // Module.finrank K E = 2}) :
    _root_.IntermediateField.fixedField
        ((quadraticCharacterEquivQuadraticSubextension K Ω).symm E).1.ker = E.1 :=
  congrArg Subtype.val ((quadraticCharacterEquivQuadraticSubextension K Ω).apply_symm_apply E)

/-- The kernel of the homomorphism associated to a quadratic subextension `E` is
`E.fixingSubgroup`. -/
@[simp]
theorem ker_quadraticCharacterEquivQuadraticSubextension_symm
    (E : {E : _root_.IntermediateField K Ω // Module.finrank K E = 2}) :
    ((quadraticCharacterEquivQuadraticSubextension K Ω).symm E).1.ker = E.1.fixingSubgroup := by
  simpa [quadraticCharacterEquivQuadraticSubextension] using
    InfiniteGalois.ker_quadraticCharacterEquivQuadraticSubextension_symm K Ω E

end FiniteGalois

end IsGalois
