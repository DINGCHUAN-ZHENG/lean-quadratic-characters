# QuadraticCharacters

A standalone Lean 4 library formalizing the canonical bijection between nontrivial continuous quadratic characters of an arbitrary (possibly infinite) Galois extension and quadratic intermediate fields.

## Mathematical Statement

Let $\Omega / K$ be a Galois extension of fields (possibly infinite), and endow its Galois group $\operatorname{Gal}(\Omega / K) = \operatorname{Aut}_K(\Omega)$ with the Krull topology. Equip $\mathbb{Z}/2\mathbb{Z}$ (written multiplicatively as `Multiplicative (ZMod 2)`) with the discrete topology.

Then the map sending a nontrivial continuous group homomorphism
$$\chi : \operatorname{Gal}(\Omega / K) \longrightarrow \mathbb{Z}/2\mathbb{Z}$$
to the fixed field of its kernel, $\Omega^{\ker \chi}$, defines a canonical bijection
$$\{\chi \in \operatorname{Hom}_{\mathrm{cont}}(\operatorname{Gal}(\Omega/K),\, \mathbb{Z}/2\mathbb{Z}) \mid \chi \neq 1\} \;\xrightarrow{\;\sim\;}\; \{E \subset \Omega \text{ intermediate field over } K \mid [E : K] = 2\}.$$
The inverse sends a quadratic intermediate field $E / K$ to the unique nontrivial continuous character whose kernel is $\operatorname{Gal}(\Omega / E)$ (`E.fixingSubgroup`).

When $\Omega / K$ is a finite Galois extension, the Krull topology is discrete, so the same bijection holds for ordinary group homomorphisms $\operatorname{Gal}(\Omega / K) \to \mathbb{Z}/2\mathbb{Z}$.

## Main Declarations

### Infinite Galois Correspondence (`QuadraticCharacters/Basic.lean`)

```lean
abbrev InfiniteGalois.QuadraticCharacter (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω] :=
  (Ω ≃ₐ[K] Ω) →ₜ* Multiplicative (ZMod 2)

def InfiniteGalois.quadraticCharacterEquivQuadraticSubextension
    (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω] :
    {χ : InfiniteGalois.QuadraticCharacter K Ω // χ ≠ 1} ≃
      {E : IntermediateField K Ω // Module.finrank K E = 2}
```

### Finite Galois Corollary (`QuadraticCharacters/Basic.lean`)

```lean
def IsGalois.quadraticCharacterEquivQuadraticSubextension
    (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω] [FiniteDimensional K Ω] :
    {χ : (Ω ≃ₐ[K] Ω) →* Multiplicative (ZMod 2) // χ ≠ 1} ≃
      {E : IntermediateField K Ω // Module.finrank K E = 2}
```

### Supporting API

- **General group and topological group lemmas**: `MonoidHom.surjective_of_ne_one_zmod2`, `MonoidHom.ext_of_ker_eq_zmod2`, `ContinuousMonoidHom.surjective_of_ne_one_zmod2`, `ContinuousMonoidHom.ext_of_ker_eq_zmod2`, `ContinuousMonoidHom.isClosed_ker_zmod2`, `ContinuousMonoidHom.isOpen_ker_zmod2`.
- **`simp` lemmas for the correspondence**: `InfiniteGalois.fixingSubgroup_quadraticCharacterFixedField`, `InfiniteGalois.quadraticCharacterEquivQuadraticSubextension_apply`, `InfiniteGalois.quadraticCharacterFixedField_symm_apply`, `InfiniteGalois.ker_quadraticCharacterEquivQuadraticSubextension_symm`, and their `IsGalois` counterparts.
- **Examples (`QuadraticCharacters/Examples.lean`)**: instantiation for the absolute Galois group of $\mathbb{Q}$ (`K = ℚ`, `Ω = AlgebraicClosure ℚ`) and for arbitrary finite Galois extensions.

## Building

- **Lean toolchain**: `leanprover/lean4:v4.36.0`
- **mathlib revision**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

To fetch precompiled mathlib oleans (when online) and build:

```bash
lake exe cache get
lake build
```

In an offline environment with `.lake/packages` already populated, run `lake build` directly from the repository root.

## Relation to mathlib

`mathlib` (`Mathlib.FieldTheory.Galois.Infinite`) provides the fundamental theorem of infinite Galois theory (`InfiniteGalois.IntermediateFieldEquivClosedSubgroup`) along with the characterizations of open and normal fixing subgroups (`InfiniteGalois.isOpen_iff_finite`, `InfiniteGalois.normal_iff_isGalois`). However, `mathlib` does not currently package the character-theoretic specialization identifying nontrivial continuous `Multiplicative (ZMod 2)`-valued characters of `Ω ≃ₐ[K] Ω` with quadratic intermediate fields. This library builds directly on top of `Mathlib.FieldTheory.Galois.Infinite` and `Mathlib.Topology.Algebra.ContinuousMonoidHom` without introducing any custom axioms or `sorry`.

## References

- J. Neukirch, *Algebraic Number Theory*, Springer, 1999, Chapter IV, §1 (Infinite Galois Theory).
- L. Ribes and P. Zalesskii, *Profinite Groups*, 2nd ed., Springer, 2010, Chapter 2.

## Disclosure

The Lean proofs in this repository were generated with AI assistance and reviewed by a human author.

## License

Released under the Apache License 2.0. See [LICENSE](LICENSE) for details.
