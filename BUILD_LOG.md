# Build and Axiom Verification Log

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **mathlib revision**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Linter flags** (`lakefile.toml`): `autoImplicit = false`, `relaxedAutoImplicit = false`, `linter.missingDocs = true`, `weak.linter.mathlibStandardSet = true`

## 1. Clean Build (`lake build`)

Command:
```bash
rm -rf .lake/build
lake build
```

Raw output:
```text
✔ [4414/4420] Built QuadraticCharacters.Basic (3.5s)
✔ [4416/4420] Built QuadraticCharacters.Examples (802ms)
✔ [4418/4420] Built QuadraticCharacters (815ms)
Build completed successfully (4420 jobs).
```

Result: **0 errors, 0 warnings**.

## 2. Type Signatures and Axiom Check (`#check @` and `#print axioms`)

Command:
```bash
lake env lean --stdin << 'EOF'
import QuadraticCharacters
#check @InfiniteGalois.quadraticCharacterEquivQuadraticSubextension
#print axioms InfiniteGalois.quadraticCharacterEquivQuadraticSubextension
#check @IsGalois.quadraticCharacterEquivQuadraticSubextension
#print axioms IsGalois.quadraticCharacterEquivQuadraticSubextension
#print axioms QuadraticCharacters.Examples.ratAbsoluteQuadraticEquiv
EOF
```

Raw output:
```lean
InfiniteGalois.quadraticCharacterEquivQuadraticSubextension : (K : Type u_1) →
  (Ω : Type u_2) →
    [inst : Field K] →
      [inst_1 : Field Ω] → [inst_2 : Algebra K Ω] → [IsGalois K Ω] → { χ // χ ≠ 1 } ≃ { E // Module.finrank K ↥E = 2 }
'InfiniteGalois.quadraticCharacterEquivQuadraticSubextension' depends on axioms: [propext, Classical.choice, Quot.sound]
IsGalois.quadraticCharacterEquivQuadraticSubextension : (K : Type u_1) →
  (Ω : Type u_2) →
    [inst : Field K] →
      [inst_1 : Field Ω] →
        [inst_2 : Algebra K Ω] →
          [IsGalois K Ω] → [FiniteDimensional K Ω] → { χ // χ ≠ 1 } ≃ { E // Module.finrank K ↥E = 2 }
'IsGalois.quadraticCharacterEquivQuadraticSubextension' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuadraticCharacters.Examples.ratAbsoluteQuadraticEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Result: all checked declarations depend strictly on the three standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
