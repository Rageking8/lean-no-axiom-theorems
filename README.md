# Lean no axiom theorems

A collection of notable theorems proved in Lean without Mathlib or any axioms, including Lean's standard ones (`propext`, `Quot.sound`, and `Classical.choice`).

## Theorems

1. [Euclid's theorem](theorems/euclids_theorem/README.md)
1. [$`\sqrt{2}`$ irrational](theorems/sqrt_two_irrational/README.md)
1. [Euler's four-square identity](theorems/eulers_four_square_identity/README.md)

## Lean proofs

All Lean proofs are self-contained and in a single file.

The version information for each Lean file will be placed at the top as a comment. This is the code used to create the version string:

```lean4
#eval IO.println <|
  "Checked using live.lean-lang.org\n" ++
  s!"Nightly Testing ({Lean.version.specialDesc.drop 8} without mathlib)\n\n" ++
  s!"Lean version: {Lean.versionString}\n" ++
  s!"Lean git hash: {Lean.githash}"
```

## AI disclosure

The theorems are fully formalized using AI, with human review of the resulting formalizations.
