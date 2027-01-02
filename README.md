# Lean no axiom theorems

A collection of notable theorems proved in Lean without Mathlib or any axioms, including Lean's standard ones (`propext`, `Quot.sound`, and `Classical.choice`). This repository exists mainly as a curiosity, exploring what is possible to state and prove in core Lean under the somewhat pathological constraint of strictly no axioms.

## Theorems

Each of the following has only one version unless otherwise stated.

1. [Euclid's theorem](theorems/euclids_theorem/README.md)
1. [$\sqrt{2}$ irrational](theorems/sqrt_two_irrational/README.md)
1. [Euler's four-square identity](theorems/eulers_four_square_identity/README.md) (2 versions)
1. [If $2^p - 1$ is prime, then $p$ is prime](theorems/if_2_pow_p_sub_1_is_prime_then_p_is_prime/README.md)
1. [Denumerability of the rationals](theorems/denumerability_of_the_rationals/README.md) (2 versions)
1. [Pythagorean triple classification](theorems/pythagorean_triple_classification/README.md)
1. [Euclid's lemma](theorems/euclids_lemma/README.md)
1. [Fermat's theorem on sums of two squares](theorems/fermats_theorem_on_sums_of_two_squares/README.md)
1. [Euclid's division lemma](theorems/euclids_division_lemma/README.md) (3 versions)
1. [Bézout's identity](theorems/bezouts_identity/README.md) (2 versions)
1. [Sophie Germain's identity](theorems/sophie_germains_identity/README.md) (2 versions)
1. [Trivial inequality: $x^2 \ge 0$](theorems/trivial_inequality_x_pow_2_ge_0/README.md) (3 versions)
1. [Fermat's Last Theorem (n = 4)](theorems/fermats_last_theorem_n_4/README.md)
1. [Fermat's Last Theorem (n = 3)](theorems/fermats_last_theorem_n_3/README.md)
1. [Fermat's Last Theorem (n = 5)](theorems/fermats_last_theorem_n_5/README.md)

## Lean proofs

This project tracks the latest nightly Lean toolchain as closely as possible. If a toolchain update breaks anything, such as when definitions are deprecated or removed or when proofs come to depend on axioms, the fixes are included in the same commit as the update.

Each Lean proof is self-contained in a single file, with no imports or dependencies. This makes the proofs easy to browse or adapt, but shared constructs have to be duplicated across files. The duplication is especially apparent when one theorem is a consequence of another and is proved using it. However, this repository is meant as a collection of artifacts rather than a reusable library, so the self-contained approach was chosen.

For a proof to be axiom-free, the theorem statement itself must not rely on any axioms. This constraint makes some formalizations less than ideal in terms of rigour and generality. For example, Lean's `Rat` addition can't be used as it depends on axioms.

Some theorems have more than one version. The versions may differ in formalization style, use one of several mathematically equivalent formulations, or replace Lean constructs that rely on axioms with custom implementations.

## AI disclosure

The theorems are fully formalized using AI, with human review of the resulting formalizations.

### Prompt

Example prompt for asking an AI to complete the theorems:

```txt
Complete the following Lean 4 proof on the latest nightly without using Mathlib or any axioms (no propext, Quot.sound, or Classical.choice):
```

Example prompt for asking an AI to lightly golf a proof:

```txt
Review the following Lean 4 proof for redundancies, and refactor it to make it shorter:
```
