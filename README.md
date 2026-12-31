# computable-inquiry

[![CI](https://github.com/moenarch-research/computable-inquiry/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/computable-inquiry/actions/workflows/ci.yml)

What can be decided, verified, refuted, or learned in the limit: Post’s theorem, incompleteness of formal systems, the limit lemma and Gold’s theorem, in Lean 4 on top of Mathlib.

**[Tour with examples](https://moenarch-research.github.io/computable-inquiry/)** · [all definitions and theorems](https://moenarch-research.github.io/computable-inquiry/reference/)

## Contents

| Module | What it covers |
| --- | --- |
| [`ComputableInquiry.Search`](ComputableInquiry/Search.lean) | bounded search and bounded quantifiers over computable tests are computable |
| [`ComputableInquiry.Verifiable`](ComputableInquiry/Verifiable.lean) | verifiable and refutable properties; a property is decidable iff it is both; effective enumerations, also in increasing order; the halting set |
| [`ComputableInquiry.FormalSystem`](ComputableInquiry/FormalSystem.lean) | formal systems with a computable proof test; consistent and complete systems are decidable; no computable function bounds the proof search of an undecidable system; incompleteness for sound systems, in the form of Kleene, and in the form of Rosser |
| [`ComputableInquiry.Limit`](ComputableInquiry/Limit.lean) | decidable in the limit means `Δ₂`; halting is decidable in the limit, totality is not |
| [`ComputableInquiry.Identification`](ComputableInquiry/Identification.lean) | identification in the limit from text and from informant; locking sequences and tell-tales; Gold’s theorem; computable learners are weaker than arbitrary ones |

For example:

```lean
theorem FormalSystem.exists_undecided_of_represents (hcon : F.Consistent) (hh : Computable h)
    (hrep : F.Represents h) : ∃ c, ¬ F.Provable (h c) ∧ ¬ F.Provable (F.neg (h c))

theorem limitDecidable_iff_isDelta₂ : LimitDecidable p ↔ IsDelta₂ p

theorem identifiable_iff [Countable α] [Nonempty H] {W : H → Set α} {𝓛 : Set (Set α)}
    (hW : 𝓛 ⊆ Set.range W) :
    Identifiable W 𝓛 ↔ 𝓛.Countable ∧ ∀ L ∈ 𝓛, ∃ T, IsTelltale 𝓛 L T

theorem not_identifiable_of_superfinite [Countable α] {W : H → Set α} {𝓛 : Set (Set α)}
    (h : Superfinite 𝓛) : ¬ Identifiable W 𝓛
```

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "ComputableInquiry"
git = "https://github.com/moenarch-research/computable-inquiry"
rev = "v0.1.0"
```

Then `import ComputableInquiry`, or a single module. Version 0.1.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

A formal system is given by a set of sentences, a computable negation and a computable test of proofs. No language of arithmetic is defined. The incompleteness theorems assume that some sentences speak about halting programs in the required way. It is not proved here that Peano arithmetic or another concrete theory has such sentences. [arithmetic-bridge](https://github.com/moenarch-research/arithmetic-bridge) proves it, and applies the theorems to Peano arithmetic. Gödel’s second theorem is not covered.

`Σ₂`, `Π₂` and `Δ₂` are defined by quantifiers over a computable relation. The characterisation by an oracle for the halting problem, and the rest of the arithmetical hierarchy, are not covered.

A learner is an arbitrary function on finite lists of examples. A text lists exactly the members of the language and has no pause symbol, so the empty language has no text. Identification means that the learner settles on one hypothesis. Behaviourally correct learning, partial learners and learners with a bounded number of changes are not covered. Texts are arbitrary sequences and need not be computable. The tell-tale condition is proved for arbitrary learners. Angluin’s theorem on computable learners, with an effective enumeration of the tell-tales, is not proved.

## Related work

* [cslib-community/cslib-frontier](https://github.com/cslib-community/cslib-frontier) treats identification in the limit in more depth: Gold’s theorem, the tell-tale condition, Angluin’s theorem for computable learners, which is missing here, pattern languages and informants. Part of it was ported from [linglib](https://github.com/linglib-community/linglib).
* [joshlf/pnp](https://github.com/joshlf/pnp) has tell-tales, classes of finite thickness and bounds on changes of mind. [Zetetic-Dhruv/formal-learning-theory-kernel](https://github.com/Zetetic-Dhruv/formal-learning-theory-kernel) has Gold’s theorem.
* [FormalizedFormalLogic/Foundation](https://github.com/FormalizedFormalLogic/Foundation) proves the incompleteness theorems for concrete theories of arithmetic. Here the systems are abstract, and what a theory must be able to express is an assumption.
* [rdehaan/ArithmeticalHierarchy](https://github.com/rdehaan/ArithmeticalHierarchy) defines all levels of the arithmetical hierarchy and has complete sets for them, among them the programs that stop on every input. [tannerduve/computability](https://github.com/tannerduve/computability) is about computation with oracles.
* Mathlib has recursively enumerable predicates, Post’s theorem and the halting problem.

This library connects these subjects through the question what a computable inquiry can settle at once, in one direction, or in the limit.

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`.

A second workflow runs `lake check --paranoid`. It replays the library, with everything it uses from Lean and Mathlib, through Lean’s kernel and the independent checkers lean4lean, nanoda, con-leche and con-ron.

To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
lake check --paranoid # slow, needs bubblewrap
```

The tests contain concrete formal systems that satisfy the hypotheses of the incompleteness theorems, and examples that show which hypotheses are needed. They run the learners on all small cases of a given size. Some of these runs are checked by Lean’s kernel. The others use `#guard`, so they are evaluated and not checked by the kernel.

## References

* E. L. Post, *Recursively enumerable sets of positive integers and their decision problems*, Bulletin of the American Mathematical Society 50 (1944)
* H. Rogers, *Theory of Recursive Functions and Effective Computability*, McGraw-Hill (1967)
* K. Gödel, *Über formal unentscheidbare Sätze der Principia Mathematica und verwandter Systeme I*, Monatshefte für Mathematik und Physik 38 (1931)
* B. Rosser, *Extensions of some theorems of Gödel and Church*, Journal of Symbolic Logic 1 (1936)
* S. C. Kleene, *Introduction to Metamathematics*, North-Holland (1952)
* A. Tarski, A. Mostowski and R. M. Robinson, *Undecidable Theories*, North-Holland (1953)
* J. R. Shoenfield, *On degrees of unsolvability*, Annals of Mathematics 69 (1959)
* E. M. Gold, *Limiting recursion*, Journal of Symbolic Logic 30 (1965)
* H. Putnam, *Trial and error predicates and the solution to a problem of Mostowski*, Journal of Symbolic Logic 30 (1965)
* E. M. Gold, *Language identification in the limit*, Information and Control 10 (1967)
* L. Blum and M. Blum, *Toward a mathematical theory of inductive inference*, Information and Control 28 (1975)
* D. Angluin, *Inductive inference of formal languages from positive data*, Information and Control 45 (1980)
* S. Jain, D. Osherson, J. S. Royer and A. Sharma, *Systems That Learn*, 2nd edition, MIT Press (1999)
* A. Beros, [*Anomalous Vacillatory Learning*](https://www.math.uchicago.edu/~drh/mcs/beros_slides.pdf), slides (2012)

## Origin

Written for moenarch-research.

## Licence

[Apache 2.0](LICENSE)
