/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ComputableInquiry

/-!
# Guess my rule

I have a rule for numbers in mind, and I name numbers that obey it: 12, 6, 18, … After each number
you say what you think the rule is. "Multiples of 6?" Then I say 9, and you change your mind:
"Multiples of 3?"

You are never told that you are right. Any guess may be overturned by the next number. When can we
still say that you have found the rule? A good answer is this: *from some point on you always make
the same guess, and it is right*. You need not know when that point is reached. This is called
**identification in the limit**, and it is a model of learning a language from examples, and of
science.

To make it precise, a rule is replaced by the set of numbers that obey it. A **learner** is a
function that takes the list of examples so far and returns a guess. It must succeed for every order
in which the examples can come, and every member of the set has to come at some time.
-/

namespace ComputableInquiryTest.Tour

open ComputableInquiry
open Nat.Partrec (Code)
open Nat.Partrec.Code (eval)

/-!
# A learner that only repeats

Suppose you know that the set is finite, and nothing else. Then there is a cautious method: guess
that the set consists of what you have seen.
-/

example : seenSoFar [12, 6] = [12, 6] := by decide

example : seenSoFar [12, 6, 12, 18, 6] = [12, 6, 18] := by decide

/-!
When all members have appeared, the guess is right and never changes again. So one method works for
*all* finite sets, and a computer can carry it out:
-/

example : ∃ M : List ℕ → List ℕ, Computable M ∧
    ∀ L : Set ℕ, L.Finite → Identifies (fun l : List ℕ => {x | x ∈ l}) M L :=
  exists_computable_identifies_finite

/-!
# One infinite set too many

Now I allow myself one more possibility: a finite set, or the set of all even numbers. It is only
one more, but it spoils everything. No learner succeeds, whether computable or not, and whatever the
form of its guesses:
-/

example {H : Type} (W : H → Set ℕ) :
    ¬ Identifiable W ({L | L.Finite} ∪ {Set.range fun n : ℕ => 2 * n}) :=
  not_identifiable_of_superfinite ⟨fun F _ => .inl F.finite_toSet, _, .inr rfl,
    Set.infinite_range_of_injective fun _ _ h => by simpa using h⟩

/-!
The reason is a trap. I name 0, 0, 0, … until you guess the set with the member 0 only. If you never
do, you have failed on that set. Then I go on with 0, 2, 0, 2, … until you guess the set of 0 and
2. In this way I drive you through infinitely many changes. In the end I have named all even
numbers, and you never settled.

This is **Gold's theorem** of 1967. In general it says that no learner succeeds on a class that
contains all nonempty finite sets and at least one infinite set.

# What a learner needs

Not every infinite collection of sets is hopeless. Suppose I must choose the multiples of some
number. Then the number itself, once named, gives the set away in the following sense: every
candidate that contains it contains all its multiples. No candidate can be *smaller* than the right
one and still fit.

Such a finite set of examples is called a **tell-tale**. Angluin's condition says that this is what
is needed. A class is identifiable exactly if it is countable and each member has a tell-tale:
-/

example {H : Type} [Nonempty H] {W : H → Set ℕ} {𝓛 : Set (Set ℕ)}
    (hW : 𝓛 ⊆ Set.range W) :
    Identifiable W 𝓛 ↔ 𝓛.Countable ∧ ∀ L ∈ 𝓛, ∃ T, IsTelltale 𝓛 L T :=
  identifiable_iff hW

/-- The multiples of `k`. -/
def multiples (k : ℕ) : Set ℕ := {n | k ∣ n}

/-- The sets of multiples can be identified. The tell-tale for the multiples of `k` is `k`. -/
example : Identifiable multiples (Set.range multiples) := by
  refine identifiable_of_isTelltale (Set.countable_range _) subset_rfl ?_
  rintro _ ⟨k, rfl⟩
  refine ⟨{k}, by simp [multiples], ?_⟩
  rintro _ ⟨m, rfl⟩ hk h
  have hk : m ∣ k := by simpa [multiples] using hk
  exact h.2 fun n hn => hk.trans hn

/-!
Another way out is to be told "no". If I also name numbers that do *not* obey the rule, and in the
end every number is named with a yes or a no, then a simple method works for every list of
candidates: guess the first candidate that agrees with everything said so far. Here candidate number
`i` is the set of multiples of `i + 1`. If there are `n` examples, only the first `n` candidates are
tried.
-/

/-- Yes to 12 and 8, no to 6, yes to 4. The guess is candidate 3, the multiples of 4. -/
example : firstConsistent (fun i a => a % (i + 1) == 0)
    [(12, true), (8, true), (6, false), (4, true)] = 3 := by decide

/-!
If a computer can test whether a number belongs to a given candidate, then a computer can play the
learner (`exists_computable_identifiesFromInformant`).

# Does the program stop?

The same idea sheds light on questions about computer programs. Does a program ever stop? If it
does, you can find out by waiting. If it does not, waiting never tells you.

A property is **verifiable** if there is evidence for each "yes" that a computer can check, and
**refutable** if there is such evidence for each "no". Having both is the same as having a
computation that always answers:
-/

example {p : ℕ → Prop} : ComputablePred p ↔ Verifiable p ∧ Refutable p :=
  computablePred_iff_verifiable_and_refutable

/-!
Take the programs that stop when they are run on their own number. This is verifiable, but no
computable test of evidence catches all the "no" answers. So no program decides it.

And yet there is a computable method that ends up with the right answer in each case: say "no", and
change to "yes" if the program stops. One change of mind is enough. But nobody tells you whether it
is still to come.
-/

example : Verifiable (· ∈ selfHalting) ∧ ¬ Refutable (· ∈ selfHalting) ∧
    LimitDecidable (· ∈ selfHalting) :=
  ⟨verifiable_selfHalting, not_refutable_selfHalting, limitDecidable_selfHalting⟩

/-!
Some questions lie beyond this too. Whether a program stops on *every* input cannot be decided even
with any finite number of changes of mind:
-/

example : ¬ LimitDecidable fun c : Code => ∀ n, (eval c n).Dom :=
  not_limitDecidable_total

/-!
```figure
d (1,2) "decidable" .accent
v (0,1) "verifiable"
r (2,1) "refutable"
l (1,0) "decidable in the limit"
d -> v
d -> r
v -> l
r -> l
caption: Each arrow leads to a weaker demand. "`n` is even" is decidable. "The program stops" is
verifiable. "It never stops" is refutable. Both are decidable in the limit. "It stops on every
input" has none of these properties.
```

# No system of proofs answers everything

A formal system, such as the axioms of arithmetic, has sentences and proofs, and a computer can
check whether something is a proof. Suppose that it never proves a sentence together with its
negation, and that it proves or refutes every sentence. Then a computer could answer all its
questions: it goes through all proofs until one of the two turns up.
-/

example {S : Type} [Primcodable S] (F : FormalSystem S) (hcon : F.Consistent)
    (hcom : F.Complete) : ComputablePred F.Provable :=
  F.computablePred_provable_of_complete hcon hcom

/-!
This cannot happen if the system can talk about programs. Let there be a sentence `h c` for each
program `c`, which a computer can write down. Assume that the system proves it if `c` returns 0, and
refutes it if `c` returns 1. Then some of these sentences can be neither proved nor refuted. This is
a form of the **incompleteness theorem** of Gödel and Rosser:
-/

example {S : Type} [Primcodable S] (F : FormalSystem S) {h : Code → S}
    (hcon : F.Consistent) (hh : Computable h) (hrep : F.Represents h) :
    ∃ c, ¬ F.Provable (h c) ∧ ¬ F.Provable (F.neg (h c)) :=
  F.exists_undecided_of_represents hcon hh hrep

/-!
That the usual axioms of arithmetic satisfy these assumptions is known, but it is not proved in this
library.
-/

end ComputableInquiryTest.Tour
