/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ComputableInquiry

/-! Complete runs over small cases. The tests with `decide` are checked by the kernel. The tests
with `#guard` are evaluated and not checked by the kernel. -/

namespace ComputableInquiry

/-! ### Bounded search -/

/-- All tests on the numbers below 4, as functions. -/
def tests : List (ℕ → Bool) :=
  (List.range 16).map fun m n => m.testBit n

/-- `leastBelow` returns the first number that passes, or the bound. It is compared with a search
through a list, for all tests and all bounds up to 4. -/
example : ∀ p ∈ tests, ∀ n ∈ List.range 5,
    leastBelow p n = ((List.range n).find? p).getD n := by
  decide

/-! ### The learner of finite languages -/

/-- All lists of a given length with members below `k`. -/
def lists (k : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (lists k n).flatMap fun l => (List.range k).map (· :: l)

/-- On each list of four numbers below 3, the guess has no repetitions and the right members. -/
example : ∀ σ ∈ lists 3 4, (seenSoFar σ).Nodup ∧ ∀ x ∈ List.range 3, x ∈ seenSoFar σ ↔ x ∈ σ := by
  decide

-- The same for all 15625 lists of six numbers below 5.
#guard (lists 5 6).length = 15625
#guard (lists 5 6).all fun σ =>
  decide (seenSoFar σ).Nodup && (List.range 5).all fun x => (seenSoFar σ).contains x == σ.contains x

-- The learner agrees with removing repetitions from the reversed list.
#guard (lists 5 6).all fun σ => seenSoFar σ == σ.reverse.dedup.reverse

/-! ### Sequences that begin with a list -/

/-- A sequence that begins with the list `σ` and goes on with 10, 11, 12, …: for all lists of at
most three numbers below 3, the first members are those of `σ` followed by the others. -/
example : ∀ k ≤ 3, ∀ σ ∈ lists 3 k, ∀ n ≤ 5,
    firstData (startWith σ fun m => 10 + m) n = (σ ++ [10, 11, 12, 13, 14]).take n := by
  decide

/-! ### Identification by enumeration -/

/-- The 16 languages over `{0, 1, 2, 3}`, listed by their characteristic numbers. -/
def lang (i a : ℕ) : Bool :=
  i.testBit a

/-- An informant for language `k` that goes through the objects `0, 1, 2, 3` in turn, beginning at
`s`. -/
def informant (k s n : ℕ) : ℕ × Bool :=
  ((s + n) % 4, lang k ((s + n) % 4))

/-- From `max 4 k` examples on, up to step 24, the learner guesses the language `k`. -/
def settles (k s : ℕ) : Bool :=
  (List.range 25).all fun n =>
    n < max 4 k || firstConsistent lang (firstData (informant k s) n) == k

#guard (List.range 16).all fun k => (List.range 4).all fun s => settles k s

-- Fewer examples are not always enough. Language 8 is `{3}`, and its first three examples fit the
-- empty language. For language 15 the learner needs 15 examples, as it tries only as many languages
-- as it has examples.
#guard firstConsistent lang (firstData (informant 8 0) 3) = 0
#guard firstConsistent lang (firstData (informant 15 0) 14) = 14

/-- The number of changes of mind up to step 24. -/
def changes (k s : ℕ) : ℕ :=
  ((List.range 24).filter fun n => firstConsistent lang (firstData (informant k s) n) !=
    firstConsistent lang (firstData (informant k s) (n + 1))).length

-- Language 0 is found at once, and for language 15 the learner changes its mind 15 times.
#guard changes 0 0 = 0 && changes 15 0 = 15

/-! ### Guesses about halting -/

open Nat.Partrec.Code (evaln)

/-- The guess, after `n` steps, whether the program with number `c` halts on input 0. -/
def guess (c n : ℕ) : Bool :=
  (List.range n).any fun m => (evaln m (Denumerable.ofNat Nat.Partrec.Code c) 0).isSome

-- For the first 200 programs the guesses up to step 12 begin with "no" and change at most once.
#guard (List.range 200).all fun c =>
  !guess c 0 && (List.range 12).all fun n => !guess c n || guess c (n + 1)

end ComputableInquiry
