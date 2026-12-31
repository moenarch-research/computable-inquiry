/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ComputableInquiry
import Mathlib.Computability.Reduce

/-! Worked examples. -/

namespace ComputableInquiry

open Nat.Partrec (Code)
open Nat.Partrec.Code (eval evaln)

/-! ### Verification and refutation -/

/-- The even numbers are listed in increasing order by `n ↦ 2 * n`, so they are decidable. -/
example : ComputablePred (· ∈ Set.range fun n : ℕ => 2 * n) :=
  (computablePred_iff_exists_strictMono
    (Set.infinite_range_of_injective fun _ _ h => by simpa using h)).mpr
    ⟨_, fun _ _ h => by simpa using h,
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).to_comp, rfl⟩

/-- A general statement about numbers, whose instances can be tested, is refutable: a
counterexample is the evidence. -/
example {test : ℕ → ℕ → Bool} (h : Computable₂ test) :
    Refutable fun a => ∀ n, test a n = true :=
  ⟨fun a n => !test a n, Primrec.not.to_comp.comp h, fun a => by simp⟩

/-- An existence statement whose instances can be tested is verifiable. -/
example {test : ℕ → ℕ → Bool} (h : Computable₂ test) :
    Verifiable fun a => ∃ n, test a n = true :=
  ⟨test, h, fun _ => Iff.rfl⟩

/-- The programs that halt on their own number can be listed, the others cannot. -/
example : EffectivelyEnumerable selfHalting ∧ ¬ EffectivelyEnumerable selfHaltingᶜ :=
  ⟨effectivelyEnumerable_iff.mpr verifiable_selfHalting,
    fun h => not_refutable_selfHalting (effectivelyEnumerable_iff.mp h)⟩

/-- The set `K` is not decidable, but it is decidable in the limit. -/
example : ¬ ComputablePred (· ∈ selfHalting) ∧ LimitDecidable (· ∈ selfHalting) :=
  ⟨not_computablePred_selfHalting, limitDecidable_selfHalting⟩

/-! ### A decidable formal system -/

/-- Sentences `(n, true)` and `(n, false)` say that `n` is even and that it is odd. Each true
sentence is an axiom. -/
def parity : FormalSystem (ℕ × Bool) where
  neg φ := (φ.1, !φ.2)
  computable_neg := Computable.fst.pair (Primrec.not.to_comp.comp Computable.snd)
  checks φ _ := decide (φ.1 % 2 = 0) == φ.2
  computable_checks := (Primrec.beq.comp (Primrec.eq.decide.comp
    (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2)) (Primrec.const 0))
      Primrec.snd).to_comp.comp Computable.fst

theorem parity_provable {φ : ℕ × Bool} :
    parity.Provable φ ↔ decide (φ.1 % 2 = 0) = φ.2 := by
  simp [FormalSystem.Provable, parity]

/-- The system is consistent and complete, hence decidable. -/
example : ComputablePred parity.Provable := by
  refine FormalSystem.computablePred_provable_of_complete ?_ ?_
  · rintro ⟨n, b⟩ ⟨h, h'⟩
    have h₁ : decide (n % 2 = 0) = b := parity_provable.mp h
    have h₂ : decide (n % 2 = 0) = !b := parity_provable.mp h'
    cases b <;> simp_all
  · rintro ⟨n, b⟩
    by_cases h : decide (n % 2 = 0) = b
    · exact .inl (parity_provable.mpr h)
    · exact .inr (parity_provable.mpr (Bool.eq_not.mpr h))

/-! ### A formal system for halting -/

/-- Sentences `(c, true)` and `(c, false)` say that the program `c` halts on input 0 and that it
does not. A proof is the number of steps after which `c` has halted. There are no proofs that a
program does not halt. -/
def halting : FormalSystem (Code × Bool) where
  neg φ := (φ.1, !φ.2)
  computable_neg := Computable.fst.pair (Primrec.not.to_comp.comp Computable.snd)
  checks φ n := (evaln n φ.1 0).isSome && φ.2
  computable_checks := (Primrec.and.comp (Primrec.option_isSome.comp
    (Nat.Partrec.Code.primrec_evaln.comp ((Primrec.snd.pair (Primrec.fst.comp Primrec.fst)).pair
      (Primrec.const 0)))) (Primrec.snd.comp Primrec.fst)).to_comp

theorem halting_provable {φ : Code × Bool} :
    halting.Provable φ ↔ (eval φ.1 0).Dom ∧ φ.2 = true := by
  rw [Part.dom_iff_mem]
  simp only [FormalSystem.Provable, halting, Bool.and_eq_true, exists_and_right,
    Nat.Partrec.Code.evaln_complete, Option.isSome_iff_exists, Option.mem_def]
  exact and_congr_left fun _ => exists_comm

theorem halting_consistent : halting.Consistent := by
  rintro ⟨c, b⟩ ⟨h, h'⟩
  rw [halting_provable] at h h'
  simp_all [halting]

theorem computable_halts : Computable fun c : Code => (c, true) :=
  Computable.id.pair (Computable.const true)

/-- All its theorems are true, and it misses a true sentence. The hypotheses of
`exists_true_not_provable` hold with the usual truth of these sentences. -/
example : ∃ c : Code, ¬ (eval c 0).Dom ∧ ¬ halting.Provable (c, false) ∧
    ¬ halting.Provable (c, true) := by
  have h := FormalSystem.exists_true_not_provable (F := halting) (h := fun c => (c, true))
    (T := fun φ => (φ.2 = true ↔ (eval φ.1 0).Dom)) ?_ ?_ computable_halts (by simp)
  · simpa [halting] using h
  · rintro ⟨c, b⟩
    cases b <;> simp [halting]
  · intro φ h
    rw [halting_provable] at h
    exact iff_of_true h.2 h.1

/-- It is undecidable, as theorems of the form `(c, true)` answer the halting problem. -/
theorem not_computablePred_halting : ¬ ComputablePred halting.Provable := fun h =>
  ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible (p := fun c : Code => (eval c 0).Dom)
      ⟨fun c => (c, true), computable_halts, fun c => by simp [halting_provable]⟩ h)

/-- Hence no computable function bounds the codes of its proofs, for instance not the square of the
code of the sentence. -/
example : ∃ φ, halting.Provable φ ∧
    ∀ n, halting.checks φ n = true → Encodable.encode φ * Encodable.encode φ < n :=
  FormalSystem.exists_provable_forall_bound_lt not_computablePred_halting
    (Primrec.nat_mul.comp Primrec.encode Primrec.encode).to_comp

/-! ### Identification from text -/

/-- The class of all languages over the numbers is superfinite, so nobody can identify it. -/
example {H : Type} (W : H → Set ℕ) : ¬ Identifiable W Set.univ :=
  not_identifiable_of_superfinite ⟨fun _ _ => trivial, Set.univ, trivial, Set.infinite_univ⟩

/-- The finite languages together with the even numbers form a superfinite class. -/
example {H : Type} (W : H → Set ℕ) :
    ¬ Identifiable W ({L | L.Finite} ∪ {Set.range fun n : ℕ => 2 * n}) :=
  not_identifiable_of_superfinite ⟨fun F _ => .inl F.finite_toSet, _, .inr rfl,
    Set.infinite_range_of_injective fun _ _ h => by simpa using h⟩

/-- The languages `ℕ \ {n}`. -/
def coSingletons : Set (Set ℕ) :=
  Set.range fun n => {n}ᶜ

/-- The languages that miss exactly one number are identifiable: none is a proper subset of
another. -/
example : Identifiable (fun n : ℕ => ({n}ᶜ : Set ℕ)) coSingletons := by
  refine identifiable_of_isTelltale (Set.countable_range _) subset_rfl ?_
  rintro _ ⟨n, rfl⟩
  refine ⟨∅, by simp, ?_⟩
  rintro _ ⟨m, rfl⟩ - h
  have h₁ : ({n} : Set ℕ) ⊆ {m} := Set.compl_subset_compl.mp h.1
  exact h.2 (Set.compl_subset_compl.mpr (by simp_all))

/-- With the language of all numbers added, the class is no longer identifiable, although it
contains no finite language. -/
example {H : Type} (W : H → Set ℕ) : ¬ Identifiable W (insert Set.univ coSingletons) := by
  intro h
  obtain ⟨T, -, hT⟩ := h.exists_isTelltale (Set.mem_insert _ _)
  obtain ⟨n, hn⟩ := T.exists_notMem
  refine hT {n}ᶜ (.inr ⟨n, rfl⟩) (fun x hx => ?_) ?_
  · rintro rfl
    exact hn hx
  · exact Set.ssubset_univ_iff.mpr fun h => (h ▸ Set.mem_univ n : n ∈ ({n}ᶜ : Set ℕ)) rfl

/-- From informant the enlarged class is identifiable, by a computable learner. Hypothesis `0`
stands for all numbers and `n + 1` for all numbers except `n`. -/
example : ∃ M : List (ℕ × Bool) → ℕ, Computable M ∧ ∀ L ∈ insert Set.univ coSingletons,
    IdentifiesFromInformant (fun i => {a | (!decide (a + 1 = i)) = true}) M L := by
  obtain ⟨M, hM, h⟩ := exists_computable_identifiesFromInformant
    (lang := fun i (a : ℕ) => !decide (a + 1 = i))
    (Primrec.not.comp (Primrec.eq.decide.comp (Primrec.succ.comp Primrec.snd) Primrec.fst)).to_comp
  refine ⟨M, hM, ?_⟩
  rintro L (rfl | ⟨n, rfl⟩)
  · convert h 0 using 1
    ext a
    simp
  · convert h (n + 1) using 1
    ext a
    simp

/-- A function that is not computable identifies more languages than any computable function. -/
example : Identifiable domain (extensions selfHalting) ∧
    ¬ ∃ M : List ℕ → Code, Computable M ∧
      ∀ L ∈ extensions selfHalting, Identifies domain M L :=
  not_computable_identifies_extensions

/-! ### Learners at work -/

example : seenSoFar [3, 1, 3, 1, 4] = [3, 1, 4] := by decide

/-- Over the initial segments `{0, …, i}`, the guess is the least segment that contains all positive
examples and no negative one. The first guess here is `1`, as the number of examples bounds the
search. -/
example :
    let lang : ℕ → ℕ → Bool := fun i a => decide (a ≤ i)
    firstConsistent lang [(3, true)] = 1 ∧
      firstConsistent lang [(3, true), (0, true), (5, false), (1, true)] = 3 ∧
      firstConsistent lang [(3, true), (0, true), (5, false), (1, true), (4, true)] = 4 := by
  decide

end ComputableInquiry
