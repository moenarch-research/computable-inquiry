/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ComputableInquiry.Verifiable

/-!
# Formal systems: completeness, decidability and incompleteness

A formal system is given here by what computability theory needs to know about it: sentences with a
computable negation, and a computable test whether a number codes a proof of a sentence. Nothing is
assumed about the language or the rules.

* `exists_formalSystem_iff`: a set of sentences is the set of theorems of a formal system iff it is
  recursively enumerable.
* `computablePred_provable_of_complete`: a consistent and complete formal system is decidable.
* `computablePred_provable_iff_exists_bound`: a formal system is decidable iff there is a computable
  bound for the code of the least proof of each theorem.
* `exists_true_not_provable`: if a sound formal system can express halting, then some true sentence
  is neither provable nor refutable.
* `exists_not_halts_not_provable`: an abstract form of Gödel's first incompleteness theorem, after
  Kleene. The system need only be consistent and prove of each halting program that it halts.
* `exists_undecided_of_represents`, `not_computablePred_provable`: a consistent system that
  represents the values 0 and 1 of programs is incomplete (Rosser) and undecidable. Soundness is not
  assumed.

The sentences `h c` in these theorems stand for "the program `c` halts on input 0" or "the program
`c` returns 0". That a concrete theory such as Robinson arithmetic has such sentences is a
hypothesis here and is not proved.

## References

* K. Gödel, *Über formal unentscheidbare Sätze der Principia Mathematica und verwandter Systeme I*,
  Monatshefte für Mathematik und Physik 38 (1931)
* B. Rosser, *Extensions of some theorems of Gödel and Church*, Journal of Symbolic Logic 1 (1936)
* S. C. Kleene, *Introduction to Metamathematics*, North-Holland (1952)
* A. Tarski, A. Mostowski and R. M. Robinson, *Undecidable Theories*, North-Holland (1953)
-/

@[expose] public section

namespace ComputableInquiry

open Encodable
open Nat.Partrec (Code)
open Nat.Partrec.Code (eval evaln)

universe u

/-- A formal system with sentences in `S`. Proofs are coded by natural numbers. -/
structure FormalSystem (S : Type u) [Primcodable S] where
  /-- The negation of a sentence. -/
  neg : S → S
  /-- Negation is computable. -/
  computable_neg : Computable neg
  /-- `checks φ n` tests whether `n` codes a proof of `φ`. -/
  checks : S → ℕ → Bool
  /-- The test is computable. -/
  computable_checks : Computable₂ checks

namespace FormalSystem

variable {S : Type u} [Primcodable S] (F : FormalSystem S)

/-- A sentence is provable if some number codes a proof of it. -/
def Provable (φ : S) : Prop :=
  ∃ n, F.checks φ n = true

/-- A system is consistent if no sentence is provable together with its negation. -/
def Consistent : Prop :=
  ∀ φ, ¬ (F.Provable φ ∧ F.Provable (F.neg φ))

/-- A system is complete if each sentence is provable or has a provable negation. -/
def Complete : Prop :=
  ∀ φ, F.Provable φ ∨ F.Provable (F.neg φ)

/-- Provability is verifiable: a proof is the evidence. -/
theorem verifiable_provable : Verifiable F.Provable :=
  ⟨F.checks, F.computable_checks, fun _ => Iff.rfl⟩

/-- Provability of the negation is verifiable. -/
theorem verifiable_provable_neg : Verifiable fun φ => F.Provable (F.neg φ) :=
  F.verifiable_provable.comp F.computable_neg

/-- A set of sentences is the set of theorems of a formal system iff it is recursively
enumerable. -/
theorem exists_formalSystem_iff {neg : S → S} (hneg : Computable neg) {T : S → Prop} :
    (∃ F : FormalSystem S, F.neg = neg ∧ ∀ φ, F.Provable φ ↔ T φ) ↔ REPred T := by
  constructor
  · rintro ⟨F, -, h⟩
    exact (verifiable_iff_rePred.mp F.verifiable_provable).of_eq h
  · intro h
    obtain ⟨R, hR, h'⟩ := verifiable_iff_rePred.mpr h
    exact ⟨⟨neg, hneg, R, hR⟩, rfl, fun φ => (h' φ).symm⟩

variable {F}

/-! ### Complete systems are decidable -/

/-- **A consistent and complete formal system is decidable.** -/
theorem computablePred_provable_of_complete (hcon : F.Consistent) (hcom : F.Complete) :
    ComputablePred F.Provable :=
  computablePred_iff_verifiable_and_refutable.mpr ⟨F.verifiable_provable,
    F.verifiable_provable_neg.of_iff fun φ =>
      ⟨fun h h' => hcon φ ⟨h', h⟩, fun h => (hcom φ).resolve_left h⟩⟩

/-- Consistency can be replaced by the rule that a contradiction proves everything. -/
theorem computablePred_provable_of_complete_of_explosive
    (hexp : ∀ φ, F.Provable φ → F.Provable (F.neg φ) → ∀ ψ, F.Provable ψ) (hcom : F.Complete) :
    ComputablePred F.Provable := by
  by_cases hcon : F.Consistent
  · exact computablePred_provable_of_complete hcon hcom
  · unfold Consistent at hcon
    push Not at hcon
    obtain ⟨φ, h, h'⟩ := hcon
    exact ((Computable.const true).computablePred (p := fun _ : S => True)).of_eq
      fun ψ => iff_of_true trivial (hexp φ h h' ψ)

/-- An undecidable consistent system leaves some sentence open. -/
theorem exists_undecided (hcon : F.Consistent) (h : ¬ ComputablePred F.Provable) :
    ∃ φ, ¬ F.Provable φ ∧ ¬ F.Provable (F.neg φ) := by
  by_contra! h'
  exact h (computablePred_provable_of_complete hcon fun φ => or_iff_not_imp_left.mpr (h' φ))

/-! ### Bounds for proofs -/

/-- **A formal system is decidable iff there is a computable bound for its proof search**: a
computable function `f` such that each theorem `φ` has a proof with a code of at most `f φ`. -/
theorem computablePred_provable_iff_exists_bound :
    ComputablePred F.Provable ↔
      ∃ f : S → ℕ, Computable f ∧ ∀ φ, F.Provable φ → ∃ n ≤ f φ, F.checks φ n = true := by
  classical
  constructor
  · intro h
    have hex : ∀ φ, ∃ n, ¬ F.Provable φ ∨ F.checks φ n = true := fun φ => by
      by_cases hφ : F.Provable φ
      · exact hφ.imp fun _ hn => .inr hn
      · exact ⟨0, .inl hφ⟩
    refine ⟨fun φ => Nat.find (hex φ), Computable.find (P := fun φ n => ¬ F.Provable φ ∨
      F.checks φ n = true) (Computable.computablePred ?_) hex, fun φ hφ =>
        ⟨_, le_rfl, (Nat.find_spec (hex φ)).resolve_left (not_not.mpr hφ)⟩⟩
    refine (Primrec.or.to_comp.comp (h.not.decide.comp Computable.fst) F.computable_checks).of_eq
      fun x => ?_
    simp
  · rintro ⟨f, hf, h⟩
    refine Computable.computablePred (((computable_exists_lt F.computable_checks).comp
      Computable.id (Computable.succ.comp hf)).of_eq fun φ => decide_eq_decide.mpr ?_)
    exact ⟨fun ⟨n, _, hn⟩ => ⟨n, hn⟩, fun hφ =>
      let ⟨n, hn, hn'⟩ := h φ hφ; ⟨n, Nat.lt_succ_of_le hn, hn'⟩⟩

/-- **No computable procedure bounds the proof search of an undecidable system.** For each
computable `f` there is a theorem `φ` without a proof whose code is at most `f φ`. -/
theorem exists_provable_forall_bound_lt (h : ¬ ComputablePred F.Provable) {f : S → ℕ}
    (hf : Computable f) : ∃ φ, F.Provable φ ∧ ∀ n, F.checks φ n = true → f φ < n := by
  by_contra! h'
  exact h (computablePred_provable_iff_exists_bound.mpr
    ⟨f, hf, fun φ hφ => let ⟨n, hn, hn'⟩ := h' φ hφ; ⟨n, hn', hn⟩⟩)

/-! ### Incompleteness -/

variable {h : Code → S}

/-- **Incompleteness from the halting problem.** Let `T` be the set of true sentences, closed under
negation in the classical sense, and let all theorems be true. If the sentence `h c` is true iff the
program `c` halts, then for some `c` that does not halt, the true sentence `¬ h c` is not provable,
and neither is `h c`. -/
theorem exists_true_not_provable {T : S → Prop} (hT : ∀ φ, T (F.neg φ) ↔ ¬ T φ)
    (hsound : ∀ φ, F.Provable φ → T φ) (hh : Computable h) (hexp : ∀ c, T (h c) ↔ (eval c 0).Dom) :
    ∃ c, T (F.neg (h c)) ∧ ¬ F.Provable (F.neg (h c)) ∧ ¬ F.Provable (h c) := by
  by_contra! h'
  refine ComputablePred.halting_problem_not_re 0 (verifiable_iff_rePred.mp ?_)
  refine (F.verifiable_provable_neg.comp hh).of_iff fun c => ⟨fun hc hdom => ?_, fun hdom => ?_⟩
  · exact (hT _).mp (hsound _ hc) ((hexp c).mpr hdom)
  · by_contra hc
    have hne : ¬ T (h c) := fun hc' => hdom ((hexp c).mp hc')
    exact hne (hsound _ (h' c ((hT _).mpr hne) hc))

/-- For each verifiable property of programs there is a program that halts on input 0 iff it has the
property itself. -/
theorem exists_fixed_point {p : Code → Prop} (hp : Verifiable p) :
    ∃ c, (eval c 0).Dom ↔ p c := by
  obtain ⟨c, hc⟩ := Code.fixed_point₂ (f := fun c _ =>
    (Part.assert (p c) fun _ => Part.some ()).map fun _ => 0)
    ((((verifiable_iff_rePred.mp hp).comp Computable.fst).map (Computable.const 0).to₂).to₂)
  exact ⟨c, by rw [hc]; simp [dom_assert_iff]⟩

/-- **An abstract form of Gödel's first incompleteness theorem**, after Kleene. Let a consistent
system prove `h c` for each program `c` that halts. Then there is a program that does not halt,
while the system does not prove this. -/
theorem exists_not_halts_not_provable (hcon : F.Consistent) (hh : Computable h)
    (hcomplete : ∀ c, (eval c 0).Dom → F.Provable (h c)) :
    ∃ c, ¬ (eval c 0).Dom ∧ ¬ F.Provable (F.neg (h c)) := by
  -- The program `c` looks for a proof that it does not halt.
  obtain ⟨c, hc⟩ := exists_fixed_point (F.verifiable_provable_neg.comp hh)
  have hneg : ¬ F.Provable (F.neg (h c)) := fun hp => hcon _ ⟨hcomplete c (hc.mpr hp), hp⟩
  exact ⟨c, fun hdom => hneg (hc.mp hdom), hneg⟩

/-- If in addition the system proves `h c` only for programs that halt, then `h c` is undecided. -/
theorem exists_undecided_of_halting (hcon : F.Consistent) (hh : Computable h)
    (hcorrect : ∀ c, (eval c 0).Dom ↔ F.Provable (h c)) :
    ∃ c, ¬ F.Provable (h c) ∧ ¬ F.Provable (F.neg (h c)) :=
  let ⟨c, hc, hneg⟩ := exists_not_halts_not_provable hcon hh fun c => (hcorrect c).mp
  ⟨c, fun hp => hc ((hcorrect c).mpr hp), hneg⟩

/-- The sentences `h c` represent the values 0 and 1 of programs: if `c` returns 0 then `h c` is
provable, and if it returns 1 then the negation is. Nothing is said about other programs.

This is not the usual notion of a representable relation, where one formula has a provable or a
refutable instance for each argument. The set of programs that return 0 is not computable, so it has
no such representation in a consistent system. What is asked for here is that provability separates
two disjoint recursively enumerable sets, as in Rosser's argument. -/
def Represents (F : FormalSystem S) (h : Code → S) : Prop :=
  ∀ c, (0 ∈ eval c 0 → F.Provable (h c)) ∧ (1 ∈ eval c 0 → F.Provable (F.neg (h c)))

/-- **An abstract form of Rosser's theorem**: a consistent system that represents the values 0 and 1
of programs has an undecided sentence. -/
theorem exists_undecided_of_represents (hcon : F.Consistent) (hh : Computable h)
    (hrep : F.Represents h) : ∃ c, ¬ F.Provable (h c) ∧ ¬ F.Provable (F.neg (h c)) := by
  -- The program `c` looks for the first proof of `h c` or `¬ h c`, and returns the opposite value.
  let g : Code → ℕ →. ℕ := fun c _ => (Nat.rfind fun n =>
    Part.some (F.checks (h c) n || F.checks (F.neg (h c)) n)).map fun n =>
      bif F.checks (h c) n then 1 else 0
  have hk : Computable₂ fun c n => F.checks (h c) n :=
    F.computable_checks.comp (hh.comp Computable.fst) Computable.snd
  have hk' : Computable₂ fun c n => F.checks (F.neg (h c)) n :=
    F.computable_checks.comp (F.computable_neg.comp (hh.comp Computable.fst)) Computable.snd
  have hor : Computable₂ fun c n => F.checks (h c) n || F.checks (F.neg (h c)) n :=
    Primrec.or.to_comp.comp hk hk'
  have hg : Partrec₂ g := by
    have h₁ : Partrec fun c : Code => (Nat.rfind fun n =>
        Part.some (F.checks (h c) n || F.checks (F.neg (h c)) n)).map fun n =>
          bif F.checks (h c) n then 1 else 0 :=
      (Partrec.rfind hor.partrec₂).map
        (Computable.cond hk (Computable.const 1) (Computable.const 0))
    exact h₁.comp Computable.fst
  obtain ⟨c, hc⟩ := Code.fixed_point₂ hg
  have hsearch : ∀ n, (F.checks (h c) n || F.checks (F.neg (h c)) n) = true →
      ∃ m, m ∈ Nat.rfind fun n => Part.some (F.checks (h c) n || F.checks (F.neg (h c)) n) :=
    fun n hn => let ⟨m, hm, _⟩ := Nat.rfind_min' hn; ⟨m, hm⟩
  have hval : ∀ m, (m ∈ Nat.rfind fun n =>
      Part.some (F.checks (h c) n || F.checks (F.neg (h c)) n)) →
      (bif F.checks (h c) m then 1 else 0) ∈ eval c 0 := fun m hm => by
    rw [hc]
    exact Part.mem_map _ hm
  have key : ∀ n, (F.checks (h c) n || F.checks (F.neg (h c)) n) = true → False := by
    intro n hn
    obtain ⟨m, hm⟩ := hsearch n hn
    have hv := hval m hm
    have hfound := (Part.mem_some_iff.mp (Nat.rfind_spec hm)).symm
    cases hm' : F.checks (h c) m with
    | true =>
      rw [hm'] at hv
      exact hcon _ ⟨⟨m, hm'⟩, (hrep c).2 hv⟩
    | false =>
      rw [hm'] at hv hfound
      exact hcon _ ⟨(hrep c).1 hv, ⟨m, hfound⟩⟩
  exact ⟨c, fun ⟨n, hn⟩ => key n (by simp [hn]), fun ⟨n, hn⟩ => key n (by simp [hn])⟩

/-- **Undecidability**: a consistent system that represents the values 0 and 1 of programs is
undecidable. -/
theorem not_computablePred_provable (hcon : F.Consistent) (hh : Computable h)
    (hrep : F.Represents h) : ¬ ComputablePred F.Provable := by
  classical
  intro hdec
  -- The program `c` decides whether `h c` is provable, and returns the opposite value.
  have hg : Partrec₂ fun (c : Code) (_ : ℕ) =>
      (Part.some (bif decide (F.Provable (h c)) then 1 else 0) : Part ℕ) :=
    ((Computable.cond (hdec.decide.comp hh) (Computable.const 1)
      (Computable.const 0)).comp Computable.fst).partrec
  obtain ⟨c, hc⟩ := Code.fixed_point₂ hg
  by_cases hp : F.Provable (h c)
  · exact hcon _ ⟨hp, (hrep c).2 (by rw [hc]; simp [hp])⟩
  · exact hp ((hrep c).1 (by rw [hc]; simp [hp]))

end FormalSystem

end ComputableInquiry
