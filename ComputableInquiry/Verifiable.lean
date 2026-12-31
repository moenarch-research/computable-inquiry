/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ComputableInquiry.Search
public import Mathlib.Computability.Halting
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Monotone.Basic

/-!
# Verification and refutation

A property is verifiable if there is a computable test of evidence such that exactly the things with
the property have evidence that passes the test. It is refutable if its negation is verifiable. This
file proves that these notions agree with those of computability theory.

* `verifiable_iff_rePred`: verifiable means recursively enumerable.
* `computablePred_iff_verifiable_and_refutable`: a property is decidable iff it is verifiable and
  refutable (Post's theorem, which Mathlib has for recursively enumerable predicates).
* `effectivelyEnumerable_iff`: a set is verifiable iff it is empty or the range of a computable
  function.
* `computablePred_iff_exists_strictMono`: an infinite set of numbers is decidable iff it is listed
  in increasing order by a computable function.
* `verifiable_selfHalting`, `not_refutable_selfHalting`: halting can be verified, not refuted.

## References

* E. L. Post, *Recursively enumerable sets of positive integers and their decision problems*,
  Bulletin of the American Mathematical Society 50 (1944)
* H. Rogers, *Theory of Recursive Functions and Effective Computability*, McGraw-Hill (1967)
-/

@[expose] public section

namespace ComputableInquiry

open Encodable
open Nat.Partrec (Code)
open Nat.Partrec.Code (eval evaln)

universe u v

variable {α : Type u} {β : Type v} [Primcodable α] [Primcodable β] {p q : α → Prop}

/-- A property is verifiable if there is a computable test `R` of evidence, coded by numbers, such
that `p a` holds iff some evidence for `a` passes the test. -/
def Verifiable (p : α → Prop) : Prop :=
  ∃ R : α → ℕ → Bool, Computable₂ R ∧ ∀ a, p a ↔ ∃ n, R a n = true

/-- A property is refutable if its negation is verifiable. -/
def Refutable (p : α → Prop) : Prop :=
  Verifiable fun a => ¬ p a

theorem dom_assert_iff {P : Prop} : (Part.assert P fun _ => Part.some ()).Dom ↔ P :=
  ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, trivial⟩⟩

/-- Verifiable properties are the recursively enumerable ones. -/
theorem verifiable_iff_rePred : Verifiable p ↔ REPred p := by
  constructor
  · rintro ⟨R, hR, h⟩
    refine (Partrec.rfind hR.partrec₂).dom_re.of_eq fun a => ?_
    rw [Nat.rfind_dom, h]
    exact ⟨fun ⟨n, hn, _⟩ => ⟨n, (Part.mem_some_iff.mp hn).symm⟩,
      fun ⟨n, hn⟩ => ⟨n, Part.mem_some_iff.mpr hn.symm, fun _ => trivial⟩⟩
  · intro h
    obtain ⟨c, hc⟩ := Code.exists_code.mp h
    refine ⟨fun a n => (evaln n c (encode a)).isSome, ?_, fun a => ?_⟩
    · exact (Primrec.option_isSome.comp (Code.primrec_evaln.comp ((Primrec.snd.pair
        (Primrec.const c)).pair (Primrec.encode.comp Primrec.fst)))).to_comp
    · have hdom : p a ↔ (eval c (encode a)).Dom := by
        rw [hc]
        simp [dom_assert_iff]
      rw [hdom, Part.dom_iff_mem]
      simp only [Code.evaln_complete, Option.isSome_iff_exists, Option.mem_def]
      exact exists_comm

/-- Decidable properties are verifiable. -/
theorem verifiable_of_computablePred (h : ComputablePred p) : Verifiable p :=
  verifiable_iff_rePred.mpr h.to_re

/-- **Post's theorem**: a property is decidable iff it is verifiable and refutable. -/
theorem computablePred_iff_verifiable_and_refutable :
    ComputablePred p ↔ Verifiable p ∧ Refutable p := by
  rw [Refutable, verifiable_iff_rePred, verifiable_iff_rePred]
  exact ComputablePred.computable_iff_re_compl_re'

/-! ### Closure properties -/

/-- A property that is equivalent to a verifiable one is verifiable. -/
theorem Verifiable.of_iff (hp : Verifiable p) (h : ∀ a, p a ↔ q a) : Verifiable q :=
  (funext fun a => propext (h a) : p = q) ▸ hp

/-- Verifiable properties are closed under computable substitution. -/
theorem Verifiable.comp {p : β → Prop} (hp : Verifiable p) {f : α → β} (hf : Computable f) :
    Verifiable fun a => p (f a) :=
  let ⟨R, hR, h⟩ := hp
  ⟨fun a => R (f a), hR.comp (hf.comp Computable.fst) Computable.snd, fun a => h (f a)⟩

/-- The conjunction of verifiable properties is verifiable. -/
theorem Verifiable.and (hp : Verifiable p) (hq : Verifiable q) : Verifiable fun a => p a ∧ q a := by
  obtain ⟨R, hR, h⟩ := hp
  obtain ⟨Q, hQ, h'⟩ := hq
  refine ⟨fun a n => R a n.unpair.1 && Q a n.unpair.2, ?_, fun a => ?_⟩
  · have hu : Computable fun x : α × ℕ => x.2.unpair := Computable.unpair.comp Computable.snd
    exact Primrec.and.to_comp.comp (hR.comp Computable.fst (Computable.fst.comp hu))
      (hQ.comp Computable.fst (Computable.snd.comp hu))
  · simp only [h, h', Bool.and_eq_true]
    exact ⟨fun ⟨⟨m, hm⟩, n, hn⟩ => ⟨Nat.pair m n, by simp [hm, hn]⟩,
      fun ⟨n, hn⟩ => ⟨⟨_, hn.1⟩, _, hn.2⟩⟩

/-- The disjunction of verifiable properties is verifiable. -/
theorem Verifiable.or (hp : Verifiable p) (hq : Verifiable q) : Verifiable fun a => p a ∨ q a := by
  obtain ⟨R, hR, h⟩ := hp
  obtain ⟨Q, hQ, h'⟩ := hq
  refine ⟨fun a n => R a n || Q a n, Primrec.or.to_comp.comp hR hQ, fun a => ?_⟩
  simp only [h, h', Bool.or_eq_true, exists_or]

/-- Verifiable properties are closed under existential quantification. -/
theorem Verifiable.exists {p : α × β → Prop} (hp : Verifiable p) :
    Verifiable fun a => ∃ b, p (a, b) := by
  obtain ⟨R, hR, h⟩ := hp
  refine ⟨fun a n => ((decode (α := β) n.unpair.1).map fun b => R (a, b) n.unpair.2).getD false,
    ?_, fun a => ?_⟩
  · have hu : Computable fun x : α × ℕ => x.2.unpair := Computable.unpair.comp Computable.snd
    refine Computable.option_getD (Computable.option_map
      (Computable.decode.comp (Computable.fst.comp hu)) ?_) (Computable.const false)
    exact hR.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)
      (Computable.snd.comp (hu.comp Computable.fst))
  · simp only [h]
    constructor
    · rintro ⟨b, n, hn⟩
      exact ⟨Nat.pair (encode b) n, by simp [hn]⟩
    · rintro ⟨n, hn⟩
      cases hd : (decode n.unpair.1 : Option β) with
      | none => simp [hd] at hn
      | some b => exact ⟨b, n.unpair.2, by simpa [hd] using hn⟩

/-- Verifiable properties are closed under quantification over the members of a list. -/
theorem Verifiable.forall_mem {p : α × β → Prop} (hp : Verifiable p) :
    Verifiable fun x : α × List β => ∀ b ∈ x.2, p (x.1, b) := by
  obtain ⟨R, hR, h⟩ := hp
  refine ⟨fun x n => decide (∀ b ∈ x.2, decide (∃ m < n, R (x.1, b) m = true) = true), ?_,
    fun x => ?_⟩
  · have ht : Computable₂ fun (y : α × ℕ) (b : β) =>
        decide (∃ m < y.2, R (y.1, b) m = true) :=
      Computable₂.comp (f := fun (z : α × β) (n : ℕ) => decide (∃ m < n, R z m = true))
        (computable_exists_lt hR) (g := fun z : (α × ℕ) × β => (z.1.1, z.2)) (h := fun z => z.1.2)
        ((Computable.fst.comp Computable.fst).pair Computable.snd)
        (Computable.snd.comp Computable.fst)
    exact Computable₂.comp (f := fun (y : α × ℕ) (l : List β) =>
        decide (∀ b ∈ l, decide (∃ m < y.2, R (y.1, b) m = true) = true))
      (computable_forall_mem ht) (g := fun z : (α × List β) × ℕ => (z.1.1, z.2))
      (h := fun z => z.1.2) ((Computable.fst.comp Computable.fst).pair Computable.snd)
      (Computable.snd.comp Computable.fst)
  · simp only [h, decide_eq_true_eq]
    obtain ⟨a, l⟩ := x
    refine ⟨fun hl => ?_, fun ⟨n, hn⟩ b hb => let ⟨m, _, hm⟩ := hn b hb; ⟨m, hm⟩⟩
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons b l ih =>
      obtain ⟨m, hm⟩ := hl b List.mem_cons_self
      obtain ⟨n, hn⟩ := ih fun b' hb' => hl b' (List.mem_cons_of_mem _ hb')
      refine ⟨max (m + 1) n, fun b' hb' => ?_⟩
      rcases List.mem_cons.mp hb' with rfl | hb'
      · exact ⟨m, by omega, hm⟩
      · obtain ⟨k, hk, hk'⟩ := hn b' hb'
        exact ⟨k, by omega, hk'⟩

/-! ### Enumerations -/

/-- A set is effectively enumerable if it is empty or the range of a computable function on the
natural numbers. -/
def EffectivelyEnumerable (s : Set α) : Prop :=
  s = ∅ ∨ ∃ f : ℕ → α, Computable f ∧ Set.range f = s

/-- **The enumeration theorem**: a set is effectively enumerable iff membership is verifiable. -/
theorem effectivelyEnumerable_iff {s : Set α} :
    EffectivelyEnumerable s ↔ Verifiable (· ∈ s) := by
  classical
  constructor
  · rintro (rfl | ⟨f, hf, rfl⟩)
    · exact ⟨fun _ _ => false, Computable.const false, by simp⟩
    · refine ⟨fun a n => decide (f n = a), ?_, fun a => by simp⟩
      exact Primrec.eq.decide.to_comp.comp (hf.comp Computable.snd) Computable.fst
  · rintro ⟨R, hR, h⟩
    rcases s.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
    · exact .inl rfl
    refine .inr ⟨fun n => ((decode (α := α) n.unpair.1).bind fun a =>
      bif R a n.unpair.2 then some a else none).getD a₀, ?_, ?_⟩
    · refine Computable.option_getD (Computable.option_bind
        (Computable.decode.comp (Computable.fst.comp Computable.unpair)) ?_) (Computable.const a₀)
      exact Computable.cond (hR.comp Computable.snd
        (Computable.snd.comp (Computable.unpair.comp Computable.fst)))
        (Computable.option_some.comp Computable.snd) (Computable.const none)
    · ext a
      constructor
      · rintro ⟨n, rfl⟩
        simp only
        cases hd : (decode n.unpair.1 : Option α) with
        | none => exact ha₀
        | some a =>
          cases hR' : R a n.unpair.2 with
          | false => simpa [hR'] using ha₀
          | true => simpa [hR'] using (h a).mpr ⟨_, hR'⟩
      · intro ha
        obtain ⟨n, hn⟩ := (h a).mp ha
        exact ⟨Nat.pair (encode a) n, by simp [hn]⟩

/-- **Enumeration in increasing order**: an infinite set of natural numbers is decidable iff it is
the range of a strictly increasing computable function. -/
theorem computablePred_iff_exists_strictMono {s : Set ℕ} (hs : s.Infinite) :
    ComputablePred (· ∈ s) ↔ ∃ f : ℕ → ℕ, StrictMono f ∧ Computable f ∧ Set.range f = s := by
  classical
  constructor
  · intro h
    -- The next member of `s` that is at least `n`.
    have hex : ∀ n, ∃ m, n ≤ m ∧ m ∈ s := fun n =>
      let ⟨m, hm, hnm⟩ := hs.exists_gt n; ⟨m, hnm.le, hm⟩
    let next : ℕ → ℕ := fun n => Nat.find (hex n)
    have hnext : Computable next := by
      refine Computable.find (P := fun n m => n ≤ m ∧ m ∈ s) ?_ hex
      refine Computable.computablePred ?_
      refine (Primrec.and.to_comp.comp Primrec.nat_le.decide.to_comp
        (h.decide.comp Computable.snd)).of_eq fun x => ?_
      simp
    let f : ℕ → ℕ := Nat.rec (next 0) fun _ y => next (y + 1)
    have hf : Computable f := (Computable.nat_rec (α := ℕ) (f := id) (g := fun _ => next 0)
      (h := fun _ y => next (y.2 + 1)) Computable.id (Computable.const _)
      (hnext.comp (Computable.succ.comp (Computable.snd.comp Computable.snd))))
    have hmem : ∀ n, next n ∈ s := fun n => (Nat.find_spec (hex n)).2
    have hmono : StrictMono f := strictMono_nat_of_lt_succ fun n =>
      Nat.lt_of_succ_le (Nat.find_spec (hex (f n + 1))).1
    refine ⟨f, hmono, hf, subset_antisymm ?_ fun m hm => ?_⟩
    · rintro _ ⟨n, rfl⟩
      cases n with
      | zero => exact hmem 0
      | succ n => exact hmem _
    · by_contra hne
      have key : ∀ n, f n < m := by
        intro n
        have hle : f n ≤ m := by
          induction n with
          | zero => exact Nat.find_min' (hex 0) ⟨Nat.zero_le _, hm⟩
          | succ n ih =>
            exact Nat.find_min' (hex (f n + 1))
              ⟨Nat.succ_le_of_lt (lt_of_le_of_ne ih fun he => hne ⟨n, he⟩), hm⟩
        exact lt_of_le_of_ne hle fun he => hne ⟨n, he⟩
      exact absurd (hmono.le_apply (x := m)) (not_le.mpr (key m))
  · rintro ⟨f, hmono, hf, rfl⟩
    have ht : Computable₂ fun k n => decide (f n = k) :=
      Primrec.eq.decide.to_comp.comp (hf.comp Computable.snd) Computable.fst
    refine Computable.computablePred (((computable_exists_lt ht).comp Computable.id
      Computable.succ).of_eq fun k => decide_eq_decide.mpr ?_)
    simp only [decide_eq_true_eq, id, Set.mem_range]
    exact ⟨fun ⟨n, _, hn⟩ => ⟨n, hn⟩, fun ⟨n, hn⟩ =>
      ⟨n, Nat.lt_succ_of_le (hn ▸ hmono.le_apply), hn⟩⟩

/-! ### Halting -/

/-- Every verifiable set of numbers is the domain of a program. -/
theorem Verifiable.exists_code {p : ℕ → Prop} (hp : Verifiable p) :
    ∃ c : Code, ∀ n, p n ↔ (eval c n).Dom := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp
    (Partrec.nat_iff.mp ((verifiable_iff_rePred.mp hp).map (Computable.const 0).to₂))
  exact ⟨c, fun n => by rw [hc]; simp [dom_assert_iff]⟩

/-- The set `K`: the numbers of the programs that halt on their own number. -/
def selfHalting : Set ℕ :=
  {n | (eval (Denumerable.ofNat Code n) n).Dom}

/-- That a program halts on its own number can be verified. -/
theorem verifiable_selfHalting : Verifiable (· ∈ selfHalting) :=
  verifiable_iff_rePred.mpr
    (Code.eval_part.comp (Computable.ofNat Code) Computable.id).dom_re

/-- That a program halts on its own number cannot be refuted by a computable test in all cases where
it is false. -/
theorem not_refutable_selfHalting : ¬ Refutable (· ∈ selfHalting) := by
  intro h
  obtain ⟨c, hc⟩ := h.exists_code
  have := hc (encode c)
  simp [selfHalting] at this

/-- **The halting problem**: no program decides which programs halt on their own number. -/
theorem not_computablePred_selfHalting : ¬ ComputablePred (· ∈ selfHalting) := fun h =>
  not_refutable_selfHalting (computablePred_iff_verifiable_and_refutable.mp h).2

end ComputableInquiry
