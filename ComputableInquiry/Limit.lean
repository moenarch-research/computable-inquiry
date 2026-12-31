/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ComputableInquiry.Verifiable

/-!
# Decidability in the limit

A property is decidable in the limit if there is a computable sequence of guesses for each question
that is right from some point on. The number of wrong guesses need not be bounded, and in general
nobody can tell when the right answer has been reached.

* `limitDecidable_iff_isDelta₂`: the limit lemma of Shoenfield, in the form that decidable in the
  limit means `Δ₂`. Here `Σ₂` and `Δ₂` are defined by quantifiers over a computable relation. The
  characterisation by an oracle for the halting problem is not proved here.
* `verifiable_iff_exists_monotone`: a property is verifiable iff it is decidable in the limit by
  guesses that start with "no" and change at most once.
* `limitDecidable_selfHalting`, `not_limitDecidable_total`: halting is decidable in the limit, but
  it is not decidable in the limit whether a program halts on all inputs.

## References

* J. R. Shoenfield, *On degrees of unsolvability*, Annals of Mathematics 69 (1959)
* E. M. Gold, *Limiting recursion*, Journal of Symbolic Logic 30 (1965)
* H. Putnam, *Trial and error predicates and the solution to a problem of Mostowski*, Journal of
  Symbolic Logic 30 (1965)
-/

@[expose] public section

namespace ComputableInquiry

open Encodable
open Nat.Partrec (Code)
open Nat.Partrec.Code (eval evaln)

universe u

variable {α : Type u} [Primcodable α] {p q : α → Prop}

/-- `p` is decidable in the limit: some computable `g` has, for each `a`, the right value `g a n`
for all large `n`. -/
def LimitDecidable (p : α → Prop) : Prop :=
  ∃ g : α → ℕ → Bool, Computable₂ g ∧ ∀ a, ∃ N, ∀ n ≥ N, (g a n = true ↔ p a)

/-- `p` is `Σ₂`: it has the form `∃ x, ∀ y, R a x y` with a computable `R`. -/
def IsSigma₂ (p : α → Prop) : Prop :=
  ∃ R : α × ℕ → ℕ → Bool, Computable₂ R ∧ ∀ a, p a ↔ ∃ x, ∀ y, R (a, x) y = true

/-- `p` is `Π₂` if its negation is `Σ₂`. -/
def IsPi₂ (p : α → Prop) : Prop :=
  IsSigma₂ fun a => ¬ p a

/-- `p` is `Δ₂` if it is both `Σ₂` and `Π₂`. -/
def IsDelta₂ (p : α → Prop) : Prop :=
  IsSigma₂ p ∧ IsPi₂ p

/-- `Π₂` properties are those of the form `∀ x, ∃ y, R a x y` with a computable `R`. -/
theorem isPi₂_iff :
    IsPi₂ p ↔ ∃ R : α × ℕ → ℕ → Bool, Computable₂ R ∧ ∀ a, p a ↔ ∀ x, ∃ y, R (a, x) y = true := by
  constructor <;> rintro ⟨R, hR, h⟩ <;>
    refine ⟨fun x y => !R x y, Primrec.not.to_comp.comp hR, fun a => ?_⟩
  · have h := h a
    simp only at h
    rw [← not_iff_not, h]
    simp
  · simp only [h]
    simp

/-- Decidable properties are decidable in the limit. -/
theorem limitDecidable_of_computablePred (h : ComputablePred p) : LimitDecidable p := by
  classical
  exact ⟨fun a _ => decide (p a), h.decide.comp Computable.fst, fun a => ⟨0, fun _ _ => by simp⟩⟩

/-- The negation of a property that is decidable in the limit is decidable in the limit. -/
theorem LimitDecidable.not (h : LimitDecidable p) : LimitDecidable fun a => ¬ p a := by
  obtain ⟨g, hg, h⟩ := h
  refine ⟨fun a n => !g a n, Primrec.not.to_comp.comp hg, fun a => ?_⟩
  obtain ⟨N, hN⟩ := h a
  exact ⟨N, fun n hn => by simp [← hN n hn]⟩

/-- The conjunction of two properties that are decidable in the limit is decidable in the limit. -/
theorem LimitDecidable.and (hp : LimitDecidable p) (hq : LimitDecidable q) :
    LimitDecidable fun a => p a ∧ q a := by
  obtain ⟨g, hg, h⟩ := hp
  obtain ⟨g', hg', h'⟩ := hq
  refine ⟨fun a n => g a n && g' a n, Primrec.and.to_comp.comp hg hg', fun a => ?_⟩
  obtain ⟨N, hN⟩ := h a
  obtain ⟨N', hN'⟩ := h' a
  exact ⟨max N N', fun n hn => by
    rw [Bool.and_eq_true, hN n (le_of_max_le_left hn), hN' n (le_of_max_le_right hn)]⟩

/-- **Verifiable means decidable in the limit with at most one change of mind**, from "no" to
"yes". -/
theorem verifiable_iff_exists_monotone :
    Verifiable p ↔ ∃ g : α → ℕ → Bool, Computable₂ g ∧ (∀ a, g a 0 = false) ∧
      (∀ a n, g a n = true → g a (n + 1) = true) ∧ ∀ a, ∃ N, ∀ n ≥ N, (g a n = true ↔ p a) := by
  constructor
  · rintro ⟨R, hR, h⟩
    refine ⟨fun a n => decide (∃ m < n, R a m = true), computable_exists_lt hR, fun a => by simp,
      fun a n hn => ?_, fun a => ?_⟩
    · obtain ⟨m, hm, hR'⟩ := of_decide_eq_true hn
      exact decide_eq_true ⟨m, by omega, hR'⟩
    · by_cases ha : p a
      · obtain ⟨m, hm⟩ := (h a).mp ha
        exact ⟨m + 1, fun n hn => iff_of_true (decide_eq_true ⟨m, by omega, hm⟩) ha⟩
      · exact ⟨0, fun n _ => iff_of_false
          (fun hn => ha ((h a).mpr ((of_decide_eq_true hn).imp fun _ => And.right))) ha⟩
  · rintro ⟨g, hg, -, hmono, h⟩
    refine ⟨g, hg, fun a => ?_⟩
    obtain ⟨N, hN⟩ := h a
    refine ⟨fun ha => ⟨N, (hN N le_rfl).mpr ha⟩, fun ⟨n, hn⟩ => ?_⟩
    have key : ∀ k, g a (n + k) = true := fun k => by
      induction k with
      | zero => exact hn
      | succ k ih => exact hmono a _ ih
    exact (hN (n + N) (Nat.le_add_left _ _)).mp (key N)

/-- Verifiable properties are decidable in the limit. -/
theorem Verifiable.limitDecidable (h : Verifiable p) : LimitDecidable p :=
  let ⟨g, hg, _, _, h⟩ := verifiable_iff_exists_monotone.mp h; ⟨g, hg, h⟩

/-! ### The limit lemma -/

/-- What is decidable in the limit is `Σ₂`. -/
theorem LimitDecidable.isSigma₂ (h : LimitDecidable p) : IsSigma₂ p := by
  obtain ⟨g, hg, h⟩ := h
  refine ⟨fun x y => g x.1 (x.2 + y), hg.comp (Computable.fst.comp Computable.fst)
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd),
    fun a => ?_⟩
  obtain ⟨N, hN⟩ := h a
  exact ⟨fun ha => ⟨N, fun y => (hN _ (Nat.le_add_right _ _)).mpr ha⟩,
    fun ⟨x, hx⟩ => (hN (x + N) (Nat.le_add_left _ _)).mp (hx N)⟩

/-- **The limit lemma**: a property is decidable in the limit iff it is `Δ₂`. -/
theorem limitDecidable_iff_isDelta₂ : LimitDecidable p ↔ IsDelta₂ p := by
  refine ⟨fun h => ⟨h.isSigma₂, h.not.isSigma₂⟩, ?_⟩
  rintro ⟨⟨R, hR, h⟩, ⟨Q, hQ, h'⟩⟩
  -- A number `w` stands for a claimed witness `w / 2`, for `p a` if `w` is odd and against `p a` if
  -- it is even. `T a w y` tests the claim at `y`.
  let T : α × ℕ → ℕ → Bool := fun x y =>
    bif x.2.bodd then R (x.1, x.2.div2) y else Q (x.1, x.2.div2) y
  have hT : Computable₂ T := by
    have hw : Computable fun z : (α × ℕ) × ℕ => z.1.2 := Computable.snd.comp Computable.fst
    have hx : Computable fun z : (α × ℕ) × ℕ => (z.1.1, z.1.2.div2) :=
      (Computable.fst.comp Computable.fst).pair (Computable.nat_div2.comp hw)
    exact Computable.cond (Computable.nat_bodd.comp hw) (hR.comp hx Computable.snd)
      (hQ.comp hx Computable.snd)
  have hbit : ∀ b n, (Nat.bit b n).bodd = b ∧ (Nat.bit b n).div2 = n := fun b n =>
    ⟨Nat.bodd_bit b n, Nat.div2_bit b n⟩
  -- After `n` steps the guess is given by the least `w ≤ n` not yet refuted.
  let test : α × ℕ → ℕ → Bool := fun x w => decide (∀ y < x.2, T (x.1, w) y = true)
  have htest : Computable₂ test :=
    Computable₂.comp (f := fun (x : α × ℕ) (n : ℕ) => decide (∀ y < n, T x y = true))
      (computable_forall_lt hT) (g := fun z : (α × ℕ) × ℕ => (z.1.1, z.2)) (h := fun z => z.1.2)
      ((Computable.fst.comp Computable.fst).pair Computable.snd)
      (Computable.snd.comp Computable.fst)
  refine ⟨fun a n => (leastBelow (test (a, n)) n).bodd, ?_, fun a => ?_⟩
  · exact Computable.nat_bodd.comp ((computable₂_leastBelow htest).comp Computable.id
      Computable.snd)
  have hodd : ∀ w, (∀ y, T (a, w) y = true) → (w.bodd = true ↔ p a) := by
    intro w hw
    cases hb : w.bodd with
    | true =>
      simp only [T, hb, Bool.cond_true] at hw
      exact iff_of_true rfl ((h a).mpr ⟨_, hw⟩)
    | false =>
      simp only [T, hb, Bool.cond_false] at hw
      exact iff_of_false (by simp) ((h' a).mpr ⟨_, hw⟩)
  have hex : ∃ w, ∀ y, T (a, w) y = true := by
    by_cases ha : p a
    · obtain ⟨x, hx⟩ := (h a).mp ha
      exact ⟨Nat.bit true x, fun y => by simp only [T, hbit, Bool.cond_true]; exact hx y⟩
    · obtain ⟨x, hx⟩ := (h' a).mp ha
      exact ⟨Nat.bit false x, fun y => by simp only [T, hbit, Bool.cond_false]; exact hx y⟩
  classical
  let w := Nat.find hex
  -- All smaller claims are refuted before some step `N`.
  have hbound : ∀ k ≤ w, ∃ N, ∀ v < k, ∃ y < N, T (a, v) y = false := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨0, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨N, hN⟩ := ih (by omega)
      have := Nat.find_min hex (m := k) (by omega)
      push Not at this
      obtain ⟨y, hy⟩ := this
      refine ⟨max N (y + 1), fun v hv => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | rfl
      · obtain ⟨y', hy', hT'⟩ := hN v hv
        exact ⟨y', by omega, hT'⟩
      · exact ⟨y, by omega, by simpa using hy⟩
  obtain ⟨N, hN⟩ := hbound w le_rfl
  refine ⟨max N (w + 1), fun n hn => ?_⟩
  have hleast : leastBelow (test (a, n)) n = w := by
    refine leastBelow_eq (by omega) (decide_eq_true fun y _ => Nat.find_spec hex y) fun v hv => ?_
    obtain ⟨y, hy, hT'⟩ := hN v hv
    exact decide_eq_false fun hall => by simp [hall y (by omega)] at hT'
  simp only [hleast]
  exact hodd w (Nat.find_spec hex)

/-! ### Halting and totality -/

/-- Halting is decidable in the limit, although it is not decidable. -/
theorem limitDecidable_selfHalting : LimitDecidable (· ∈ selfHalting) :=
  verifiable_selfHalting.limitDecidable

/-- That a program halts on all inputs is `Π₂`. -/
theorem isPi₂_total : IsPi₂ fun c : Code => ∀ n, (eval c n).Dom := by
  refine isPi₂_iff.mpr ⟨fun x k => (evaln k x.1 x.2).isSome, ?_, fun c => ?_⟩
  · exact (Primrec.option_isSome.comp (Code.primrec_evaln.comp ((Primrec.snd.pair
      (Primrec.fst.comp Primrec.fst)).pair (Primrec.snd.comp Primrec.fst)))).to_comp
  · refine forall_congr' fun n => ?_
    rw [Part.dom_iff_mem]
    simp only [Code.evaln_complete, Option.isSome_iff_exists, Option.mem_def]
    exact exists_comm

/-- **It is not decidable in the limit whether a program halts on all inputs.** Hence `Δ₂` is a
proper part of `Π₂`. -/
theorem not_limitDecidable_total : ¬ LimitDecidable fun c : Code => ∀ n, (eval c n).Dom := by
  rintro ⟨g, hg, h⟩
  -- On input `n`, the program `c` waits for a guess after step `n` that says it is not total.
  have hg' : Computable₂ fun (x : Code × ℕ) (k : ℕ) => !g x.1 (x.2 + k) :=
    Primrec.not.to_comp.comp (hg.comp (Computable.fst.comp Computable.fst)
      (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd))
  obtain ⟨c, hc⟩ := Code.fixed_point₂ (f := fun c n =>
      Nat.rfind fun k => Part.some (!g c (n + k))) (Partrec.rfind hg'.partrec₂)
  have hdom : ∀ n, (eval c n).Dom ↔ ∃ k, g c (n + k) = false := by
    intro n
    rw [hc]
    refine (Nat.rfind_dom (p := fun k => Part.some (!g c (n + k)))).trans ?_
    exact ⟨fun ⟨k, hk, _⟩ => ⟨k, by simpa using (Part.mem_some_iff.mp hk).symm⟩,
      fun ⟨k, hk⟩ => ⟨k, by simp [hk], fun _ => trivial⟩⟩
  obtain ⟨N, hN⟩ := h c
  by_cases ht : ∀ n, (eval c n).Dom
  · obtain ⟨k, hk⟩ := (hdom N).mp (ht N)
    rw [(hN _ (Nat.le_add_right _ _)).mpr ht] at hk
    exact absurd hk (by simp)
  · refine ht fun n => (hdom n).mpr ⟨N, ?_⟩
    exact Bool.eq_false_iff.mpr fun hg' => ht ((hN _ (Nat.le_add_left _ _)).mp hg')

end ComputableInquiry
