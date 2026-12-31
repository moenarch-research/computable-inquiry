/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Computability.Halting

/-!
# Bounded search

`leastBelow p n` is the least number below `n` with `p`, or `n` if there is none. It is computable
in `n` and in the parameters of `p`. Bounded quantifiers over computable tests are computable for
the same reason. Mathlib has such results for primitive recursive tests.
-/

@[expose] public section

namespace ComputableInquiry

universe u v

variable {α : Type u} {β : Type v} [Primcodable α] [Primcodable β]

/-- The least number below `n` with `p`, or `n` if there is none. -/
def leastBelow (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if leastBelow p n < n then leastBelow p n else if p n then n else n + 1

/-- The search returns at most the bound. -/
theorem leastBelow_le (p : ℕ → Bool) (n : ℕ) : leastBelow p n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [leastBelow]; split_ifs <;> omega

/-- All numbers below the result fail the test. -/
theorem eq_false_of_lt_leastBelow {p : ℕ → Bool} {n m : ℕ} (h : m < leastBelow p n) :
    p m = false := by
  induction n with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    rw [leastBelow] at h
    have := leastBelow_le p n
    split_ifs at h with h₁ h₂
    · exact ih h
    · exact ih (by omega)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
      · exact ih (by omega)
      · simpa using h₂

/-- A result below the bound passes the test. -/
theorem leastBelow_spec {p : ℕ → Bool} {n : ℕ} (h : leastBelow p n < n) :
    p (leastBelow p n) = true := by
  induction n with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    rw [leastBelow] at h ⊢
    split_ifs at h ⊢ with h₁ h₂
    · exact ih h₁
    · exact h₂
    · omega

/-- The result is below the bound iff some number below the bound passes the test. -/
theorem leastBelow_lt_iff {p : ℕ → Bool} {n : ℕ} :
    leastBelow p n < n ↔ ∃ m < n, p m = true := by
  refine ⟨fun h => ⟨_, h, leastBelow_spec h⟩, fun ⟨m, hm, hp⟩ => ?_⟩
  by_contra h
  rw [eq_false_of_lt_leastBelow (p := p) (n := n) (by omega)] at hp
  exact absurd hp (by simp)

/-- If `m` is the least number with `p`, it is found as soon as the bound is large enough. -/
theorem leastBelow_eq {p : ℕ → Bool} {n m : ℕ} (hmn : m < n) (hm : p m = true)
    (hlt : ∀ k < m, p k = false) : leastBelow p n = m := by
  have h := leastBelow_lt_iff.mpr ⟨m, hmn, hm⟩
  refine le_antisymm ?_ ?_
  · by_contra h'
    rw [eq_false_of_lt_leastBelow (p := p) (m := m) (n := n) (by omega)] at hm
    exact absurd hm (by simp)
  · by_contra h'
    have := leastBelow_spec h
    rw [hlt _ (by omega)] at this
    exact absurd this (by simp)

/-- The bounded search is computable, if the test is. -/
theorem computable₂_leastBelow {p : α → ℕ → Bool} (hp : Computable₂ p) :
    Computable₂ fun a n => leastBelow (p a) n := by
  have hstep : Computable₂ fun (x : α × ℕ) (y : ℕ × ℕ) =>
      if y.2 < y.1 then y.2 else if p x.1 y.1 then y.1 else y.1 + 1 := by
    have hlt : Computable fun z : (α × ℕ) × ℕ × ℕ => decide (z.2.2 < z.2.1) :=
      (Primrec.nat_lt.decide.comp (Primrec.snd.comp Primrec.snd)
        (Primrec.fst.comp Primrec.snd)).to_comp
    have hn : Computable fun z : (α × ℕ) × ℕ × ℕ => z.2.1 := Computable.fst.comp Computable.snd
    have hpn : Computable fun z : (α × ℕ) × ℕ × ℕ => p z.1.1 z.2.1 :=
      hp.comp (Computable.fst.comp Computable.fst) hn
    refine (Computable.cond hlt (Computable.snd.comp Computable.snd)
      (Computable.cond hpn hn (Computable.succ.comp hn))).of_eq fun z => ?_
    simp only [Bool.cond_eq_ite, decide_eq_true_eq, Nat.succ_eq_add_one]
  refine (Computable.nat_rec (f := fun x : α × ℕ => x.2) (g := fun _ => 0) Computable.snd
    (Computable.const 0) hstep).of_eq fun ⟨a, n⟩ => ?_
  change Nat.rec 0 _ n = leastBelow (p a) n
  induction n with
  | zero => rfl
  | succ n ih => simp only [leastBelow, ← ih]

/-- A bounded existential quantifier over a computable test is computable. -/
theorem computable_exists_lt {p : α → ℕ → Bool} (hp : Computable₂ p) :
    Computable₂ fun a n => decide (∃ m < n, p a m = true) := by
  have h : Computable fun x : α × ℕ => decide (leastBelow (p x.1) x.2 < x.2) :=
    Primrec.nat_lt.decide.to_comp.comp (computable₂_leastBelow hp) Computable.snd
  exact h.of_eq fun x => decide_eq_decide.mpr leastBelow_lt_iff

/-- A bounded universal quantifier over a computable test is computable. -/
theorem computable_forall_lt {p : α → ℕ → Bool} (hp : Computable₂ p) :
    Computable₂ fun a n => decide (∀ m < n, p a m = true) := by
  have hnot : Computable₂ fun a n => !p a n := Primrec.not.to_comp.comp hp
  refine (Primrec.not.to_comp.comp (computable_exists_lt hnot)).of_eq fun x => ?_
  rw [← decide_not]
  refine decide_eq_decide.mpr ?_
  simp

/-- Whether a computable test holds for all members of a list is computable. -/
theorem computable_forall_mem {p : α → β → Bool} (hp : Computable₂ p) :
    Computable₂ fun a (l : List β) => decide (∀ b ∈ l, p a b = true) := by
  have hget : Computable₂ fun (x : α × List β) (n : ℕ) =>
      ((x.2[n]?).map (p x.1)).getD true := by
    refine Computable.option_getD (Computable.option_map
      (Computable.list_getElem?.comp (Computable.snd.comp Computable.fst) Computable.snd) ?_)
      (Computable.const true)
    exact hp.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)) Computable.snd
  have h : Computable fun x : α × List β =>
      decide (∀ m < x.2.length, ((x.2[m]?).map (p x.1)).getD true = true) :=
    (computable_forall_lt hget).comp Computable.id (Computable.list_length.comp Computable.snd)
  refine h.of_eq fun x => decide_eq_decide.mpr ?_
  rw [List.forall_mem_iff_forall_getElem]
  exact forall₂_congr fun m hm => by simp [hm]

end ComputableInquiry
