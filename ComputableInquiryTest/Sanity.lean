/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ComputableInquiry
import Mathlib.Computability.Reduce

/-! Tests of the definitions: each has instances and non-instances, and the hypotheses of the main
theorems can be satisfied and are needed. -/

namespace ComputableInquiry

open Nat.Partrec (Code)
open Nat.Partrec.Code (eval evaln)

/-! ### Verifiable, refutable, enumerable -/

/-- The four combinations of verifiable and refutable all occur. -/
example : Verifiable (fun _ : ℕ => True) ∧ Refutable (fun _ : ℕ => True) := by
  classical
  exact computablePred_iff_verifiable_and_refutable.mp
    (((Computable.const true).computablePred (p := fun _ : ℕ => True)).of_eq fun _ => Iff.rfl)

example : Verifiable (· ∈ selfHalting) ∧ ¬ Refutable (· ∈ selfHalting) :=
  ⟨verifiable_selfHalting, not_refutable_selfHalting⟩

theorem refutable_compl_selfHalting : Refutable (· ∉ selfHalting) :=
  verifiable_selfHalting.of_iff fun _ => not_not.symm

example : ¬ Verifiable (· ∉ selfHalting) ∧ Refutable (· ∉ selfHalting) :=
  ⟨not_refutable_selfHalting, refutable_compl_selfHalting⟩

/-- The programs `2 n` in `K` together with the programs `2 n + 1` outside `K`. -/
def mixed (n : ℕ) : Prop :=
  if n % 2 = 0 then n / 2 ∈ selfHalting else n / 2 ∉ selfHalting

example : ¬ Verifiable mixed ∧ ¬ Refutable mixed := by
  have h₀ : Computable fun n : ℕ => 2 * n :=
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).to_comp
  have h₁ : Computable fun n : ℕ => 2 * n + 1 := Computable.succ.comp h₀
  have hdiv : ∀ n, (2 * n + 1) / 2 = n := fun n => by omega
  constructor
  · intro h
    exact not_refutable_selfHalting ((h.comp h₁).of_iff fun n => by simp [mixed, hdiv])
  · intro h
    exact not_refutable_selfHalting ((Verifiable.comp h h₀).of_iff fun n => by simp [mixed])

example : EffectivelyEnumerable (∅ : Set ℕ) ∧ EffectivelyEnumerable (Set.univ : Set ℕ) :=
  ⟨.inl rfl, .inr ⟨id, Computable.id, Set.range_id⟩⟩

/-- The empty set is not the range of a function, so its case in the definition is needed. -/
example : ¬ ∃ f : ℕ → ℕ, Computable f ∧ Set.range f = ∅ := fun ⟨f, _, h⟩ =>
  (Set.range_nonempty f).ne_empty h

/-- A finite set has no strictly increasing enumeration, so `hs` is needed in
`computablePred_iff_exists_strictMono`. -/
example : ¬ ∃ f : ℕ → ℕ, StrictMono f ∧ Computable f ∧ Set.range f = {0} := by
  rintro ⟨f, hf, -, h⟩
  exact Set.infinite_range_of_injective hf.injective (h ▸ Set.finite_singleton 0)

/-! ### Decidability in the limit -/

example : IsDelta₂ (· ∈ selfHalting) := limitDecidable_iff_isDelta₂.mp limitDecidable_selfHalting

/-- Totality is `Π₂` and not `Σ₂`. -/
example : IsPi₂ (fun c : Code => ∀ n, (eval c n).Dom) ∧
    ¬ IsSigma₂ (fun c : Code => ∀ n, (eval c n).Dom) :=
  ⟨isPi₂_total, fun h =>
    not_limitDecidable_total (limitDecidable_iff_isDelta₂.mpr ⟨h, isPi₂_total⟩)⟩

/-- Limits of guesses go beyond both verifiable and refutable properties. -/
example : LimitDecidable (· ∉ selfHalting) ∧ ¬ Verifiable (· ∉ selfHalting) :=
  ⟨limitDecidable_selfHalting.not, not_refutable_selfHalting⟩

/-! ### Formal systems -/

/-- The system in which everything is provable, by any proof. -/
def trivialSystem : FormalSystem ℕ :=
  ⟨id, Computable.id, fun _ _ => true, Computable.const true⟩

/-- The system without proofs. -/
def emptySystem : FormalSystem ℕ :=
  ⟨id, Computable.id, fun _ _ => false, Computable.const false⟩

example : trivialSystem.Complete ∧ ¬ trivialSystem.Consistent :=
  ⟨fun _ => .inl ⟨0, rfl⟩, fun h => h 0 ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩⟩

example : emptySystem.Consistent ∧ ¬ emptySystem.Complete := by
  refine ⟨fun _ ⟨⟨_, h⟩, _⟩ => by simp [emptySystem] at h, fun h => ?_⟩
  rcases h 0 with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [emptySystem] at h

/-- A complete system that is not consistent can be undecidable, so consistency is needed in
`computablePred_provable_of_complete`. Here `(n, true)` is a theorem for all `n`, and `(n, false)`
is one if `n` is in `K`. -/
example : ∃ F : FormalSystem (ℕ × Bool), F.Complete ∧ ¬ F.Consistent ∧
    ¬ ComputablePred F.Provable := by
  have hv : Verifiable fun φ : ℕ × Bool => φ.1 ∈ selfHalting ∨ φ.2 = true :=
    (verifiable_selfHalting.comp Computable.fst).or (verifiable_of_computablePred
      (Primrec.eq.comp Primrec.snd (Primrec.const true)).computablePred)
  obtain ⟨F, hneg, hF⟩ := (FormalSystem.exists_formalSystem_iff (neg := fun φ : ℕ × Bool =>
    (φ.1, !φ.2)) (Computable.fst.pair (Primrec.not.to_comp.comp Computable.snd))).mpr
      (verifiable_iff_rePred.mp hv)
  have hK : ∀ n, F.Provable (n, false) ↔ n ∈ selfHalting := fun n => by simp [hF]
  refine ⟨F, ?_, ?_, fun h => ?_⟩
  · rintro ⟨n, b⟩
    rw [hneg, hF, hF]
    cases b <;> simp
  · obtain ⟨n, hn⟩ := selfHalting_nonempty
    exact fun h => h (n, false) ⟨(hK n).mpr hn, by rw [hneg, hF]; simp⟩
  · exact not_computablePred_selfHalting (ComputablePred.computable_of_manyOneReducible
      (p := (· ∈ selfHalting)) ⟨fun n => (n, false), Computable.id.pair (Computable.const false),
        fun n => (hK n).symm⟩ h)

/-- Sentences `(c, true)` and `(c, false)` say that `c` returns 0 and that it returns 1 on input 0.
A proof is a sufficient number of steps. -/
def values : FormalSystem (Code × Bool) where
  neg φ := (φ.1, !φ.2)
  computable_neg := Computable.fst.pair (Primrec.not.to_comp.comp Computable.snd)
  checks φ n := decide (evaln n φ.1 0 = some (bif φ.2 then 0 else 1))
  computable_checks := (Primrec.eq.decide.comp
    (Nat.Partrec.Code.primrec_evaln.comp ((Primrec.snd.pair (Primrec.fst.comp Primrec.fst)).pair
      (Primrec.const 0)))
    (Primrec.option_some.comp (Primrec.cond (Primrec.snd.comp Primrec.fst) (Primrec.const 0)
      (Primrec.const 1)))).to_comp

theorem values_provable {φ : Code × Bool} :
    values.Provable φ ↔ (bif φ.2 then 0 else 1) ∈ eval φ.1 0 := by
  rw [Nat.Partrec.Code.evaln_complete]
  simp [FormalSystem.Provable, values]

theorem values_consistent : values.Consistent := by
  rintro ⟨c, b⟩ ⟨h, h'⟩
  rw [values_provable] at h h'
  have := Part.mem_unique h h'
  cases b <;> simp [values] at this

/-- The hypotheses of Rosser's theorem can be satisfied. -/
example : ∃ c, ¬ values.Provable (c, true) ∧ ¬ values.Provable (values.neg (c, true)) :=
  FormalSystem.exists_undecided_of_represents (h := fun c => (c, true)) values_consistent
    (Computable.id.pair (Computable.const true))
    fun _ => ⟨fun h => values_provable.mpr h, fun h => values_provable.mpr h⟩

/-- An inconsistent system represents all programs and has no undecided sentence, so consistency is
needed. -/
example : trivialSystem.Represents (fun _ => 0) ∧
    ¬ ∃ φ, ¬ trivialSystem.Provable φ ∧ ¬ trivialSystem.Provable (trivialSystem.neg φ) :=
  ⟨fun _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => ⟨0, rfl⟩⟩, fun ⟨_, h, _⟩ => h ⟨0, rfl⟩⟩

/-- A system without proofs represents nothing: the program `zero` returns 0. -/
example (h : Code → ℕ) : ¬ emptySystem.Represents h := fun hrep => by
  obtain ⟨n, hn⟩ := (hrep .zero).1 (Part.mem_some 0)
  simp [emptySystem] at hn

/-! ### Texts and learners -/

example : IsText (fun n => n % 2) {0, 1} := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨n, rfl⟩
    have := Nat.mod_lt n two_pos
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  · rintro _ (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- The empty language has no text. Therefore every learner identifies it. -/
example (t : ℕ → ℕ) : ¬ IsText t ∅ := (Set.range_nonempty t).ne_empty

example (M : List ℕ → ℕ) (W : ℕ → Set ℕ) : Identifies W M ∅ := fun t ht =>
  absurd ht (Set.range_nonempty t).ne_empty

/-- A learner that always guesses the same language identifies this language and no other nonempty
one. -/
example : Identifies (fun _ : Unit => ({0} : Set ℕ)) (fun _ => ()) {0} ∧
    ¬ Identifies (fun _ : Unit => ({0} : Set ℕ)) (fun _ => ()) {1} := by
  refine ⟨fun t _ => ⟨(), rfl, 0, fun _ _ => rfl⟩, fun h => ?_⟩
  obtain ⟨_, he, _⟩ := h (fun _ => 1) (Set.range_const)
  exact absurd (Set.singleton_eq_singleton_iff.mp he) (by simp)

/-- To settle on a language is not enough, the hypothesis itself has to stay the same. Here each
number describes `{0}`, and the learner guesses the number of examples. -/
example : ¬ Identifies (fun _ : ℕ => ({0} : Set ℕ)) List.length {0} := fun h => by
  obtain ⟨e, -, N, hN⟩ := h (fun _ => 0) Set.range_const
  have h₁ := hN N le_rfl
  have h₂ := hN (N + 1) (Nat.le_succ N)
  rw [length_firstData] at h₁ h₂
  omega

/-- Without hypotheses there are no learners, so `[Nonempty H]` is needed in `identifiable_iff`. -/
example (W : Empty → Set ℕ) : ¬ Identifiable W ∅ ∧
    (∅ : Set (Set ℕ)).Countable ∧ ∀ L ∈ (∅ : Set (Set ℕ)), ∃ T, IsTelltale ∅ L T :=
  ⟨fun ⟨M, _⟩ => (M []).elim, Set.countable_empty, by simp⟩

/-- A language needs a description to be identified. -/
example : ¬ Identifiable (fun _ : Unit => (∅ : Set ℕ)) {{0}} := by
  rintro ⟨M, h⟩
  obtain ⟨_, he, _⟩ := h {0} rfl (fun _ => 0) Set.range_const
  exact (Set.singleton_nonempty 0).ne_empty he.symm

/-- On its language, the learner `seenSoFar` is locked by a list of all members, and not by the
empty list. -/
example : IsLocking seenSoFar ({0, 1} : Set ℕ) [0, 1] ∧
    ¬ IsLocking seenSoFar ({0, 1} : Set ℕ) [] := by
  refine ⟨⟨by simp, fun τ hτ => ?_⟩, fun h => ?_⟩
  · induction τ using List.reverseRecOn with
    | nil => rfl
    | append_singleton τ x ih =>
      rw [← List.append_assoc, seenSoFar, List.foldl_append, ← seenSoFar,
        ih fun y hy => hτ y (by simp [hy])]
      rcases hτ x (by simp) with rfl | rfl <;> decide
  · exact absurd (h.2 [0] (by simp)) (by decide)

/-- `{0}` is a tell-tale of `{0, 1}` in a class without `{0}`, but not in a class with it. -/
example : IsTelltale {{0, 1}, {1}} ({0, 1} : Set ℕ) {0} ∧
    ¬ IsTelltale {{0, 1}, {0}} ({0, 1} : Set ℕ) {0} := by
  constructor
  · refine ⟨by simp, ?_⟩
    rintro L (rfl | rfl) hT h
    · exact h.ne rfl
    · simp at hT
  · intro h
    refine h.2 {0} (by simp) (by simp) ⟨by simp, fun h' => ?_⟩
    exact absurd (h' (.inr rfl)) (by simp)

/-- The class of finite languages is not superfinite, and neither is `{ℕ}`. Both are
identifiable. -/
example : ¬ Superfinite {L : Set ℕ | L.Finite} ∧ ¬ Superfinite {(Set.univ : Set ℕ)} := by
  refine ⟨fun ⟨_, L, hL, h⟩ => h hL, fun ⟨h, _⟩ => ?_⟩
  have h₀ : (({0} : Finset ℕ) : Set ℕ) = Set.univ := h {0} (by simp)
  exact Set.infinite_univ (h₀ ▸ Finset.finite_toSet _)

example : Identifiable (fun l : List ℕ => {x | x ∈ l}) {L : Set ℕ | L.Finite} :=
  let ⟨M, _, h⟩ := exists_computable_identifies_finite (α := ℕ); ⟨M, h⟩

/-- The set `K` has members and non-members, so the class `extensions selfHalting` has several
members. -/
example : selfHalting.Nonempty ∧ selfHaltingᶜ.Infinite := by
  refine ⟨selfHalting_nonempty, fun h => not_refutable_selfHalting ?_⟩
  have hmem : PrimrecRel fun (l : List ℕ) (x : ℕ) => ∃ y ∈ l, y = x :=
    PrimrecRel.exists_mem_list Primrec.eq
  exact (verifiable_of_computablePred (p := fun n : ℕ => ∃ y ∈ h.toFinset.toList, y = n)
    (hmem.comp (Primrec.const _) (Primrec.id (α := ℕ))).computablePred).of_iff fun n => by simp

/-- For a nonempty `A`, the class `extensions A` consists of the languages `A ∪ {x}` for all numbers
`x`. -/
example {A : Set ℕ} (hA : A.Nonempty) : extensions A = Set.range fun x => insert x A := by
  ext L
  constructor
  · rintro (rfl | ⟨x, -, rfl⟩)
    · exact ⟨hA.some, Set.insert_eq_of_mem hA.some_mem⟩
    · exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    by_cases hx : x ∈ A
    · exact .inl (Set.insert_eq_of_mem hx)
    · exact .inr ⟨x, hx, rfl⟩

/-- An informant that marks the multiples of 3. -/
example : IsInformant (fun n : ℕ => (n, decide (n % 3 = 0))) {n | n % 3 = 0} :=
  ⟨fun a => ⟨a, rfl⟩, fun n => by simp⟩

end ComputableInquiry
