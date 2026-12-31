/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ComputableInquiry.Verifiable
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Set.Finite.Basic

/-!
# Identification in the limit

A learner sees more and more examples from an unknown language and guesses, after each example, what
the language is. It identifies the language if, whatever the order of the examples, from some point
on it always makes the same guess, and this guess is right. A class of languages is identifiable if
one learner identifies all its members (Gold).

A language is a set of objects of a type `α`. A text for `L` is a sequence of objects with range
`L`, so the empty language has no text and is identified by every learner, for lack of a case. A
guess is a hypothesis `e : H`, and `W e` is the language that it describes. Learners are arbitrary
functions. Where computability matters, it is stated.

* `exists_isLocking`: the locking sequence lemma of Blum and Blum.
* `identifiable_iff`: over a countable `α`, a class is identifiable by some function iff it is
  countable and each member has a tell-tale set in the class (Angluin's condition).
* `not_identifiable_of_superfinite`: **Gold's theorem**: no class that contains all nonempty finite
  languages and an infinite one is identifiable from text.
* `exists_computable_identifies_finite`: a computable learner identifies all finite languages.
* `not_computable_identifies_extensions`: a class that some function identifies, but no computable
  function. That computable functions do not identify it is an example in the slides of Beros.
* `identifiable_from_informant`: with positive and negative examples, every countable class is
  identifiable, and by a computable learner if the class is uniformly decidable.

## References

* E. M. Gold, *Language identification in the limit*, Information and Control 10 (1967)
* L. Blum and M. Blum, *Toward a mathematical theory of inductive inference*, Information and
  Control 28 (1975)
* D. Angluin, *Inductive inference of formal languages from positive data*, Information and Control
  45 (1980)
* S. Jain, D. Osherson, J. S. Royer and A. Sharma, *Systems That Learn*, 2nd edition, MIT Press
  (1999)
* A. Beros, *Anomalous Vacillatory Learning*, slides (2012),
  <https://www.math.uchicago.edu/~drh/mcs/beros_slides.pdf>
-/

@[expose] public section

namespace ComputableInquiry

open Encodable
open Nat.Partrec (Code)
open Nat.Partrec.Code (eval evaln)

universe u v w

variable {α : Type u} {D : Type w} {H : Type v}

/-! ### Learners -/

/-- The first `n` members of a sequence. -/
def firstData (t : ℕ → D) (n : ℕ) : List D :=
  (List.range n).map t

/-- On the data `t`, the learner `M` settles on the hypothesis `e`. -/
def ConvergesTo (M : List D → H) (t : ℕ → D) (e : H) : Prop :=
  ∃ N, ∀ n ≥ N, M (firstData t n) = e

/-- A text for `L` lists the members of `L`, in any order and with repetitions. It need not be
computable. -/
def IsText (t : ℕ → α) (L : Set α) : Prop :=
  Set.range t = L

/-- The learner `M` identifies `L` from text if on each text for `L` it settles on a hypothesis that
describes `L`. -/
def Identifies (W : H → Set α) (M : List α → H) (L : Set α) : Prop :=
  ∀ t, IsText t L → ∃ e, W e = L ∧ ConvergesTo M t e

/-- A class of languages is identifiable from text if some function identifies all its members. -/
def Identifiable (W : H → Set α) (𝓛 : Set (Set α)) : Prop :=
  ∃ M : List α → H, ∀ L ∈ 𝓛, Identifies W M L

@[simp]
theorem length_firstData (t : ℕ → D) (n : ℕ) : (firstData t n).length = n := by
  simp [firstData]

@[simp]
theorem mem_firstData {t : ℕ → D} {n : ℕ} {x : D} : x ∈ firstData t n ↔ ∃ m < n, t m = x := by
  simp [firstData]

theorem firstData_succ (t : ℕ → D) (n : ℕ) : firstData t (n + 1) = firstData t n ++ [t n] := by
  simp [firstData, List.range_succ]

/-- A learner settles on at most one guess. -/
theorem ConvergesTo.unique {M : List D → H} {t : ℕ → D} {e e' : H} (h : ConvergesTo M t e)
    (h' : ConvergesTo M t e') : e = e' := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨N', hN'⟩ := h'
  rw [← hN _ (le_max_left N N'), hN' _ (le_max_right N N')]

/-- A part of an identifiable class is identifiable, by the same learner. -/
theorem Identifiable.mono {W : H → Set α} {𝓛 𝓛' : Set (Set α)} (h : Identifiable W 𝓛)
    (hsub : 𝓛' ⊆ 𝓛) : Identifiable W 𝓛' :=
  let ⟨M, hM⟩ := h; ⟨M, fun L hL => hM L (hsub hL)⟩

/-- The sequence that begins with the list `σ` and goes on with `t`. -/
def startWith (σ : List D) (t : ℕ → D) (n : ℕ) : D :=
  if h : n < σ.length then σ[n] else t (n - σ.length)

theorem firstData_startWith (σ : List D) (t : ℕ → D) (n : ℕ) :
    firstData (startWith σ t) (σ.length + n) = σ ++ firstData t n := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [firstData, List.getElem_map, List.getElem_range, startWith, List.getElem_append]

theorem range_startWith (σ : List D) (t : ℕ → D) :
    Set.range (startWith σ t) = {x | x ∈ σ} ∪ Set.range t := by
  ext x
  simp only [Set.mem_range, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, rfl⟩
    unfold startWith
    split
    · exact .inl (List.getElem_mem _)
    · exact .inr ⟨_, rfl⟩
  · rintro (h | ⟨n, rfl⟩)
    · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem h
      exact ⟨n, by simp [startWith, hn]⟩
    · exact ⟨σ.length + n, by simp [startWith]⟩

theorem isText_startWith {σ : List α} {t : ℕ → α} {L : Set α} (ht : IsText t L)
    (hσ : ∀ x ∈ σ, x ∈ L) : IsText (startWith σ t) L := by
  rw [IsText, range_startWith, ht]
  exact Set.union_eq_self_of_subset_left hσ

/-- A nonempty countable language has a text. -/
theorem exists_isText {L : Set α} (hL : L.Nonempty) (hcount : L.Countable) : ∃ t, IsText t L :=
  let ⟨t, ht⟩ := hcount.exists_eq_range hL; ⟨t, ht.symm⟩

/-! ### Locking sequences -/

/-- `σ` is a locking sequence for `M` on `L`: it consists of members of `L`, and no further members
of `L` change the guess of `M`. -/
def IsLocking (M : List α → H) (L : Set α) (σ : List α) : Prop :=
  (∀ x ∈ σ, x ∈ L) ∧ ∀ τ : List α, (∀ x ∈ τ, x ∈ L) → M (σ ++ τ) = M σ

/-- If no list is locking, there is a text on which the learner never settles. -/
theorem exists_text_not_converges {M : List α → H} {L : Set α} {t : ℕ → α} (ht : IsText t L)
    (h : ∀ σ, ¬ IsLocking M L σ) : ∃ s, IsText s L ∧ ∀ e, ¬ ConvergesTo M s e := by
  have hex : ∀ σ : List α, (∀ x ∈ σ, x ∈ L) →
      ∃ τ : List α, (∀ x ∈ τ, x ∈ L) ∧ M (σ ++ τ) ≠ M σ := by
    intro σ hσ
    by_contra! h'
    exact h σ ⟨hσ, h'⟩
  choose! ext hextL hext using hex
  -- Append the next member of `t`, and then a list that changes the guess.
  let st : ℕ → List α := Nat.rec [] fun n σ => (σ ++ [t n]) ++ ext (σ ++ [t n])
  have hst : ∀ n, st (n + 1) = (st n ++ [t n]) ++ ext (st n ++ [t n]) := fun _ => rfl
  have htL : ∀ n, t n ∈ L := fun n => ht ▸ Set.mem_range_self n
  have hstL : ∀ n, ∀ x ∈ st n, x ∈ L := by
    intro n
    induction n with
    | zero => exact fun x hx => absurd hx List.not_mem_nil
    | succ n ih =>
      have h₁ : ∀ x ∈ st n ++ [t n], x ∈ L := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact ih x hx
        · exact List.mem_singleton.mp hx ▸ htL n
      intro x hx
      rw [hst] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h₁ x hx
      · exact hextL _ h₁ x hx
  have hstL' : ∀ n, ∀ x ∈ st n ++ [t n], x ∈ L := by
    intro n x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hstL n x hx
    · exact List.mem_singleton.mp hx ▸ htL n
  have hprefix : ∀ {m n}, m ≤ n → st m <+: st n := by
    intro m n hmn
    induction hmn with
    | refl => exact List.prefix_rfl
    | @step n _ ih =>
      refine ih.trans ?_
      rw [Nat.succ_eq_add_one, hst, List.append_assoc]
      exact List.prefix_append _ _
  have hlen : ∀ n, n ≤ (st n).length := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      rw [hst]
      simp only [List.length_append, List.length_singleton]
      omega
  -- The limit of the lists.
  let s : ℕ → α := fun k => (st (k + 1))[k]'(hlen (k + 1))
  have hs : ∀ n k (hk : k < (st n).length), s k = (st n)[k] := by
    intro n k hk
    rcases le_total (k + 1) n with h' | h'
    · exact (hprefix h').getElem _
    · exact ((hprefix h').getElem hk).symm
  have hfirst : ∀ n σ, σ <+: st n → firstData s σ.length = σ := by
    intro n σ hσ
    refine List.ext_getElem (by simp) fun k h₁ h₂ => ?_
    simp only [firstData, List.getElem_map, List.getElem_range]
    rw [hs n k (lt_of_lt_of_le h₂ hσ.length_le), ← hσ.getElem h₂]
  refine ⟨s, Set.Subset.antisymm ?_ fun x hx => ?_, fun e ⟨N, hN⟩ => ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact hstL (k + 1) _ (List.getElem_mem _)
  · obtain ⟨n, rfl⟩ : x ∈ Set.range t := ht.symm ▸ hx
    have hmem : t n ∈ st (n + 1) := by rw [hst]; simp
    obtain ⟨k, hk, he⟩ := List.getElem_of_mem hmem
    exact ⟨k, (hs (n + 1) k hk).trans he⟩
  · have hp : st N ++ [t N] <+: st (N + 1) := by
      rw [hst]
      exact List.prefix_append _ _
    have h₁ := hN (st N ++ [t N]).length (by
      have := hlen N
      simp only [List.length_append, List.length_singleton]
      omega)
    have h₂ := hN (st (N + 1)).length ((Nat.le_succ N).trans (hlen (N + 1)))
    rw [hfirst (N + 1) _ hp] at h₁
    rw [hfirst (N + 1) _ List.prefix_rfl, hst] at h₂
    exact hext _ (hstL' N) (h₂.trans h₁.symm)

/-- After a locking sequence, the learner settles on its present guess. -/
theorem IsLocking.convergesTo {M : List α → H} {L : Set α} {σ : List α} (h : IsLocking M L σ)
    {t : ℕ → α} (ht : ∀ n, t n ∈ L) : ConvergesTo M (startWith σ t) (M σ) := by
  refine ⟨σ.length, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [firstData_startWith]
  refine h.2 _ fun x hx => ?_
  obtain ⟨m, -, rfl⟩ := mem_firstData.mp hx
  exact ht m

/-- **The locking sequence lemma** (Blum and Blum). If `M` identifies a nonempty countable language
`L`, then there is a locking sequence for `M` on `L`, and the guess at that point describes `L`. -/
theorem exists_isLocking {W : H → Set α} {M : List α → H} {L : Set α} (h : Identifies W M L)
    (hL : L.Nonempty) (hcount : L.Countable) : ∃ σ, IsLocking M L σ ∧ W (M σ) = L := by
  obtain ⟨t, ht⟩ := exists_isText hL hcount
  by_contra! h'
  by_cases hlock : ∃ σ, IsLocking M L σ
  · obtain ⟨σ, hσ⟩ := hlock
    obtain ⟨e, he, hconv⟩ := h _ (isText_startWith ht hσ.1)
    have := hconv.unique (hσ.convergesTo fun n => ht ▸ Set.mem_range_self n)
    exact h' σ hσ (this ▸ he)
  · obtain ⟨s, hs, hdiv⟩ := exists_text_not_converges (M := M) ht (not_exists.mp hlock)
    obtain ⟨e, -, he⟩ := h s hs
    exact hdiv e he

/-! ### Tell-tale sets -/

/-- `T` is a tell-tale of `L` in the class `𝓛`: a finite subset of `L` such that no member of `𝓛`
that contains `T` is a proper subset of `L`. -/
def IsTelltale (𝓛 : Set (Set α)) (L : Set α) (T : Finset α) : Prop :=
  ↑T ⊆ L ∧ ∀ L' ∈ 𝓛, ↑T ⊆ L' → ¬ L' ⊂ L

/-- Every member of an identifiable class has a tell-tale. -/
theorem Identifiable.exists_isTelltale [Countable α] {W : H → Set α} {𝓛 : Set (Set α)}
    (h : Identifiable W 𝓛) {L : Set α} (hL : L ∈ 𝓛) : ∃ T, IsTelltale 𝓛 L T := by
  classical
  obtain ⟨M, hM⟩ := h
  rcases L.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨∅, by simp, fun L' _ _ h => h.2 (Set.empty_subset _)⟩
  obtain ⟨σ, hσ, hW⟩ := exists_isLocking (hM L hL) ⟨a, ha⟩ L.to_countable
  refine ⟨insert a σ.toFinset, ?_, fun L' hL' hT hlt => ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · exact hσ.1 x (List.mem_toFinset.mp hx)
  -- On a text for `L'` that begins with `σ`, the learner stays with its guess for `L`.
  obtain ⟨t, ht⟩ := exists_isText (L := L') ⟨a, hT (by simp)⟩ L'.to_countable
  obtain ⟨e, he, hconv⟩ := hM L' hL' _ (isText_startWith ht fun x hx =>
    hT (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hx))))
  have := hconv.unique (hσ.convergesTo fun n => hlt.subset (ht ▸ Set.mem_range_self n))
  rw [this, hW] at he
  exact hlt.ne he.symm

/-- An identifiable class over a countable type is countable. -/
theorem Identifiable.countable [Countable α] {W : H → Set α} {𝓛 : Set (Set α)}
    (h : Identifiable W 𝓛) : 𝓛.Countable := by
  obtain ⟨M, hM⟩ := h
  refine ((Set.countable_range fun σ => W (M σ)).union (Set.countable_singleton ∅)).mono ?_
  intro L hL
  rcases L.eq_empty_or_nonempty with rfl | hne
  · exact .inr rfl
  · obtain ⟨σ, -, hW⟩ := exists_isLocking (hM L hL) hne L.to_countable
    exact .inl ⟨σ, hW⟩

/-- A countable class whose members have tell-tales is identifiable. The learner guesses the first
language of an enumeration that contains the examples seen, and whose tell-tale has been seen. -/
theorem identifiable_of_isTelltale [Nonempty H] {W : H → Set α} {𝓛 : Set (Set α)}
    (hcount : 𝓛.Countable) (hW : 𝓛 ⊆ Set.range W) (hT : ∀ L ∈ 𝓛, ∃ T, IsTelltale 𝓛 L T) :
    Identifiable W 𝓛 := by
  classical
  rcases 𝓛.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => Classical.arbitrary H, by simp⟩
  obtain ⟨lang, hlang⟩ := hcount.exists_eq_range hne
  have hmem : ∀ i, lang i ∈ 𝓛 := fun i => hlang ▸ Set.mem_range_self i
  choose name hname using fun i => hW (hmem i)
  choose T hT' using fun i => hT _ (hmem i)
  let ok : List α → ℕ → Prop := fun σ i => ↑(T i) ⊆ {x | x ∈ σ} ∧ {x | x ∈ σ} ⊆ lang i
  let M : List α → H := fun σ => name (if h : ∃ i, ok σ i then Nat.find h else 0)
  refine ⟨M, fun L hL t ht => ?_⟩
  have hexL : ∃ k, lang k = L := by rwa [hlang] at hL
  let k := Nat.find hexL
  have hk : lang k = L := Nat.find_spec hexL
  refine ⟨name k, (hname k).trans hk, ?_⟩
  have hdata : ∀ n, {x | x ∈ firstData t n} ⊆ L := by
    rintro n x hx
    obtain ⟨m, -, rfl⟩ := mem_firstData.mp hx
    exact ht ▸ Set.mem_range_self m
  have hmono : ∀ {m n}, m ≤ n → {x | x ∈ firstData t m} ⊆ {x | x ∈ firstData t n} := by
    intro m n hmn x hx
    obtain ⟨i, hi, rfl⟩ := mem_firstData.mp hx
    exact mem_firstData.mpr ⟨i, by omega, rfl⟩
  -- The language `lang k` is accepted from some point on.
  have haccept : ∃ N, ∀ n ≥ N, ok (firstData t n) k := by
    have hfin : ∀ S : Finset α, ↑S ⊆ L → ∃ N, ↑S ⊆ {x | x ∈ firstData t N} := by
      intro S hS
      induction S using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | insert a S _ ih =>
        obtain ⟨N, hN⟩ := ih fun x hx => hS (by simp [Finset.mem_coe.mp hx])
        obtain ⟨m, rfl⟩ : a ∈ Set.range t := ht.symm ▸ hS (by simp)
        refine ⟨max N (m + 1), fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact mem_firstData.mpr ⟨m, by omega, rfl⟩
        · exact hmono (le_max_left _ _) (hN hx)
    obtain ⟨N, hN⟩ := hfin (T k) (hk ▸ (hT' k).1)
    exact ⟨N, fun n hn => ⟨hN.trans (hmono hn), hk ▸ hdata n⟩⟩
  -- An earlier language is rejected from some point on.
  have hreject : ∀ i < k, ∃ N, ∀ n ≥ N, ¬ ok (firstData t n) i := by
    intro i hi
    have hne' : lang i ≠ L := Nat.find_min hexL hi
    by_cases hsub : L ⊆ lang i
    · have hT'' : ¬ (T i : Set α) ⊆ L := fun h =>
        (hT' i).2 L hL h (Set.ssubset_iff_subset_ne.mpr ⟨hsub, hne'.symm⟩)
      exact ⟨0, fun n _ h => hT'' (h.1.trans (hdata n))⟩
    · obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp hsub
      obtain ⟨m, rfl⟩ : x ∈ Set.range t := ht.symm ▸ hx
      exact ⟨m + 1, fun n hn h => hx' (h.2 (mem_firstData.mpr ⟨m, by omega, rfl⟩))⟩
  obtain ⟨N, hN⟩ := haccept
  have hall : ∀ j ≤ k, ∃ N', ∀ n ≥ N', ∀ i < j, ¬ ok (firstData t n) i := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨0, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨N₁, h₁⟩ := ih (by omega)
      obtain ⟨N₂, h₂⟩ := hreject j (by omega)
      refine ⟨max N₁ N₂, fun n hn i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact h₁ n (le_of_max_le_left hn) i hi
      · exact h₂ n (le_of_max_le_right hn)
  obtain ⟨N', hN'⟩ := hall k le_rfl
  refine ⟨max N N', fun n hn => ?_⟩
  have hex : ∃ i, ok (firstData t n) i := ⟨k, hN n (le_of_max_le_left hn)⟩
  have hfind : Nat.find hex = k := by
    rw [Nat.find_eq_iff]
    exact ⟨hN n (le_of_max_le_left hn), hN' n (le_of_max_le_right hn)⟩
  simp only [M, hex, dite_true, hfind]

/-- **Angluin's condition for arbitrary learners**: over a countable type, a class of languages that
have descriptions is identifiable from text by some function iff it is countable and each member has
a tell-tale in the class. This is Condition 2 of Angluin. Her theorem on computable learners asks in
addition that the tell-tales can be enumerated effectively. -/
theorem identifiable_iff [Countable α] [Nonempty H] {W : H → Set α} {𝓛 : Set (Set α)}
    (hW : 𝓛 ⊆ Set.range W) :
    Identifiable W 𝓛 ↔ 𝓛.Countable ∧ ∀ L ∈ 𝓛, ∃ T, IsTelltale 𝓛 L T :=
  ⟨fun h => ⟨h.countable, fun _ hL => h.exists_isTelltale hL⟩,
    fun ⟨h, h'⟩ => identifiable_of_isTelltale h hW h'⟩

/-! ### Gold's theorem -/

/-- A class is superfinite if it contains all nonempty finite languages and at least one infinite
language. Usually the empty language is required too. It is left out here, so more classes count as
superfinite. -/
def Superfinite (𝓛 : Set (Set α)) : Prop :=
  (∀ F : Finset α, F.Nonempty → ↑F ∈ 𝓛) ∧ ∃ L ∈ 𝓛, L.Infinite

/-- **Gold's theorem**: no superfinite class of languages is identifiable from text, whatever the
learner and the way in which it describes languages. -/
theorem not_identifiable_of_superfinite [Countable α] {W : H → Set α} {𝓛 : Set (Set α)}
    (h : Superfinite 𝓛) : ¬ Identifiable W 𝓛 := by
  classical
  intro hid
  obtain ⟨hfin, L, hL, hinf⟩ := h
  obtain ⟨T, hTL, hT⟩ := hid.exists_isTelltale hL
  obtain ⟨a, ha⟩ := hinf.nonempty
  -- A finite subset of `L` that contains the tell-tale is in the class.
  refine hT _ (hfin (insert a T) (Finset.insert_nonempty a T)) (by simp) ?_
  refine Set.ssubset_iff_subset_ne.mpr ⟨?_, fun he => hinf (he ▸ (insert a T).finite_toSet)⟩
  rw [Finset.coe_insert]
  exact Set.insert_subset ha hTL

/-- The learner that guesses the list of the examples seen so far, without repetitions. -/
def seenSoFar [DecidableEq α] (σ : List α) : List α :=
  σ.foldl (fun l x => if x ∈ l then l else l ++ [x]) []

/-- `seenSoFar σ` has the same members as `σ`. -/
theorem mem_seenSoFar [DecidableEq α] {σ : List α} {x : α} : x ∈ seenSoFar σ ↔ x ∈ σ := by
  have key : ∀ (σ l : List α), x ∈ σ.foldl (fun l x => if x ∈ l then l else l ++ [x]) l ↔
      x ∈ l ∨ x ∈ σ := by
    intro σ
    induction σ with
    | nil => simp
    | cons y σ ih =>
      intro l
      rw [List.foldl_cons, ih]
      split
      · rename_i hy
        rw [List.mem_cons]
        exact ⟨fun h => h.imp_right .inr, fun h => h.elim .inl fun h => h.elim
          (fun h => .inl (h ▸ hy)) .inr⟩
      · simp [or_assoc]
  simpa [seenSoFar] using key σ []

/-- The learner `seenSoFar` identifies every finite language. -/
theorem identifies_seenSoFar [DecidableEq α] {L : Set α} (hL : L.Finite) :
    Identifies (fun l : List α => {x | x ∈ l}) seenSoFar L := by
  intro t ht
  have hall : ∃ N, ∀ x ∈ L, ∃ m < N, t m = x := by
    choose! f hf using fun x (hx : x ∈ L) => (ht.symm ▸ hx : x ∈ Set.range t)
    refine ⟨hL.toFinset.sup f + 1, fun x hx => ⟨f x, Nat.lt_succ_of_le ?_, hf x hx⟩⟩
    exact Finset.le_sup (f := f) (hL.mem_toFinset.mpr hx)
  obtain ⟨N, hN⟩ := hall
  refine ⟨seenSoFar (firstData t N), ?_, N, fun n hn => ?_⟩
  · ext x
    rw [Set.mem_ofPred_eq, mem_seenSoFar, mem_firstData]
    exact ⟨fun ⟨m, _, hm⟩ => ht ▸ ⟨m, hm⟩, hN x⟩
  · induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [firstData_succ]
      have hmem : t n ∈ seenSoFar (firstData t n) := by
        obtain ⟨m, hm, he⟩ := hN (t n) (ht ▸ Set.mem_range_self n)
        exact mem_seenSoFar.mpr (mem_firstData.mpr ⟨m, by omega, he⟩)
      rw [← ih]
      unfold seenSoFar at hmem ⊢
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ite_eq_left hmem]

/-- The learner `seenSoFar` is computable. -/
theorem computable_seenSoFar [Primcodable α] [DecidableEq α] :
    Computable (seenSoFar : List α → List α) := by
  have hmem : PrimrecRel fun (l : List α) (x : α) => ∃ y ∈ l, y = x :=
    PrimrecRel.exists_mem_list Primrec.eq
  have hstep : Primrec₂ fun (_ : List α) (y : List α × α) =>
      if ∃ z ∈ y.1, z = y.2 then y.1 else y.1 ++ [y.2] :=
    Primrec.ite (hmem.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.comp Primrec.snd)
      (Primrec.list_concat.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  refine ((Primrec.list_foldl Primrec.id (Primrec.const []) hstep).of_eq fun σ => ?_).to_comp
  simp [seenSoFar]

/-- **The finite languages are identifiable from text**, and by a computable learner. -/
theorem exists_computable_identifies_finite [Primcodable α] :
    ∃ M : List α → List α, Computable M ∧
      ∀ L : Set α, L.Finite → Identifies (fun l : List α => {x | x ∈ l}) M L := by
  classical
  exact ⟨seenSoFar, computable_seenSoFar, fun _ => identifies_seenSoFar⟩

/-! ### Computable learners and arbitrary learners -/

/-- The language of a program: the numbers on which it halts. -/
def domain (c : Code) : Set ℕ :=
  {n | (eval c n).Dom}

/-- The class of `A` and all languages that have one more member than `A`. If `A` is not empty,
these are the languages `A ∪ {x}` for all numbers `x`. -/
def extensions (A : Set ℕ) : Set (Set ℕ) :=
  {L | L = A ∨ ∃ x ∉ A, L = insert x A}

/-- If `A` is verifiable, some function identifies the class `extensions A`, with programs as
hypotheses. -/
theorem identifiable_extensions {A : Set ℕ} (hA : Verifiable (· ∈ A)) :
    Identifiable domain (extensions A) := by
  have hsub : ∀ L ∈ extensions A, A ⊆ L := by
    rintro L (rfl | ⟨x, -, rfl⟩)
    · exact subset_rfl
    · exact Set.subset_insert _ _
  refine identifiable_of_isTelltale ?_ ?_ ?_
  · refine ((Set.countable_singleton A).union (Set.countable_range fun x => insert x A)).mono ?_
    rintro L (rfl | ⟨x, -, rfl⟩)
    · exact .inl rfl
    · exact .inr ⟨x, rfl⟩
  · rintro L hL
    have hv : Verifiable (· ∈ L) := by
      rcases hL with rfl | ⟨x, -, rfl⟩
      · exact hA
      · refine Verifiable.or (verifiable_of_computablePred ?_) hA
        exact (Primrec.eq.comp Primrec.id (Primrec.const x)).computablePred
    obtain ⟨c, hc⟩ := hv.exists_code
    exact ⟨c, Set.ext fun n => (hc n).symm⟩
  · rintro L (rfl | ⟨x, hx, rfl⟩)
    · exact ⟨∅, by simp, fun L' hL' _ h => h.2 (hsub L' hL')⟩
    · refine ⟨{x}, by simp, fun L' hL' hT h => h.2 (Set.insert_subset (hT (by simp)) (hsub L' hL'))⟩

/-- If a computable learner identifies `extensions A`, where `A` is a nonempty verifiable set, then
`A` is refutable: `x` is not in `A` iff some examples from `A` together with `x` make the learner
leave its guess for `A`. The hypotheses can be anything that can be coded. -/
theorem refutable_of_computable_identifies [Primcodable H] {W : H → Set ℕ} {A : Set ℕ}
    (hA : Verifiable (· ∈ A)) (hne : A.Nonempty) {M : List ℕ → H} (hM : Computable M)
    (h : ∀ L ∈ extensions A, Identifies W M L) : Refutable (· ∈ A) := by
  classical
  obtain ⟨σ, hσ, hW⟩ := exists_isLocking (h A (.inl rfl)) hne A.to_countable
  have key : ∀ x, (∃ τ : List ℕ, (∀ y ∈ τ, y ∈ A ∨ y = x) ∧ M (σ ++ x :: τ) ≠ M σ) ↔ x ∉ A := by
    intro x
    constructor
    · rintro ⟨τ, hτ, hne'⟩ hx
      refine hne' (hσ.2 _ fun y hy => ?_)
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact (hτ y hy).elim id fun he => he ▸ hx
    · intro hx
      by_contra! h'
      obtain ⟨t, ht⟩ := exists_isText hne A.to_countable
      have htext : IsText (startWith (σ ++ [x]) t) (insert x A) := by
        rw [IsText, range_startWith, ht]
        ext y
        simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append, List.mem_singleton,
          Set.mem_insert_iff]
        exact ⟨fun h => h.elim (fun h => h.elim (fun h => .inr (hσ.1 y h)) .inl) .inr,
          fun h => h.elim (fun h => .inl (.inr h)) .inr⟩
      obtain ⟨e, he, N, hN⟩ := h _ (.inr ⟨x, hx, rfl⟩) _ htext
      have h₁ := hN ((σ ++ [x]).length + N) (Nat.le_add_left _ _)
      rw [firstData_startWith, List.append_assoc, List.singleton_append,
        h' (firstData t N) fun y hy => ?_] at h₁
      · rw [← h₁, hW] at he
        exact hx (he ▸ Set.mem_insert x A)
      · obtain ⟨m, -, rfl⟩ := mem_firstData.mp hy
        exact .inl (ht ▸ Set.mem_range_self m)
  refine Verifiable.of_iff (Verifiable.exists (β := List ℕ) (p := fun z : ℕ × List ℕ =>
    (∀ y ∈ z.2, y ∈ A ∨ y = z.1) ∧ M (σ ++ z.1 :: z.2) ≠ M σ) (Verifiable.and ?_ ?_)) key
  · refine Verifiable.forall_mem (p := fun z : ℕ × ℕ => z.2 ∈ A ∨ z.2 = z.1) (.or ?_ ?_)
    · exact hA.comp Computable.snd
    · exact verifiable_of_computablePred (Primrec.eq.comp Primrec.snd Primrec.fst).computablePred
  · refine verifiable_of_computablePred (Computable.computablePred ?_)
    have h₁ : Computable fun z : ℕ × List ℕ => M (σ ++ z.1 :: z.2) :=
      hM.comp (Primrec.list_append.comp (Primrec.const σ)
        (Primrec.list_cons.comp Primrec.fst Primrec.snd)).to_comp
    refine (Primrec.not.to_comp.comp (Primrec.eq.decide.to_comp.comp h₁
      (Computable.const (M σ)))).of_eq fun z => ?_
    simp

/-- Some program halts on its own number. -/
theorem selfHalting_nonempty : selfHalting.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  refine not_computablePred_selfHalting ?_
  rw [h]
  exact ((Computable.const false).computablePred (p := fun _ : ℕ => False)).of_eq fun _ => Iff.rfl

/-- **Computable learners are weaker than arbitrary ones.** Some function identifies the halting set
`K` and all its extensions by one number, but no computable function does. -/
theorem not_computable_identifies_extensions :
    Identifiable domain (extensions selfHalting) ∧
      ¬ ∃ M : List ℕ → Code, Computable M ∧
        ∀ L ∈ extensions selfHalting, Identifies domain M L :=
  ⟨identifiable_extensions verifiable_selfHalting, fun ⟨_, hM, h⟩ =>
    not_refutable_selfHalting (refutable_of_computable_identifies verifiable_selfHalting
      selfHalting_nonempty hM h)⟩

/-! ### Positive and negative examples -/

/-- An informant for `L` lists all objects, each marked whether it belongs to `L`. -/
def IsInformant (t : ℕ → α × Bool) (L : Set α) : Prop :=
  (∀ a, ∃ n, (t n).1 = a) ∧ ∀ n, (t n).2 = true ↔ (t n).1 ∈ L

/-- The learner `M` identifies `L` from informant if on each informant for `L` it settles on a
hypothesis that describes `L`. -/
def IdentifiesFromInformant (W : H → Set α) (M : List (α × Bool) → H) (L : Set α) : Prop :=
  ∀ t, IsInformant t L → ∃ e, W e = L ∧ ConvergesTo M t e

/-- Identification by enumeration: guess the first language of the list `lang` that agrees with all
examples. If there are `n` examples, only the first `n` languages are tried, and if none of them
agrees, the guess is `n`. -/
def firstConsistent (lang : ℕ → α → Bool) (σ : List (α × Bool)) : ℕ :=
  leastBelow (fun i => decide (∀ x ∈ σ, (lang i x.1 == x.2) = true)) σ.length

/-- Identification by enumeration works for every enumerated class. -/
theorem identifiesFromInformant_firstConsistent (lang : ℕ → α → Bool) (k : ℕ) :
    IdentifiesFromInformant (fun i => {a | lang i a = true}) (firstConsistent lang)
      {a | lang k a = true} := by
  classical
  intro t ⟨hall, ht⟩
  have hex : ∃ i, {a | lang i a = true} = {a | lang k a = true} := ⟨k, rfl⟩
  let m := Nat.find hex
  have hm : ∀ a, lang m a = lang k a := fun a =>
    Bool.eq_iff_iff.mpr (Set.ext_iff.mp (Nat.find_spec hex) a)
  have hmark : ∀ n, (t n).2 = lang k (t n).1 := fun n => Bool.eq_iff_iff.mpr (ht n)
  refine ⟨m, Nat.find_spec hex, ?_⟩
  -- Each earlier language disagrees with some example.
  have hreject : ∀ j ≤ m, ∃ N, ∀ i < j, ∃ n < N, lang i (t n).1 ≠ (t n).2 := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨0, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨N, hN⟩ := ih (by omega)
      have hne : ∃ a, lang j a ≠ lang k a := by
        by_contra! h
        exact Nat.find_min hex (m := j) (by omega) (Set.ext fun a => by simp [h a])
      obtain ⟨a, ha⟩ := hne
      obtain ⟨n, rfl⟩ := hall a
      refine ⟨max N (n + 1), fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · obtain ⟨n', hn', h'⟩ := hN i hi
        exact ⟨n', by omega, h'⟩
      · exact ⟨n, by omega, by rwa [hmark]⟩
  obtain ⟨N, hN⟩ := hreject m le_rfl
  refine ⟨max N (m + 1), fun n hn => ?_⟩
  refine leastBelow_eq (by rw [length_firstData]; omega) (decide_eq_true fun x hx => ?_)
    fun i hi => decide_eq_false fun h => ?_
  · obtain ⟨n', -, rfl⟩ := mem_firstData.mp hx
    rw [hm, hmark]
    exact beq_self_eq_true _
  · obtain ⟨n', hn', hne⟩ := hN i hi
    exact hne (eq_of_beq (h _ (mem_firstData.mpr ⟨n', by omega, rfl⟩)))

/-- With positive and negative examples, some function identifies any given countable class of
languages that have descriptions. -/
theorem identifiable_from_informant [Nonempty H] {W : H → Set α} {𝓛 : Set (Set α)}
    (hcount : 𝓛.Countable) (hW : 𝓛 ⊆ Set.range W) :
    ∃ M : List (α × Bool) → H, ∀ L ∈ 𝓛, IdentifiesFromInformant W M L := by
  classical
  rcases 𝓛.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => Classical.arbitrary H, by simp⟩
  obtain ⟨lang, rfl⟩ := hcount.exists_eq_range hne
  choose name hname using fun i => hW (Set.mem_range_self i)
  refine ⟨fun σ => name (firstConsistent (fun i a => decide (a ∈ lang i)) σ), ?_⟩
  rintro _ ⟨k, rfl⟩ t ht
  have hset : ∀ i, {a | decide (a ∈ lang i) = true} = lang i := fun i => by simp
  obtain ⟨m, hm, N, hN⟩ := identifiesFromInformant_firstConsistent
    (fun i a => decide (a ∈ lang i)) k t (by rwa [hset])
  refine ⟨name m, (hname m).trans ?_, N, fun n hn => congrArg name (hN n hn)⟩
  rw [← hset m, ← hset k]
  exact hm

/-- **Gold's theorem on informants**: a uniformly decidable sequence of languages is identified from
informant by a computable learner. -/
theorem exists_computable_identifiesFromInformant [Primcodable α] {lang : ℕ → α → Bool}
    (hlang : Computable₂ lang) : ∃ M : List (α × Bool) → ℕ, Computable M ∧
      ∀ k, IdentifiesFromInformant (fun i => {a | lang i a = true}) M {a | lang k a = true} := by
  refine ⟨firstConsistent lang, ?_, identifiesFromInformant_firstConsistent lang⟩
  have hbeq : Computable₂ fun (i : ℕ) (x : α × Bool) => lang i x.1 == x.2 :=
    Primrec.beq.to_comp.comp (hlang.comp Computable.fst (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)
  have htest : Computable₂ fun (σ : List (α × Bool)) (i : ℕ) =>
      decide (∀ x ∈ σ, (lang i x.1 == x.2) = true) :=
    Computable₂.comp (f := fun (i : ℕ) (σ : List (α × Bool)) =>
        decide (∀ x ∈ σ, (lang i x.1 == x.2) = true))
      (computable_forall_mem hbeq) (g := fun z : List (α × Bool) × ℕ => z.2) (h := fun z => z.1)
      Computable.snd Computable.fst
  exact (computable₂_leastBelow htest).comp Computable.id Computable.list_length

end ComputableInquiry
