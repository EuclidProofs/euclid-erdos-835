/-!
# Core Definitions for Erdős Problem #835

Pure Lean 4 core formalization (zero external dependencies) of:
- `Subset n` and `KSubset n k` (subsets and `k`-subsets of `Fin n`)
- Complete duplicate-free enumeration `kSubsets n k` with decidable quantifiers
- `Nat.choose`, `Nat.factorial`, `Nat.Prime`
- `IsErdos835Coloring`, `Erdos835Exists`
- `IsSteiner`, `IsLargeSetColoring`, `IsLargeSet`
- `IsJohnsonAdjacent`, `IsJohnsonProperColoring`
-/

namespace Nat

/-- Binomial coefficient `C(n, k)` defined by Pascal's recurrence. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

@[simp] theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

@[simp] theorem choose_zero_succ (k : Nat) : choose 0 (k + 1) = 0 := rfl

@[simp] theorem choose_succ_succ (n k : Nat) :
    choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

@[simp] theorem choose_one_right (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [choose, ih, Nat.add_comm]

theorem choose_eq_zero_of_lt : ∀ {n k : Nat}, n < k → choose n k = 0
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    have h1 : n < k := Nat.lt_of_succ_lt_succ h
    have h2 : n < k + 1 := Nat.lt_trans h1 (Nat.lt_succ_self k)
    simp [choose_eq_zero_of_lt h1, choose_eq_zero_of_lt h2]

@[simp] theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [choose_succ_succ, ih, choose_eq_zero_of_lt (Nat.lt_succ_self n)]

/-- Factorial `n!`. -/
def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

@[simp] theorem factorial_zero : factorial 0 = 1 := rfl

@[simp] theorem factorial_succ (n : Nat) : factorial (n + 1) = (n + 1) * factorial n := rfl

theorem factorial_pos (n : Nat) : 0 < factorial n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

/-- Standard primality predicate on natural numbers. -/
def Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

end Nat

namespace Erdos835

/-- A subset of `Fin n`, represented inductively as a length-indexed vector of booleans.
Bit `0` is the head element, bit `i + 1` is bit `i` of the tail. -/
inductive Subset : Nat → Type where
  | nil : Subset 0
  | cons : Bool → Subset n → Subset (n + 1)
  deriving DecidableEq, Repr

namespace Subset

/-- Head membership bit (element `0 : Fin (n + 1)`). -/
def head : {n : Nat} → Subset (n + 1) → Bool
  | _, .cons b _ => b

/-- Tail subset (elements `1, ..., n` shifted down to `Fin n`). -/
def tail : {n : Nat} → Subset (n + 1) → Subset n
  | _, .cons _ s => s

@[simp] theorem head_cons {n : Nat} (b : Bool) (s : Subset n) :
    (Subset.cons b s).head = b := rfl

@[simp] theorem tail_cons {n : Nat} (b : Bool) (s : Subset n) :
    (Subset.cons b s).tail = s := rfl

@[simp] theorem cons_head_tail {n : Nat} (s : Subset (n + 1)) :
    Subset.cons s.head s.tail = s := by
  cases s; rfl

theorem nil_unique (s : Subset 0) : s = .nil := by
  cases s; rfl

/-- The empty subset of `Fin n`. -/
def empty : (n : Nat) → Subset n
  | 0 => .nil
  | n + 1 => .cons false (empty n)

/-- The full subset of `Fin n`. -/
def full : (n : Nat) → Subset n
  | 0 => .nil
  | n + 1 => .cons true (full n)

/-- Membership of `i : Fin n` in `s : Subset n`. -/
def mem : {n : Nat} → Fin n → Subset n → Bool
  | _ + 1, ⟨0, _⟩, .cons b _ => b
  | _ + 1, ⟨i + 1, h⟩, .cons _ s => mem ⟨i, Nat.lt_of_succ_lt_succ h⟩ s

/-- Cardinality (popcount) of a subset. -/
def card : {n : Nat} → Subset n → Nat
  | 0, .nil => 0
  | _ + 1, .cons true s => card s + 1
  | _ + 1, .cons false s => card s

@[simp] theorem card_nil : card .nil = 0 := rfl
@[simp] theorem card_cons_true {n : Nat} (s : Subset n) :
    card (.cons true s) = card s + 1 := rfl
@[simp] theorem card_cons_false {n : Nat} (s : Subset n) :
    card (.cons false s) = card s := rfl

@[simp] theorem card_empty (n : Nat) : (empty n).card = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

@[simp] theorem card_full (n : Nat) : (full n).card = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [full, ih]

theorem card_le : {n : Nat} → (s : Subset n) → s.card ≤ n
  | 0, .nil => Nat.le_refl 0
  | _ + 1, .cons true s => Nat.succ_le_succ (card_le s)
  | _ + 1, .cons false s => Nat.le_succ_of_le (card_le s)

theorem eq_empty_of_card_zero : {n : Nat} → (s : Subset n) → s.card = 0 → s = empty n
  | 0, .nil, _ => rfl
  | _ + 1, .cons true s, h => by simp at h
  | _ + 1, .cons false s, h => by
    simp only [card_cons_false] at h
    rw [empty, eq_empty_of_card_zero s h]

/-- Boolean subset test: `a.sub b = true` iff `a ⊆ b`. -/
def sub : {n : Nat} → Subset n → Subset n → Bool
  | 0, .nil, .nil => true
  | _ + 1, .cons a s, .cons b t => (!a || b) && sub s t

/-- Complement of a subset in `Fin n`. -/
def compl : {n : Nat} → Subset n → Subset n
  | 0, .nil => .nil
  | _ + 1, .cons b s => .cons (!b) (compl s)

/-- Intersection of two subsets. -/
def inter : {n : Nat} → Subset n → Subset n → Subset n
  | 0, .nil, .nil => .nil
  | _ + 1, .cons a s, .cons b t => .cons (a && b) (inter s t)

/-- Union of two subsets. -/
def union : {n : Nat} → Subset n → Subset n → Subset n
  | 0, .nil, .nil => .nil
  | _ + 1, .cons a s, .cons b t => .cons (a || b) (union s t)

/-- Encode a subset as a natural number bitmask (`bit i = mem i s`). -/
def toNat : {n : Nat} → Subset n → Nat
  | 0, .nil => 0
  | _ + 1, .cons b s => 2 * toNat s + (if b then 1 else 0)

/-- Decode a natural number bitmask into a subset of `Fin n`. -/
def ofNat : (n : Nat) → Nat → Subset n
  | 0, _ => .nil
  | n + 1, m => .cons (m % 2 == 1) (ofNat n (m / 2))

theorem ext : {n : Nat} → {a b : Subset n} → (∀ i : Fin n, a.mem i = b.mem i) → a = b
  | 0, .nil, .nil, _ => rfl
  | n + 1, .cons x s, .cons y t, h => by
    have h0 : x = y := h ⟨0, Nat.succ_pos n⟩
    have htail : s = t := ext (fun i => h ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
    rw [h0, htail]

@[simp] theorem sub_nil : sub .nil .nil = true := rfl

@[simp] theorem sub_cons {n : Nat} (a b : Bool) (s t : Subset n) :
    sub (.cons a s) (.cons b t) = ((!a || b) && sub s t) := rfl

@[simp] theorem sub_refl : {n : Nat} → (s : Subset n) → s.sub s = true
  | 0, .nil => rfl
  | _ + 1, .cons true s => by simp [sub_refl s]
  | _ + 1, .cons false s => by simp [sub_refl s]

theorem sub_trans : {n : Nat} → {a b c : Subset n} →
    a.sub b = true → b.sub c = true → a.sub c = true
  | 0, .nil, .nil, .nil, _, _ => rfl
  | _ + 1, .cons x s, .cons y t, .cons z u, h1, h2 => by
    simp only [sub_cons, Bool.and_eq_true] at h1 h2 ⊢
    constructor
    · cases x <;> cases y <;> cases z <;> simp_all
    · exact sub_trans h1.2 h2.2

theorem sub_antisymm : {n : Nat} → {a b : Subset n} →
    a.sub b = true → b.sub a = true → a = b
  | 0, .nil, .nil, _, _ => rfl
  | _ + 1, .cons x s, .cons y t, h1, h2 => by
    simp only [sub_cons, Bool.and_eq_true] at h1 h2
    have hxy : x = y := by cases x <;> cases y <;> simp_all
    rw [hxy, sub_antisymm h1.2 h2.2]

theorem sub_iff_mem : {n : Nat} → {a b : Subset n} →
    a.sub b = true ↔ ∀ i : Fin n, a.mem i = true → b.mem i = true
  | 0, .nil, .nil => by
    constructor
    · intro _ i; exact absurd i.2 (Nat.not_lt_zero _)
    · intro _; rfl
  | n + 1, .cons x s, .cons y t => by
    constructor
    · intro h i hi
      simp only [sub_cons, Bool.and_eq_true] at h
      cases i with
      | mk idx hidx =>
        cases idx with
        | zero =>
          change x = true at hi
          change y = true
          cases x <;> cases y <;> simp_all
        | succ j =>
          exact (sub_iff_mem.mp h.2) ⟨j, Nat.lt_of_succ_lt_succ hidx⟩ hi
    · intro h
      simp only [sub_cons, Bool.and_eq_true]
      constructor
      · have h0 : x = true → y = true := h ⟨0, Nat.succ_pos n⟩
        cases x <;> cases y <;> simp_all
      · exact sub_iff_mem.mpr (fun i hi => h ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ hi)

theorem sub_card_le : ∀ {n : Nat} {a b : Subset n},
    a.sub b = true → a.card ≤ b.card
  | 0, .nil, .nil, _ => Nat.le_refl 0
  | _ + 1, .cons true s, .cons true t, h => by
    simp only [sub_cons, Bool.not_true, Bool.false_or, Bool.true_and] at h
    exact Nat.succ_le_succ (sub_card_le h)
  | _ + 1, .cons true _, .cons false _, h => by
    simp at h
  | _ + 1, .cons false s, .cons true t, h => by
    simp only [sub_cons, Bool.not_false, Bool.true_or, Bool.true_and] at h
    exact Nat.le_succ_of_le (sub_card_le h)
  | _ + 1, .cons false s, .cons false t, h => by
    simp only [sub_cons, Bool.not_false, Bool.true_or, Bool.true_and] at h
    exact sub_card_le (a := s) (b := t) h

theorem eq_of_sub_of_card_eq : {n : Nat} → {a b : Subset n} →
    a.sub b = true → a.card = b.card → a = b
  | 0, .nil, .nil, _, _ => rfl
  | _ + 1, .cons true s, .cons true t, hsub, hcard => by
    simp only [sub_cons, Bool.not_true, Bool.false_or, Bool.true_and] at hsub
    simp only [card_cons_true] at hcard
    rw [eq_of_sub_of_card_eq hsub (Nat.succ.inj hcard)]
  | _ + 1, .cons true _, .cons false _, hsub, _ => by
    simp at hsub
  | _ + 1, .cons false s, .cons true t, hsub, hcard => by
    simp only [sub_cons, Bool.not_false, Bool.true_or, Bool.true_and] at hsub
    simp only [card_cons_false, card_cons_true] at hcard
    have hle := sub_card_le hsub
    omega
  | _ + 1, .cons false s, .cons false t, hsub, hcard => by
    simp only [sub_cons, Bool.not_false, Bool.true_or, Bool.true_and] at hsub
    simp only [card_cons_false] at hcard
    rw [eq_of_sub_of_card_eq hsub hcard]

@[simp] theorem compl_compl : {n : Nat} → (s : Subset n) → s.compl.compl = s
  | 0, .nil => rfl
  | _ + 1, .cons b s => by simp [compl, compl_compl s]

theorem card_compl_add : {n : Nat} → (s : Subset n) → s.compl.card + s.card = n
  | 0, .nil => rfl
  | _ + 1, .cons true s => by
    have ih := card_compl_add s
    simp only [compl, Bool.not_true, card_cons_false, card_cons_true]
    omega
  | _ + 1, .cons false s => by
    have ih := card_compl_add s
    simp only [compl, Bool.not_false, card_cons_true, card_cons_false]
    omega

theorem card_compl {n : Nat} (s : Subset n) : s.compl.card = n - s.card := by
  have h := card_compl_add s
  omega

theorem sub_compl_iff : {n : Nat} → {a b : Subset n} →
    a.compl.sub b.compl = b.sub a
  | 0, .nil, .nil => rfl
  | _ + 1, .cons x s, .cons y t => by
    simp only [compl, sub_cons, sub_compl_iff]
    cases x <;> cases y <;> rfl

theorem card_inter_add_card_union : {n : Nat} → (a b : Subset n) →
    (a.inter b).card + (a.union b).card = a.card + b.card
  | 0, .nil, .nil => rfl
  | _ + 1, .cons x s, .cons y t => by
    have ih := card_inter_add_card_union s t
    cases x <;> cases y <;> simp [inter, union] <;> omega

theorem inter_sub_left : {n : Nat} → (a b : Subset n) → (a.inter b).sub a = true
  | 0, .nil, .nil => rfl
  | _ + 1, .cons x s, .cons y t => by
    simp only [inter, sub_cons, Bool.and_eq_true]
    exact ⟨by cases x <;> cases y <;> rfl, inter_sub_left s t⟩

theorem inter_sub_right : {n : Nat} → (a b : Subset n) → (a.inter b).sub b = true
  | 0, .nil, .nil => rfl
  | _ + 1, .cons x s, .cons y t => by
    simp only [inter, sub_cons, Bool.and_eq_true]
    exact ⟨by cases x <;> cases y <;> rfl, inter_sub_right s t⟩

theorem left_sub_union : {n : Nat} → (a b : Subset n) → a.sub (a.union b) = true
  | 0, .nil, .nil => rfl
  | _ + 1, .cons x s, .cons y t => by
    simp only [union, sub_cons, Bool.and_eq_true]
    exact ⟨by cases x <;> cases y <;> rfl, left_sub_union s t⟩

theorem right_sub_union : {n : Nat} → (a b : Subset n) → b.sub (a.union b) = true
  | 0, .nil, .nil => rfl
  | _ + 1, .cons x s, .cons y t => by
    simp only [union, sub_cons, Bool.and_eq_true]
    exact ⟨by cases x <;> cases y <;> rfl, right_sub_union s t⟩

theorem union_sub_of_sub : {n : Nat} → {a b c : Subset n} →
    a.sub c = true → b.sub c = true → (a.union b).sub c = true
  | 0, .nil, .nil, .nil, _, _ => rfl
  | _ + 1, .cons x s, .cons y t, .cons z u, h1, h2 => by
    simp only [union, sub_cons, Bool.and_eq_true] at h1 h2 ⊢
    exact ⟨by cases x <;> cases y <;> cases z <;> simp_all, union_sub_of_sub h1.2 h2.2⟩

theorem sub_inter_of_sub : {n : Nat} → {a b c : Subset n} →
    a.sub b = true → a.sub c = true → a.sub (b.inter c) = true
  | 0, .nil, .nil, .nil, _, _ => rfl
  | _ + 1, .cons x s, .cons y t, .cons z u, h1, h2 => by
    simp only [inter, sub_cons, Bool.and_eq_true] at h1 h2 ⊢
    exact ⟨by cases x <;> cases y <;> cases z <;> simp_all, sub_inter_of_sub h1.2 h2.2⟩

theorem inter_comm : {n : Nat} → (a b : Subset n) → a.inter b = b.inter a
  | 0, .nil, .nil => rfl
  | _ + 1, .cons x s, .cons y t => by
    simp only [inter, inter_comm s t, Bool.and_comm]

theorem union_comm : {n : Nat} → (a b : Subset n) → a.union b = b.union a
  | 0, .nil, .nil => rfl
  | _ + 1, .cons x s, .cons y t => by
    simp only [union, union_comm s t, Bool.or_comm]

theorem ofNat_toNat : {n : Nat} → (s : Subset n) → ofNat n s.toNat = s
  | 0, .nil => rfl
  | _ + 1, .cons true s => by
    simp only [toNat, ite_true, ofNat]
    have h1 : (2 * s.toNat + 1) % 2 = 1 := by omega
    have h2 : (2 * s.toNat + 1) / 2 = s.toNat := by omega
    rw [h1, h2, ofNat_toNat s]
    rfl
  | _ + 1, .cons false s => by
    simp only [toNat, Bool.false_eq_true, ite_false, Nat.add_zero, ofNat]
    have h1 : (2 * s.toNat) % 2 = 0 := by omega
    have h2 : (2 * s.toNat) / 2 = s.toNat := by omega
    rw [h1, h2, ofNat_toNat s]
    rfl

theorem toNat_injective {n : Nat} {a b : Subset n} (h : a.toNat = b.toNat) : a = b := by
  have h' := congrArg (ofNat n) h
  rwa [ofNat_toNat, ofNat_toNat] at h'

theorem toNat_lt : {n : Nat} → (s : Subset n) → s.toNat < 2 ^ n
  | 0, .nil => Nat.zero_lt_one
  | n + 1, .cons b s => by
    have ih := toNat_lt s
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    cases b <;> simp only [toNat, ite_true, Bool.false_eq_true, ite_false] <;> omega

end Subset

/-- The type of `k`-element subsets of `Fin n`. -/
abbrev KSubset (n k : Nat) := { s : Subset n // s.card = k }

namespace KSubset

/-- Prepend `false` (element `0` absent) to a `k`-subset of `Fin n`. -/
def consFalse {n k : Nat} (s : KSubset n k) : KSubset (n + 1) k :=
  ⟨.cons false s.1, s.2⟩

/-- Prepend `true` (element `0` present) to a `k`-subset of `Fin n`. -/
def consTrue {n k : Nat} (s : KSubset n k) : KSubset (n + 1) (k + 1) :=
  ⟨.cons true s.1, by simp [s.2]⟩

/-- Complement of a `k`-subset of `Fin n` as an `(n - k)`-subset. -/
def compl {n k : Nat} (s : KSubset n k) : KSubset n (n - k) :=
  ⟨s.1.compl, by rw [Subset.card_compl, s.2]⟩

/-- Complement of a `k`-subset of `Fin (2 * k)` as a `k`-subset of `Fin (2 * k)`. -/
def complHalf {k : Nat} (s : KSubset (2 * k) k) : KSubset (2 * k) k :=
  ⟨s.1.compl, by
    have h := s.1.card_compl_add
    have hs := s.2
    omega⟩

@[simp] theorem complHalf_complHalf {k : Nat} (s : KSubset (2 * k) k) :
    s.complHalf.complHalf = s := by
  apply Subtype.ext
  exact Subset.compl_compl s.1

/-- Complement of a `(k + 1)`-subset of `Fin (2 * k)` as a `(k - 1)`-subset of `Fin (2 * k)`. -/
def complPlus {k : Nat} (hk : 1 ≤ k) (s : KSubset (2 * k) (k + 1)) :
    KSubset (2 * k) (k - 1) :=
  ⟨s.1.compl, by
    have h := s.1.card_compl_add
    have hs := s.2
    omega⟩

/-- Complement of a `(k - 1)`-subset of `Fin (2 * k)` as a `(k + 1)`-subset of `Fin (2 * k)`. -/
def complMinus {k : Nat} (hk : 1 ≤ k) (s : KSubset (2 * k) (k - 1)) :
    KSubset (2 * k) (k + 1) :=
  ⟨s.1.compl, by
    have h := s.1.card_compl_add
    have hs := s.2
    omega⟩

theorem consFalse_injective {n k : Nat} :
    Function.Injective (@consFalse n k) := by
  intro ⟨a, ha⟩ ⟨b, hb⟩ h
  have hv : Subset.cons false a = Subset.cons false b := congrArg Subtype.val h
  exact Subtype.ext (congrArg Subset.tail hv)

theorem consTrue_injective {n k : Nat} :
    Function.Injective (@consTrue n k) := by
  intro ⟨a, ha⟩ ⟨b, hb⟩ h
  have hv : Subset.cons true a = Subset.cons true b := congrArg Subtype.val h
  exact Subtype.ext (congrArg Subset.tail hv)

end KSubset

/-- Canonical duplicate-free list of all `k`-subsets of `Fin n`, following Pascal's recurrence. -/
def kSubsets : (n k : Nat) → List (KSubset n k)
  | n, 0 => [⟨Subset.empty n, Subset.card_empty n⟩]
  | 0, _ + 1 => []
  | n + 1, k + 1 =>
    (kSubsets n k).map KSubset.consTrue ++ (kSubsets n (k + 1)).map KSubset.consFalse

theorem kSubsets_mem : {n k : Nat} → (s : KSubset n k) → s ∈ kSubsets n k
  | n, 0, ⟨s, hs⟩ => by
    simp only [kSubsets, List.mem_singleton]
    exact Subtype.ext (Subset.eq_empty_of_card_zero s hs)
  | 0, k + 1, ⟨.nil, hs⟩ => by
    simp at hs
  | n + 1, k + 1, ⟨.cons true s, hs⟩ => by
    simp only [Subset.card_cons_true] at hs
    have hs' : s.card = k := Nat.succ.inj hs
    simp only [kSubsets, List.mem_append, List.mem_map]
    left
    exact ⟨⟨s, hs'⟩, kSubsets_mem ⟨s, hs'⟩, rfl⟩
  | n + 1, k + 1, ⟨.cons false s, hs⟩ => by
    simp only [Subset.card_cons_false] at hs
    simp only [kSubsets, List.mem_append, List.mem_map]
    right
    exact ⟨⟨s, hs⟩, kSubsets_mem ⟨s, hs⟩, rfl⟩

theorem kSubsets_length : (n k : Nat) → (kSubsets n k).length = Nat.choose n k
  | n, 0 => by simp [kSubsets]
  | 0, _ + 1 => by simp [kSubsets]
  | n + 1, k + 1 => by
    simp [kSubsets, List.length_append, List.length_map,
      kSubsets_length n k, kSubsets_length n (k + 1)]

private theorem nodup_map_of_inj {α β : Type} {f : α → β} (hf : Function.Injective f) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj hf h.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, hb, hfb⟩
    exact h.1 (hf hfb ▸ hb)

theorem kSubsets_nodup : (n k : Nat) → (kSubsets n k).Nodup
  | _, 0 => by simp [kSubsets]
  | 0, _ + 1 => List.nodup_nil
  | n + 1, k + 1 => by
    simp only [kSubsets]
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact nodup_map_of_inj KSubset.consTrue_injective (kSubsets_nodup n k)
    · exact nodup_map_of_inj KSubset.consFalse_injective (kSubsets_nodup n (k + 1))
    · intro x hx y hy hxy
      rw [List.mem_map] at hx hy
      rcases hx with ⟨a, _, rfl⟩
      rcases hy with ⟨b, _, rfl⟩
      have hv := congrArg Subtype.val hxy
      simp [KSubset.consTrue, KSubset.consFalse] at hv

/-- Decidable universal quantifier over `KSubset n k`. -/
instance decidableForallKSubset {n k : Nat} {P : KSubset n k → Prop}
    [DecidablePred P] : Decidable (∀ s : KSubset n k, P s) :=
  if h : ∀ s ∈ kSubsets n k, P s then
    isTrue (fun s => h s (kSubsets_mem s))
  else
    isFalse (fun hall => h (fun s _ => hall s))

/-- Decidable existential quantifier over `KSubset n k`. -/
instance decidableExistsKSubset {n k : Nat} {P : KSubset n k → Prop}
    [DecidablePred P] : Decidable (∃ s : KSubset n k, P s) :=
  if h : ∃ s ∈ kSubsets n k, P s then
    isTrue (let ⟨s, _, hs⟩ := h; ⟨s, hs⟩)
  else
    isFalse (fun ⟨s, hs⟩ => h ⟨s, kSubsets_mem s, hs⟩)

/-! ## Core Combinatorial Definitions for Erdős Problem #835 -/

/-- An Erdős #835 coloring of the `k`-subsets of `Fin (2 * k)` with `k + 1` colors:
every `(k + 1)`-subset `A` contains `k`-subsets of all `k + 1` colors. -/
def IsErdos835Coloring (k : Nat) (c : KSubset (2 * k) k → Fin (k + 1)) : Prop :=
  ∀ (A : KSubset (2 * k) (k + 1)) (col : Fin (k + 1)),
    ∃ (S : KSubset (2 * k) k), S.1.sub A.1 = true ∧ c S = col

/-- Existence of an Erdős #835 coloring for parameter `k`. -/
def Erdos835Exists (k : Nat) : Prop :=
  ∃ c : KSubset (2 * k) k → Fin (k + 1), IsErdos835Coloring k c

/-- A Steiner system `S(t, k, v)` on `Fin v`: a family `B` of `k`-subsets such that
every `t`-subset of `Fin v` is contained in a unique block of `B`. -/
def IsSteiner (t k v : Nat) (B : KSubset v k → Prop) : Prop :=
  ∀ T : KSubset v t,
    (∃ S : KSubset v k, B S ∧ T.1.sub S.1 = true) ∧
    (∀ S₁ S₂ : KSubset v k,
      B S₁ → T.1.sub S₁.1 = true →
      B S₂ → T.1.sub S₂.1 = true → S₁ = S₂)

/-- A Large Set `LS(t, k, v)` coloring: a partition of all `k`-subsets of `Fin v` into
`C(v - t, k - t)` pairwise disjoint Steiner systems `S(t, k, v)`. -/
def IsLargeSetColoring (t k v : Nat)
    (f : KSubset v k → Fin (Nat.choose (v - t) (k - t))) : Prop :=
  ∀ col : Fin (Nat.choose (v - t) (k - t)), IsSteiner t k v (fun S => f S = col)

/-- Existence of a Large Set `LS(t, k, v)`. -/
def IsLargeSet (t k v : Nat) : Prop :=
  ∃ f : KSubset v k → Fin (Nat.choose (v - t) (k - t)), IsLargeSetColoring t k v f

/-- Adjacency in the Johnson graph `J(n, k)`: two `k`-subsets whose intersection has size `k - 1`. -/
def IsJohnsonAdjacent {n k : Nat} (S₁ S₂ : KSubset n k) : Prop :=
  (S₁.1.inter S₂.1).card + 1 = k

/-- Proper `(k + 1)`-coloring of the Johnson graph `J(2 * k, k)`. -/
def IsJohnsonProperColoring (k : Nat) (c : KSubset (2 * k) k → Fin (k + 1)) : Prop :=
  ∀ S₁ S₂ : KSubset (2 * k) k, IsJohnsonAdjacent S₁ S₂ → c S₁ ≠ c S₂

end Erdos835
