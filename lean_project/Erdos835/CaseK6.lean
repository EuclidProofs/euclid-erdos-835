import Erdos835.Defs
import Erdos835.Structure

/-!
# Witt Design `W_12 = S(5, 6, 12)` and the `k = 6` (`p = 7`) Disjointness Obstruction

This file provides a pure Lean 4 kernel-checked formalization for the `k = 6` (`p = 7`)
case of Erdős Problem #835:

1. **Constructive Existence of `W_12 = S(5, 6, 12)`** (`w12_is_steiner`):
   Constructs the 132 weight-6 block supports of the extended ternary Golay code `G_12`
   over `F_3` (verified directly against all `3^6 = 729` codewords) and proves in the
   Lean 4 kernel that `w12Design` is a valid Steiner system `IsSteiner 5 6 12 w12Design`.
   This demonstrates constructively why `k = 6` cannot be eliminated by single-design
   nonexistence.

2. **Pairwise Disjoint Witness** (`w12_two_disjoint_exist`):
   Exhibits an explicit odd permutation `tau0 : Perm12` such that `W_12` and `tau0(W_12)`
   are two completely disjoint `S(5, 6, 12)` designs (`D(5, 6, 12) ≥ 2`).

3. **Alternating-Group Parity Obstruction on `W_12`** (`w12_even_perm_intersects`):
   Exhibits a complete 50-element Schreier stabilizer chain of `M_12 = Aut(W_12) ≤ A_12`
   (5 levels of sizes `12, 11, 10, 9, 8`, all kernel-verified to be even automorphisms of
   `W_12`) to reduce any even permutation `σ ∈ A_12` to an even permutation `τ ∈ A_{5..11}`
   fixing `{0, 1, 2, 3, 4}` pointwise. A kernel-checked traversal over all `2,520` even
   permutations of `{5..11}` using 17 witness blocks proves that `σ(W_12)` ALWAYS shares
   at least one block with `W_12` whenever `σ ∈ A_12`.

4. **Kramer–Mesner (1974) 3-Disjoint Obstruction** (`no_three_disjoint_w12_isomorphic`):
   No three permutation-isomorphic copies `σ₁(W_12), σ₂(W_12), σ₃(W_12)` can be pairwise
   disjoint (by pigeonhole on permutation parity in `S_12 / A_12`).

5. **Conditional Nonexistence of `LS(5, 6, 12)` and `Erdos835Exists 6`**
   (`not_isLargeSet_5_6_12_of_w12_unique`, `erdos835_k6_false_of_w12_unique`):
   Under the explicit hypothesis that every `S(5, 6, 12)` is permutation-isomorphic to
   `W_12` (Witt 1938 uniqueness), both `¬ IsLargeSet 5 6 12` and `¬ Erdos835Exists 6` follow.
-/

namespace Erdos835.CaseK6

/-! ## Binary-Tree Range Checker (Depth-Logarithmic Kernel `decide`) -/

/-- Binary-tree universal checker over `[lo, lo + 2 ^ depth)` with recursion depth `depth`. -/
def checkRange (f : Nat → Bool) : Nat → Nat → Bool
  | 0, lo => f lo
  | d + 1, lo => checkRange f d lo && checkRange f d (lo + 2 ^ d)

theorem checkRange_sound {f : Nat → Bool} :
    ∀ {d lo m : Nat}, checkRange f d lo = true → lo ≤ m → m < lo + 2 ^ d → f m = true
  | 0, lo, m, h, hlo, hhi => by
    have hm : m = lo := by omega
    subst hm; exact h
  | d + 1, lo, m, h, hlo, hhi => by
    simp only [checkRange, Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
    by_cases hmid : m < lo + 2 ^ d
    · exact checkRange_sound h.1 hlo hmid
    · exact checkRange_sound h.2 (by omega) (by omega)

/-- Count how many `m ∈ [lo, lo + 2 ^ depth)` satisfy `f m = true`. -/
def countRange (f : Nat → Bool) : Nat → Nat → Nat
  | 0, lo => if f lo then 1 else 0
  | d + 1, lo => countRange f d lo + countRange f d (lo + 2 ^ d)

/-! ## General Bitmask and `Subset` Helpers -/

/-- Insert element `i : Fin n` into a `Subset n`. -/
def insertAt : {n : Nat} → Fin n → Subset n → Subset n
  | _ + 1, ⟨0, _⟩, .cons _ s => .cons true s
  | _ + 1, ⟨i + 1, h⟩, .cons b s => .cons b (insertAt ⟨i, Nat.lt_of_succ_lt_succ h⟩ s)

private theorem insertAt_zero {n : Nat} (b : Bool) (s : Subset n) :
    insertAt ⟨0, Nat.succ_pos n⟩ (.cons b s) = .cons true s := rfl

private theorem insertAt_succ {n : Nat} (i : Nat) (h : i + 1 < n + 1) (b : Bool) (s : Subset n) :
    insertAt ⟨i + 1, h⟩ (.cons b s) = .cons b (insertAt ⟨i, Nat.lt_of_succ_lt_succ h⟩ s) := rfl

theorem sub_insertAt : {n : Nat} → (i : Fin n) → (s : Subset n) →
    s.sub (insertAt i s) = true
  | _ + 1, ⟨0, _⟩, .cons b s => by
    rw [insertAt_zero]
    cases b <;> simp [Subset.sub_refl]
  | _ + 1, ⟨i + 1, h⟩, .cons b s => by
    rw [insertAt_succ]
    cases b <;> simp [sub_insertAt ⟨i, Nat.lt_of_succ_lt_succ h⟩ s]

theorem card_insertAt : {n : Nat} → (i : Fin n) → (s : Subset n) →
    s.mem i = false → (insertAt i s).card = s.card + 1
  | _ + 1, ⟨0, _⟩, .cons false s, _ => rfl
  | _ + 1, ⟨0, _⟩, .cons true _, h => Bool.noConfusion h
  | _ + 1, ⟨i + 1, h⟩, .cons true s, hm => by
    have ih := card_insertAt ⟨i, Nat.lt_of_succ_lt_succ h⟩ s hm
    rw [insertAt_succ]
    simp [ih]
  | _ + 1, ⟨i + 1, h⟩, .cons false s, hm => by
    rw [insertAt_succ]
    exact card_insertAt ⟨i, Nat.lt_of_succ_lt_succ h⟩ s hm

theorem toNat_insertAt : {n : Nat} → (i : Fin n) → (s : Subset n) →
    s.mem i = false → (insertAt i s).toNat = s.toNat + 2 ^ i.1
  | _ + 1, ⟨0, _⟩, .cons false s, _ => by
    rw [insertAt_zero]
    simp [Subset.toNat]
  | _ + 1, ⟨0, _⟩, .cons true _, h => Bool.noConfusion h
  | _ + 1, ⟨i + 1, h⟩, .cons b s, hm => by
    have ih : (insertAt ⟨i, Nat.lt_of_succ_lt_succ h⟩ s).toNat = s.toNat + 2 ^ i :=
      toNat_insertAt ⟨i, Nat.lt_of_succ_lt_succ h⟩ s hm
    have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [insertAt_succ]
    cases b <;> simp only [Subset.toNat, ite_true, Bool.false_eq_true, ite_false] <;> omega

theorem eq_insertAt_of_sub_card : {n : Nat} → {t s : Subset n} →
    t.sub s = true → s.card = t.card + 1 →
    ∃ i : Fin n, t.mem i = false ∧ s = insertAt i t
  | 0, .nil, .nil, _, hcard => by simp at hcard
  | _ + 1, .cons true t, .cons false _, hsub, _ => by simp at hsub
  | _ + 1, .cons true t, .cons true s, hsub, hcard => by
    simp only [Subset.sub_cons, Bool.not_true, Bool.false_or, Bool.true_and] at hsub
    simp only [Subset.card_cons_true] at hcard
    obtain ⟨i, hmem, heq⟩ := eq_insertAt_of_sub_card hsub (Nat.succ.inj hcard)
    exact ⟨⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, hmem, by rw [insertAt_succ, heq]⟩
  | _ + 1, .cons false t, .cons false s, hsub, hcard => by
    simp only [Subset.sub_cons, Bool.not_false, Bool.true_or, Bool.true_and] at hsub
    simp only [Subset.card_cons_false] at hcard
    obtain ⟨i, hmem, heq⟩ := eq_insertAt_of_sub_card hsub hcard
    exact ⟨⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, hmem, by rw [insertAt_succ, heq]⟩
  | _ + 1, .cons false t, .cons true s, hsub, hcard => by
    simp only [Subset.sub_cons, Bool.not_false, Bool.true_or, Bool.true_and] at hsub
    simp only [Subset.card_cons_false, Subset.card_cons_true] at hcard
    have hts : t = s := Subset.eq_of_sub_of_card_eq hsub (Nat.succ.inj hcard).symm
    exact ⟨⟨0, Nat.succ_pos _⟩, rfl, by rw [insertAt_zero, hts]⟩

/-- Popcount of the lowest `n` bits of a natural number `m`. -/
def popcount : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, m => (m % 2) + popcount n (m / 2)

theorem popcount_toNat : {n : Nat} → (s : Subset n) → popcount n s.toNat = s.card
  | 0, .nil => rfl
  | _ + 1, .cons true s => by
    have ih := popcount_toNat s
    simp only [Subset.toNat, ite_true, Subset.card_cons_true, popcount]
    have h1 : (2 * s.toNat + 1) % 2 = 1 := by omega
    have h2 : (2 * s.toNat + 1) / 2 = s.toNat := by omega
    rw [h1, h2, ih]
    omega
  | _ + 1, .cons false s => by
    have ih := popcount_toNat s
    simp only [Subset.toNat, Bool.false_eq_true, ite_false, Nat.add_zero,
      Subset.card_cons_false, popcount]
    have h1 : (2 * s.toNat) % 2 = 0 := by omega
    have h2 : (2 * s.toNat) / 2 = s.toNat := by omega
    rw [h1, h2, ih]
    omega

theorem mem_eq_testBit : {n : Nat} → (s : Subset n) → (i : Fin n) →
    s.mem i = ((s.toNat >>> i.1) % 2 == 1)
  | _ + 1, .cons true s, ⟨0, _⟩ => by
    change true = (((2 * s.toNat + 1) >>> 0) % 2 == 1)
    simp only [Nat.shiftRight_zero]
    have h : (2 * s.toNat + 1) % 2 = 1 := by omega
    simp [h]
  | _ + 1, .cons false s, ⟨0, _⟩ => by
    change false = (((2 * s.toNat + 0) >>> 0) % 2 == 1)
    simp only [Nat.add_zero, Nat.shiftRight_zero]
    have h : (2 * s.toNat) % 2 = 0 := by omega
    simp [h]
  | _ + 1, .cons b s, ⟨i + 1, h⟩ => by
    have ih := mem_eq_testBit s ⟨i, Nat.lt_of_succ_lt_succ h⟩
    have hshift : (Subset.cons b s).toNat >>> (i + 1) = s.toNat >>> i := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_succ,
        Nat.mul_comm (2 ^ i) 2, ← Nat.div_div_eq_div_mul]
      cases b
      · simp only [Subset.toNat, Bool.false_eq_true, ite_false, Nat.add_zero]
        have hdiv : (2 * s.toNat) / 2 = s.toNat := by omega
        rw [hdiv]
      · simp only [Subset.toNat, ite_true]
        have hdiv : (2 * s.toNat + 1) / 2 = s.toNat := by omega
        rw [hdiv]
    change s.mem ⟨i, Nat.lt_of_succ_lt_succ h⟩ = (((Subset.cons b s).toNat >>> (i + 1)) % 2 == 1)
    rw [hshift, ih]

/-! ## Extended Ternary Golay Code `G_12` and Witt Design `W_12 = S(5, 6, 12)` -/

/-- Support bitmask of the `G_12` codeword generated by ternary message `m < 729`
under the standard `[I_6 | A_6]` generator matrix over `F_3`. -/
def golaySupportMask (m : Nat) : Nat :=
  let c0 := m % 3
  let c1 := (m / 3) % 3
  let c2 := (m / 9) % 3
  let c3 := (m / 27) % 3
  let c4 := (m / 81) % 3
  let c5 := (m / 243) % 3
  let bit (col : Nat) (v : Nat) : Nat := if v % 3 == 0 then 0 else 1 <<< col
  bit 0 c0 ||| bit 1 c1 ||| bit 2 c2 ||| bit 3 c3 ||| bit 4 c4 ||| bit 5 c5 |||
  bit 6 (c1 + c2 + c3 + c4 + c5) |||
  bit 7 (c0 + c2 + 2 * c3 + 2 * c4 + c5) |||
  bit 8 (c0 + c1 + c3 + 2 * c4 + 2 * c5) |||
  bit 9 (c0 + 2 * c1 + c2 + c4 + 2 * c5) |||
  bit 10 (c0 + 2 * c1 + 2 * c2 + c3 + c5) |||
  bit 11 (c0 + c1 + 2 * c2 + 2 * c3 + c4)

/-- Exact 4096-bit lookup table of the 132 weight-6 block masks of the Witt design
`W_12 = S(5, 6, 12)` (bit `m` is `1` iff `m` is a weight-6 support of `G_12`). -/
def w12Table : Nat :=
  0x200000000000000040000001001000000000000000000001000010000000004000000010000020000000000080040200000000000000001000000000400100000000100000000002000000200000840000000000200040000000010000200008000000040100008000420000000000000000000000001000000000100000000400000000200001000000400000020080000000004000002000000002010080000001000000400008002004000000000000000001000000008000200000400200000000400024000001000008000000000010000000020400000400800000000000008200000000000000000008000000000000001000000000000000000041000000000000010020000020400000000800000000001000008000002400020000000040020000040001000000008000000000000000002004001000020000008000000100804000000004000002000000000100400000020000008000040000000020000000080000000008000000000000000000000000420001000080200000001000040000800000000200040000000000210000040000004000000000080000000080020000000008000000000000000040200100000000000400000800000002000000000800008000000000000000000008008000000200000000000000040000000000000000000000000000000

/-- O(1) kernel membership test for a 12-bit mask `m` in `W_12`. -/
def isW12Mask (m : Nat) : Bool :=
  (w12Table >>> m) % 2 == 1

/-- The Witt design `W_12 = S(5, 6, 12)` as a predicate on `KSubset 12 6`. -/
def w12Design (S : KSubset 12 6) : Prop :=
  isW12Mask S.1.toNat = true

/-- `W_12` has exactly `132` blocks, and every block has cardinality `6`. -/
theorem w12_block_count : countRange isW12Mask 12 0 = 132 := by
  decide

theorem isW12Mask_card_six_range :
    checkRange (fun m => !isW12Mask m || (popcount 12 m == 6)) 12 0 = true := by
  decide

private theorem isW12Mask_card_six {m : Nat} (hm : m < 4096) (hw : isW12Mask m = true) :
    popcount 12 m = 6 := by
  have h := checkRange_sound isW12Mask_card_six_range (Nat.zero_le m) hm
  simp only [hw, Bool.not_true, Bool.false_or, beq_iff_eq] at h
  exact h

/-- Every nonzero codeword of the extended ternary Golay code `G_12` has Hamming weight
at least `6`, there are `264` weight-6 codewords (`132` pairs `±c`), and every weight-6
codeword support belongs to `w12Table`. -/
theorem golay_min_distance_and_w12 :
    checkRange (fun m =>
      if m < 729 then
        let s := golaySupportMask m
        let w := popcount 12 s
        (m == 0 || 6 ≤ w) && (w != 6 || isW12Mask s)
      else true) 10 0 = true ∧
    countRange (fun m => m < 729 && popcount 12 (golaySupportMask m) == 6) 10 0 = 264 := by
  decide

/-- Count how many `i < 12` are outside `m` and complete `m` to a block of `W_12`. -/
def w12ExtCount (m : Nat) : Nat :=
  (List.range 12).foldl (fun acc i =>
    if (m >>> i) % 2 == 0 && isW12Mask (m + 2 ^ i) then acc + 1 else acc) 0

private theorem checkAll5Subsets_true :
    checkRange (fun m => !(popcount 12 m == 5) || (w12ExtCount m == 1)) 12 0 = true := by
  decide

private theorem w12ExtCount_eq_one {m : Nat} (hm : m < 4096) (hpop : popcount 12 m = 5) :
    w12ExtCount m = 1 := by
  have h := checkRange_sound checkAll5Subsets_true (Nat.zero_le m) hm
  simp only [hpop, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at h
  exact h

private theorem foldl_count_eq_one_exists {P : Nat → Bool} :
    ∀ (l : List Nat) (acc : Nat),
      l.foldl (fun a i => if P i then a + 1 else a) acc = acc + 1 →
      ∃ i ∈ l, P i = true
  | [], _, h => by simp at h
  | x :: xs, acc, h => by
    simp only [List.foldl_cons] at h
    cases hx : P x
    · simp only [hx, Bool.false_eq_true, ite_false] at h
      obtain ⟨i, hi, hPi⟩ := foldl_count_eq_one_exists xs acc h
      exact ⟨i, List.mem_cons_of_mem x hi, hPi⟩
    · exact ⟨x, List.mem_cons_self, hx⟩

private theorem foldl_count_ge (P : Nat → Bool) :
    ∀ (l : List Nat) (acc : Nat),
      acc ≤ l.foldl (fun a i => if P i then a + 1 else a) acc
  | [], acc => Nat.le_refl acc
  | x :: xs, acc => by
    simp only [List.foldl_cons]
    cases P x
    · exact foldl_count_ge P xs acc
    · exact Nat.le_trans (Nat.le_succ acc) (foldl_count_ge P xs (acc + 1))

private theorem foldl_count_ge_succ_of_mem {P : Nat → Bool} :
    ∀ {l : List Nat} {x : Nat} (acc : Nat),
      x ∈ l → P x = true →
      acc + 1 ≤ l.foldl (fun a i => if P i then a + 1 else a) acc
  | [], _, _, hx, _ => nomatch hx
  | y :: xs, x, acc, hx, hPx => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · simp only [hPx, ite_true]
      exact foldl_count_ge P xs (acc + 1)
    · cases P y
      · exact foldl_count_ge_succ_of_mem acc hmem hPx
      · exact Nat.le_trans (Nat.le_succ _) (foldl_count_ge_succ_of_mem (acc + 1) hmem hPx)

private theorem foldl_count_eq_one_unique {P : Nat → Bool} :
    ∀ {l : List Nat} {i j : Nat} (acc : Nat),
      l.Nodup →
      l.foldl (fun a k => if P k then a + 1 else a) acc = acc + 1 →
      i ∈ l → P i = true → j ∈ l → P j = true → i = j
  | [], _, _, _, _, _, hi, _, _, _ => nomatch hi
  | y :: xs, i, j, acc, hnd, hcnt, hi, hPi, hj, hPj => by
    rw [List.nodup_cons] at hnd
    simp only [List.foldl_cons] at hcnt
    rcases List.mem_cons.mp hi with rfl | hi' <;>
    rcases List.mem_cons.mp hj with rfl | hj'
    · rfl
    · simp only [hPi, ite_true] at hcnt
      have hge := foldl_count_ge_succ_of_mem (acc + 1) hj' hPj
      omega
    · simp only [hPj, ite_true] at hcnt
      have hge := foldl_count_ge_succ_of_mem (acc + 1) hi' hPi
      omega
    · cases hy : P y
      · simp only [hy, Bool.false_eq_true, ite_false] at hcnt
        exact foldl_count_eq_one_unique acc hnd.2 hcnt hi' hPi hj' hPj
      · simp only [hy, ite_true] at hcnt
        have hge := foldl_count_ge_succ_of_mem (acc + 1) hi' hPi
        omega

/-- **Constructive Verification of the Witt Design `W_12 = S(5, 6, 12)`**:
every 5-subset of `Fin 12` is contained in a unique block of `w12Design`. -/
theorem w12_is_steiner : IsSteiner 5 6 12 w12Design := by
  intro T
  have hlt : T.1.toNat < 4096 := T.1.toNat_lt
  have hpop : popcount 12 T.1.toNat = 5 := by rw [popcount_toNat, T.2]
  have hcnt : w12ExtCount T.1.toNat = 1 := w12ExtCount_eq_one hlt hpop
  constructor
  · obtain ⟨i, hi, hPi⟩ := foldl_count_eq_one_exists (List.range 12) 0 hcnt
    have hilt : i < 12 := List.mem_range.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hPi
    let fi : Fin 12 := ⟨i, hilt⟩
    have hmem : T.1.mem fi = false := by
      rw [mem_eq_testBit]
      simp [fi, hPi.1]
    let S : KSubset 12 6 := ⟨insertAt fi T.1, by rw [card_insertAt fi T.1 hmem, T.2]⟩
    refine ⟨S, ?_, sub_insertAt fi T.1⟩
    show isW12Mask (insertAt fi T.1).toNat = true
    rw [toNat_insertAt fi T.1 hmem]
    exact hPi.2
  · intro S₁ S₂ h₁ hsub₁ h₂ hsub₂
    obtain ⟨i₁, hmem₁, heq₁⟩ := eq_insertAt_of_sub_card hsub₁ (by rw [S₁.2, T.2])
    obtain ⟨i₂, hmem₂, heq₂⟩ := eq_insertAt_of_sub_card hsub₂ (by rw [S₂.2, T.2])
    have hbit₁ : (T.1.toNat >>> i₁.1) % 2 = 0 := by
      have hm := mem_eq_testBit T.1 i₁
      rw [hmem₁] at hm
      have hne : (T.1.toNat >>> i₁.1) % 2 ≠ 1 := by intro h; simp [h] at hm
      omega
    have hbit₂ : (T.1.toNat >>> i₂.1) % 2 = 0 := by
      have hm := mem_eq_testBit T.1 i₂
      rw [hmem₂] at hm
      have hne : (T.1.toNat >>> i₂.1) % 2 ≠ 1 := by intro h; simp [h] at hm
      omega
    have hw₁ : isW12Mask (T.1.toNat + 2 ^ i₁.1) = true := by
      rw [← toNat_insertAt i₁ T.1 hmem₁, ← heq₁]; exact h₁
    have hw₂ : isW12Mask (T.1.toNat + 2 ^ i₂.1) = true := by
      rw [← toNat_insertAt i₂ T.1 hmem₂, ← heq₂]; exact h₂
    have hP₁ : ((T.1.toNat >>> i₁.1) % 2 == 0 && isW12Mask (T.1.toNat + 2 ^ i₁.1)) = true := by
      simp [hbit₁, hw₁]
    have hP₂ : ((T.1.toNat >>> i₂.1) % 2 == 0 && isW12Mask (T.1.toNat + 2 ^ i₂.1)) = true := by
      simp [hbit₂, hw₂]
    have hij : i₁.1 = i₂.1 :=
      foldl_count_eq_one_unique 0 List.nodup_range hcnt
        (List.mem_range.mpr i₁.2) hP₁ (List.mem_range.mpr i₂.2) hP₂
    have hfi : i₁ = i₂ := Fin.ext hij
    apply Subtype.ext
    rw [heq₁, heq₂, hfi]

/-! ## Permutations of `Fin 12` and Sign Homomorphism -/

/-- Bijection (permutation) of `Fin 12`. -/
structure Perm12 where
  toFun : Fin 12 → Fin 12
  invFun : Fin 12 → Fin 12
  left_inv : ∀ x : Fin 12, invFun (toFun x) = x
  right_inv : ∀ x : Fin 12, toFun (invFun x) = x

namespace Perm12

/-- Identity permutation of `Fin 12`. -/
def id : Perm12 where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl

/-- Composition `(p.comp q).toFun x = p.toFun (q.toFun x)`. -/
def comp (p q : Perm12) : Perm12 where
  toFun x := p.toFun (q.toFun x)
  invFun x := q.invFun (p.invFun x)
  left_inv x := by rw [p.left_inv, q.left_inv]
  right_inv x := by rw [q.right_inv, p.right_inv]

/-- Inverse permutation of `p`. -/
def inv (p : Perm12) : Perm12 where
  toFun := p.invFun
  invFun := p.toFun
  left_inv := p.right_inv
  right_inv := p.left_inv

theorem injective (p : Perm12) : Function.Injective p.toFun := by
  intro x y h
  have h' := congrArg p.invFun h
  rwa [p.left_inv, p.left_inv] at h'

/-- All 66 ordered pairs `(i, j)` of `Fin 12` with `i < j`. -/
def pairs12 : List (Fin 12 × Fin 12) :=
  (List.finRange 12).flatMap fun i =>
    (List.finRange 12).filterMap fun j =>
      if i.1 < j.1 then some (i, j) else none

private theorem pairs12_nodup : pairs12.Nodup := by decide

private theorem mem_pairs12_iff_pair :
    ∀ i j : Fin 12, (i, j) ∈ pairs12 ↔ i.1 < j.1 := by
  decide

private theorem mem_pairs12_iff (ij : Fin 12 × Fin 12) :
    ij ∈ pairs12 ↔ ij.1.1 < ij.2.1 :=
  mem_pairs12_iff_pair ij.1 ij.2

/-- Indicator of whether `p` inverts the pair `(i, j)`. -/
def invBit (p : Perm12) (ij : Fin 12 × Fin 12) : Bool :=
  decide (p.toFun ij.2 < p.toFun ij.1)

/-- XOR fold of a boolean function over a list. -/
def xorFold {α : Type} (l : List α) (f : α → Bool) : Bool :=
  l.foldl (fun acc x => xor acc (f x)) false

private theorem foldl_xor_shift {α : Type} (f : α → Bool) :
    ∀ (l : List α) (init : Bool),
      l.foldl (fun acc x => xor acc (f x)) init =
      xor init (l.foldl (fun acc x => xor acc (f x)) false)
  | [], init => by cases init <;> rfl
  | x :: xs, init => by
    simp only [List.foldl_cons]
    rw [foldl_xor_shift f xs (xor init (f x)),
        foldl_xor_shift f xs (xor false (f x))]
    cases init <;> cases f x <;> cases xs.foldl (fun acc y => xor acc (f y)) false <;> rfl

private theorem xorFold_cons {α : Type} (x : α) (xs : List α) (f : α → Bool) :
    xorFold (x :: xs) f = xor (f x) (xorFold xs f) := by
  simp only [xorFold, List.foldl_cons, Bool.false_xor]
  exact foldl_xor_shift f xs (f x)

private theorem xorFold_xor {α : Type} (f g : α → Bool) :
    ∀ l : List α, xorFold l (fun x => xor (f x) (g x)) = xor (xorFold l f) (xorFold l g)
  | [] => rfl
  | x :: xs => by
    rw [xorFold_cons, xorFold_cons, xorFold_cons, xorFold_xor f g xs]
    cases f x <;> cases g x <;> cases xorFold xs f <;> cases xorFold xs g <;> rfl

private theorem xorFold_erase {α : Type} [DecidableEq α] (f : α → Bool) :
    ∀ {l : List α} {x : α}, x ∈ l →
      xorFold l f = xor (f x) (xorFold (l.erase x) f)
  | [], _, hx => nomatch hx
  | y :: xs, x, hx => by
    by_cases hxy : y = x
    · subst hxy
      simp [List.erase_cons_head, xorFold_cons]
    · have hbeq : (y == x) = false := beq_false_of_ne hxy
      have hx' : x ∈ xs := (List.mem_cons.mp hx).resolve_left (Ne.symm hxy)
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ite_false, xorFold_cons]
      rw [xorFold_erase f hx']
      cases f y <;> cases f x <;> cases xorFold (xs.erase x) f <;> rfl

private theorem xorFold_bij {α : Type} [DecidableEq α] (e : α → α) (g : α → Bool) :
    ∀ {l₁ l₂ : List α},
      l₁.Nodup → l₂.Nodup → l₁.length = l₂.length →
      (∀ x ∈ l₁, e x ∈ l₂) →
      (∀ x ∈ l₁, ∀ y ∈ l₁, e x = e y → x = y) →
      xorFold l₁ (fun x => g (e x)) = xorFold l₂ g
  | [], l₂, _, _, hlen, _, _ => by
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | x :: xs, l₂, hnd₁, hnd₂, hlen, hmem, hinj => by
    rw [List.nodup_cons] at hnd₁
    have hex : e x ∈ l₂ := hmem x List.mem_cons_self
    rw [xorFold_cons, xorFold_erase g hex]
    congr 1
    refine xorFold_bij e g hnd₁.2 (hnd₂.erase (e x)) ?_ ?_ ?_
    · rw [List.length_erase_of_mem hex]
      simp only [List.length_cons] at hlen
      omega
    · intro y hy
      have hy₂ : e y ∈ l₂ := hmem y (List.mem_cons_of_mem x hy)
      have hne : e y ≠ e x := fun h => hnd₁.1 (hinj y (List.mem_cons_of_mem x hy) x List.mem_cons_self h ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr hy₂
    · intro y hy z hz heq
      exact hinj y (List.mem_cons_of_mem x hy) z (List.mem_cons_of_mem x hz) heq

/-- Permutation sign (parity of inversions: `false` = even, `true` = odd). -/
def sign (p : Perm12) : Bool :=
  xorFold pairs12 (invBit p)

/-- Image of an unordered pair `(i, j)` under `q`, normalized to increasing order. -/
def pairMap (q : Perm12) (ij : Fin 12 × Fin 12) : Fin 12 × Fin 12 :=
  if q.toFun ij.1 < q.toFun ij.2 then
    (q.toFun ij.1, q.toFun ij.2)
  else
    (q.toFun ij.2, q.toFun ij.1)

private theorem pairMap_mem (q : Perm12) {ij : Fin 12 × Fin 12} (h : ij ∈ pairs12) :
    pairMap q ij ∈ pairs12 := by
  rw [mem_pairs12_iff] at h ⊢
  have hne : q.toFun ij.1 ≠ q.toFun ij.2 := fun heq => by
    have := q.injective heq
    omega
  dsimp [pairMap]
  split
  · next hlt => exact hlt
  · next hge =>
    have : (q.toFun ij.1).1 ≠ (q.toFun ij.2).1 := fun hval => hne (Fin.ext hval)
    change (q.toFun ij.2).1 < (q.toFun ij.1).1
    omega

private theorem pairMap_inj (q : Perm12) {a b : Fin 12 × Fin 12}
    (ha : a ∈ pairs12) (hb : b ∈ pairs12) (heq : pairMap q a = pairMap q b) : a = b := by
  rw [mem_pairs12_iff] at ha hb
  dsimp [pairMap] at heq
  split at heq <;> split at heq
  · have h1 := q.injective (congrArg Prod.fst heq)
    have h2 := q.injective (congrArg Prod.snd heq)
    exact Prod.ext h1 h2
  · have h1 := q.injective (congrArg Prod.fst heq)
    have h2 := q.injective (congrArg Prod.snd heq)
    omega
  · have h1 := q.injective (congrArg Prod.fst heq)
    have h2 := q.injective (congrArg Prod.snd heq)
    omega
  · have h1 := q.injective (congrArg Prod.fst heq)
    have h2 := q.injective (congrArg Prod.snd heq)
    exact Prod.ext h2 h1

private theorem invBit_comp (p q : Perm12) {ij : Fin 12 × Fin 12} (h : ij ∈ pairs12) :
    invBit (p.comp q) ij = xor (invBit q ij) (invBit p (pairMap q ij)) := by
  rw [mem_pairs12_iff] at h
  have hne_q : q.toFun ij.1 ≠ q.toFun ij.2 := fun heq => by
    have := q.injective heq; omega
  have hne_pq : p.toFun (q.toFun ij.1) ≠ p.toFun (q.toFun ij.2) := fun heq =>
    hne_q (p.injective heq)
  have hne_pq_val : (p.toFun (q.toFun ij.1)).1 ≠ (p.toFun (q.toFun ij.2)).1 :=
    fun hv => hne_pq (Fin.ext hv)
  dsimp [invBit, comp, pairMap]
  by_cases hq : q.toFun ij.1 < q.toFun ij.2
  · have hnotq : ¬ (q.toFun ij.2 < q.toFun ij.1) := by
      change ¬ ((q.toFun ij.2).1 < (q.toFun ij.1).1)
      have : (q.toFun ij.1).1 < (q.toFun ij.2).1 := hq
      omega
    simp [hq, hnotq]
  · have hqgt : q.toFun ij.2 < q.toFun ij.1 := by
      have hne_q_val : (q.toFun ij.1).1 ≠ (q.toFun ij.2).1 := fun hv => hne_q (Fin.ext hv)
      change (q.toFun ij.2).1 < (q.toFun ij.1).1
      have : ¬ ((q.toFun ij.1).1 < (q.toFun ij.2).1) := hq
      omega
    simp only [hq, ite_false, hqgt, decide_true, Bool.true_xor]
    by_cases hp : p.toFun (q.toFun ij.2) < p.toFun (q.toFun ij.1)
    · have hnotp : ¬ (p.toFun (q.toFun ij.1) < p.toFun (q.toFun ij.2)) := by
        change ¬ ((p.toFun (q.toFun ij.1)).1 < (p.toFun (q.toFun ij.2)).1)
        have : (p.toFun (q.toFun ij.2)).1 < (p.toFun (q.toFun ij.1)).1 := hp
        omega
      simp [hp, hnotp]
    · have hp' : p.toFun (q.toFun ij.1) < p.toFun (q.toFun ij.2) := by
        change (p.toFun (q.toFun ij.1)).1 < (p.toFun (q.toFun ij.2)).1
        have : ¬ ((p.toFun (q.toFun ij.2)).1 < (p.toFun (q.toFun ij.1)).1) := hp
        omega
      simp [hp, hp']

/-- Homomorphism property of permutation parity on `S_12`. -/
theorem sign_comp (p q : Perm12) : (p.comp q).sign = xor p.sign q.sign := by
  unfold sign
  have hpoint : ∀ l : List (Fin 12 × Fin 12), (∀ x ∈ l, x ∈ pairs12) →
      xorFold l (invBit (p.comp q)) =
      xorFold l (fun ij => xor (invBit q ij) (invBit p (pairMap q ij))) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [xorFold_cons, xorFold_cons, invBit_comp p q (hl x List.mem_cons_self),
          ih (fun y hy => hl y (List.mem_cons_of_mem x hy))]
  rw [hpoint pairs12 (fun _ h => h), xorFold_xor]
  have hbij := xorFold_bij (pairMap q) (invBit p) pairs12_nodup pairs12_nodup rfl
    (fun x hx => pairMap_mem q hx)
    (fun x hx y hy h => pairMap_inj q hx hy h)
  rw [hbij, Bool.xor_comm]

theorem sign_id : Perm12.id.sign = false := by
  unfold sign
  have hfalse : ∀ l : List (Fin 12 × Fin 12), (∀ ij ∈ l, ij.1.1 < ij.2.1) →
      xorFold l (invBit Perm12.id) = false := by
    intro l hl
    induction l with
    | nil => rfl
    | cons ij xs ih =>
      rw [xorFold_cons, ih (fun x hx => hl x (List.mem_cons_of_mem ij hx))]
      have hlt : ij.1.1 < ij.2.1 := hl ij List.mem_cons_self
      have hbit : invBit Perm12.id ij = false := by
        unfold invBit id
        exact decide_eq_false (by change ¬ (ij.2.1 < ij.1.1); omega)
      rw [hbit]; rfl
  exact hfalse pairs12 (fun ij hij => (mem_pairs12_iff ij).mp hij)

theorem sign_inv (p : Perm12) : p.inv.sign = p.sign := by
  have hc : p.comp p.inv = Perm12.id := by
    cases p
    simp only [comp, inv, id]
    congr 1 <;> funext x <;> simp_all
  have hs := congrArg sign hc
  rw [sign_comp, sign_id] at hs
  cases hp : p.sign <;> cases hi : p.inv.sign <;> simp_all

/-- Inversion parity of a list of natural numbers. -/
def listParity : List Nat → Bool
  | [] => false
  | x :: xs =>
    let inv := xs.foldl (fun acc y => if y < x then !acc else acc) false
    xor inv (listParity xs)

/-- Fast 12-point parity via `listParity` (calls `f` only 12 times). -/
def fastSign (f : Fin 12 → Fin 12) : Bool :=
  listParity
    [(f ⟨0, by decide⟩).1, (f ⟨1, by decide⟩).1, (f ⟨2, by decide⟩).1,
     (f ⟨3, by decide⟩).1, (f ⟨4, by decide⟩).1, (f ⟨5, by decide⟩).1,
     (f ⟨6, by decide⟩).1, (f ⟨7, by decide⟩).1, (f ⟨8, by decide⟩).1,
     (f ⟨9, by decide⟩).1, (f ⟨10, by decide⟩).1, (f ⟨11, by decide⟩).1]

private theorem pairs12_eq_explicit :
    pairs12 =
      [(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨0, by decide⟩, ⟨2, by decide⟩),
       (⟨0, by decide⟩, ⟨3, by decide⟩), (⟨0, by decide⟩, ⟨4, by decide⟩),
       (⟨0, by decide⟩, ⟨5, by decide⟩), (⟨0, by decide⟩, ⟨6, by decide⟩),
       (⟨0, by decide⟩, ⟨7, by decide⟩), (⟨0, by decide⟩, ⟨8, by decide⟩),
       (⟨0, by decide⟩, ⟨9, by decide⟩), (⟨0, by decide⟩, ⟨10, by decide⟩),
       (⟨0, by decide⟩, ⟨11, by decide⟩),
       (⟨1, by decide⟩, ⟨2, by decide⟩), (⟨1, by decide⟩, ⟨3, by decide⟩),
       (⟨1, by decide⟩, ⟨4, by decide⟩), (⟨1, by decide⟩, ⟨5, by decide⟩),
       (⟨1, by decide⟩, ⟨6, by decide⟩), (⟨1, by decide⟩, ⟨7, by decide⟩),
       (⟨1, by decide⟩, ⟨8, by decide⟩), (⟨1, by decide⟩, ⟨9, by decide⟩),
       (⟨1, by decide⟩, ⟨10, by decide⟩), (⟨1, by decide⟩, ⟨11, by decide⟩),
       (⟨2, by decide⟩, ⟨3, by decide⟩), (⟨2, by decide⟩, ⟨4, by decide⟩),
       (⟨2, by decide⟩, ⟨5, by decide⟩), (⟨2, by decide⟩, ⟨6, by decide⟩),
       (⟨2, by decide⟩, ⟨7, by decide⟩), (⟨2, by decide⟩, ⟨8, by decide⟩),
       (⟨2, by decide⟩, ⟨9, by decide⟩), (⟨2, by decide⟩, ⟨10, by decide⟩),
       (⟨2, by decide⟩, ⟨11, by decide⟩),
       (⟨3, by decide⟩, ⟨4, by decide⟩), (⟨3, by decide⟩, ⟨5, by decide⟩),
       (⟨3, by decide⟩, ⟨6, by decide⟩), (⟨3, by decide⟩, ⟨7, by decide⟩),
       (⟨3, by decide⟩, ⟨8, by decide⟩), (⟨3, by decide⟩, ⟨9, by decide⟩),
       (⟨3, by decide⟩, ⟨10, by decide⟩), (⟨3, by decide⟩, ⟨11, by decide⟩),
       (⟨4, by decide⟩, ⟨5, by decide⟩), (⟨4, by decide⟩, ⟨6, by decide⟩),
       (⟨4, by decide⟩, ⟨7, by decide⟩), (⟨4, by decide⟩, ⟨8, by decide⟩),
       (⟨4, by decide⟩, ⟨9, by decide⟩), (⟨4, by decide⟩, ⟨10, by decide⟩),
       (⟨4, by decide⟩, ⟨11, by decide⟩),
       (⟨5, by decide⟩, ⟨6, by decide⟩), (⟨5, by decide⟩, ⟨7, by decide⟩),
       (⟨5, by decide⟩, ⟨8, by decide⟩), (⟨5, by decide⟩, ⟨9, by decide⟩),
       (⟨5, by decide⟩, ⟨10, by decide⟩), (⟨5, by decide⟩, ⟨11, by decide⟩),
       (⟨6, by decide⟩, ⟨7, by decide⟩), (⟨6, by decide⟩, ⟨8, by decide⟩),
       (⟨6, by decide⟩, ⟨9, by decide⟩), (⟨6, by decide⟩, ⟨10, by decide⟩),
       (⟨6, by decide⟩, ⟨11, by decide⟩),
       (⟨7, by decide⟩, ⟨8, by decide⟩), (⟨7, by decide⟩, ⟨9, by decide⟩),
       (⟨7, by decide⟩, ⟨10, by decide⟩), (⟨7, by decide⟩, ⟨11, by decide⟩),
       (⟨8, by decide⟩, ⟨9, by decide⟩), (⟨8, by decide⟩, ⟨10, by decide⟩),
       (⟨8, by decide⟩, ⟨11, by decide⟩),
       (⟨9, by decide⟩, ⟨10, by decide⟩), (⟨9, by decide⟩, ⟨11, by decide⟩),
       (⟨10, by decide⟩, ⟨11, by decide⟩)] := by
  decide

private theorem listParity_cons_eq_xorFold (a : Nat) (l : List Nat) :
    listParity (a :: l) = xor (xorFold l (fun y => decide (y < a))) (listParity l) := by
  have hgen : ∀ (l : List Nat) (init : Bool),
      l.foldl (fun acc y => if y < a then !acc else acc) init =
      l.foldl (fun acc y => xor acc (decide (y < a))) init := by
    intro l
    induction l with
    | nil => intro init; rfl
    | cons y ys ih =>
      intro init
      simp only [List.foldl_cons]
      by_cases hy : y < a
      · simp only [hy, ite_true, decide_true, Bool.xor_true]; exact ih (!init)
      · simp only [hy, ite_false, decide_false, Bool.xor_false]; exact ih init
  change xor (l.foldl (fun acc y => if y < a then !acc else acc) false) (listParity l) =
         xor (l.foldl (fun acc y => xor acc (decide (y < a))) false) (listParity l)
  rw [hgen l false]

theorem sign_eq_fastSign (p : Perm12) : p.sign = fastSign p.toFun := by
  unfold sign fastSign
  rw [pairs12_eq_explicit]
  repeat rw [listParity_cons_eq_xorFold]
  repeat rw [xorFold_cons]
  simp only [listParity, xorFold, List.foldl_nil, Bool.xor_false, Bool.xor_assoc, invBit]
  rfl

/-! ### Action of `Perm12` on `Subset 12`, `KSubset 12 6`, and 12-bit Masks -/

/-- Apply permutation `p` to a 12-bit mask `m`. -/
def actMask (p : Perm12) (m : Nat) : Nat :=
  (List.finRange 12).foldl (fun acc i =>
    if (m >>> i.1) % 2 == 1 then acc ||| (1 <<< (p.toFun i).1) else acc) 0

/-- Apply permutation `p` to a `Subset 12` (so `i ∈ p(S) ↔ p⁻¹(i) ∈ S`). -/
def actSubset (p : Perm12) (s : Subset 12) : Subset 12 :=
  Subset.ofNat 12 (actMask p s.toNat)

theorem actMask_lt_4096 (p : Perm12) (m : Nat) : actMask p m < 4096 := by
  unfold actMask
  have hgen : ∀ (l : List (Fin 12)) (acc : Nat), acc < 4096 →
      l.foldl (fun a i => if (m >>> i.1) % 2 == 1 then a ||| (1 <<< (p.toFun i).1) else a) acc < 4096 := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons i xs ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      apply ih
      split
      · have hbit : 1 <<< (p.toFun i).1 < 4096 := by
          have hi := (p.toFun i).2
          rw [Nat.shiftLeft_eq, Nat.one_mul]
          exact Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) hi) (by decide)
        exact Nat.or_lt_two_pow (n := 12) hacc hbit
      · exact hacc
  exact hgen (List.finRange 12) 0 (by decide)

theorem toNat_ofNat_lt_4096 {m : Nat} (hm : m < 4096) :
    (Subset.ofNat 12 m).toNat = m := by
  have h : ∀ (n k : Nat), k < 2 ^ n → (Subset.ofNat n k).toNat = k := by
    intro n
    induction n with
    | zero => intro k hk; simp [Subset.ofNat, Subset.toNat]; omega
    | succ n ih =>
      intro k hk
      have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
      have hdiv : k / 2 < 2 ^ n := by omega
      have hrec := ih (k / 2) hdiv
      simp only [Subset.ofNat, Subset.toNat]
      by_cases hmod : k % 2 = 1
      · simp [hmod, hrec]; omega
      · have hmod0 : k % 2 = 0 := by omega
        simp [hmod0, hrec]; omega
  exact h 12 m hm

theorem toNat_actSubset (p : Perm12) (s : Subset 12) :
    (actSubset p s).toNat = actMask p s.toNat :=
  toNat_ofNat_lt_4096 (actMask_lt_4096 p s.toNat)

private theorem testBit_foldl_or (p : Perm12) (m : Nat) (j : Fin 12) :
    ∀ (l : List (Fin 12)) (acc : Nat),
      ((l.foldl (fun a i => if (m >>> i.1) % 2 == 1 then a ||| (1 <<< (p.toFun i).1) else a) acc) >>> j.1) % 2 = 1 ↔
      ((acc >>> j.1) % 2 = 1 ∨ ∃ i ∈ l, (m >>> i.1) % 2 = 1 ∧ p.toFun i = j)
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons]
    rw [testBit_foldl_or p m j xs]
    by_cases hx : (m >>> x.1) % 2 = 1
    · simp only [hx, beq_self_eq_true, ite_true]
      have hor : ((acc ||| (1 <<< (p.toFun x).1)) >>> j.1) % 2 = 1 ↔
          ((acc >>> j.1) % 2 = 1 ∨ p.toFun x = j) := by
        have htb := Nat.testBit_or acc (1 <<< (p.toFun x).1) j.1
        have h1 : ∀ a : Nat, a.testBit j.1 = ((a >>> j.1) % 2 == 1) := by
          intro a; simp [Nat.testBit]
        have hbit1 : (1 <<< (p.toFun x).1).testBit j.1 = decide (p.toFun x = j) := by
          rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
          by_cases hpx : p.toFun x = j
          · simp [hpx]
          · have hne : (p.toFun x).1 ≠ j.1 := fun hv => hpx (Fin.ext hv)
            simp [hpx, hne]
        rw [h1, h1, hbit1] at htb
        constructor
        · intro h
          have : (((acc ||| 1 <<< (p.toFun x).1) >>> j.1) % 2 == 1) = true := by simp [h]
          rw [htb, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
          exact this
        · intro h
          have : (((acc >>> j.1) % 2 == 1) || decide (p.toFun x = j)) = true := by
            rw [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; exact h
          rw [← htb, beq_iff_eq] at this
          exact this
      rw [hor]
      constructor
      · rintro ((hacc | hpx) | ⟨i, hi, hmi, hpi⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨x, List.mem_cons_self, hx, hpx⟩
        · exact Or.inr ⟨i, List.mem_cons_of_mem x hi, hmi, hpi⟩
      · rintro (hacc | ⟨i, hi, hmi, hpi⟩)
        · exact Or.inl (Or.inl hacc)
        · rcases List.mem_cons.mp hi with rfl | hi'
          · exact Or.inl (Or.inr hpi)
          · exact Or.inr ⟨i, hi', hmi, hpi⟩
    · have hxf : ((m >>> x.1) % 2 == 1) = false := by
        cases h : ((m >>> x.1) % 2 == 1)
        · rfl
        · exact absurd (beq_iff_eq.mp h) hx
      simp only [hxf, Bool.false_eq_true, ite_false]
      constructor
      · rintro (hacc | ⟨i, hi, hmi, hpi⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨i, List.mem_cons_of_mem x hi, hmi, hpi⟩
      · rintro (hacc | ⟨i, hi, hmi, hpi⟩)
        · exact Or.inl hacc
        · rcases List.mem_cons.mp hi with rfl | hi'
          · exact absurd hmi hx
          · exact Or.inr ⟨i, hi', hmi, hpi⟩

theorem actMask_bit (p : Perm12) (m : Nat) (j : Fin 12) :
    ((actMask p m) >>> j.1) % 2 = 1 ↔ (m >>> (p.invFun j).1) % 2 = 1 := by
  unfold actMask
  rw [testBit_foldl_or]
  constructor
  · rintro (h0 | ⟨i, _, hmi, hpi⟩)
    · simp at h0
    · have : i = p.invFun j := by rw [← hpi, p.left_inv]
      rwa [← this]
  · intro hm
    exact Or.inr ⟨p.invFun j, List.mem_finRange _, hm, p.right_inv j⟩

theorem actMask_comp (p q : Perm12) (m : Nat) :
    actMask (p.comp q) m = actMask p (actMask q m) := by
  have h1 := actMask_lt_4096 (p.comp q) m
  have h2 := actMask_lt_4096 p (actMask q m)
  rw [← toNat_ofNat_lt_4096 h1, ← toNat_ofNat_lt_4096 h2]
  congr 1
  apply Subset.ext
  intro j
  rw [mem_eq_testBit, mem_eq_testBit, toNat_ofNat_lt_4096 h1, toNat_ofNat_lt_4096 h2]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, actMask_bit]
  rfl

theorem actMask_id {m : Nat} (hm : m < 4096) : actMask Perm12.id m = m := by
  have h1 := actMask_lt_4096 Perm12.id m
  have hsub : Subset.ofNat 12 (actMask Perm12.id m) = Subset.ofNat 12 m := by
    apply Subset.ext
    intro j
    rw [mem_eq_testBit, mem_eq_testBit, toNat_ofNat_lt_4096 h1, toNat_ofNat_lt_4096 hm]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, actMask_bit]
    rfl
  have := congrArg Subset.toNat hsub
  rwa [toNat_ofNat_lt_4096 h1, toNat_ofNat_lt_4096 hm] at this

theorem actMask_inv_left (p : Perm12) {m : Nat} (hm : m < 4096) :
    actMask p.inv (actMask p m) = m := by
  rw [← actMask_comp]
  have hid : p.inv.comp p = Perm12.id := by
    cases p
    simp only [comp, inv, id]
    congr 1 <;> funext x <;> simp_all
  rw [hid, actMask_id hm]

theorem actMask_card (p : Perm12) (s : Subset 12) :
    (actSubset p s).card = s.card := by
  have herase_len : ∀ (f : Fin 12 → Bool) (l' : List (Fin 12)) (a : Fin 12),
      l'.Nodup → a ∈ l' →
      (l'.filter f).length = (if f a then 1 else 0) + ((l'.erase a).filter f).length := by
    intro f l' a
    induction l' with
    | nil => intro _ ha; nomatch ha
    | cons y ys ihy =>
      intro hnd' ha
      rw [List.nodup_cons] at hnd'
      by_cases hya : y = a
      · subst hya
        simp only [List.erase_cons_head, List.filter_cons]
        cases f y <;> simp [Nat.add_comm]
      · have hbeq : (y == a) = false := beq_false_of_ne hya
        have hmem' : a ∈ ys := (List.mem_cons.mp ha).resolve_left (Ne.symm hya)
        have hrec := ihy hnd'.2 hmem'
        simp only [List.erase_cons, hbeq, Bool.false_eq_true, ite_false, List.filter_cons]
        cases f y <;> simp [hrec] <;> omega
  have hcount : ∀ (l : List (Fin 12)) (f : Fin 12 → Bool) {l' : List (Fin 12)},
      l.Nodup → l'.Nodup → l.length = l'.length →
      (∀ x ∈ l, p.toFun x ∈ l') →
      (l.filter (fun x => f (p.toFun x))).length = (l'.filter f).length := by
    intro l f
    induction l with
    | nil =>
      intro l' _ _ hlen _
      cases l' with
      | nil => rfl
      | cons _ _ => simp at hlen
    | cons x xs ih =>
      intro l' hnd hnd' hlen hmem
      rw [List.nodup_cons] at hnd
      have hpx : p.toFun x ∈ l' := hmem x List.mem_cons_self
      rw [List.filter_cons, herase_len f l' (p.toFun x) hnd' hpx]
      have hrec := ih (l' := l'.erase (p.toFun x)) hnd.2 (hnd'.erase _)
        (by rw [List.length_erase_of_mem hpx]; simp only [List.length_cons] at hlen; omega)
        (fun y hy => (List.mem_erase_of_ne (fun h => hnd.1 (by rw [← p.injective h]; exact hy))).mpr
          (hmem y (List.mem_cons_of_mem x hy)))
      cases f (p.toFun x) <;> simp [hrec, Nat.add_comm]
  have hcard_eq : ∀ {n : Nat} (u : Subset n),
      u.card = ((List.finRange n).filter (fun i => u.mem i)).length := by
    intro n
    induction n with
    | zero => intro u; cases u; rfl
    | succ n ih =>
      intro u
      cases u with
      | cons b t =>
        rw [List.finRange_succ, List.filter_cons]
        have hmap : ((List.finRange n).map Fin.succ).filter (fun i => (Subset.cons b t).mem i) =
            ((List.finRange n).filter (fun i => t.mem i)).map Fin.succ := by
          clear ih
          induction (List.finRange n) with
          | nil => rfl
          | cons a as iha =>
            have hm : (Subset.cons b t).mem a.succ = t.mem a := rfl
            simp only [List.map_cons, List.filter_cons, hm]
            cases t.mem a <;> simp [iha]
        have h0 : (Subset.cons b t).mem 0 = b := rfl
        rw [h0, hmap]
        cases b <;> simp [List.length_map, ← ih t]
  rw [hcard_eq (actSubset p s), hcard_eq s]
  have hmem_act : ∀ i : Fin 12, (actSubset p s).mem (p.toFun i) = s.mem i := by
    intro i
    rw [mem_eq_testBit, mem_eq_testBit, toNat_actSubset]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, actMask_bit, p.left_inv]
  have hfilt : ((List.finRange 12).filter (fun i => s.mem i)).length =
      ((List.finRange 12).filter (fun i => (actSubset p s).mem (p.toFun i))).length := by
    congr 1
    apply List.filter_congr
    intro i _
    exact (hmem_act i).symm
  rw [hfilt]
  exact (hcount (List.finRange 12) (fun j => (actSubset p s).mem j)
    (List.nodup_finRange 12) (List.nodup_finRange 12) rfl
    (fun _ _ => List.mem_finRange _)).symm

/-- Action of `p : Perm12` on `KSubset 12 6`. -/
def actKSubset (p : Perm12) (S : KSubset 12 6) : KSubset 12 6 :=
  ⟨actSubset p S.1, by rw [actMask_card, S.2]⟩

theorem actKSubset_comp (p q : Perm12) (S : KSubset 12 6) :
    actKSubset (p.comp q) S = actKSubset p (actKSubset q S) := by
  apply Subtype.ext
  apply Subset.toNat_injective
  simp only [actKSubset, toNat_actSubset, actMask_comp]

theorem actKSubset_inv_left (p : Perm12) (S : KSubset 12 6) :
    actKSubset p.inv (actKSubset p S) = S := by
  apply Subtype.ext
  apply Subset.toNat_injective
  simp only [actKSubset, toNat_actSubset, actMask_inv_left p S.1.toNat_lt]

/-- Image of a design `B` under `p : Perm12`: `S ∈ p(B) ↔ p⁻¹(S) ∈ B`. -/
def imageDesign (p : Perm12) (B : KSubset 12 6 → Prop) : KSubset 12 6 → Prop :=
  fun S => B (actKSubset p.inv S)

theorem imageDesign_mem (p : Perm12) (B : KSubset 12 6 → Prop) (S : KSubset 12 6) :
    imageDesign p B (actKSubset p S) ↔ B S := by
  simp [imageDesign, actKSubset_inv_left]

end Perm12

/-! ## Explicit Disjoint Pair of Witt Designs (`D(5, 6, 12) ≥ 2`) -/

/-- Build a `Fin 12 → Fin 12` function from a 12-element list of naturals. -/
def funOfList12 (l : List Nat) (x : Fin 12) : Fin 12 :=
  let v := l.getD x.1 0
  if h : v < 12 then ⟨v, h⟩ else ⟨0, by decide⟩

/-- Explicit odd permutation `tau0` fixing `{0, 1, 2, 3, 4}` such that `tau0(W_12)` is
completely disjoint from `W_12`. -/
def tau0List : List Nat := [0, 1, 2, 3, 4, 5, 7, 8, 11, 10, 6, 9]
def tau0InvList : List Nat := [0, 1, 2, 3, 4, 5, 10, 6, 7, 11, 9, 8]

def tau0 : Perm12 where
  toFun := funOfList12 tau0List
  invFun := funOfList12 tau0InvList
  left_inv := by decide
  right_inv := by decide

theorem tau0_sign_odd : tau0.sign = true := by
  rw [Perm12.sign_eq_fastSign]
  decide

private theorem tau0_disjoint_range :
    checkRange (fun m => !isW12Mask m || !isW12Mask (tau0.actMask m)) 12 0 = true := by
  decide

/-- Two completely disjoint `S(5, 6, 12)` designs exist on `Fin 12`: `W_12` and `tau0(W_12)`. -/
theorem w12_two_disjoint_exist :
    ∃ p : Perm12,
      (∀ S : KSubset 12 6, ¬ (w12Design S ∧ Perm12.imageDesign p w12Design S)) := by
  refine ⟨tau0, fun S ⟨h₁, h₂⟩ => ?_⟩
  have hm := checkRange_sound tau0_disjoint_range
    (Nat.zero_le _) (Perm12.actKSubset tau0.inv S).1.toNat_lt
  simp only [w12Design, Perm12.imageDesign] at h₁ h₂
  rw [h₂, Bool.not_true, Bool.false_or] at hm
  have hback : tau0.actMask (Perm12.actKSubset tau0.inv S).1.toNat = S.1.toNat := by
    have hact := Perm12.actKSubset_inv_left tau0.inv S
    have hinv : tau0.inv.inv = tau0 := by cases tau0; rfl
    rw [hinv] at hact
    have ht := congrArg (fun X : KSubset 12 6 => X.1.toNat) hact
    simpa [Perm12.actKSubset, Perm12.toNat_actSubset] using ht
  rw [hback, h₁] at hm
  exact Bool.noConfusion hm

/-! ## 50-Element Schreier Stabilizer Chain of `M_12 = Aut(W_12) ≤ A_12` -/

/-- Level 0 of the `M_12` stabilizer chain: maps `j ↦ 0` for `j ∈ {0..11}`. -/
def stabL0 : List (List Nat) :=
  [ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    [1, 0, 2, 3, 4, 8, 10, 9, 5, 7, 6, 11],
    [1, 2, 0, 3, 4, 7, 5, 6, 10, 8, 9, 11],
    [1, 2, 3, 0, 4, 5, 7, 8, 9, 6, 10, 11],
    [1, 2, 3, 4, 0, 9, 6, 10, 5, 7, 8, 11],
    [1, 2, 3, 4, 8, 0, 10, 5, 7, 6, 11, 9],
    [1, 2, 3, 4, 5, 7, 0, 9, 11, 8, 10, 6],
    [1, 2, 3, 4, 7, 6, 8, 0, 9, 11, 5, 10],
    [1, 2, 3, 4, 6, 10, 11, 8, 0, 9, 7, 5],
    [1, 2, 3, 4, 10, 5, 9, 11, 8, 0, 6, 7],
    [1, 2, 3, 4, 9, 11, 7, 6, 10, 5, 0, 8],
    [1, 2, 3, 4, 11, 8, 5, 7, 6, 10, 9, 0] ]

/-- Level 1 of the `M_12` stabilizer chain: fixes `0`, maps `j ↦ 1` for `j ∈ {1..11}`. -/
def stabL1 : List (List Nat) :=
  [ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    [0, 2, 1, 3, 4, 9, 8, 10, 6, 5, 7, 11],
    [0, 2, 3, 1, 4, 8, 9, 5, 7, 10, 6, 11],
    [0, 2, 3, 4, 1, 7, 10, 6, 8, 9, 5, 11],
    [0, 2, 3, 4, 5, 1, 6, 8, 9, 10, 11, 7],
    [0, 2, 3, 4, 8, 9, 1, 7, 11, 5, 6, 10],
    [0, 2, 3, 4, 9, 10, 5, 1, 7, 11, 8, 6],
    [0, 2, 3, 4, 10, 6, 11, 5, 1, 7, 9, 8],
    [0, 2, 3, 4, 6, 8, 7, 11, 5, 1, 10, 9],
    [0, 2, 3, 4, 7, 11, 9, 10, 6, 8, 1, 5],
    [0, 2, 3, 4, 11, 5, 8, 9, 10, 6, 7, 1] ]

/-- Level 2 of the `M_12` stabilizer chain: fixes `0, 1`, maps `j ↦ 2` for `j ∈ {2..11}`. -/
def stabL2 : List (List Nat) :=
  [ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    [0, 1, 3, 2, 4, 6, 5, 9, 10, 7, 8, 11],
    [0, 1, 3, 4, 2, 10, 7, 8, 6, 5, 9, 11],
    [0, 1, 3, 4, 9, 2, 8, 6, 5, 7, 11, 10],
    [0, 1, 3, 4, 6, 5, 2, 10, 11, 9, 8, 7],
    [0, 1, 3, 4, 5, 7, 9, 2, 10, 11, 6, 8],
    [0, 1, 3, 4, 7, 8, 11, 9, 2, 10, 5, 6],
    [0, 1, 3, 4, 8, 6, 10, 11, 9, 2, 7, 5],
    [0, 1, 3, 4, 10, 11, 5, 7, 8, 6, 2, 9],
    [0, 1, 3, 4, 11, 9, 6, 5, 7, 8, 10, 2] ]

/-- Level 3 of the `M_12` stabilizer chain: fixes `0, 1, 2`, maps `j ↦ 3` for `j ∈ {3..11}`. -/
def stabL3 : List (List Nat) :=
  [ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    [0, 1, 2, 4, 3, 8, 9, 10, 5, 6, 7, 11],
    [0, 1, 2, 4, 7, 3, 10, 5, 6, 9, 11, 8],
    [0, 1, 2, 4, 5, 6, 3, 8, 11, 7, 10, 9],
    [0, 1, 2, 4, 6, 9, 7, 3, 8, 11, 5, 10],
    [0, 1, 2, 4, 9, 10, 11, 7, 3, 8, 6, 5],
    [0, 1, 2, 4, 10, 5, 8, 11, 7, 3, 9, 6],
    [0, 1, 2, 4, 8, 11, 6, 9, 10, 5, 3, 7],
    [0, 1, 2, 4, 11, 7, 5, 6, 9, 10, 8, 3] ]

/-- Level 4 of the `M_12` stabilizer chain: fixes `0, 1, 2, 3`, maps `j ↦ 4` for `j ∈ {4..11}`. -/
def stabL4 : List (List Nat) :=
  [ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    [0, 1, 2, 3, 10, 4, 7, 8, 9, 6, 11, 5],
    [0, 1, 2, 3, 8, 9, 4, 5, 11, 10, 7, 6],
    [0, 1, 2, 3, 9, 6, 10, 4, 5, 11, 8, 7],
    [0, 1, 2, 3, 6, 7, 11, 10, 4, 5, 9, 8],
    [0, 1, 2, 3, 7, 8, 5, 11, 10, 4, 6, 9],
    [0, 1, 2, 3, 5, 11, 9, 6, 7, 8, 4, 10],
    [0, 1, 2, 3, 11, 10, 8, 9, 6, 7, 5, 4] ]

/-- Inverse lists for Level 0..4 of the `M_12` stabilizer chain. -/
def stabInvL0 : List (List Nat) :=
  [ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    [1, 0, 2, 3, 4, 8, 10, 9, 5, 7, 6, 11],
    [2, 0, 1, 3, 4, 6, 7, 5, 9, 10, 8, 11],
    [3, 0, 1, 2, 4, 5, 9, 6, 7, 8, 10, 11],
    [4, 0, 1, 2, 3, 8, 6, 9, 10, 5, 7, 11],
    [5, 0, 1, 2, 3, 7, 9, 8, 4, 11, 6, 10],
    [6, 0, 1, 2, 3, 4, 11, 5, 9, 7, 10, 8],
    [7, 0, 1, 2, 3, 10, 5, 4, 6, 8, 11, 9],
    [8, 0, 1, 2, 3, 11, 4, 10, 7, 9, 5, 6],
    [9, 0, 1, 2, 3, 5, 10, 11, 8, 6, 4, 7],
    [10, 0, 1, 2, 3, 9, 7, 6, 11, 4, 8, 5],
    [11, 0, 1, 2, 3, 6, 8, 7, 5, 10, 9, 4] ]

def stabInvL1 : List (List Nat) :=
  [ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    [0, 2, 1, 3, 4, 9, 8, 10, 6, 5, 7, 11],
    [0, 3, 1, 2, 4, 7, 10, 8, 5, 6, 9, 11],
    [0, 4, 1, 2, 3, 10, 7, 5, 8, 9, 6, 11],
    [0, 5, 1, 2, 3, 4, 6, 11, 7, 8, 9, 10],
    [0, 6, 1, 2, 3, 9, 10, 7, 4, 5, 11, 8],
    [0, 7, 1, 2, 3, 6, 11, 8, 10, 4, 5, 9],
    [0, 8, 1, 2, 3, 7, 5, 9, 11, 10, 4, 6],
    [0, 9, 1, 2, 3, 8, 4, 6, 5, 11, 10, 7],
    [0, 10, 1, 2, 3, 11, 8, 4, 9, 6, 7, 5],
    [0, 11, 1, 2, 3, 5, 9, 10, 6, 7, 8, 4] ]

def stabInvL2 : List (List Nat) :=
  [ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    [0, 1, 3, 2, 4, 6, 5, 9, 10, 7, 8, 11],
    [0, 1, 4, 2, 3, 9, 8, 6, 7, 10, 5, 11],
    [0, 1, 5, 2, 3, 8, 7, 9, 6, 4, 11, 10],
    [0, 1, 6, 2, 3, 5, 4, 11, 10, 9, 7, 8],
    [0, 1, 7, 2, 3, 4, 10, 5, 11, 6, 8, 9],
    [0, 1, 8, 2, 3, 10, 11, 4, 5, 7, 9, 6],
    [0, 1, 9, 2, 3, 11, 5, 10, 4, 8, 6, 7],
    [0, 1, 10, 2, 3, 6, 9, 7, 8, 11, 4, 5],
    [0, 1, 11, 2, 3, 7, 6, 8, 9, 5, 10, 4] ]

def stabInvL3 : List (List Nat) :=
  [ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    [0, 1, 2, 4, 3, 8, 9, 10, 5, 6, 7, 11],
    [0, 1, 2, 5, 3, 7, 8, 4, 11, 9, 6, 10],
    [0, 1, 2, 6, 3, 4, 5, 9, 7, 11, 10, 8],
    [0, 1, 2, 7, 3, 10, 4, 6, 8, 5, 11, 9],
    [0, 1, 2, 8, 3, 11, 10, 7, 9, 4, 5, 6],
    [0, 1, 2, 9, 3, 5, 11, 8, 6, 10, 4, 7],
    [0, 1, 2, 10, 3, 9, 6, 11, 4, 7, 8, 5],
    [0, 1, 2, 11, 3, 6, 7, 5, 10, 8, 9, 4] ]

def stabInvL4 : List (List Nat) :=
  [ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    [0, 1, 2, 3, 5, 11, 9, 6, 7, 8, 4, 10],
    [0, 1, 2, 3, 6, 7, 11, 10, 4, 5, 9, 8],
    [0, 1, 2, 3, 7, 8, 5, 11, 10, 4, 6, 9],
    [0, 1, 2, 3, 8, 9, 4, 5, 11, 10, 7, 6],
    [0, 1, 2, 3, 9, 6, 10, 4, 5, 11, 8, 7],
    [0, 1, 2, 3, 10, 4, 7, 8, 9, 6, 11, 5],
    [0, 1, 2, 3, 11, 10, 8, 9, 6, 7, 5, 4] ]

/-- Lookup level `k : Fin 5` and index `j : Fin 12` in the stabilizer chain. -/
def stabList (k : Fin 5) (j : Fin 12) : List Nat :=
  let lvl := match k.1 with
    | 0 => stabL0
    | 1 => stabL1
    | 2 => stabL2
    | 3 => stabL3
    | _ => stabL4
  lvl.getD j.1 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]

/-- Lookup inverse level `k : Fin 5` and index `j : Fin 12` in the stabilizer chain. -/
def stabInvList (k : Fin 5) (j : Fin 12) : List Nat :=
  let lvl := match k.1 with
    | 0 => stabInvL0
    | 1 => stabInvL1
    | 2 => stabInvL2
    | 3 => stabInvL3
    | _ => stabInvL4
  lvl.getD j.1 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]

private theorem stab_left_inv :
    ∀ (k : Fin 5) (j x : Fin 12),
      funOfList12 (stabInvList k j) (funOfList12 (stabList k j) x) = x := by
  decide

private theorem stab_right_inv :
    ∀ (k : Fin 5) (j x : Fin 12),
      funOfList12 (stabList k j) (funOfList12 (stabInvList k j) x) = x := by
  decide

/-- The `(k, j)`-th stabilizer-chain element as a `Perm12`. -/
def stabPerm (k : Fin 5) (j : Fin 12) : Perm12 where
  toFun := funOfList12 (stabList k j)
  invFun := funOfList12 (stabInvList k j)
  left_inv := stab_left_inv k j
  right_inv := stab_right_inv k j

/-- Level-wise kernel verification of parity, prefix fixing, and target mapping. -/
private theorem stabL_props_0 :
    ∀ j : Fin 12,
      Perm12.fastSign (stabPerm ⟨0, by decide⟩ j).toFun = false ∧
      (∀ i : Fin 12, i.1 < 0 → (stabPerm ⟨0, by decide⟩ j).toFun i = i) ∧
      (0 ≤ j.1 → (stabPerm ⟨0, by decide⟩ j).toFun j = ⟨0, by decide⟩) := by decide

private theorem stabL_props_1 :
    ∀ j : Fin 12,
      Perm12.fastSign (stabPerm ⟨1, by decide⟩ j).toFun = false ∧
      (∀ i : Fin 12, i.1 < 1 → (stabPerm ⟨1, by decide⟩ j).toFun i = i) ∧
      (1 ≤ j.1 → (stabPerm ⟨1, by decide⟩ j).toFun j = ⟨1, by decide⟩) := by decide

private theorem stabL_props_2 :
    ∀ j : Fin 12,
      Perm12.fastSign (stabPerm ⟨2, by decide⟩ j).toFun = false ∧
      (∀ i : Fin 12, i.1 < 2 → (stabPerm ⟨2, by decide⟩ j).toFun i = i) ∧
      (2 ≤ j.1 → (stabPerm ⟨2, by decide⟩ j).toFun j = ⟨2, by decide⟩) := by decide

private theorem stabL_props_3 :
    ∀ j : Fin 12,
      Perm12.fastSign (stabPerm ⟨3, by decide⟩ j).toFun = false ∧
      (∀ i : Fin 12, i.1 < 3 → (stabPerm ⟨3, by decide⟩ j).toFun i = i) ∧
      (3 ≤ j.1 → (stabPerm ⟨3, by decide⟩ j).toFun j = ⟨3, by decide⟩) := by decide

private theorem stabL_props_4 :
    ∀ j : Fin 12,
      Perm12.fastSign (stabPerm ⟨4, by decide⟩ j).toFun = false ∧
      (∀ i : Fin 12, i.1 < 4 → (stabPerm ⟨4, by decide⟩ j).toFun i = i) ∧
      (4 ≤ j.1 → (stabPerm ⟨4, by decide⟩ j).toFun j = ⟨4, by decide⟩) := by decide

private theorem stabPerm_props (k : Fin 5) (j : Fin 12) :
    Perm12.fastSign (stabPerm k j).toFun = false ∧
    (∀ i : Fin 12, i.1 < k.1 → (stabPerm k j).toFun i = i) ∧
    (k.1 ≤ j.1 → (stabPerm k j).toFun j = ⟨k.1, Nat.lt_trans k.2 (by decide)⟩) := by
  rcases k with ⟨v, hv⟩
  have hv_cases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
  rcases hv_cases with rfl | rfl | rfl | rfl | rfl
  · exact stabL_props_0 j
  · exact stabL_props_1 j
  · exact stabL_props_2 j
  · exact stabL_props_3 j
  · exact stabL_props_4 j

private theorem stabPerm_sign (k : Fin 5) (j : Fin 12) : (stabPerm k j).sign = false := by
  rw [Perm12.sign_eq_fastSign]
  exact (stabPerm_props k j).1

/-- Level-wise kernel verification that every inverse stabilizer-chain element preserves `W_12`. -/
private theorem stabL_inv_w12_0 :
    ∀ j : Fin 12, checkRange (fun m =>
      !isW12Mask m || isW12Mask ((stabPerm ⟨0, by decide⟩ j).inv.actMask m)) 12 0 = true := by decide

private theorem stabL_inv_w12_1 :
    ∀ j : Fin 12, checkRange (fun m =>
      !isW12Mask m || isW12Mask ((stabPerm ⟨1, by decide⟩ j).inv.actMask m)) 12 0 = true := by decide

private theorem stabL_inv_w12_2 :
    ∀ j : Fin 12, checkRange (fun m =>
      !isW12Mask m || isW12Mask ((stabPerm ⟨2, by decide⟩ j).inv.actMask m)) 12 0 = true := by decide

private theorem stabL_inv_w12_3 :
    ∀ j : Fin 12, checkRange (fun m =>
      !isW12Mask m || isW12Mask ((stabPerm ⟨3, by decide⟩ j).inv.actMask m)) 12 0 = true := by decide

private theorem stabL_inv_w12_4 :
    ∀ j : Fin 12, checkRange (fun m =>
      !isW12Mask m || isW12Mask ((stabPerm ⟨4, by decide⟩ j).inv.actMask m)) 12 0 = true := by decide

private theorem stabPerm_inv_preserves_w12 (k : Fin 5) (j : Fin 12) :
    checkRange (fun m =>
      !isW12Mask m || isW12Mask ((stabPerm k j).inv.actMask m)) 12 0 = true := by
  rcases k with ⟨v, hv⟩
  have hv_cases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
  rcases hv_cases with rfl | rfl | rfl | rfl | rfl
  · exact stabL_inv_w12_0 j
  · exact stabL_inv_w12_1 j
  · exact stabL_inv_w12_2 j
  · exact stabL_inv_w12_3 j
  · exact stabL_inv_w12_4 j

private theorem stabPerm_inv_preserves_isW12Mask (k : Fin 5) (j : Fin 12) {m : Nat}
    (hm : m < 4096) (hw : isW12Mask m = true) :
    isW12Mask ((stabPerm k j).inv.actMask m) = true := by
  have h := checkRange_sound (stabPerm_inv_preserves_w12 k j) (Nat.zero_le m) hm
  simp only [hw, Bool.not_true, Bool.false_or] at h
  exact h

private theorem stabPerm_exists (k : Fin 5) (j : Fin 12) :
    ∃ g : Perm12,
      g.sign = false ∧
      (∀ s : Nat, s < 4096 → isW12Mask s = true → isW12Mask (g.inv.actMask s) = true) ∧
      (∀ i : Fin 12, i.1 < k.1 → g.toFun i = i) ∧
      (k.1 ≤ j.1 → g.toFun j = ⟨k.1, Nat.lt_trans k.2 (by decide)⟩) :=
  ⟨stabPerm k j, stabPerm_sign k j, fun _ hs hw => stabPerm_inv_preserves_isW12Mask k j hs hw,
    (stabPerm_props k j).2.1, (stabPerm_props k j).2.2⟩

/-- **5-Transitivity of `M_12 ≤ A_12`**: for any `σ : Perm12`, there exists an even
automorphism `m ∈ M_12 ≤ A_12` such that `m⁻¹` preserves `W_12` and `m ∘ σ` fixes
`{0, 1, 2, 3, 4}` pointwise. -/
theorem exists_even_aut_fixing_prefix (σ : Perm12) :
    ∃ m : Perm12,
      m.sign = false ∧
      (∀ s : Nat, s < 4096 → isW12Mask s = true → isW12Mask (m.inv.actMask s) = true) ∧
      (∀ i : Fin 12, i.1 < 5 → (m.comp σ).toFun i = i) := by
  let f0 : Fin 12 := ⟨0, by decide⟩
  let f1 : Fin 12 := ⟨1, by decide⟩
  let f2 : Fin 12 := ⟨2, by decide⟩
  let f3 : Fin 12 := ⟨3, by decide⟩
  let f4 : Fin 12 := ⟨4, by decide⟩
  obtain ⟨g0, hg0_s, hg0_w, _, hg0_m⟩ := stabPerm_exists ⟨0, by decide⟩ (σ.toFun f0)
  let σ1 := g0.comp σ
  have hσ1_0 : σ1.toFun f0 = f0 := hg0_m (Nat.zero_le _)
  have hσ1_1_ge : 1 ≤ (σ1.toFun f1).1 := by
    cases Nat.lt_or_ge (σ1.toFun f1).1 1 with
    | inl hlt =>
      have h0 : σ1.toFun f1 = f0 := Fin.ext (show (σ1.toFun f1).1 = 0 by omega)
      exact absurd (congrArg Fin.val (σ1.injective (h0.trans hσ1_0.symm))) (by decide)
    | inr hge => exact hge
  obtain ⟨g1, hg1_s, hg1_w, hg1_f, hg1_m⟩ := stabPerm_exists ⟨1, by decide⟩ (σ1.toFun f1)
  let σ2 := g1.comp σ1
  have hσ2_0 : σ2.toFun f0 = f0 := by
    change g1.toFun (σ1.toFun f0) = f0; rw [hσ1_0]; exact hg1_f f0 (by decide)
  have hσ2_1 : σ2.toFun f1 = f1 := hg1_m hσ1_1_ge
  have hσ2_2_ge : 2 ≤ (σ2.toFun f2).1 := by
    cases Nat.lt_or_ge (σ2.toFun f2).1 2 with
    | inl hlt =>
      have hcases : (σ2.toFun f2).1 = 0 ∨ (σ2.toFun f2).1 = 1 := by omega
      rcases hcases with h0 | h1
      · exact absurd (congrArg Fin.val (σ2.injective ((Fin.ext h0).trans hσ2_0.symm))) (by decide)
      · exact absurd (congrArg Fin.val (σ2.injective ((Fin.ext h1).trans hσ2_1.symm))) (by decide)
    | inr hge => exact hge
  obtain ⟨g2, hg2_s, hg2_w, hg2_f, hg2_m⟩ := stabPerm_exists ⟨2, by decide⟩ (σ2.toFun f2)
  let σ3 := g2.comp σ2
  have hσ3_0 : σ3.toFun f0 = f0 := by
    change g2.toFun (σ2.toFun f0) = f0; rw [hσ2_0]; exact hg2_f f0 (by decide)
  have hσ3_1 : σ3.toFun f1 = f1 := by
    change g2.toFun (σ2.toFun f1) = f1; rw [hσ2_1]; exact hg2_f f1 (by decide)
  have hσ3_2 : σ3.toFun f2 = f2 := hg2_m hσ2_2_ge
  have hσ3_3_ge : 3 ≤ (σ3.toFun f3).1 := by
    cases Nat.lt_or_ge (σ3.toFun f3).1 3 with
    | inl hlt =>
      have hcases : (σ3.toFun f3).1 = 0 ∨ (σ3.toFun f3).1 = 1 ∨ (σ3.toFun f3).1 = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · exact absurd (congrArg Fin.val (σ3.injective ((Fin.ext h0).trans hσ3_0.symm))) (by decide)
      · exact absurd (congrArg Fin.val (σ3.injective ((Fin.ext h1).trans hσ3_1.symm))) (by decide)
      · exact absurd (congrArg Fin.val (σ3.injective ((Fin.ext h2).trans hσ3_2.symm))) (by decide)
    | inr hge => exact hge
  obtain ⟨g3, hg3_s, hg3_w, hg3_f, hg3_m⟩ := stabPerm_exists ⟨3, by decide⟩ (σ3.toFun f3)
  let σ4 := g3.comp σ3
  have hσ4_0 : σ4.toFun f0 = f0 := by
    change g3.toFun (σ3.toFun f0) = f0; rw [hσ3_0]; exact hg3_f f0 (by decide)
  have hσ4_1 : σ4.toFun f1 = f1 := by
    change g3.toFun (σ3.toFun f1) = f1; rw [hσ3_1]; exact hg3_f f1 (by decide)
  have hσ4_2 : σ4.toFun f2 = f2 := by
    change g3.toFun (σ3.toFun f2) = f2; rw [hσ3_2]; exact hg3_f f2 (by decide)
  have hσ4_3 : σ4.toFun f3 = f3 := hg3_m hσ3_3_ge
  have hσ4_4_ge : 4 ≤ (σ4.toFun f4).1 := by
    cases Nat.lt_or_ge (σ4.toFun f4).1 4 with
    | inl hlt =>
      have hcases : (σ4.toFun f4).1 = 0 ∨ (σ4.toFun f4).1 = 1 ∨
                    (σ4.toFun f4).1 = 2 ∨ (σ4.toFun f4).1 = 3 := by omega
      rcases hcases with h0 | h1 | h2 | h3
      · exact absurd (congrArg Fin.val (σ4.injective ((Fin.ext h0).trans hσ4_0.symm))) (by decide)
      · exact absurd (congrArg Fin.val (σ4.injective ((Fin.ext h1).trans hσ4_1.symm))) (by decide)
      · exact absurd (congrArg Fin.val (σ4.injective ((Fin.ext h2).trans hσ4_2.symm))) (by decide)
      · exact absurd (congrArg Fin.val (σ4.injective ((Fin.ext h3).trans hσ4_3.symm))) (by decide)
    | inr hge => exact hge
  obtain ⟨g4, hg4_s, hg4_w, hg4_f, hg4_m⟩ := stabPerm_exists ⟨4, by decide⟩ (σ4.toFun f4)
  let m := g4.comp (g3.comp (g2.comp (g1.comp g0)))
  have hcomp_eq : ∀ x : Fin 12, (m.comp σ).toFun x = g4.toFun (σ4.toFun x) := fun _ => rfl
  refine ⟨m, ?_, ?_, ?_⟩
  · show (g4.comp (g3.comp (g2.comp (g1.comp g0)))).sign = false
    rw [Perm12.sign_comp, Perm12.sign_comp, Perm12.sign_comp, Perm12.sign_comp,
      hg0_s, hg1_s, hg2_s, hg3_s, hg4_s]
    rfl
  · intro s hs hws
    have hminv : m.inv = g0.inv.comp (g1.inv.comp (g2.inv.comp (g3.inv.comp g4.inv))) := by
      cases g0; cases g1; cases g2; cases g3; cases g4; rfl
    rw [hminv]
    simp only [Perm12.actMask_comp]
    apply hg0_w _ (Perm12.actMask_lt_4096 _ _)
    apply hg1_w _ (Perm12.actMask_lt_4096 _ _)
    apply hg2_w _ (Perm12.actMask_lt_4096 _ _)
    apply hg3_w _ (Perm12.actMask_lt_4096 _ _)
    exact hg4_w _ hs hws
  · intro i hi
    rw [hcomp_eq]
    have hi_cases : i = f0 ∨ i = f1 ∨ i = f2 ∨ i = f3 ∨ i = f4 := by
      rcases i with ⟨v, hv⟩
      change v < 5 at hi
      have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    rcases hi_cases with rfl | rfl | rfl | rfl | rfl
    · rw [hσ4_0]; exact hg4_f f0 (by decide)
    · rw [hσ4_1]; exact hg4_f f1 (by decide)
    · rw [hσ4_2]; exact hg4_f f2 (by decide)
    · rw [hσ4_3]; exact hg4_f f3 (by decide)
    · exact hg4_m hσ4_4_ge

/-! ## Kernel Check Over All 2,520 Even Permutations of `{5..11}` -/

/-- Fast image check of the 17 witness blocks of `W_12` under a tail permutation
`(p5, p6, p7, p8, p9, p10, p11)`. -/
def hitWitness (p5 p6 p7 p8 p9 p10 _p11 : Nat) : Bool :=
  let b5 := 1 <<< p5; let b6 := 1 <<< p6; let b7 := 1 <<< p7
  let b8 := 1 <<< p8; let b9 := 1 <<< p9; let b10 := 1 <<< p10
  isW12Mask (30 ||| b5 ||| b6) ||
  isW12Mask (23 ||| b7 ||| b8) ||
  isW12Mask (9  ||| b5 ||| b6 ||| b7 ||| b8) ||
  isW12Mask (29 ||| b6 ||| b9) ||
  isW12Mask (20 ||| b5 ||| b7 ||| b8 ||| b9) ||
  isW12Mask (10 ||| b6 ||| b7 ||| b8 ||| b9) ||
  isW12Mask (7  ||| b5 ||| b6 ||| b7) ||
  isW12Mask (26 ||| b5 ||| b7 ||| b9) ||
  isW12Mask (13 ||| b5 ||| b8 ||| b9) ||
  isW12Mask (19 ||| b6 ||| b8 ||| b9) ||
  isW12Mask (15 ||| b5 ||| b10) ||
  isW12Mask (20 ||| b5 ||| b6 ||| b7 ||| b10) ||
  isW12Mask (26 ||| b6 ||| b8 ||| b10) ||
  isW12Mask (3  ||| b6 ||| b7 ||| b9 ||| b10) ||
  isW12Mask (17 ||| b5 ||| b8 ||| b9 ||| b10) ||
  isW12Mask (12 ||| b7 ||| b8 ||| b9 ||| b10) ||
  isW12Mask (6  ||| b5 ||| b6 ||| b8 ||| b9)

/-- Check all permutations of `avail` appended to reversed prefix `revPref`:
every even permutation of `[5, 6, 7, 8, 9, 10, 11]` hits at least one witness block. -/
def checkTailPerms : Nat → List Nat → List Nat → Bool
  | 0, _, revPref =>
    match revPref with
    | [p11, p10, p9, p8, p7, p6, p5] =>
      if Perm12.listParity [p5, p6, p7, p8, p9, p10, p11] then true
      else hitWitness p5 p6 p7 p8 p9 p10 p11
    | _ => false
  | fuel + 1, avail, revPref =>
    avail.all (fun x => checkTailPerms fuel (avail.erase x) (x :: revPref))

/-- Kernel-checked verification across all `7! / 2 = 2,520` even permutations of `{5..11}`:
every even permutation fixing `{0..4}` maps at least one of the 17 witness blocks into `W_12`. -/
theorem checkTailPerms_all_even :
    checkTailPerms 7 [5, 6, 7, 8, 9, 10, 11] [] = true := by
  decide

private theorem checkTailPerms_sound :
    ∀ (rest avail revPref : List Nat),
      checkTailPerms rest.length avail revPref = true →
      rest.Nodup →
      rest.length = avail.length →
      (∀ x ∈ rest, x ∈ avail) →
      checkTailPerms 0 [] (rest.reverse ++ revPref) = true
  | [], avail, revPref, hchk, _, hlen, _ => by
    cases avail with
    | nil => exact hchk
    | cons _ _ => simp at hlen
  | x :: xs, avail, revPref, hchk, hnd, hlen, hmem => by
    rw [List.nodup_cons] at hnd
    have hx : x ∈ avail := hmem x List.mem_cons_self
    simp only [List.length_cons, checkTailPerms, List.all_eq_true] at hchk
    have hstep := hchk x hx
    have hlen' : xs.length = (avail.erase x).length := by
      rw [List.length_erase_of_mem hx]
      simp only [List.length_cons] at hlen
      omega
    have hmem' : ∀ y ∈ xs, y ∈ avail.erase x := fun y hy =>
      (List.mem_erase_of_ne (fun h => hnd.1 (by rw [← h]; exact hy))).mpr
        (hmem y (List.mem_cons_of_mem x hy))
    have hrec := checkTailPerms_sound xs (avail.erase x) (x :: revPref) hstep hnd.2 hlen' hmem'
    simpa [List.reverse_cons, List.append_assoc] using hrec

private theorem tail_listParity_eq_sign (τ : Perm12)
    (hfix : ∀ i : Fin 12, i.1 < 5 → τ.toFun i = i) :
    Perm12.listParity [(τ.toFun ⟨5, by decide⟩).1, (τ.toFun ⟨6, by decide⟩).1,
                (τ.toFun ⟨7, by decide⟩).1, (τ.toFun ⟨8, by decide⟩).1,
                (τ.toFun ⟨9, by decide⟩).1, (τ.toFun ⟨10, by decide⟩).1,
                (τ.toFun ⟨11, by decide⟩).1] = τ.sign := by
  have hge5 : ∀ i : Fin 12, 5 ≤ i.1 → 5 ≤ (τ.toFun i).1 := by
    intro i hi
    cases Nat.lt_or_ge (τ.toFun i).1 5 with
    | inl hlt5 =>
      have hfix_img := hfix (τ.toFun i) hlt5
      have heq := τ.injective hfix_img.symm
      omega
    | inr hge => exact hge
  have hinv_lt : ∀ i j : Fin 12, i.1 < 5 → i.1 < j.1 →
      Perm12.invBit τ (i, j) = false := by
    intro i j hi hij
    unfold Perm12.invBit
    rw [hfix i hi]
    have hle : i.1 < (τ.toFun j).1 := by
      by_cases hj : j.1 < 5
      · rw [hfix j hj]; exact hij
      · have := hge5 j (by omega); omega
    have : ¬ ((τ.toFun j).1 < i.1) := by omega
    exact decide_eq_false this
  have hsign_expand : τ.sign =
      xor (decide ((τ.toFun ⟨6, by decide⟩).1 < (τ.toFun ⟨5, by decide⟩).1))
      (xor (decide ((τ.toFun ⟨7, by decide⟩).1 < (τ.toFun ⟨5, by decide⟩).1))
      (xor (decide ((τ.toFun ⟨8, by decide⟩).1 < (τ.toFun ⟨5, by decide⟩).1))
      (xor (decide ((τ.toFun ⟨9, by decide⟩).1 < (τ.toFun ⟨5, by decide⟩).1))
      (xor (decide ((τ.toFun ⟨10, by decide⟩).1 < (τ.toFun ⟨5, by decide⟩).1))
      (xor (decide ((τ.toFun ⟨11, by decide⟩).1 < (τ.toFun ⟨5, by decide⟩).1))
      (xor (decide ((τ.toFun ⟨7, by decide⟩).1 < (τ.toFun ⟨6, by decide⟩).1))
      (xor (decide ((τ.toFun ⟨8, by decide⟩).1 < (τ.toFun ⟨6, by decide⟩).1))
      (xor (decide ((τ.toFun ⟨9, by decide⟩).1 < (τ.toFun ⟨6, by decide⟩).1))
      (xor (decide ((τ.toFun ⟨10, by decide⟩).1 < (τ.toFun ⟨6, by decide⟩).1))
      (xor (decide ((τ.toFun ⟨11, by decide⟩).1 < (τ.toFun ⟨6, by decide⟩).1))
      (xor (decide ((τ.toFun ⟨8, by decide⟩).1 < (τ.toFun ⟨7, by decide⟩).1))
      (xor (decide ((τ.toFun ⟨9, by decide⟩).1 < (τ.toFun ⟨7, by decide⟩).1))
      (xor (decide ((τ.toFun ⟨10, by decide⟩).1 < (τ.toFun ⟨7, by decide⟩).1))
      (xor (decide ((τ.toFun ⟨11, by decide⟩).1 < (τ.toFun ⟨7, by decide⟩).1))
      (xor (decide ((τ.toFun ⟨9, by decide⟩).1 < (τ.toFun ⟨8, by decide⟩).1))
      (xor (decide ((τ.toFun ⟨10, by decide⟩).1 < (τ.toFun ⟨8, by decide⟩).1))
      (xor (decide ((τ.toFun ⟨11, by decide⟩).1 < (τ.toFun ⟨8, by decide⟩).1))
      (xor (decide ((τ.toFun ⟨10, by decide⟩).1 < (τ.toFun ⟨9, by decide⟩).1))
      (xor (decide ((τ.toFun ⟨11, by decide⟩).1 < (τ.toFun ⟨9, by decide⟩).1))
           (decide ((τ.toFun ⟨11, by decide⟩).1 < (τ.toFun ⟨10, by decide⟩).1))))))))))))))))))))) := by
    unfold Perm12.sign
    have hsplit : Perm12.xorFold Perm12.pairs12 (Perm12.invBit τ) =
        Perm12.xorFold (Perm12.pairs12.filter (fun ij => decide (5 ≤ ij.1.1))) (Perm12.invBit τ) := by
      have hgen : ∀ l : List (Fin 12 × Fin 12), (∀ ij ∈ l, ij.1.1 < ij.2.1) →
          Perm12.xorFold l (Perm12.invBit τ) =
          Perm12.xorFold (l.filter (fun ij => decide (5 ≤ ij.1.1))) (Perm12.invBit τ) := by
        intro l hl
        induction l with
        | nil => rfl
        | cons ij xs ih =>
          rw [Perm12.xorFold_cons, List.filter_cons]
          have hxs := ih (fun x hx => hl x (List.mem_cons_of_mem ij hx))
          by_cases h5 : 5 ≤ ij.1.1
          · simp only [h5, decide_true, ite_true, Perm12.xorFold_cons, hxs]
          · simp only [h5, decide_false, Bool.false_eq_true, ite_false]
            rw [hinv_lt ij.1 ij.2 (by omega) (hl ij List.mem_cons_self), Bool.false_xor, hxs]
      exact hgen Perm12.pairs12 (fun ij hij => (Perm12.mem_pairs12_iff ij).mp hij)
    rw [hsplit]
    have hfilt21 : Perm12.pairs12.filter (fun ij => decide (5 ≤ ij.1.1)) =
        [(⟨5, by decide⟩, ⟨6, by decide⟩), (⟨5, by decide⟩, ⟨7, by decide⟩),
         (⟨5, by decide⟩, ⟨8, by decide⟩), (⟨5, by decide⟩, ⟨9, by decide⟩),
         (⟨5, by decide⟩, ⟨10, by decide⟩), (⟨5, by decide⟩, ⟨11, by decide⟩),
         (⟨6, by decide⟩, ⟨7, by decide⟩), (⟨6, by decide⟩, ⟨8, by decide⟩),
         (⟨6, by decide⟩, ⟨9, by decide⟩), (⟨6, by decide⟩, ⟨10, by decide⟩),
         (⟨6, by decide⟩, ⟨11, by decide⟩), (⟨7, by decide⟩, ⟨8, by decide⟩),
         (⟨7, by decide⟩, ⟨9, by decide⟩), (⟨7, by decide⟩, ⟨10, by decide⟩),
         (⟨7, by decide⟩, ⟨11, by decide⟩), (⟨8, by decide⟩, ⟨9, by decide⟩),
         (⟨8, by decide⟩, ⟨10, by decide⟩), (⟨8, by decide⟩, ⟨11, by decide⟩),
         (⟨9, by decide⟩, ⟨10, by decide⟩), (⟨9, by decide⟩, ⟨11, by decide⟩),
         (⟨10, by decide⟩, ⟨11, by decide⟩)] := by decide
    rw [hfilt21]
    repeat rw [Perm12.xorFold_cons]
    simp only [Perm12.xorFold, List.foldl_nil, Bool.xor_false, Perm12.invBit]
    rfl
  rw [hsign_expand]
  have hfold_bool : ∀ (x : Nat) (l : List Nat),
      l.foldl (fun acc y => if y < x then !acc else acc) false =
      l.foldl (fun acc y => xor acc (decide (y < x))) false := by
    intro x l
    have hgen : ∀ (l : List Nat) (init : Bool),
        l.foldl (fun acc y => if y < x then !acc else acc) init =
        l.foldl (fun acc y => xor acc (decide (y < x))) init := by
      intro l
      induction l with
      | nil => intro init; rfl
      | cons y ys ih =>
        intro init
        simp only [List.foldl_cons]
        by_cases hy : y < x
        · simp only [hy, ite_true, decide_true, Bool.xor_true]; exact ih (!init)
        · simp only [hy, ite_false, decide_false, Bool.xor_false]; exact ih init
    exact hgen l false
  have hstep : ∀ (a : Nat) (l : List Nat),
      Perm12.listParity (a :: l) =
      xor (Perm12.xorFold l (fun y => decide (y < a))) (Perm12.listParity l) := by
    intro a l
    change xor (l.foldl (fun acc y => if y < a then !acc else acc) false) (Perm12.listParity l) =
           xor (l.foldl (fun acc y => xor acc (decide (y < a))) false) (Perm12.listParity l)
    rw [hfold_bool]
  repeat rw [hstep]
  repeat rw [Perm12.xorFold_cons]
  simp only [Perm12.listParity, Perm12.xorFold, List.foldl_nil, Bool.xor_false, Bool.xor_assoc]

private theorem actMask_eq_witness (τ : Perm12)
    (hfix : ∀ i : Fin 12, i.1 < 5 → τ.toFun i = i)
    (m fixed : Nat) (moving : List Nat)
    (hfixed_lt : fixed < 32)
    (hmov_bounds : ∀ i ∈ moving, 5 ≤ i ∧ i < 12)
    (hdecomp : m = fixed ||| moving.foldl (fun acc i => acc ||| (1 <<< i)) 0) :
    τ.actMask m = fixed ||| moving.foldl (fun acc i =>
      acc ||| (1 <<< (τ.toFun (if h : i < 12 then ⟨i, h⟩ else ⟨0, by decide⟩)).1)) 0 := by
  have hlt_rhs : fixed ||| moving.foldl (fun acc i =>
      acc ||| (1 <<< (τ.toFun (if h : i < 12 then ⟨i, h⟩ else ⟨0, by decide⟩)).1)) 0 < 4096 := by
    have hf : fixed < 4096 := by omega
    have hfold : ∀ (l : List Nat) (acc : Nat), acc < 4096 →
        l.foldl (fun a i => a ||| (1 <<< (τ.toFun (if h : i < 12 then ⟨i, h⟩ else ⟨0, by decide⟩)).1)) acc < 4096 := by
      intro l
      induction l with
      | nil => intro acc h; exact h
      | cons x xs ih =>
        intro acc hacc
        simp only [List.foldl_cons]
        apply ih
        have hbit : 1 <<< (τ.toFun (if h : x < 12 then ⟨x, h⟩ else ⟨0, by decide⟩)).1 < 4096 := by
          have hi := (τ.toFun (if h : x < 12 then ⟨x, h⟩ else ⟨0, by decide⟩)).2
          rw [Nat.shiftLeft_eq, Nat.one_mul]
          exact Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) hi) (by decide)
        exact Nat.or_lt_two_pow (n := 12) hacc hbit
    exact Nat.or_lt_two_pow (n := 12) hf (hfold moving 0 (by decide))
  have h1 := Perm12.actMask_lt_4096 τ m
  rw [← Perm12.toNat_ofNat_lt_4096 h1, ← Perm12.toNat_ofNat_lt_4096 hlt_rhs]
  congr 1
  apply Subset.ext
  intro j
  rw [mem_eq_testBit, mem_eq_testBit, Perm12.toNat_ofNat_lt_4096 h1, Perm12.toNat_ofNat_lt_4096 hlt_rhs]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, Perm12.actMask_bit]
  have htb_iff : ∀ (a : Nat) (k : Nat), (a >>> k) % 2 = 1 ↔ a.testBit k = true := by
    intro a k; simp [Nat.testBit]
  rw [htb_iff, htb_iff, hdecomp, Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true]
  have hfold_tb : ∀ (f : Nat → Nat) (l : List Nat) (acc k : Nat),
      (l.foldl (fun a i => a ||| (1 <<< f i)) acc).testBit k = true ↔
      (acc.testBit k = true ∨ ∃ i ∈ l, f i = k) := by
    intro f l
    induction l with
    | nil => intro acc k; simp
    | cons x xs ih =>
      intro acc k
      simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true]
      have hb : (1 <<< f x).testBit k = true ↔ f x = k := by
        rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq]
      rw [hb]
      constructor
      · rintro ((hacc | hfx) | ⟨i, hi, hfi⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨x, List.mem_cons_self, hfx⟩
        · exact Or.inr ⟨i, List.mem_cons_of_mem x hi, hfi⟩
      · rintro (hacc | ⟨i, hi, hfi⟩)
        · exact Or.inl (Or.inl hacc)
        · rcases List.mem_cons.mp hi with rfl | hi'
          · exact Or.inl (Or.inr hfi)
          · exact Or.inr ⟨i, hi', hfi⟩
  rw [hfold_tb, hfold_tb]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
  have hfixed_hi : ∀ k : Nat, 5 ≤ k → fixed.testBit k = false := by
    intro k hk
    have h32 : 32 ≤ 2 ^ k := Nat.le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by omega) hk)
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hfixed_lt h32)
  have hinv_fix : ∀ x : Fin 12, x.1 < 5 → τ.invFun x = x := by
    intro x hx
    have hfx := hfix x hx
    have := congrArg τ.invFun hfx
    rw [τ.left_inv] at this
    exact this.symm
  constructor
  · rintro (hf | ⟨i, hi, hieq⟩)
    · left
      have hj5 : (τ.invFun j).1 < 5 := by
        cases Nat.lt_or_ge (τ.invFun j).1 5 with
        | inl hlt => exact hlt
        | inr hge =>
          have := hfixed_hi (τ.invFun j).1 hge
          rw [this] at hf; exact Bool.noConfusion hf
      have hj_eq : j = τ.invFun j := by
        have := hfix (τ.invFun j) hj5
        rw [τ.right_inv] at this
        exact this
      rwa [hj_eq]
    · right
      obtain ⟨_, hilt⟩ := hmov_bounds i hi
      refine ⟨i, hi, ?_⟩
      simp only [hilt, dite_true]
      have hfi : ⟨i, hilt⟩ = τ.invFun j := Fin.ext hieq
      rw [hfi, τ.right_inv]
  · rintro (hf | ⟨i, hi, hieq⟩)
    · left
      have hj5 : j.1 < 5 := by
        cases Nat.lt_or_ge j.1 5 with
        | inl hlt => exact hlt
        | inr hge =>
          have := hfixed_hi j.1 hge
          rw [this] at hf; exact Bool.noConfusion hf
      rw [hinv_fix j hj5]
      exact hf
    · right
      obtain ⟨_, hilt⟩ := hmov_bounds i hi
      refine ⟨i, hi, ?_⟩
      simp only [hilt, dite_true] at hieq
      have hfi : τ.toFun ⟨i, hilt⟩ = j := Fin.ext hieq
      have := congrArg τ.invFun hfi
      rw [τ.left_inv] at this
      exact congrArg Fin.val this

/-- Every even permutation `τ : Perm12` fixing `{0, 1, 2, 3, 4}` pointwise maps some block
of `W_12` into `W_12`. -/
theorem even_tail_perm_intersects_w12 (τ : Perm12)
    (hfix : ∀ i : Fin 12, i.1 < 5 → τ.toFun i = i)
    (heven : τ.sign = false) :
    ∃ m : Nat, m < 4096 ∧ isW12Mask m = true ∧ isW12Mask (τ.actMask m) = true := by
  let p5 := (τ.toFun ⟨5, by decide⟩).1
  let p6 := (τ.toFun ⟨6, by decide⟩).1
  let p7 := (τ.toFun ⟨7, by decide⟩).1
  let p8 := (τ.toFun ⟨8, by decide⟩).1
  let p9 := (τ.toFun ⟨9, by decide⟩).1
  let p10 := (τ.toFun ⟨10, by decide⟩).1
  let p11 := (τ.toFun ⟨11, by decide⟩).1
  let rest : List Nat := [p5, p6, p7, p8, p9, p10, p11]
  have hge5 : ∀ i : Fin 12, 5 ≤ i.1 → 5 ≤ (τ.toFun i).1 := by
    intro i hi
    cases Nat.lt_or_ge (τ.toFun i).1 5 with
    | inl hlt5 =>
      have hfix_img := hfix (τ.toFun i) hlt5
      have := τ.injective hfix_img.symm
      omega
    | inr hge => exact hge
  have hmem_avail : ∀ x ∈ rest, x ∈ ([5, 6, 7, 8, 9, 10, 11] : List Nat) := by
    have haux : ∀ i : Fin 12, 5 ≤ i.1 → (τ.toFun i).1 ∈ ([5, 6, 7, 8, 9, 10, 11] : List Nat) := by
      intro i hi
      have h5 := hge5 i hi
      have h12 := (τ.toFun i).2
      have : (τ.toFun i).1 = 5 ∨ (τ.toFun i).1 = 6 ∨ (τ.toFun i).1 = 7 ∨
             (τ.toFun i).1 = 8 ∨ (τ.toFun i).1 = 9 ∨ (τ.toFun i).1 = 10 ∨
             (τ.toFun i).1 = 11 := by omega
      rcases this with h | h | h | h | h | h | h <;> simp [h]
    intro x hx
    simp only [rest, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact haux ⟨5, by decide⟩ (by decide)
    · exact haux ⟨6, by decide⟩ (by decide)
    · exact haux ⟨7, by decide⟩ (by decide)
    · exact haux ⟨8, by decide⟩ (by decide)
    · exact haux ⟨9, by decide⟩ (by decide)
    · exact haux ⟨10, by decide⟩ (by decide)
    · exact haux ⟨11, by decide⟩ (by decide)
  have hne_fin : ∀ i j : Fin 12, i ≠ j → (τ.toFun i).1 ≠ (τ.toFun j).1 := fun i j hij h =>
    hij (τ.injective (Fin.ext h))
  have hnodup : rest.Nodup := by
    simp only [rest, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨hne_fin _ _ (by decide), hne_fin _ _ (by decide), hne_fin _ _ (by decide),
             hne_fin _ _ (by decide), hne_fin _ _ (by decide), hne_fin _ _ (by decide)⟩,
            ⟨hne_fin _ _ (by decide), hne_fin _ _ (by decide), hne_fin _ _ (by decide),
             hne_fin _ _ (by decide), hne_fin _ _ (by decide)⟩,
            ⟨hne_fin _ _ (by decide), hne_fin _ _ (by decide), hne_fin _ _ (by decide),
             hne_fin _ _ (by decide)⟩,
            ⟨hne_fin _ _ (by decide), hne_fin _ _ (by decide), hne_fin _ _ (by decide)⟩,
            ⟨hne_fin _ _ (by decide), hne_fin _ _ (by decide)⟩,
            hne_fin _ _ (by decide)⟩
  have hleaf := checkTailPerms_sound rest [5, 6, 7, 8, 9, 10, 11] []
    checkTailPerms_all_even hnodup rfl hmem_avail
  have hpar : Perm12.listParity [p5, p6, p7, p8, p9, p10, p11] = false := by
    rw [tail_listParity_eq_sign τ hfix, heven]
  simp only [rest, List.reverse_cons, List.reverse_nil, List.nil_append, List.append_nil,
    List.cons_append, checkTailPerms, hpar, Bool.false_eq_true, ite_false] at hleaf
  have hhit : ∀ (m fixed : Nat) (moving : List Nat),
      m < 4096 → fixed < 32 → isW12Mask m = true →
      (∀ i ∈ moving, 5 ≤ i ∧ i < 12) →
      m = fixed ||| moving.foldl (fun acc i => acc ||| (1 <<< i)) 0 →
      isW12Mask (fixed ||| moving.foldl (fun acc i =>
        acc ||| (1 <<< (τ.toFun (if h : i < 12 then ⟨i, h⟩ else ⟨0, by decide⟩)).1)) 0) = true →
      ∃ b : Nat, b < 4096 ∧ isW12Mask b = true ∧ isW12Mask (τ.actMask b) = true := by
    intro m fixed moving hm hf hw hmb hdec hres
    refine ⟨m, hm, hw, ?_⟩
    rw [actMask_eq_witness τ hfix m fixed moving hf hmb hdec]
    exact hres
  simp only [hitWitness, Bool.or_eq_true] at hleaf
  rcases hleaf with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
  · exact hhit 126 30 [5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by simpa [p5, p6, Nat.or_assoc] using h)
  · exact hhit 407 23 [7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by simpa [p7, p8, Nat.or_assoc] using h)
  · exact hhit 489 9 [5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by simpa [p5, p6, p7, p8, Nat.or_assoc] using h)
  · exact hhit 605 29 [6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by simpa [p6, p9, Nat.or_assoc] using h)
  · exact hhit 948 20 [5, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by simpa [p5, p7, p8, p9, Nat.or_assoc] using h)
  · exact hhit 970 10 [6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by simpa [p6, p7, p8, p9, Nat.or_assoc] using h)
  · exact hhit 231 7 [5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by simpa [p5, p6, p7, Nat.or_assoc] using h)
  · exact hhit 698 26 [5, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by simpa [p5, p7, p9, Nat.or_assoc] using h)
  · exact hhit 813 13 [5, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by simpa [p5, p8, p9, Nat.or_assoc] using h)
  · exact hhit 851 19 [6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by simpa [p6, p8, p9, Nat.or_assoc] using h)
  · exact hhit 1071 15 [5, 10] (by decide) (by decide) (by decide) (by decide) (by decide) (by simpa [p5, p10, Nat.or_assoc] using h)
  · exact hhit 1268 20 [5, 6, 7, 10] (by decide) (by decide) (by decide) (by decide) (by decide) (by simpa [p5, p6, p7, p10, Nat.or_assoc] using h)
  · exact hhit 1370 26 [6, 8, 10] (by decide) (by decide) (by decide) (by decide) (by decide) (by simpa [p6, p8, p10, Nat.or_assoc] using h)
  · exact hhit 1731 3 [6, 7, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide) (by simpa [p6, p7, p9, p10, Nat.or_assoc] using h)
  · exact hhit 1841 17 [5, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide) (by simpa [p5, p8, p9, p10, Nat.or_assoc] using h)
  · exact hhit 1932 12 [7, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide) (by simpa [p7, p8, p9, p10, Nat.or_assoc] using h)
  · exact hhit 870 6 [5, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by simpa [p5, p6, p8, p9, Nat.or_assoc] using h)

/-- **Parity Obstruction Theorem for `W_12`**:
for EVERY even permutation `σ ∈ A_12`, the image `σ(W_12)` shares at least one 6-block
with `W_12`. -/
theorem w12_even_perm_intersects (σ : Perm12) (heven : σ.sign = false) :
    ∃ S : KSubset 12 6, w12Design S ∧ Perm12.imageDesign σ w12Design S := by
  obtain ⟨m, hm_even, hm_inv_pres, hfix⟩ := exists_even_aut_fixing_prefix σ
  let τ := m.comp σ
  have hτ_even : τ.sign = false := by
    rw [Perm12.sign_comp, hm_even, heven]; rfl
  obtain ⟨b, hb_lt, hb_w12, hτb_w12⟩ := even_tail_perm_intersects_w12 τ hfix hτ_even
  have hσb_w12 : isW12Mask (σ.actMask b) = true := by
    have hτb_lt := Perm12.actMask_lt_4096 τ b
    have h1 := hm_inv_pres (τ.actMask b) hτb_lt hτb_w12
    have heq : m.inv.actMask (τ.actMask b) = σ.actMask b := by
      rw [← Perm12.actMask_comp]
      have : m.inv.comp τ = σ := by
        cases m; cases σ
        simp only [τ, Perm12.comp, Perm12.inv]
        congr 1 <;> funext x <;> simp_all
      rw [this]
    rwa [heq] at h1
  let B_sub : Subset 12 := Subset.ofNat 12 b
  have hB_toNat : B_sub.toNat = b := Perm12.toNat_ofNat_lt_4096 hb_lt
  have hB_card : B_sub.card = 6 := by
    rw [← popcount_toNat, hB_toNat]
    exact isW12Mask_card_six hb_lt hb_w12
  let B : KSubset 12 6 := ⟨B_sub, hB_card⟩
  refine ⟨σ.actKSubset B, ?_, ?_⟩
  · show isW12Mask (σ.actKSubset B).1.toNat = true
    simp only [Perm12.actKSubset, Perm12.toNat_actSubset]
    rw [hB_toNat]
    exact hσb_w12
  · rw [Perm12.imageDesign_mem]
    show isW12Mask B.1.toNat = true
    rw [hB_toNat]
    exact hb_w12

/-! ## Kramer–Mesner (1974) Disjointness Obstruction for `W_12` -/

/-- **Kramer–Mesner (1974) 3-Disjoint Obstruction for `W_12`**:
no three permutation-isomorphic copies of the Witt design `W_12 = S(5, 6, 12)`
can be pairwise disjoint. -/
theorem no_three_disjoint_w12_isomorphic (σ₁ σ₂ σ₃ : Perm12)
    (hd₁₂ : ∀ S, ¬ (Perm12.imageDesign σ₁ w12Design S ∧ Perm12.imageDesign σ₂ w12Design S))
    (hd₁₃ : ∀ S, ¬ (Perm12.imageDesign σ₁ w12Design S ∧ Perm12.imageDesign σ₃ w12Design S))
    (hd₂₃ : ∀ S, ¬ (Perm12.imageDesign σ₂ w12Design S ∧ Perm12.imageDesign σ₃ w12Design S)) :
    False := by
  have hdiff : ∀ p q : Perm12,
      (∀ S, ¬ (Perm12.imageDesign p w12Design S ∧ Perm12.imageDesign q w12Design S)) →
      p.sign ≠ q.sign := by
    intro p q hdisj hsame
    let r := p.inv.comp q
    have hr_even : r.sign = false := by
      rw [Perm12.sign_comp, Perm12.sign_inv, hsame]
      cases q.sign <;> rfl
    obtain ⟨S, hSw, hSr⟩ := w12_even_perm_intersects r hr_even
    have h1 : Perm12.imageDesign p w12Design (p.actKSubset S) :=
      (Perm12.imageDesign_mem p w12Design S).mpr hSw
    have h2 : Perm12.imageDesign q w12Design (p.actKSubset S) := by
      unfold Perm12.imageDesign at hSr ⊢
      have heq : q.inv.actKSubset (p.actKSubset S) = r.inv.actKSubset S := by
        rw [← Perm12.actKSubset_comp]
        have : q.inv.comp p = r.inv := by
          cases p; cases q; rfl
        rw [this]
      rw [heq]
      exact hSr
    exact hdisj (p.actKSubset S) ⟨h1, h2⟩
  have hs₁₂ := hdiff σ₁ σ₂ hd₁₂
  have hs₁₃ := hdiff σ₁ σ₃ hd₁₃
  have hs₂₃ := hdiff σ₂ σ₃ hd₂₃
  generalize σ₁.sign = b1 at hs₁₂ hs₁₃
  generalize σ₂.sign = b2 at hs₁₂ hs₂₃
  generalize σ₃.sign = b3 at hs₁₃ hs₂₃
  cases b1 <;> cases b2 <;> cases b3 <;> simp_all

/-- **Conditional Nonexistence of `LS(5, 6, 12)`**:
assuming Witt's (1938) uniqueness theorem for `S(5, 6, 12)` up to permutation isomorphism
(stated explicitly as `h_unique`), no Large Set `LS(5, 6, 12)` exists. -/
theorem not_isLargeSet_5_6_12_of_w12_unique
    (h_unique : ∀ B : KSubset 12 6 → Prop, IsSteiner 5 6 12 B →
      ∃ σ : Perm12, ∀ S : KSubset 12 6, B S ↔ Perm12.imageDesign σ w12Design S) :
    ¬ IsLargeSet 5 6 12 := by
  rintro ⟨f, hf⟩
  obtain ⟨σ₀, hσ₀⟩ := h_unique _ (hf ⟨0, by decide⟩)
  obtain ⟨σ₁, hσ₁⟩ := h_unique _ (hf ⟨1, by decide⟩)
  obtain ⟨σ₂, hσ₂⟩ := h_unique _ (hf ⟨2, by decide⟩)
  refine no_three_disjoint_w12_isomorphic σ₀ σ₁ σ₂ ?_ ?_ ?_
  · intro S ⟨h0, h1⟩
    have hf0 := (hσ₀ S).mpr h0
    have hf1 := (hσ₁ S).mpr h1
    rw [hf0] at hf1
    exact absurd (congrArg Fin.val hf1) (by decide)
  · intro S ⟨h0, h2⟩
    have hf0 := (hσ₀ S).mpr h0
    have hf2 := (hσ₂ S).mpr h2
    rw [hf0] at hf2
    exact absurd (congrArg Fin.val hf2) (by decide)
  · intro S ⟨h1, h2⟩
    have hf1 := (hσ₁ S).mpr h1
    have hf2 := (hσ₂ S).mpr h2
    rw [hf1] at hf2
    exact absurd (congrArg Fin.val hf2) (by decide)

/-- **Conditional Nonexistence of `Erdos835Exists 6`**:
assuming Witt's (1938) uniqueness theorem for `S(5, 6, 12)`, no Erdős #835 coloring
exists for `k = 6` (`p = 7`). -/
theorem erdos835_k6_false_of_w12_unique
    (h_unique : ∀ B : KSubset 12 6 → Prop, IsSteiner 5 6 12 B →
      ∃ σ : Perm12, ∀ S : KSubset 12 6, B S ↔ Perm12.imageDesign σ w12Design S) :
    ¬ Erdos835Exists 6 := by
  intro h
  have hls : IsLargeSet 5 6 12 := (erdos835_iff_largeSet (k := 6) (by decide)).mp h
  exact not_isLargeSet_5_6_12_of_w12_unique h_unique hls

end Erdos835.CaseK6
