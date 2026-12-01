import Erdos835.Defs
import Erdos835.Structure

/-!
# Disproof of Erdős Problem #835 for k = 4 (p = 5)

This file establishes a complete, kernel-checked Lean 4 proof of Cayley's (1850)
nonexistence theorem for 3 pairwise disjoint Fano planes `S(2, 3, 7)` on `Fin 7`,
`¬ IsLargeSet 2 3 7`, and **`erdos835_k4_false : ¬ Erdos835Exists 4`**.

## Proof Architecture (Pure Lean 4 Kernel)
1. **Classification of `S(2, 3, 7)`**: Any Steiner triple system `B` of type `S(2, 3, 7)`
   on `Fin 7` is uniquely determined by three parameters `(a, c, x) : Fin 7 × Fin 7 × Fin 7`:
   - `a` is the third point of the block through `{0, 1}`,
   - `b := if a = 2 then 3 else 2` is the smallest point outside `{0, 1, a}`,
   - `c` is the third point of the block through `{0, b}`,
   - `x` is the third point of the block through `{1, b}`,
   - `y` is the unique remaining point of `Fin 7 \ {0, 1, a, b, c, x}`.
   Uniqueness forces all 7 blocks to be:
   `{0, 1, a}, {0, b, c}, {0, x, y}, {1, b, x}, {1, c, y}, {a, b, y}, {a, c, x}`.
   This yields exactly `5 × 3 × 2 = 30` canonical Fano planes.
2. **Alternating-Group Parity Obstruction (`S_7 / A_7`)**:
   Every automorphism of a Fano plane is an even permutation (`GL(3, 2) ≤ A_7`).
   A kernel-decided check over all `30 × 30` pairs verifies that any two disjoint Fano
   planes have opposite permutation parity `fanoSign : Bool`.
3. **Pigeonhole**: Among any 3 pairwise disjoint `S(2, 3, 7)` designs, two must share
   the same `Bool` parity — contradiction. Hence `¬ IsLargeSet 2 3 7`.
-/

namespace Erdos835.CaseK4

/-! ## Bitmask Helpers on `Fin 7` -/

/-- Bitmask of a 2-element subset `{u, v}` of `Fin 7`. -/
def pairMask (u v : Fin 7) : Nat :=
  (1 <<< u.1) ||| (1 <<< v.1)

/-- Bitmask of a 3-element subset `{u, v, w}` of `Fin 7`. -/
def tripleMask (u v w : Fin 7) : Nat :=
  (1 <<< u.1) ||| (1 <<< v.1) ||| (1 <<< w.1)

private theorem pairMask_card :
    ∀ u v : Fin 7, u ≠ v → (Subset.ofNat 7 (pairMask u v)).card = 2 := by
  decide

private theorem tripleMask_card :
    ∀ u v w : Fin 7, u ≠ v → u ≠ w → v ≠ w →
      (Subset.ofNat 7 (tripleMask u v w)).card = 3 := by
  decide

/-- Construct a `KSubset 7 2` from two distinct points of `Fin 7`. -/
def mkPair (u v : Fin 7) (huv : u ≠ v) : KSubset 7 2 :=
  ⟨Subset.ofNat 7 (pairMask u v), pairMask_card u v huv⟩

/-- Construct a `KSubset 7 3` from three pairwise distinct points of `Fin 7`. -/
def mkTriple (u v w : Fin 7) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) : KSubset 7 3 :=
  ⟨Subset.ofNat 7 (tripleMask u v w), tripleMask_card u v w huv huw hvw⟩

private theorem pair_sub_iff :
    ∀ (u v : Fin 7) (huv : u ≠ v) (S : KSubset 7 3),
      (mkPair u v huv).1.sub S.1 = true ↔ (S.1.mem u = true ∧ S.1.mem v = true) := by
  decide

private theorem third_of_sub_pair :
    ∀ (u v : Fin 7) (huv : u ≠ v) (S : KSubset 7 3),
      (mkPair u v huv).1.sub S.1 = true →
      ∃ w : Fin 7, w ≠ u ∧ w ≠ v ∧ S.1.toNat = tripleMask u v w := by
  decide

private theorem mkTriple_toNat :
    ∀ (u v w : Fin 7) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w),
      (mkTriple u v w huv huw hvw).1.toNat = tripleMask u v w := by
  decide

private theorem mkTriple_mem_left :
    ∀ (u v w : Fin 7) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w),
      (mkTriple u v w huv huw hvw).1.mem u = true := by
  decide

private theorem mkTriple_mem_mid :
    ∀ (u v w : Fin 7) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w),
      (mkTriple u v w huv huw hvw).1.mem v = true := by
  decide

private theorem mkTriple_mem_right :
    ∀ (u v w : Fin 7) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w),
      (mkTriple u v w huv huw hvw).1.mem w = true := by
  decide

private theorem mkTriple_mem_iff :
    ∀ (u v w z : Fin 7) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w),
      (mkTriple u v w huv huw hvw).1.mem z = true ↔ (z = u ∨ z = v ∨ z = w) := by
  decide

private theorem kSubset7_ext_toNat {S₁ S₂ : KSubset 7 3}
    (h : S₁.1.toNat = S₂.1.toNat) : S₁ = S₂ :=
  Subtype.ext (Subset.toNat_injective h)

/-! ## Canonical 30-Parameter Fano Plane Classification -/

/-- The canonical choice `b := if a = 2 then 3 else 2` outside `{0, 1, a}`. -/
def bOf (a : Fin 7) : Fin 7 :=
  if a = ⟨2, by decide⟩ then ⟨3, by decide⟩ else ⟨2, by decide⟩

/-- The unique element of `Fin 7` outside `{0, 1, a, bOf a, c, x}`. -/
def remElem (a c x : Fin 7) : Fin 7 :=
  let b := bOf a
  let used := (1 <<< 0) ||| (1 <<< 1) ||| (1 <<< a.1) ||| (1 <<< b.1) ||| (1 <<< c.1) ||| (1 <<< x.1)
  if (used >>> 2) % 2 == 0 then ⟨2, by decide⟩
  else if (used >>> 3) % 2 == 0 then ⟨3, by decide⟩
  else if (used >>> 4) % 2 == 0 then ⟨4, by decide⟩
  else if (used >>> 5) % 2 == 0 then ⟨5, by decide⟩
  else ⟨6, by decide⟩

/-- Validity predicate for the 30 canonical Fano parameter triples `(a, c, x)`. -/
def validParams (a c x : Fin 7) : Bool :=
  let b := bOf a
  (a != ⟨0, by decide⟩) && (a != ⟨1, by decide⟩) &&
  (c != ⟨0, by decide⟩) && (c != ⟨1, by decide⟩) && (c != a) && (c != b) &&
  (x != ⟨0, by decide⟩) && (x != ⟨1, by decide⟩) && (x != a) && (x != b) && (x != c)

/-- The 7 triple masks of the Fano plane determined by `(a, c, x)`. -/
def fanoBlocks (a c x : Fin 7) : List Nat :=
  let f0 : Fin 7 := ⟨0, by decide⟩
  let f1 : Fin 7 := ⟨1, by decide⟩
  let b := bOf a
  let y := remElem a c x
  [ tripleMask f0 f1 a,
    tripleMask f0 b c,
    tripleMask f0 x y,
    tripleMask f1 b x,
    tripleMask f1 c y,
    tripleMask a b y,
    tripleMask a c x ]

/-- Membership test for a 3-subset bitmask `m` in the Fano plane `(a, c, x)`. -/
def isFanoBlock (a c x : Fin 7) (m : Nat) : Bool :=
  (fanoBlocks a c x).any (fun t => t == m)

/-- List of all 30 valid canonical parameter triples `(a, c, x)`. -/
def allFanoParams : List (Fin 7 × Fin 7 × Fin 7) :=
  (List.finRange 7).flatMap fun a =>
    (List.finRange 7).flatMap fun c =>
      (List.finRange 7).filterMap fun x =>
        if validParams a c x then some (a, c, x) else none

theorem allFanoParams_length : allFanoParams.length = 30 := by
  decide

private theorem mem_allFanoParams_iff :
    ∀ a c x : Fin 7, (a, c, x) ∈ allFanoParams ↔ validParams a c x = true := by
  decide

private theorem remElem_distinct_and_cover :
    ∀ a c x : Fin 7, validParams a c x = true →
      let f0 : Fin 7 := ⟨0, by decide⟩
      let f1 : Fin 7 := ⟨1, by decide⟩
      let b := bOf a
      let y := remElem a c x
      y ≠ f0 ∧ y ≠ f1 ∧ y ≠ a ∧ y ≠ b ∧ y ≠ c ∧ y ≠ x ∧
      (∀ z : Fin 7, z = f0 ∨ z = f1 ∨ z = a ∨ z = b ∨ z = c ∨ z = x ∨ z = y) := by
  decide

private theorem fano_covers_all_pairs :
    ∀ p ∈ allFanoParams, ∀ u v : Fin 7, u ≠ v →
      ∃ S : KSubset 7 3,
        isFanoBlock p.1 p.2.1 p.2.2 S.1.toNat = true ∧
        S.1.mem u = true ∧ S.1.mem v = true := by
  decide

private theorem kSubset_has_two_mem :
    ∀ S : KSubset 7 3, ∃ u v : Fin 7, u ≠ v ∧ S.1.mem u = true ∧ S.1.mem v = true := by
  decide

/-! ## Extracting the Unique Fano Parameterization from `IsSteiner 2 3 7 B` -/

private theorem unique_of_two_mem {B : KSubset 7 3 → Prop} (hB : IsSteiner 2 3 7 B)
    {S₁ S₂ : KSubset 7 3} (h₁ : B S₁) (h₂ : B S₂)
    (u v : Fin 7) (huv : u ≠ v)
    (hu₁ : S₁.1.mem u = true) (hv₁ : S₁.1.mem v = true)
    (hu₂ : S₂.1.mem u = true) (hv₂ : S₂.1.mem v = true) : S₁ = S₂ := by
  have hs₁ : (mkPair u v huv).1.sub S₁.1 = true := (pair_sub_iff u v huv S₁).mpr ⟨hu₁, hv₁⟩
  have hs₂ : (mkPair u v huv).1.sub S₂.1 = true := (pair_sub_iff u v huv S₂).mpr ⟨hu₂, hv₂⟩
  exact (hB (mkPair u v huv)).2 S₁ S₂ h₁ hs₁ h₂ hs₂

private theorem exists_third_in_B {B : KSubset 7 3 → Prop} (hB : IsSteiner 2 3 7 B)
    (u v : Fin 7) (huv : u ≠ v) :
    ∃ (w : Fin 7) (huw : u ≠ w) (hvw : v ≠ w), B (mkTriple u v w huv huw hvw) := by
  obtain ⟨S, hBS, hsub⟩ := (hB (mkPair u v huv)).1
  obtain ⟨w, hwu, hwv, htoNat⟩ := third_of_sub_pair u v huv S hsub
  have huw : u ≠ w := hwu.symm
  have hvw : v ≠ w := hwv.symm
  refine ⟨w, huw, hvw, ?_⟩
  have heq : mkTriple u v w huv huw hvw = S :=
    kSubset7_ext_toNat (by rw [mkTriple_toNat, htoNat])
  rw [heq]
  exact hBS

private theorem block_mem_ne {B : KSubset 7 3 → Prop} (hB : IsSteiner 2 3 7 B)
    {S₁ S₂ : KSubset 7 3} (h₁ : B S₁) (h₂ : B S₂)
    (u v : Fin 7) (huv : u ≠ v)
    (hu₁ : S₁.1.mem u = true) (hv₁ : S₁.1.mem v = true)
    (hu₂ : S₂.1.mem u = true) (hv₂ : S₂.1.mem v = true)
    (z : Fin 7) (hz₁ : S₁.1.mem z = true) : S₂.1.mem z = true := by
  have heq := unique_of_two_mem hB h₁ h₂ u v huv hu₁ hv₁ hu₂ hv₂
  rw [← heq]
  exact hz₁

private theorem not_mem_of_disjoint_third {B : KSubset 7 3 → Prop} (hB : IsSteiner 2 3 7 B)
    {u v w p q r : Fin 7}
    {huv : u ≠ v} {huw : u ≠ w} {hvw : v ≠ w}
    {hpq : p ≠ q} {hpr : p ≠ r} {hqr : q ≠ r}
    (h₁ : B (mkTriple u v w huv huw hvw))
    (h₂ : B (mkTriple p q r hpq hpr hqr))
    (x y : Fin 7) (hxy : x ≠ y)
    (hx₁ : x = u ∨ x = v ∨ x = w) (hy₁ : y = u ∨ y = v ∨ y = w)
    (hx₂ : x = p ∨ x = q ∨ x = r) (hy₂ : y = p ∨ y = q ∨ y = r)
    (z : Fin 7) (hz₁ : z = u ∨ z = v ∨ z = w) :
    z = p ∨ z = q ∨ z = r := by
  have hx₁' := (mkTriple_mem_iff u v w x huv huw hvw).mpr hx₁
  have hy₁' := (mkTriple_mem_iff u v w y huv huw hvw).mpr hy₁
  have hx₂' := (mkTriple_mem_iff p q r x hpq hpr hqr).mpr hx₂
  have hy₂' := (mkTriple_mem_iff p q r y hpq hpr hqr).mpr hy₂
  have hz₁' := (mkTriple_mem_iff u v w z huv huw hvw).mpr hz₁
  have hz₂' := block_mem_ne hB h₁ h₂ x y hxy hx₁' hy₁' hx₂' hy₂' z hz₁'
  exact (mkTriple_mem_iff p q r z hpq hpr hqr).mp hz₂'

/-- Every Steiner triple system `S(2, 3, 7)` on `Fin 7` is one of the 30 canonical Fano planes. -/
theorem steiner237_eq_canonical {B : KSubset 7 3 → Prop} (hB : IsSteiner 2 3 7 B) :
    ∃ p ∈ allFanoParams, ∀ S : KSubset 7 3,
      B S ↔ isFanoBlock p.1 p.2.1 p.2.2 S.1.toNat = true := by
  let f0 : Fin 7 := ⟨0, by decide⟩
  let f1 : Fin 7 := ⟨1, by decide⟩
  have h01 : f0 ≠ f1 := by decide
  -- 1. Block through {0, 1} gives `a`.
  obtain ⟨a, h0a, h1a, hB01a⟩ := exists_third_in_B hB f0 f1 h01
  let b := bOf a
  have h0b : f0 ≠ b := by
    dsimp [b, bOf, f0]; split <;> decide
  have h1b : f1 ≠ b := by
    dsimp [b, bOf, f1]; split <;> decide
  have hab : a ≠ b := by
    dsimp [b, bOf]
    split
    · next h => rw [h]; decide
    · next h => exact h
  -- 2. Block through {0, b} gives `c`.
  obtain ⟨c, h0c, hbc, hB0bc⟩ := exists_third_in_B hB f0 b h0b
  have h1c : f1 ≠ c := by
    intro h
    have hmem := not_mem_of_disjoint_third hB hB0bc hB01a f0 f1 h01
      (Or.inl rfl) (Or.inr (Or.inr h)) (Or.inl rfl) (Or.inr (Or.inl rfl))
      b (Or.inr (Or.inl rfl))
    rcases hmem with hb0 | hb1 | hba
    · exact h0b hb0.symm
    · exact h1b hb1.symm
    · exact hab hba.symm
  have hac : a ≠ c := by
    intro h
    have hmem := not_mem_of_disjoint_third hB hB0bc hB01a f0 a h0a
      (Or.inl rfl) (Or.inr (Or.inr h)) (Or.inl rfl) (Or.inr (Or.inr rfl))
      b (Or.inr (Or.inl rfl))
    rcases hmem with hb0 | hb1 | hba
    · exact h0b hb0.symm
    · exact h1b hb1.symm
    · exact hab hba.symm
  -- 3. Block through {1, b} gives `x`.
  obtain ⟨x, h1x, hbx, hB1bx⟩ := exists_third_in_B hB f1 b h1b
  have h0x : f0 ≠ x := by
    intro h
    have hmem := not_mem_of_disjoint_third hB hB1bx hB01a f0 f1 h01
      (Or.inr (Or.inr h)) (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inl rfl))
      b (Or.inr (Or.inl rfl))
    rcases hmem with hb0 | hb1 | hba
    · exact h0b hb0.symm
    · exact h1b hb1.symm
    · exact hab hba.symm
  have hax : a ≠ x := by
    intro h
    have hmem := not_mem_of_disjoint_third hB hB1bx hB01a f1 a h1a
      (Or.inl rfl) (Or.inr (Or.inr h)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
      b (Or.inr (Or.inl rfl))
    rcases hmem with hb0 | hb1 | hba
    · exact h0b hb0.symm
    · exact h1b hb1.symm
    · exact hab hba.symm
  have hcx : c ≠ x := by
    intro h
    have hmem := not_mem_of_disjoint_third hB hB1bx hB0bc b c hbc
      (Or.inr (Or.inl rfl)) (Or.inr (Or.inr h)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
      f1 (Or.inl rfl)
    rcases hmem with h10 | h1b' | h1c'
    · exact h01 h10.symm
    · exact h1b h1b'
    · exact h1c h1c'
  -- Validate `(a, c, x)` and extract `y`.
  have hvalid : validParams a c x = true := by
    simp only [validParams, Bool.and_eq_true, bne_iff_ne]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0a.symm, h1a.symm⟩, h0c.symm⟩, h1c.symm⟩, hac.symm⟩, hbc.symm⟩,
      h0x.symm⟩, h1x.symm⟩, hax.symm⟩, hbx.symm⟩, hcx.symm⟩
  have hmemParams : (a, c, x) ∈ allFanoParams := (mem_allFanoParams_iff a c x).mpr hvalid
  let y := remElem a c x
  obtain ⟨hy0, hy1, hya, hyb, hyc, hyx, hcover⟩ := remElem_distinct_and_cover a c x hvalid
  have h0y : f0 ≠ y := hy0.symm
  have h1y : f1 ≠ y := hy1.symm
  have hay : a ≠ y := hya.symm
  have hby : b ≠ y := hyb.symm
  have hcy : c ≠ y := hyc.symm
  have hxy : x ≠ y := hyx.symm
  -- 4. Block through {0, x} must be {0, x, y}.
  obtain ⟨w0x, h0w0x, hxw0x, hB0xw⟩ := exists_third_in_B hB f0 x h0x
  have hw0x_eq : w0x = y := by
    rcases hcover w0x with h | h | h | h | h | h | h
    · exact absurd h h0w0x.symm
    · have hm := not_mem_of_disjoint_third hB hB0xw hB01a f0 f1 h01
        (Or.inl rfl) (Or.inr (Or.inr h.symm)) (Or.inl rfl) (Or.inr (Or.inl rfl))
        x (Or.inr (Or.inl rfl))
      rcases hm with hx0 | hx1 | hxa
      · exact absurd hx0 h0x.symm
      · exact absurd hx1 h1x.symm
      · exact absurd hxa hax.symm
    · have hm := not_mem_of_disjoint_third hB hB0xw hB01a f0 a h0a
        (Or.inl rfl) (Or.inr (Or.inr h.symm)) (Or.inl rfl) (Or.inr (Or.inr rfl))
        x (Or.inr (Or.inl rfl))
      rcases hm with hx0 | hx1 | hxa
      · exact absurd hx0 h0x.symm
      · exact absurd hx1 h1x.symm
      · exact absurd hxa hax.symm
    · have hm := not_mem_of_disjoint_third hB hB0xw hB0bc f0 b h0b
        (Or.inl rfl) (Or.inr (Or.inr h.symm)) (Or.inl rfl) (Or.inr (Or.inl rfl))
        x (Or.inr (Or.inl rfl))
      rcases hm with hx0 | hxb | hxc
      · exact absurd hx0 h0x.symm
      · exact absurd hxb hbx.symm
      · exact absurd hxc hcx.symm
    · have hm := not_mem_of_disjoint_third hB hB0xw hB0bc f0 c h0c
        (Or.inl rfl) (Or.inr (Or.inr h.symm)) (Or.inl rfl) (Or.inr (Or.inr rfl))
        x (Or.inr (Or.inl rfl))
      rcases hm with hx0 | hxb | hxc
      · exact absurd hx0 h0x.symm
      · exact absurd hxb hbx.symm
      · exact absurd hxc hcx.symm
    · exact absurd h hxw0x.symm
    · exact h
  have hB0xy : B (mkTriple f0 x y h0x h0y hxy) := by
    have heq : mkTriple f0 x y h0x h0y hxy = mkTriple f0 x w0x h0x h0w0x hxw0x :=
      kSubset7_ext_toNat (by rw [mkTriple_toNat, mkTriple_toNat, hw0x_eq])
    rw [heq]; exact hB0xw
  -- 5. Block through {1, c} must be {1, c, y}.
  obtain ⟨w1c, h1w1c, hcw1c, hB1cw⟩ := exists_third_in_B hB f1 c h1c
  have hw1c_eq : w1c = y := by
    rcases hcover w1c with h | h | h | h | h | h | h
    · have hm := not_mem_of_disjoint_third hB hB1cw hB01a f0 f1 h01
        (Or.inr (Or.inr h.symm)) (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inl rfl))
        c (Or.inr (Or.inl rfl))
      rcases hm with hc0 | hc1 | hca
      · exact absurd hc0 h0c.symm
      · exact absurd hc1 h1c.symm
      · exact absurd hca hac.symm
    · exact absurd h h1w1c.symm
    · have hm := not_mem_of_disjoint_third hB hB1cw hB01a f1 a h1a
        (Or.inl rfl) (Or.inr (Or.inr h.symm)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
        c (Or.inr (Or.inl rfl))
      rcases hm with hc0 | hc1 | hca
      · exact absurd hc0 h0c.symm
      · exact absurd hc1 h1c.symm
      · exact absurd hca hac.symm
    · have hm := not_mem_of_disjoint_third hB hB1cw hB0bc b c hbc
        (Or.inr (Or.inr h.symm)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
        f1 (Or.inl rfl)
      rcases hm with h10 | h1b' | h1c'
      · exact absurd h10 h01.symm
      · exact absurd h1b' h1b
      · exact absurd h1c' h1c
    · exact absurd h hcw1c.symm
    · have hm := not_mem_of_disjoint_third hB hB1cw hB1bx f1 x h1x
        (Or.inl rfl) (Or.inr (Or.inr h.symm)) (Or.inl rfl) (Or.inr (Or.inr rfl))
        c (Or.inr (Or.inl rfl))
      rcases hm with hc1 | hcb | hcx'
      · exact absurd hc1 h1c.symm
      · exact absurd hcb hbc.symm
      · exact absurd hcx' hcx
    · exact h
  have hB1cy : B (mkTriple f1 c y h1c h1y hcy) := by
    have heq : mkTriple f1 c y h1c h1y hcy = mkTriple f1 c w1c h1c h1w1c hcw1c :=
      kSubset7_ext_toNat (by rw [mkTriple_toNat, mkTriple_toNat, hw1c_eq])
    rw [heq]; exact hB1cw
  -- 6. Block through {a, b} must be {a, b, y}.
  obtain ⟨wab, hawab, hbwab, hBabw⟩ := exists_third_in_B hB a b hab
  have hwab_eq : wab = y := by
    rcases hcover wab with h | h | h | h | h | h | h
    · have hm := not_mem_of_disjoint_third hB hBabw hB01a f0 a h0a
        (Or.inr (Or.inr h.symm)) (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inr rfl))
        b (Or.inr (Or.inl rfl))
      rcases hm with hb0 | hb1 | hba
      · exact absurd hb0 h0b.symm
      · exact absurd hb1 h1b.symm
      · exact absurd hba hab.symm
    · have hm := not_mem_of_disjoint_third hB hBabw hB01a f1 a h1a
        (Or.inr (Or.inr h.symm)) (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
        b (Or.inr (Or.inl rfl))
      rcases hm with hb0 | hb1 | hba
      · exact absurd hb0 h0b.symm
      · exact absurd hb1 h1b.symm
      · exact absurd hba hab.symm
    · exact absurd h hawab.symm
    · exact absurd h hbwab.symm
    · have hm := not_mem_of_disjoint_third hB hBabw hB0bc b c hbc
        (Or.inr (Or.inl rfl)) (Or.inr (Or.inr h.symm)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
        a (Or.inl rfl)
      rcases hm with ha0 | hab' | hac'
      · exact absurd ha0 h0a.symm
      · exact absurd hab' hab
      · exact absurd hac' hac
    · have hm := not_mem_of_disjoint_third hB hBabw hB1bx b x hbx
        (Or.inr (Or.inl rfl)) (Or.inr (Or.inr h.symm)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
        a (Or.inl rfl)
      rcases hm with ha1 | hab' | hax'
      · exact absurd ha1 h1a.symm
      · exact absurd hab' hab
      · exact absurd hax' hax
    · exact h
  have hBaby : B (mkTriple a b y hab hay hby) := by
    have heq : mkTriple a b y hab hay hby = mkTriple a b wab hab hawab hbwab :=
      kSubset7_ext_toNat (by rw [mkTriple_toNat, mkTriple_toNat, hwab_eq])
    rw [heq]; exact hBabw
  -- 7. Block through {a, c} must be {a, c, x}.
  obtain ⟨wac, hawac, hcwac, hBacw⟩ := exists_third_in_B hB a c hac
  have hwac_eq : wac = x := by
    rcases hcover wac with h | h | h | h | h | h | h
    · have hm := not_mem_of_disjoint_third hB hBacw hB01a f0 a h0a
        (Or.inr (Or.inr h.symm)) (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inr rfl))
        c (Or.inr (Or.inl rfl))
      rcases hm with hc0 | hc1 | hca
      · exact absurd hc0 h0c.symm
      · exact absurd hc1 h1c.symm
      · exact absurd hca hac.symm
    · have hm := not_mem_of_disjoint_third hB hBacw hB01a f1 a h1a
        (Or.inr (Or.inr h.symm)) (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
        c (Or.inr (Or.inl rfl))
      rcases hm with hc0 | hc1 | hca
      · exact absurd hc0 h0c.symm
      · exact absurd hc1 h1c.symm
      · exact absurd hca hac.symm
    · exact absurd h hawac.symm
    · have hm := not_mem_of_disjoint_third hB hBacw hB0bc b c hbc
        (Or.inr (Or.inr h.symm)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
        a (Or.inl rfl)
      rcases hm with ha0 | hab' | hac'
      · exact absurd ha0 h0a.symm
      · exact absurd hab' hab
      · exact absurd hac' hac
    · exact absurd h hcwac.symm
    · exact h
    · have hm := not_mem_of_disjoint_third hB hBacw hB1cy c y hcy
        (Or.inr (Or.inl rfl)) (Or.inr (Or.inr h.symm)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
        a (Or.inl rfl)
      rcases hm with ha1 | hac' | hay'
      · exact absurd ha1 h1a.symm
      · exact absurd hac' hac
      · exact absurd hay' hay
  have hBacx : B (mkTriple a c x hac hax hcx) := by
    have heq : mkTriple a c x hac hax hcx = mkTriple a c wac hac hawac hcwac :=
      kSubset7_ext_toNat (by rw [mkTriple_toNat, mkTriple_toNat, hwac_eq])
    rw [heq]; exact hBacw
  -- Helper: every canonical block is in `B`.
  have hcanon_in_B : ∀ S : KSubset 7 3, isFanoBlock a c x S.1.toNat = true → B S := by
    intro S hS
    simp only [isFanoBlock, fanoBlocks, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_true, beq_iff_eq] at hS
    rcases hS with h | h | h | h | h | h | h
    · rw [kSubset7_ext_toNat (S₁ := S) (S₂ := mkTriple f0 f1 a h01 h0a h1a)
            (by rw [mkTriple_toNat, h])]; exact hB01a
    · rw [kSubset7_ext_toNat (S₁ := S) (S₂ := mkTriple f0 b c h0b h0c hbc)
            (by rw [mkTriple_toNat, h])]; exact hB0bc
    · rw [kSubset7_ext_toNat (S₁ := S) (S₂ := mkTriple f0 x y h0x h0y hxy)
            (by rw [mkTriple_toNat, h])]; exact hB0xy
    · rw [kSubset7_ext_toNat (S₁ := S) (S₂ := mkTriple f1 b x h1b h1x hbx)
            (by rw [mkTriple_toNat, h])]; exact hB1bx
    · rw [kSubset7_ext_toNat (S₁ := S) (S₂ := mkTriple f1 c y h1c h1y hcy)
            (by rw [mkTriple_toNat, h])]; exact hB1cy
    · rw [kSubset7_ext_toNat (S₁ := S) (S₂ := mkTriple a b y hab hay hby)
            (by rw [mkTriple_toNat, h])]; exact hBaby
    · rw [kSubset7_ext_toNat (S₁ := S) (S₂ := mkTriple a c x hac hax hcx)
            (by rw [mkTriple_toNat, h])]; exact hBacx
  -- Conclude equivalence for all `S : KSubset 7 3`.
  refine ⟨(a, c, x), hmemParams, fun S => ⟨?_, hcanon_in_B S⟩⟩
  intro hBS
  obtain ⟨u, v, huv, huS, hvS⟩ := kSubset_has_two_mem S
  obtain ⟨T, hTfano, huT, hvT⟩ := fano_covers_all_pairs (a, c, x) hmemParams u v huv
  have hBT : B T := hcanon_in_B T hTfano
  have hST : S = T := unique_of_two_mem hB hBS hBT u v huv huS hvS huT hvT
  rw [hST]
  exact hTfano

/-! ## Parity Obstruction (`S_7 / A_7`) & Cayley's Nonexistence Theorem -/

/-- Count inversions modulo 2 of a list of natural numbers (permutation parity). -/
def listParity : List Nat → Bool
  | [] => false
  | x :: xs =>
    let inv := xs.foldl (fun acc y => if x > y then !acc else acc) false
    xor inv (listParity xs)

/-- Alternating-group parity (`S_7 / A_7` coset) of the Fano plane `(a, c, x)`. -/
def fanoSign (p : Fin 7 × Fin 7 × Fin 7) : Bool :=
  let a := p.1
  let c := p.2.1
  let x := p.2.2
  listParity [0, 1, (bOf a).1, a.1, c.1, x.1, (remElem a c x).1]

/-- Boolean disjointness test between two canonical Fano planes. -/
def fanoDisjoint (p₁ p₂ : Fin 7 × Fin 7 × Fin 7) : Bool :=
  (fanoBlocks p₁.1 p₁.2.1 p₁.2.2).all fun m =>
    !(isFanoBlock p₂.1 p₂.2.1 p₂.2.2 m)

/-- Kernel-verified parity obstruction: any two disjoint Fano planes on `Fin 7`
have opposite permutation parity in `S_7 / A_7`. -/
theorem fano_disjoint_opp_sign :
    ∀ p₁ ∈ allFanoParams, ∀ p₂ ∈ allFanoParams,
      fanoDisjoint p₁ p₂ = true → fanoSign p₁ ≠ fanoSign p₂ := by
  decide

private theorem fanoDisjoint_of_disjoint :
    ∀ p₁ ∈ allFanoParams, ∀ p₂ ∈ allFanoParams,
      (∀ S : KSubset 7 3,
        ¬ (isFanoBlock p₁.1 p₁.2.1 p₁.2.2 S.1.toNat = true ∧
           isFanoBlock p₂.1 p₂.2.1 p₂.2.2 S.1.toNat = true)) →
      fanoDisjoint p₁ p₂ = true := by
  decide

/-- **Cayley (1850)**: No three Steiner triple systems `S(2, 3, 7)` on `Fin 7`
can be pairwise disjoint. -/
theorem no_three_disjoint_steiner_2_3_7
    {B₁ B₂ B₃ : KSubset 7 3 → Prop}
    (h₁ : IsSteiner 2 3 7 B₁) (h₂ : IsSteiner 2 3 7 B₂) (h₃ : IsSteiner 2 3 7 B₃)
    (hd₁₂ : ∀ S, ¬ (B₁ S ∧ B₂ S))
    (hd₁₃ : ∀ S, ¬ (B₁ S ∧ B₃ S))
    (hd₂₃ : ∀ S, ¬ (B₂ S ∧ B₃ S)) : False := by
  obtain ⟨p₁, hp₁, hiff₁⟩ := steiner237_eq_canonical h₁
  obtain ⟨p₂, hp₂, hiff₂⟩ := steiner237_eq_canonical h₂
  obtain ⟨p₃, hp₃, hiff₃⟩ := steiner237_eq_canonical h₃
  have hdisj₁₂ : fanoDisjoint p₁ p₂ = true :=
    fanoDisjoint_of_disjoint p₁ hp₁ p₂ hp₂ (fun S ⟨hs₁, hs₂⟩ =>
      hd₁₂ S ⟨(hiff₁ S).mpr hs₁, (hiff₂ S).mpr hs₂⟩)
  have hdisj₁₃ : fanoDisjoint p₁ p₃ = true :=
    fanoDisjoint_of_disjoint p₁ hp₁ p₃ hp₃ (fun S ⟨hs₁, hs₃⟩ =>
      hd₁₃ S ⟨(hiff₁ S).mpr hs₁, (hiff₃ S).mpr hs₃⟩)
  have hdisj₂₃ : fanoDisjoint p₂ p₃ = true :=
    fanoDisjoint_of_disjoint p₂ hp₂ p₃ hp₃ (fun S ⟨hs₂, hs₃⟩ =>
      hd₂₃ S ⟨(hiff₂ S).mpr hs₂, (hiff₃ S).mpr hs₃⟩)
  have hs₁₂ := fano_disjoint_opp_sign p₁ hp₁ p₂ hp₂ hdisj₁₂
  have hs₁₃ := fano_disjoint_opp_sign p₁ hp₁ p₃ hp₃ hdisj₁₃
  have hs₂₃ := fano_disjoint_opp_sign p₂ hp₂ p₃ hp₃ hdisj₂₃
  cases h1 : fanoSign p₁ <;> cases h2 : fanoSign p₂ <;> cases h3 : fanoSign p₃ <;> simp_all

/-- No Large Set `LS(2, 3, 7)` exists (it would require 5 pairwise disjoint Fano planes). -/
theorem not_isLargeSet_2_3_7 : ¬ IsLargeSet 2 3 7 := by
  rintro ⟨f, hf⟩
  have h0 := hf ⟨0, by decide⟩
  have h1 := hf ⟨1, by decide⟩
  have h2 := hf ⟨2, by decide⟩
  refine no_three_disjoint_steiner_2_3_7 h0 h1 h2 ?_ ?_ ?_
  · intro S ⟨hs0, hs1⟩; rw [hs0] at hs1; exact absurd (congrArg Fin.val hs1) (by decide)
  · intro S ⟨hs0, hs2⟩; rw [hs0] at hs2; exact absurd (congrArg Fin.val hs2) (by decide)
  · intro S ⟨hs1, hs2⟩; rw [hs1] at hs2; exact absurd (congrArg Fin.val hs2) (by decide)

end Erdos835.CaseK4

namespace Erdos835

/-- **Complete Disproof of Erdős Problem #835 for `k = 4` (`p = 5`)**:
an Erdős #835 coloring for `k = 4` implies `IsLargeSet 3 4 8`, which by 1-point
contraction (`erdos835_contract 4 1`) implies `IsLargeSet 2 3 7`, contradicting
Cayley's (1850) nonexistence of 3 pairwise disjoint Fano planes `S(2, 3, 7)`. -/
theorem erdos835_k4_false : ¬ Erdos835Exists 4 := by
  intro h
  exact CaseK4.not_isLargeSet_2_3_7 (erdos835_contract 4 1 (by decide) (by decide) h)

end Erdos835
