import Erdos835.Defs

/-!
# Structural Theorems for Erdős Problem #835

Pure Lean 4 core proofs (zero external dependencies) of:
1. `erdos835_k2_exists`: constructive kernel-verified 3-coloring for `k = 2`.
2. `erdos835_iff_johnsonProper`: equivalence with proper `(k + 1)`-coloring of `J(2k, k)`.
3. `erdos835_iff_largeSet`: equivalence with a Large Set `LS(k - 1, k, 2k)` of Steiner systems.
4. `steiner_contract`, `largeSet_contract`, `erdos835_contract`: derived design & large-set contraction.
5. `steiner_card_mul_choose`, `steiner_divisibility`, `erdos835_divisibility`:
   double-counting replication divisibility `(k + 1) ∣ Nat.choose (k + r) r` for all `1 ≤ r ≤ k`.
-/

namespace Erdos835

/-! ## 1. Constructive Existence for `k = 2` -/

/-- Explicit 3-coloring of the 6 two-element subsets of `Fin 4`:
pairs of complementary 2-subsets share each color. -/
def coloringK2 (s : KSubset 4 2) : Fin 3 :=
  match s.1.toNat with
  | 3 | 12 => ⟨0, by decide⟩
  | 5 | 10 => ⟨1, by decide⟩
  | _ => ⟨2, by decide⟩

theorem isErdos835Coloring_k2 : IsErdos835Coloring 2 coloringK2 := by
  unfold IsErdos835Coloring
  decide

theorem erdos835_k2_exists : Erdos835Exists 2 :=
  ⟨coloringK2, isErdos835Coloring_k2⟩

/-! ## 2. Binomial & List Counting Utilities -/

theorem choose_succ_self (n : Nat) : Nat.choose (n + 1) n = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.choose_succ_succ, ih, Nat.choose_self]

theorem choose_mul_succ : ∀ (n j : Nat),
    (n - j) * Nat.choose n j = (j + 1) * Nat.choose n (j + 1)
  | 0, j => by simp
  | n + 1, 0 => by simp [Nat.choose_one_right]; omega
  | n + 1, j + 1 => by
    by_cases hjn : j + 1 ≤ n
    · have hsub : n + 1 - (j + 1) = n - j := by omega
      have hsub2 : n - j = (n - (j + 1)) + 1 := by omega
      rw [hsub, Nat.choose_succ_succ, Nat.mul_add]
      rw [choose_mul_succ n j]
      have hstep : (n - j) * Nat.choose n (j + 1) =
          Nat.choose n (j + 1) + (n - (j + 1)) * Nat.choose n (j + 1) := by
        rw [hsub2, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hstep, choose_mul_succ n (j + 1)]
      rw [Nat.choose_succ_succ]
      have h1 : (j + 1) * Nat.choose n (j + 1) +
          (Nat.choose n (j + 1) + (j + 2) * Nat.choose n (j + 2)) =
          (j + 2) * Nat.choose n (j + 1) + (j + 2) * Nat.choose n (j + 2) := by
        have hadd : (j + 2) * Nat.choose n (j + 1) =
            (j + 1) * Nat.choose n (j + 1) + Nat.choose n (j + 1) := by
          rw [Nat.succ_mul]
        omega
      rw [h1, ← Nat.mul_add]
    · have hgt : n < j + 1 := by omega
      have hgt2 : n + 1 < j + 2 := by omega
      rw [Nat.choose_eq_zero_of_lt hgt2, Nat.mul_zero]
      by_cases heq : j + 1 = n + 1
      · rw [heq]; simp
      · have hlt : n + 1 < j + 1 := by omega
        rw [Nat.choose_eq_zero_of_lt hlt, Nat.mul_zero]

/-- Number of `t`-subsets contained in any fixed `k`-subset `B` of `Fin n` is `C(k, t)`. -/
theorem countP_sub_kSubsets : ∀ {n k t : Nat} (B : KSubset n k),
    (kSubsets n t).countP (fun T => T.1.sub B.1) = Nat.choose k t
  | n, k, 0, B => by
    simp only [kSubsets, List.countP_cons, List.countP_nil, Nat.choose_zero_right]
    have hempty : ∀ {m : Nat} (s : Subset m), (Subset.empty m).sub s = true := by
      intro m s
      induction s with
      | nil => rfl
      | cons b s ih => simp [Subset.empty, ih]
    simp [hempty B.1]
  | 0, k, t + 1, ⟨.nil, hB⟩ => by
    simp only [Subset.card_nil] at hB
    subst hB
    rfl
  | n + 1, k, t + 1, ⟨.cons false s, hB⟩ => by
    simp only [Subset.card_cons_false] at hB
    simp only [kSubsets, List.countP_append, List.countP_map]
    have hfalse : (kSubsets n t).countP ((fun T : KSubset (n + 1) (t + 1) => T.1.sub (.cons false s)) ∘ KSubset.consTrue) = 0 := by
      rw [List.countP_eq_zero]
      intro x _
      simp [Function.comp, KSubset.consTrue]
    have htrue : (kSubsets n (t + 1)).countP ((fun T : KSubset (n + 1) (t + 1) => T.1.sub (.cons false s)) ∘ KSubset.consFalse) =
        (kSubsets n (t + 1)).countP (fun T => T.1.sub s) := by
      congr 1
    rw [hfalse, Nat.zero_add, htrue]
    exact countP_sub_kSubsets (n := n) (k := k) (t := t + 1) ⟨s, hB⟩
  | n + 1, k, t + 1, ⟨.cons true s, hB⟩ => by
    simp only [Subset.card_cons_true] at hB
    subst hB
    simp only [kSubsets, List.countP_append, List.countP_map]
    have h1 : (kSubsets n t).countP ((fun T : KSubset (n + 1) (t + 1) => T.1.sub (.cons true s)) ∘ KSubset.consTrue) =
        (kSubsets n t).countP (fun T => T.1.sub s) := by
      congr 1
    have h2 : (kSubsets n (t + 1)).countP ((fun T : KSubset (n + 1) (t + 1) => T.1.sub (.cons true s)) ∘ KSubset.consFalse) =
        (kSubsets n (t + 1)).countP (fun T => T.1.sub s) := by
      congr 1
    rw [h1, h2]
    rw [countP_sub_kSubsets (n := n) (k := s.card) (t := t) ⟨s, rfl⟩]
    rw [countP_sub_kSubsets (n := n) (k := s.card) (t := t + 1) ⟨s, rfl⟩]
    rfl

private theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l₁, l₂, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub a (by simp)
    have hsub' : ∀ x ∈ l₁, x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (by simp [hx]))
    have ih := length_le_of_nodup_subset hnd.2 hsub'
    have herase : (l₂.erase a).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

private theorem length_filter_eq_countP {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length = l.countP p := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.filter_cons, List.countP_cons]
    cases p a <;> simp [ih]

private theorem inj_of_surj_fin {α : Type} [DecidableEq α] {m : Nat} {l : List α}
    (hlen : l.length ≤ m) (f : α → Fin m)
    (hsurj : ∀ y : Fin m, ∃ x ∈ l, f x = y) :
    ∀ x₁ ∈ l, ∀ x₂ ∈ l, f x₁ = f x₂ → x₁ = x₂ := by
  intro x₁ hx₁ x₂ hx₂ hfeq
  by_cases h : x₁ = x₂
  · exact h
  · exfalso
    let l' := l.erase x₁
    have hlen' : l'.length < m := by
      have her := List.length_erase_of_mem hx₁
      have hpos : 0 < l.length := List.length_pos_of_mem hx₁
      change (l.erase x₁).length < m
      omega
    have hsub : ∀ y ∈ List.finRange m, y ∈ l'.map f := by
      intro y _
      rcases hsurj y with ⟨x, hx, hfx⟩
      rw [List.mem_map]
      by_cases hxx₁ : x = x₁
      · refine ⟨x₂, (List.mem_erase_of_ne (Ne.symm h)).mpr hx₂, ?_⟩
        rw [← hfeq, ← hxx₁, hfx]
      · exact ⟨x, (List.mem_erase_of_ne hxx₁).mpr hx, hfx⟩
    have hle := length_le_of_nodup_subset (List.nodup_finRange m) hsub
    rw [List.length_finRange, List.length_map] at hle
    omega

private theorem surj_of_inj_fin {α : Type} [DecidableEq α] {m : Nat} {l : List α}
    (hnd : l.Nodup) (hlen : l.length = m) (f : α → Fin m)
    (hinj : ∀ x₁ ∈ l, ∀ x₂ ∈ l, f x₁ = f x₂ → x₁ = x₂) :
    ∀ y : Fin m, ∃ x ∈ l, f x = y := by
  intro y
  by_cases hmem : y ∈ l.map f
  · rw [List.mem_map] at hmem
    exact hmem
  · exfalso
    have hndf : (l.map f).Nodup := by
      clear hlen hmem y
      induction l with
      | nil => exact List.nodup_nil
      | cons a tl ih =>
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd.2 (fun x₁ hx₁ x₂ hx₂ h => hinj x₁ (by simp [hx₁]) x₂ (by simp [hx₂]) h)⟩
        intro hma
        rw [List.mem_map] at hma
        rcases hma with ⟨b, hb, hfb⟩
        have hab : b = a := hinj b (by simp [hb]) a (by simp) hfb
        exact hnd.1 (hab ▸ hb)
    have hsub : ∀ z ∈ l.map f, z ∈ (List.finRange m).erase y := by
      intro z hz
      have hne : z ≠ y := fun h => hmem (h ▸ hz)
      exact (List.mem_erase_of_ne hne).mpr (List.mem_finRange z)
    have hle := length_le_of_nodup_subset hndf hsub
    rw [List.length_map, hlen, List.length_erase_of_mem (List.mem_finRange y),
      List.length_finRange] at hle
    have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) y.2
    omega

/-! ## 3. Equivalence with Johnson Graph Coloring and Large Sets -/

/-- Every Erdős #835 coloring is injective on the `k`-subsets of any `(k + 1)`-subset. -/
theorem erdos835_inj_on_sub {k : Nat} {c : KSubset (2 * k) k → Fin (k + 1)}
    (hc : IsErdos835Coloring k c) (A : KSubset (2 * k) (k + 1))
    {S₁ S₂ : KSubset (2 * k) k}
    (h1 : S₁.1.sub A.1 = true) (h2 : S₂.1.sub A.1 = true)
    (heq : c S₁ = c S₂) : S₁ = S₂ := by
  let L := (kSubsets (2 * k) k).filter (fun S => S.1.sub A.1)
  have hlen : L.length = k + 1 := by
    rw [length_filter_eq_countP, countP_sub_kSubsets A, choose_succ_self]
  have hsurj : ∀ col : Fin (k + 1), ∃ S ∈ L, c S = col := by
    intro col
    rcases hc A col with ⟨S, hsub, hcol⟩
    exact ⟨S, List.mem_filter.mpr ⟨kSubsets_mem S, hsub⟩, hcol⟩
  have hS1 : S₁ ∈ L := List.mem_filter.mpr ⟨kSubsets_mem S₁, h1⟩
  have hS2 : S₂ ∈ L := List.mem_filter.mpr ⟨kSubsets_mem S₂, h2⟩
  exact inj_of_surj_fin (Nat.le_of_eq hlen) c hsurj S₁ hS1 S₂ hS2 heq

/-- Equivalence between Erdős #835 colorings and proper `(k + 1)`-colorings of `J(2k, k)`. -/
theorem erdos835_iff_johnsonProper {k : Nat} (c : KSubset (2 * k) k → Fin (k + 1)) :
    IsErdos835Coloring k c ↔ IsJohnsonProperColoring k c := by
  constructor
  · intro hc S₁ S₂ hadj heq
    have hcu := Subset.card_inter_add_card_union S₁.1 S₂.1
    have hcardU : (S₁.1.union S₂.1).card = k + 1 := by
      have h1 := S₁.2
      have h2 := S₂.2
      unfold IsJohnsonAdjacent at hadj
      omega
    let A : KSubset (2 * k) (k + 1) := ⟨S₁.1.union S₂.1, hcardU⟩
    have hS12 : S₁ = S₂ :=
      erdos835_inj_on_sub hc A (Subset.left_sub_union S₁.1 S₂.1)
        (Subset.right_sub_union S₁.1 S₂.1) heq
    subst hS12
    have hinter : S₁.1.inter S₁.1 = S₁.1 := by
      apply Subset.sub_antisymm (Subset.inter_sub_left _ _)
      exact Subset.sub_inter_of_sub (Subset.sub_refl _) (Subset.sub_refl _)
    unfold IsJohnsonAdjacent at hadj
    rw [hinter, S₁.2] at hadj
    omega
  · intro hprop A col
    let L := (kSubsets (2 * k) k).filter (fun S => S.1.sub A.1)
    have hnd : L.Nodup := (kSubsets_nodup (2 * k) k).filter _
    have hlen : L.length = k + 1 := by
      rw [length_filter_eq_countP, countP_sub_kSubsets A, choose_succ_self]
    have hinj : ∀ S₁ ∈ L, ∀ S₂ ∈ L, c S₁ = c S₂ → S₁ = S₂ := by
      intro S₁ h1 S₂ h2 heq
      by_cases hS : S₁ = S₂
      · exact hS
      · exfalso
        have hsub1 : S₁.1.sub A.1 = true := (List.mem_filter.mp h1).2
        have hsub2 : S₂.1.sub A.1 = true := (List.mem_filter.mp h2).2
        have hunion_sub : (S₁.1.union S₂.1).sub A.1 = true :=
          Subset.union_sub_of_sub hsub1 hsub2
        have hle : (S₁.1.union S₂.1).card ≤ k + 1 := by
          have := Subset.sub_card_le hunion_sub
          rw [A.2] at this
          exact this
        have hge : k ≤ (S₁.1.union S₂.1).card := by
          have := Subset.sub_card_le (Subset.left_sub_union S₁.1 S₂.1)
          rw [S₁.2] at this
          exact this
        have hne_k : (S₁.1.union S₂.1).card ≠ k := by
          intro hck
          have h1eq : S₁.1 = S₁.1.union S₂.1 :=
            Subset.eq_of_sub_of_card_eq (Subset.left_sub_union S₁.1 S₂.1) (by rw [S₁.2, hck])
          have h2eq : S₂.1 = S₁.1.union S₂.1 :=
            Subset.eq_of_sub_of_card_eq (Subset.right_sub_union S₁.1 S₂.1) (by rw [S₂.2, hck])
          exact hS (Subtype.ext (h1eq.trans h2eq.symm))
        have hcardU : (S₁.1.union S₂.1).card = k + 1 := by omega
        have hcu := Subset.card_inter_add_card_union S₁.1 S₂.1
        have hadj : IsJohnsonAdjacent S₁ S₂ := by
          unfold IsJohnsonAdjacent
          have hs1 := S₁.2
          have hs2 := S₂.2
          omega
        exact hprop S₁ S₂ hadj heq
    rcases surj_of_inj_fin hnd hlen c hinj col with ⟨S, hS, hcol⟩
    exact ⟨S, (List.mem_filter.mp hS).2, hcol⟩

/-- Complement equivalence: `c` is an Erdős #835 coloring iff every color class of
`S ↦ c (compl S)` is a Steiner system `S(k - 1, k, 2k)`. -/
theorem erdos835_iff_steiner_compl {k : Nat} (hk : 1 ≤ k)
    (c : KSubset (2 * k) k → Fin (k + 1)) :
    IsErdos835Coloring k c ↔
      ∀ col : Fin (k + 1), IsSteiner (k - 1) k (2 * k) (fun S => c S.complHalf = col) := by
  constructor
  · intro hc col T
    let A := T.complMinus hk
    constructor
    · rcases hc A col with ⟨S', hsub, hcol⟩
      refine ⟨S'.complHalf, ?_, ?_⟩
      · simpa using hcol
      · have h1 : T.1.sub S'.complHalf.1 = S'.complHalf.1.compl.sub T.1.compl := by
          rw [Subset.sub_compl_iff]
        rw [h1]
        change S'.1.compl.compl.sub A.1 = true
        rw [Subset.compl_compl]
        exact hsub
    · intro S₁ S₂ hB1 hsub1 hB2 hsub2
      have h1 : S₁.complHalf.1.sub A.1 = true := by
        change S₁.1.compl.sub T.1.compl = true
        rw [Subset.sub_compl_iff]
        exact hsub1
      have h2 : S₂.complHalf.1.sub A.1 = true := by
        change S₂.1.compl.sub T.1.compl = true
        rw [Subset.sub_compl_iff]
        exact hsub2
      have heq := erdos835_inj_on_sub hc A h1 h2 (hB1.trans hB2.symm)
      have := congrArg KSubset.complHalf heq
      simpa using this
  · intro hst A col
    let T := A.complPlus hk
    rcases (hst col T).1 with ⟨S, hcol, hsub⟩
    refine ⟨S.complHalf, ?_, hcol⟩
    have h1 : S.1.compl.sub T.1.compl = true := by
      rw [Subset.sub_compl_iff]
      exact hsub
    change S.1.compl.sub A.1 = true
    have hTA : T.1.compl = A.1 := Subset.compl_compl A.1
    rwa [hTA] at h1

/-- Equivalence between `Erdos835Exists k` and the existence of a Large Set `LS(k - 1, k, 2k)`. -/
theorem erdos835_iff_largeSet {k : Nat} (hk : 1 ≤ k) :
    Erdos835Exists k ↔ IsLargeSet (k - 1) k (2 * k) := by
  have hdim : Nat.choose (2 * k - (k - 1)) (k - (k - 1)) = k + 1 := by
    have h1 : 2 * k - (k - 1) = k + 1 := by omega
    have h2 : k - (k - 1) = 1 := by omega
    rw [h1, h2, Nat.choose_one_right]
  constructor
  · rintro ⟨c, hc⟩
    have hst := (erdos835_iff_steiner_compl hk c).mp hc
    refine ⟨fun S => (c S.complHalf).cast hdim.symm, ?_⟩
    intro col T
    have hT := hst (col.cast hdim) T
    constructor
    · rcases hT.1 with ⟨S, hcol, hsub⟩
      refine ⟨S, ?_, hsub⟩
      exact Fin.ext (by simpa using congrArg Fin.val hcol)
    · intro S₁ S₂ h1 hsub1 h2 hsub2
      exact hT.2 S₁ S₂
        (Fin.ext (by simpa using congrArg Fin.val h1)) hsub1
        (Fin.ext (by simpa using congrArg Fin.val h2)) hsub2
  · rintro ⟨f, hf⟩
    let c : KSubset (2 * k) k → Fin (k + 1) := fun S => (f S.complHalf).cast hdim
    refine ⟨c, (erdos835_iff_steiner_compl hk c).mpr ?_⟩
    intro col T
    have hT := hf (col.cast hdim.symm) T
    constructor
    · rcases hT.1 with ⟨S, hcol, hsub⟩
      refine ⟨S, ?_, hsub⟩
      change (f S.complHalf.complHalf).cast hdim = col
      rw [KSubset.complHalf_complHalf]
      exact Fin.ext (by simpa using congrArg Fin.val hcol)
    · intro S₁ S₂ h1 hsub1 h2 hsub2
      have h1' : f S₁ = col.cast hdim.symm := by
        change (f S₁.complHalf.complHalf).cast hdim = col at h1
        rw [KSubset.complHalf_complHalf] at h1
        exact Fin.ext (by simpa using congrArg Fin.val h1)
      have h2' : f S₂ = col.cast hdim.symm := by
        change (f S₂.complHalf.complHalf).cast hdim = col at h2
        rw [KSubset.complHalf_complHalf] at h2
        exact Fin.ext (by simpa using congrArg Fin.val h2)
      exact hT.2 S₁ S₂ h1' hsub1 h2' hsub2

/-! ## 4. Derived Design & Large-Set Contraction Theorems -/

/-- One-point contraction of a Steiner system: fixing point `0` maps `S(t+1, k+1, v+1)`
to a derived Steiner system `S(t, k, v)`. -/
theorem steiner_contract {t k v : Nat} {B : KSubset (v + 1) (k + 1) → Prop}
    (hB : IsSteiner (t + 1) (k + 1) (v + 1) B) :
    IsSteiner t k v (fun S => B S.consTrue) := by
  intro T
  have hT := hB T.consTrue
  constructor
  · rcases hT.1 with ⟨⟨s, hs⟩, hBs, hsub⟩
    cases s with
    | cons b s' =>
      cases b with
      | false =>
        simp [KSubset.consTrue] at hsub
      | true =>
        simp only [KSubset.consTrue, Subset.sub_cons, Bool.not_true, Bool.false_or,
          Bool.true_and] at hsub
        simp only [Subset.card_cons_true] at hs
        exact ⟨⟨s', Nat.succ.inj hs⟩, hBs, hsub⟩
  · intro S₁ S₂ h1 hsub1 h2 hsub2
    have hsub1' : T.consTrue.1.sub S₁.consTrue.1 = true := by
      simpa [KSubset.consTrue] using hsub1
    have hsub2' : T.consTrue.1.sub S₂.consTrue.1 = true := by
      simpa [KSubset.consTrue] using hsub2
    exact KSubset.consTrue_injective (hT.2 S₁.consTrue S₂.consTrue h1 hsub1' h2 hsub2')

/-- One-point contraction of a Large Set: `LS(t + 1, k + 1, v + 1)` implies `LS(t, k, v)`. -/
theorem largeSet_contract {t k v : Nat} (h : IsLargeSet (t + 1) (k + 1) (v + 1)) :
    IsLargeSet t k v := by
  have hdim : Nat.choose (v + 1 - (t + 1)) (k + 1 - (t + 1)) = Nat.choose (v - t) (k - t) := by
    rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
  rcases h with ⟨f, hf⟩
  refine ⟨fun S => (f S.consTrue).cast hdim, ?_⟩
  intro col
  have hst := steiner_contract (hf (col.cast hdim.symm))
  intro T
  have hT := hst T
  constructor
  · rcases hT.1 with ⟨S, hcol, hsub⟩
    exact ⟨S, Fin.ext (by simpa using congrArg Fin.val hcol), hsub⟩
  · intro S₁ S₂ h1 hsub1 h2 hsub2
    exact hT.2 S₁ S₂
      (Fin.ext (by simpa using congrArg Fin.val h1)) hsub1
      (Fin.ext (by simpa using congrArg Fin.val h2)) hsub2

/-- Iterated `s`-point contraction of a Steiner system. -/
theorem steiner_contract_iter : ∀ (s : Nat) {t k v : Nat},
    s ≤ t → s ≤ k → s ≤ v →
    (∃ B : KSubset v k → Prop, IsSteiner t k v B) →
    ∃ B' : KSubset (v - s) (k - s) → Prop, IsSteiner (t - s) (k - s) (v - s) B'
  | 0, _, _, _, _, _, _, h => h
  | s + 1, t, k, v, hst, hsk, hsv, h => by
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
    rcases h with ⟨B, hB⟩
    have hstep : ∃ B₁, IsSteiner t' k' v' B₁ := ⟨fun S => B S.consTrue, steiner_contract hB⟩
    have ih := steiner_contract_iter s (by omega) (by omega) (by omega) hstep
    rw [Nat.succ_sub_succ, Nat.succ_sub_succ, Nat.succ_sub_succ]
    exact ih

/-- Iterated `s`-point contraction of a Large Set. -/
theorem largeSet_contract_iter : ∀ (s : Nat) {t k v : Nat},
    s ≤ t → s ≤ k → s ≤ v →
    IsLargeSet t k v → IsLargeSet (t - s) (k - s) (v - s)
  | 0, _, _, _, _, _, _, h => h
  | s + 1, t, k, v, hst, hsk, hsv, h => by
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
    have ih := largeSet_contract_iter s (by omega) (by omega) (by omega) (largeSet_contract h)
    simpa [Nat.succ_sub_succ] using ih

/-- Any Erdős #835 coloring for `k` induces a Large Set `LS(k - 1 - s, k - s, 2k - s)`
for every `0 ≤ s ≤ k - 1`. -/
theorem erdos835_contract (k s : Nat) (hk : 1 ≤ k) (hs : s ≤ k - 1)
    (h : Erdos835Exists k) :
    IsLargeSet (k - 1 - s) (k - s) (2 * k - s) :=
  largeSet_contract_iter s hs (by omega) (by omega) ((erdos835_iff_largeSet hk).mp h)

/-! ## 5. Double-Counting Replication & Divisibility Lemma -/

private theorem sum_map_const {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ tl ih =>
    simp [ih, Nat.succ_mul, Nat.add_comm]

private theorem sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem countP_eq_sum_map {α : Type} (l : List α) (p : α → Bool) :
    l.countP p = (l.map (fun x => if p x then 1 else 0)).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.countP_cons, List.map_cons, List.sum_cons, ih]
    cases p a <;> simp <;> omega

private theorem sum_countP_swap {α β : Type} (xs : List α) (ys : List β) (p : α → β → Bool) :
    (xs.map (fun x => ys.countP (fun y => p x y))).sum =
    (ys.map (fun y => xs.countP (fun x => p x y))).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.countP_nil]
    rw [sum_map_const, Nat.mul_zero]
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have hstep : ∀ y, (a :: tl).countP (fun x => p x y) =
        (if p a y then 1 else 0) + tl.countP (fun x => p x y) := by
      intro y
      simp only [List.countP_cons]
      cases p a y <;> simp <;> omega
    have hrhs : (ys.map (fun y => (a :: tl).countP (fun x => p x y))).sum =
        (ys.map (fun y => if p a y then 1 else 0)).sum +
        (ys.map (fun y => tl.countP (fun x => p x y))).sum := by
      rw [← sum_map_add]
      congr 1
      apply List.map_congr_left
      intro y _
      exact hstep y
    rw [hrhs, ← countP_eq_sum_map]

private theorem countP_eq_one_of_unique {α : Type} {l : List α} (hnd : l.Nodup)
    (p : α → Bool) {x₀ : α} (hx₀ : x₀ ∈ l) (hp₀ : p x₀ = true)
    (huniq : ∀ x ∈ l, p x = true → x = x₀) :
    l.countP p = 1 := by
  induction l with
  | nil => cases hx₀
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.mem_cons] at hx₀
    simp only [List.countP_cons]
    rcases hx₀ with rfl | hmem
    · rw [hp₀]
      have hzero : tl.countP p = 0 := by
        rw [List.countP_eq_zero]
        intro x hx hpx
        have hxa := huniq x (by simp [hx]) hpx
        exact hnd.1 (hxa ▸ hx)
      simp [hzero]
    · have hpa : p a = false := by
        cases h : p a with
        | false => rfl
        | true =>
          have hax := huniq a (by simp) h
          exact absurd (hax ▸ hmem) hnd.1
      rw [hpa]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih hnd.2 hmem (fun x hx hpx => huniq x (by simp [hx]) hpx)

/-- Double-counting block count identity for any Steiner system `S(t, k, v)`:
`|B| * C(k, t) = C(v, t)`. -/
theorem steiner_card_mul_choose {t k v : Nat} (B : KSubset v k → Prop) [DecidablePred B]
    (hB : IsSteiner t k v B) :
    ((kSubsets v k).filter (fun S => decide (B S))).length * Nat.choose k t = Nat.choose v t := by
  let blocks := (kSubsets v k).filter (fun S => decide (B S))
  have hnd : blocks.Nodup := (kSubsets_nodup v k).filter _
  have hlhs : (blocks.map (fun S => (kSubsets v t).countP (fun T => T.1.sub S.1))).sum =
      blocks.length * Nat.choose k t := by
    have hcongr : blocks.map (fun S => (kSubsets v t).countP (fun T => T.1.sub S.1)) =
        blocks.map (fun _ => Nat.choose k t) := by
      apply List.map_congr_left
      intro S _
      exact countP_sub_kSubsets S
    rw [hcongr, sum_map_const]
  have hrhs : ((kSubsets v t).map (fun T => blocks.countP (fun S => T.1.sub S.1))).sum =
      Nat.choose v t := by
    have hcongr : (kSubsets v t).map (fun T => blocks.countP (fun S => T.1.sub S.1)) =
        (kSubsets v t).map (fun _ => 1) := by
      apply List.map_congr_left
      intro T _
      rcases (hB T).1 with ⟨S₀, hBS₀, hsub₀⟩
      have hS₀mem : S₀ ∈ blocks := List.mem_filter.mpr ⟨kSubsets_mem S₀, decide_eq_true hBS₀⟩
      exact countP_eq_one_of_unique hnd (fun S => T.1.sub S.1) hS₀mem hsub₀ (fun S hS hsub =>
        (hB T).2 S S₀ (of_decide_eq_true (List.mem_filter.mp hS).2) hsub hBS₀ hsub₀)
    rw [hcongr, sum_map_const, kSubsets_length, Nat.mul_one]
  rw [← hlhs, sum_countP_swap, hrhs]

/-- Replication divisibility theorem for any Steiner system `S(k - 1, k, 2k)`:
for every `1 ≤ r ≤ k`, `(k + 1) ∣ Nat.choose (k + r) r`. -/
theorem steiner_divisibility {k r : Nat} (hr1 : 1 ≤ r) (hrk : r ≤ k)
    {B : KSubset (2 * k) k → Prop} (hB : IsSteiner (k - 1) k (2 * k) B) :
    (k + 1) ∣ Nat.choose (k + r) r := by
  let s := k - r
  have hst : s ≤ k - 1 := by omega
  have hsk : s ≤ k := by omega
  have hsv : s ≤ 2 * k := by omega
  have hst_ex : ∃ B' : KSubset (2 * k - s) (k - s) → Prop,
      IsSteiner (k - 1 - s) (k - s) (2 * k - s) B' :=
    steiner_contract_iter s hst hsk hsv ⟨B, hB⟩
  have ht_eq : k - 1 - s = r - 1 := by omega
  have hk_eq : k - s = r := by omega
  have hv_eq : 2 * k - s = k + r := by omega
  rw [ht_eq, hk_eq, hv_eq] at hst_ex
  rcases hst_ex with ⟨B₀, hB₀⟩
  letI : DecidablePred B₀ := fun x => Classical.propDecidable (B₀ x)
  have hcnt := steiner_card_mul_choose B₀ hB₀
  generalize ((kSubsets (k + r) r).filter (fun S => decide (B₀ S))).length = m at hcnt
  have hchoose_r : Nat.choose r (r - 1) = r := by
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    exact choose_succ_self r'
  rw [hchoose_r] at hcnt
  have hbinom := choose_mul_succ (k + r) (r - 1)
  have h1 : k + r - (r - 1) = k + 1 := by omega
  have h2 : r - 1 + 1 = r := by omega
  rw [h1, h2] at hbinom
  have hmul : r * ((k + 1) * m) = r * Nat.choose (k + r) r := by
    rw [← hbinom, ← hcnt]
    have : r * ((k + 1) * m) = (k + 1) * (m * r) := by
      rw [Nat.mul_left_comm, Nat.mul_comm r m]
    exact this
  have heq : (k + 1) * m = Nat.choose (k + r) r :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) hmul
  exact ⟨m, heq.symm⟩

/-- Every Erdős #835 coloring for `k` implies `(k + 1) ∣ Nat.choose (k + r) r` for all `1 ≤ r ≤ k`. -/
theorem erdos835_divisibility {k r : Nat} (hr1 : 1 ≤ r) (hrk : r ≤ k)
    (h : Erdos835Exists k) : (k + 1) ∣ Nat.choose (k + r) r := by
  have hk : 1 ≤ k := by omega
  rcases h with ⟨c, hc⟩
  have hst := (erdos835_iff_steiner_compl hk c).mp hc ⟨0, Nat.succ_pos k⟩
  exact steiner_divisibility hr1 hrk hst

end Erdos835
