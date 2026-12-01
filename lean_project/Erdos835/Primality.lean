import Erdos835.Defs
import Erdos835.Structure

/-!
# Primality Theorem for Erdős Problem #835

Pure Lean 4 core proof (zero external dependencies) of the Kummer / Ma–Tang primality condition:
if a Steiner system `S(k - 1, k, 2k)` (or an Erdős #835 coloring for `k`) exists with `k ≥ 1`,
then `k + 1` MUST be prime!

In particular, every composite `k + 1` (`k = 3, 5, 7, 8, 9, 11, 13, 14, 15, ...`) is immediately
refuted as a one-line corollary.
-/

namespace Erdos835

/-- Rising product `a * (a + 1) * ... * (a + n - 1)`. -/
def risingProd : Nat → Nat → Nat
  | _, 0 => 1
  | a, n + 1 => a * risingProd (a + 1) n

/-- Fundamental identity relating factorial, binomial coefficient, and rising product:
`r! * C(k + r, r) = (k + 1) * (k + 2) * ... * (k + r)`. -/
theorem factorial_mul_choose_eq_risingProd : ∀ (r k : Nat),
    Nat.factorial r * Nat.choose (k + r) r = risingProd (k + 1) r
  | 0, _ => by simp [risingProd]
  | r + 1, k => by
    have hbinom := choose_mul_succ (k + (r + 1)) r
    have hsub : k + (r + 1) - r = k + 1 := by omega
    rw [hsub] at hbinom
    have hidx : k + (r + 1) = (k + 1) + r := by omega
    calc
      Nat.factorial (r + 1) * Nat.choose (k + (r + 1)) (r + 1)
          = Nat.factorial r * ((r + 1) * Nat.choose (k + (r + 1)) (r + 1)) := by
            rw [Nat.factorial_succ, Nat.mul_comm (r + 1), Nat.mul_assoc]
      _ = Nat.factorial r * ((k + 1) * Nat.choose ((k + 1) + r) r) := by
            rw [← hbinom, hidx]
      _ = (k + 1) * (Nat.factorial r * Nat.choose ((k + 1) + r) r) := by
            rw [Nat.mul_left_comm]
      _ = (k + 1) * risingProd ((k + 1) + 1) r := by
            rw [factorial_mul_choose_eq_risingProd r (k + 1)]
      _ = risingProd (k + 1) (r + 1) := rfl

/-- Euclid's lemma for `Nat.Prime`: if `p` is prime and `p ∣ a * b`, then `p ∣ a ∨ p ∣ b`. -/
theorem prime_dvd_mul {p a b : Nat} (hp : Nat.Prime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.Coprime p a := by
      unfold Nat.Coprime
      rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | hp'
      · exact h1
      · exfalso
        exact ha (hp' ▸ Nat.gcd_dvd_right p a)
    exact hcop.dvd_of_dvd_mul_left h

/-- If a prime `p` divides `risingProd a m`, then `p` divides `a + i` for some `i < m`. -/
theorem prime_dvd_risingProd : ∀ {p a m : Nat},
    Nat.Prime p → p ∣ risingProd a m → ∃ i, i < m ∧ p ∣ a + i
  | p, _, 0, hp, h => by
    simp only [risingProd] at h
    have hle : p ≤ 1 := Nat.le_of_dvd Nat.zero_lt_one h
    have hp2 := hp.1
    omega
  | p, a, m + 1, hp, h => by
    simp only [risingProd] at h
    rcases prime_dvd_mul hp h with h1 | h2
    · exact ⟨0, Nat.succ_pos m, by simpa using h1⟩
    · rcases prime_dvd_risingProd hp h2 with ⟨i, hi, hdvd⟩
      refine ⟨i + 1, Nat.succ_lt_succ hi, ?_⟩
      have heq : a + 1 + i = a + (i + 1) := by omega
      rwa [heq] at hdvd

/-- Every natural number `n ≥ 2` has a prime divisor. -/
theorem exists_prime_dvd (n : Nat) (hn : 2 ≤ n) : ∃ p, Nat.Prime p ∧ p ∣ n := by
  by_cases hp : Nat.Prime n
  · exact ⟨n, hp, Nat.dvd_refl n⟩
  · have hex : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n :=
      Classical.byContradiction fun hnone =>
        hp ⟨hn, fun d hd => Classical.byContradiction fun hne =>
          hnone ⟨d, hd, fun h1 => hne (Or.inl h1), fun h2 => hne (Or.inr h2)⟩⟩
    rcases hex with ⟨d, hdvd, hne1, hnen⟩
    have hdpos : 0 < d := by
      rcases hdvd with ⟨q, hq⟩
      by_cases hd0 : d = 0
      · rw [hd0, Nat.zero_mul] at hq; omega
      · omega
    have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdvd
    have hdlt : d < n := by omega
    have hd2 : 2 ≤ d := by omega
    rcases exists_prime_dvd d hd2 with ⟨p, hpPrime, hpd⟩
    exact ⟨p, hpPrime, Nat.dvd_trans hpd hdvd⟩
termination_by n

/-- Every composite number `n ≥ 2` has a proper prime divisor `p < n`. -/
theorem exists_prime_dvd_lt {n : Nat} (hn : 2 ≤ n) (hnp : ¬ Nat.Prime n) :
    ∃ p, Nat.Prime p ∧ p ∣ n ∧ p < n := by
  have hex : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n :=
    Classical.byContradiction fun hnone =>
      hnp ⟨hn, fun d hd => Classical.byContradiction fun hne =>
        hnone ⟨d, hd, fun h1 => hne (Or.inl h1), fun h2 => hne (Or.inr h2)⟩⟩
  rcases hex with ⟨d, hdvd, hne1, hnen⟩
  have hdpos : 0 < d := by
    rcases hdvd with ⟨q, hq⟩
    by_cases hd0 : d = 0
    · rw [hd0, Nat.zero_mul] at hq; omega
    · omega
  have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdvd
  have hdlt : d < n := by omega
  have hd2 : 2 ≤ d := by omega
  rcases exists_prime_dvd d hd2 with ⟨p, hpPrime, hpd⟩
  have hple : p ≤ d := Nat.le_of_dvd hdpos hpd
  exact ⟨p, hpPrime, Nat.dvd_trans hpd hdvd, Nat.lt_of_le_of_lt hple hdlt⟩

/-- Elementary non-divisibility core lemma: if a prime `p` divides `k + 1`, then
`k + 1` CANNOT divide `C(k + p, p)`. -/
theorem not_dvd_choose_of_prime_dvd {k p : Nat} (hp : Nat.Prime p) (hdvd : p ∣ k + 1) :
    ¬ ((k + 1) ∣ Nat.choose (k + p) p) := by
  rintro ⟨q, hq⟩
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by have := hp.1; omega⟩
  have hid := factorial_mul_choose_eq_risingProd (p' + 1) k
  rw [hq] at hid
  simp only [risingProd] at hid
  have hmul : (k + 1) * (Nat.factorial (p' + 1) * q) =
      (k + 1) * risingProd (k + 2) p' := by
    rw [← hid, Nat.mul_left_comm]
  have heq : Nat.factorial (p' + 1) * q = risingProd (k + 2) p' :=
    Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) hmul
  have hp_dvd_prod : (p' + 1) ∣ risingProd (k + 2) p' := by
    rw [← heq, Nat.factorial_succ, Nat.mul_assoc]
    exact Nat.dvd_mul_right (p' + 1) _
  rcases prime_dvd_risingProd hp hp_dvd_prod with ⟨i, hi, hdvd_i⟩
  have hsum : k + 2 + i = (k + 1) + (i + 1) := by omega
  rw [hsum] at hdvd_i
  have hdvd_succ : (p' + 1) ∣ (i + 1) := (Nat.dvd_add_right hdvd).mp hdvd_i
  have hle : p' + 1 ≤ i + 1 := Nat.le_of_dvd (Nat.succ_pos i) hdvd_succ
  omega

/-- Primality theorem for single Steiner systems `S(k - 1, k, 2k)`:
for any `k ≥ 1`, if `S(k - 1, k, 2k)` exists then `k + 1` is prime. -/
theorem steiner_implies_prime (k : Nat) (hk : 1 ≤ k)
    {B : KSubset (2 * k) k → Prop} (hB : IsSteiner (k - 1) k (2 * k) B) :
    Nat.Prime (k + 1) :=
  Classical.byContradiction fun hnp => by
    rcases exists_prime_dvd_lt (by omega : 2 ≤ k + 1) hnp with ⟨p, hpPrime, hpdvd, hplt⟩
    have hdiv : (k + 1) ∣ Nat.choose (k + p) p :=
      steiner_divisibility (by have := hpPrime.1; omega) (by omega) hB
    exact not_dvd_choose_of_prime_dvd hpPrime hpdvd hdiv

/-- General Primality Theorem for Erdős Problem #835 (`k ≥ 1`):
if an Erdős #835 coloring exists for `k ≥ 1`, then `k + 1` is prime. -/
theorem erdos835_implies_prime_ge1 (k : Nat) (hk : 1 ≤ k) (h : Erdos835Exists k) :
    Nat.Prime (k + 1) := by
  rcases h with ⟨c, hc⟩
  exact steiner_implies_prime k hk ((erdos835_iff_steiner_compl hk c).mp hc ⟨0, Nat.succ_pos k⟩)

/-- Main Kummer / Ma–Tang Primality Theorem for Erdős Problem #835:
for all `k ≥ 3`, if `Erdos835Exists k` holds, then `Nat.Prime (k + 1)`. -/
theorem erdos835_implies_prime (k : Nat) (hk : k ≥ 3) (h : Erdos835Exists k) :
    Nat.Prime (k + 1) :=
  erdos835_implies_prime_ge1 k (by omega) h

/-! ## Immediate Nonexistence Corollaries for Composite `k + 1` -/

theorem not_prime_of_mul {a b : Nat} (ha : 2 ≤ a) (hb : 2 ≤ b) : ¬ Nat.Prime (a * b) := by
  intro hp
  have hdvd : a ∣ a * b := Nat.dvd_mul_right a b
  rcases hp.2 a hdvd with h1 | heq
  · omega
  · have hlt : a < a * b := by
      calc
        a = a * 1 := (Nat.mul_one a).symm
        _ < a * b := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega

theorem erdos835_k3_false : ¬ Erdos835Exists 3 := fun h =>
  not_prime_of_mul (a := 2) (b := 2) (by omega) (by omega) (erdos835_implies_prime 3 (by omega) h)

theorem erdos835_k5_false : ¬ Erdos835Exists 5 := fun h =>
  not_prime_of_mul (a := 2) (b := 3) (by omega) (by omega) (erdos835_implies_prime 5 (by omega) h)

theorem erdos835_k7_false : ¬ Erdos835Exists 7 := fun h =>
  not_prime_of_mul (a := 2) (b := 4) (by omega) (by omega) (erdos835_implies_prime 7 (by omega) h)

theorem erdos835_k8_false : ¬ Erdos835Exists 8 := fun h =>
  not_prime_of_mul (a := 3) (b := 3) (by omega) (by omega) (erdos835_implies_prime 8 (by omega) h)

theorem erdos835_k9_false : ¬ Erdos835Exists 9 := fun h =>
  not_prime_of_mul (a := 2) (b := 5) (by omega) (by omega) (erdos835_implies_prime 9 (by omega) h)

theorem erdos835_k11_false : ¬ Erdos835Exists 11 := fun h =>
  not_prime_of_mul (a := 3) (b := 4) (by omega) (by omega) (erdos835_implies_prime 11 (by omega) h)

theorem erdos835_k13_false : ¬ Erdos835Exists 13 := fun h =>
  not_prime_of_mul (a := 2) (b := 7) (by omega) (by omega) (erdos835_implies_prime 13 (by omega) h)

theorem erdos835_k14_false : ¬ Erdos835Exists 14 := fun h =>
  not_prime_of_mul (a := 3) (b := 5) (by omega) (by omega) (erdos835_implies_prime 14 (by omega) h)

theorem erdos835_k15_false : ¬ Erdos835Exists 15 := fun h =>
  not_prime_of_mul (a := 4) (b := 4) (by omega) (by omega) (erdos835_implies_prime 15 (by omega) h)

end Erdos835
