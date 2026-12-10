/-
Copyright 2026 Paul Lee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Erdos699.Basic

/-!
# Erdős Problem 699: the exclusion test behind the `n ≤ j^{3/2}` sharpening

Write `g = gcd(C(n, i), C(n, j))`. A counterexample is `1 ≤ i < j ≤ n / 2` with no prime `p ≥ i`
dividing `g`. This file proves the two facts used to rule out candidate values of `n`, and the
test that combines them.

* `factorization_choose_le_maxVal` (exponent cap): `v_p(C(n, i)) ≤ a_p(n, i)`, where
  `a_p(n, i) = max_{k < i} v_p(n - k)`. By Kummer, a borrow at position `e` when subtracting `i`
  from `n` in base `p` forces `n mod p^e < i`, so `p^e ∣ n - k` for `k = n mod p^e < i`.
* `gcd_le_capProd`: in a counterexample, `g ≤ G(n, i) = ∏_{p < i prime} p^{a_p(n, i)}`.
* `prime_le_of_counterexample` (smoothness): in a counterexample, every prime factor of
  `n (n - 1) ⋯ (n - i + 1)` is at most `j`.
* `exclusion`: if `C(n, i) > G(n, i) · C(J, i)`, or some `n - k` with `k < i` has a prime factor
  above `J`, then no `j ≤ J` gives a counterexample with this `n` and `i`.

The finite enumeration of candidate `n` (a Chinese-remainder argument on the largest prime powers
in `G(n, i)`) and the check of each candidate are computations outside this file.
-/

@[expose] public section

namespace Erdos699

open Finset

/-- `a_p(n, i) = max_{k < i} v_p(n - k)`. -/
def maxVal (p n i : ℕ) : ℕ := (range i).sup fun k => (n - k).factorization p

/-- `G(n, i) = ∏_{p < i, p prime} p ^ a_p(n, i)`. -/
def capProd (n i : ℕ) : ℕ := ∏ p ∈ (range i).filter Nat.Prime, p ^ maxVal p n i

/-- A borrow at position `e` when subtracting `i` from `n` in base `p` gives `e ≤ a_p(n, i)`. -/
theorem le_maxVal_of_carry {p n i e : ℕ} (hp : p.Prime) (hin : i ≤ n)
    (hcarry : p ^ e ≤ i % p ^ e + (n - i) % p ^ e) : e ≤ maxVal p n i := by
  set q := p ^ e with hq
  have hq0 : 0 < q := pow_pos hp.pos e
  have h1 : i % q < q := Nat.mod_lt _ hq0
  have h2 : (n - i) % q < q := Nat.mod_lt _ hq0
  have hsum : n % q = (i % q + (n - i) % q) % q := by
    rw [← Nat.add_mod]
    congr 1
    omega
  have h3 : (i % q + (n - i) % q) % q = i % q + (n - i) % q - q := by
    rw [Nat.mod_eq_sub_mod hcarry, Nat.mod_eq_of_lt (by omega)]
  have h4 : i % q ≤ i := Nat.mod_le _ _
  have hlt : n % q < i := by omega
  have hdvd : q ∣ n - n % q := Nat.dvd_sub_mod n
  have hne : n - n % q ≠ 0 := by omega
  have hle : e ≤ (n - n % q).factorization p := (hp.pow_dvd_iff_le_factorization hne).1 hdvd
  exact le_trans hle (le_sup (f := fun k => (n - k).factorization p) (mem_range.2 hlt))

/-- Exponent cap: `v_p(C(n, i)) ≤ a_p(n, i) = max_{k < i} v_p(n - k)`. -/
theorem factorization_choose_le_maxVal {p n i : ℕ} (hp : p.Prime) (hin : i ≤ n) :
    (n.choose i).factorization p ≤ maxVal p n i := by
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp, padicValNat_choose (b := Nat.log p n + 1) hin (Nat.lt_succ_self _)]
  calc _ ≤ #(Ico 1 (maxVal p n i + 1)) := by
        apply card_le_card
        intro e he
        simp only [mem_filter, mem_Ico] at he ⊢
        exact ⟨he.1.1, Nat.lt_succ_of_le (le_maxVal_of_carry hp hin he.2)⟩
    _ = maxVal p n i := by simp

/-- In a counterexample, `gcd(C(n, i), C(n, j)) ≤ G(n, i)`. -/
theorem gcd_le_capProd {n i j : ℕ} (hin : i ≤ n)
    (hcon : ∀ p : ℕ, p.Prime → i ≤ p → ¬ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    Nat.gcd (n.choose i) (n.choose j) ≤ capProd n i := by
  set g := Nat.gcd (n.choose i) (n.choose j) with hg_def
  have hc : n.choose i ≠ 0 := (Nat.choose_pos hin).ne'
  have hg : g ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.choose_pos hin)).ne'
  have hsub : g.primeFactors ⊆ (range i).filter Nat.Prime := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    simp only [mem_filter, mem_range]
    refine ⟨?_, hpp⟩
    by_contra h
    exact hcon p hpp (not_lt.1 h) (Nat.dvd_of_mem_primeFactors hp)
  calc g = g.factorization.prod (fun p k => p ^ k) := (Nat.prod_factorization_pow_eq_self hg).symm
    _ = ∏ p ∈ g.primeFactors, p ^ g.factorization p := by
        rw [Finsupp.prod, Nat.support_factorization]
    _ ≤ ∏ p ∈ g.primeFactors, p ^ maxVal p n i := by
        refine Finset.prod_le_prod (fun p hp => ?_)
        have hpp := Nat.prime_of_mem_primeFactors hp
        refine Nat.pow_le_pow_right hpp.pos ?_
        exact le_trans ((Nat.factorization_le_iff_dvd hg hc).2 (Nat.gcd_dvd_left _ _) p)
          (factorization_choose_le_maxVal hpp hin)
    _ ≤ capProd n i := by
        unfold capProd
        refine Finset.prod_le_prod_of_subset_of_one_le hsub (fun p hp _ => ?_)
        exact Nat.one_le_pow _ _ (mem_filter.1 hp).2.pos

/-- If a prime `p > m` divides `n - k` with `k < m`, then `p ∣ C(n, m)`. -/
theorem prime_dvd_choose_of_dvd_sub {p n m k : ℕ} (hp : p.Prime) (hpm : m < p) (hkm : k < m)
    (hdvd : p ∣ n - k) : p ∣ n.choose m := by
  have h1 : p ∣ n.descFactorial m := by
    rw [Nat.descFactorial_eq_prod_range]
    exact hdvd.trans (dvd_prod_of_mem _ (mem_range.2 hkm))
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
  rcases (Nat.Prime.dvd_mul hp).1 h1 with h | h
  · exact absurd ((hp.dvd_factorial).1 h) (by omega)
  · exact h

/-- Smoothness: in a counterexample, every prime factor of `n - k` with `k < i` is at most `j`. -/
theorem prime_le_of_counterexample {n i j k p : ℕ} (hij : i < j)
    (hcon : ∀ q : ℕ, q.Prime → i ≤ q → ¬ q ∣ Nat.gcd (n.choose i) (n.choose j))
    (hk : k < i) (hp : p.Prime) (hdvd : p ∣ n - k) : p ≤ j := by
  by_contra h
  push Not at h
  exact hcon p hp (by omega)
    (Nat.dvd_gcd (prime_dvd_choose_of_dvd_sub hp (by omega) hk hdvd)
      (prime_dvd_choose_of_dvd_sub hp h (by omega) hdvd))

/-- **Exclusion test.** Fix `n`, `i ≥ 1` and a bound `J`. If `C(n, i) > G(n, i) · C(J, i)`, or
some `n - k` with `k < i` has a prime factor above `J`, then Erdős Problem 699 holds for this `n`,
this `i` and every `j` with `i < j ≤ n / 2` and `j ≤ J`. -/
theorem exclusion {n i J : ℕ} (_hi : 1 ≤ i)
    (hexcl : capProd n i * J.choose i < n.choose i ∨
      ∃ k < i, ∃ p : ℕ, p.Prime ∧ p ∣ n - k ∧ J < p) :
    ∀ j : ℕ, i < j → j ≤ n / 2 → j ≤ J →
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) := by
  intro j hij hjn hjJ
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  have hin : i ≤ n := by omega
  rcases hexcl with h | ⟨k, hk, p, hp, hdvd, hJp⟩
  · have hB : 0 < j.choose i := Nat.choose_pos hij.le
    have hg0 : 0 < Nat.gcd (n.choose i) (n.choose j) :=
      Nat.gcd_pos_of_pos_left _ (Nat.choose_pos hin)
    have h1 : n.choose i ≤ Nat.gcd (n.choose i) (n.choose j) * j.choose i :=
      Nat.le_of_dvd (Nat.mul_pos hg0 hB) (choose_dvd_gcd_mul hij.le)
    have h2 := gcd_le_capProd hin hcon
    have h3 : j.choose i ≤ J.choose i := Nat.choose_le_choose i hjJ
    have h4 : n.choose i ≤ capProd n i * J.choose i := h1.trans (Nat.mul_le_mul h2 h3)
    omega
  · have := prime_le_of_counterexample hij hcon hk hp hdvd
    omega

end Erdos699
