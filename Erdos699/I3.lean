/-
Copyright 2026 Paul Lee. Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib

/-!
# Erdős #699, the case i = 3

Every i = 3 counterexample (3 < j, 2j ≤ n, gcd(C(n,3), C(n,j)) has no prime factor other than 2)
satisfies `(n - 2) * (n - 1)^2 < 18 * j^2 * (j - 1)^2`.

Proof (found with Fable, 9 Dec 2026; hand-checked; this file machine-checks it):
* digit lemma (Kummer): if `q^α ∣ n - k`, `k < q^α`, `q ∤ C(n,j)` then `j mod q^α ≤ k`;
* `cpart x` = `x` with all factors 2 removed and a lone factor 3 removed; then
  `cpart n ∣ j`, `cpart (n-1) ∣ j(j-1)`, `cpart (n-2) ∣ j(j-1)(j-2)`;
* Lemma 1: `4 ∣ n`; Lemma 3: with `K = j(j-1)/cpart(n-1)`, `cpart(n-2) ∣ K(K - 2t)`, and the
  three cases `K > 2t`, `K = 2t`, `K < 2t`.
-/

open Finset

@[expose] public section

namespace Erdos699I3

/-! ### Digit lemma -/

/-- **Digit lemma.** If `q^α ∣ n - k` with `k < q^α` and `q ∤ C(n, j)`, then `j mod q^α ≤ k`. -/
theorem digit_lemma {q α n k j : ℕ} (hq : q.Prime) (hkn : k ≤ n) (hk : k < q ^ α)
    (hdvd : q ^ α ∣ n - k) (hjn : j ≤ n) (hnd : ¬ q ∣ n.choose j) : j % q ^ α ≤ k := by
  have : Fact q.Prime := ⟨hq⟩
  by_contra hlt
  push Not at hlt
  have hα : 1 ≤ α := by
    rcases Nat.eq_zero_or_pos α with h | h
    · subst h; simp only [pow_zero, Nat.mod_one] at hlt; omega
    · exact h
  set M := q ^ α with hM
  have hMpos : 0 < M := pos_of_gt hk
  have hnmod : n % M = k := by
    calc n % M = ((n - k) + k) % M := by rw [Nat.sub_add_cancel hkn]
      _ = k := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, zero_add, Nat.mod_mod,
                      Nat.mod_eq_of_lt hk]
  have hcarry : M ≤ j % M + (n - j) % M := by
    by_contra hsmall
    push Not at hsmall
    have hsum : (j % M + (n - j) % M) % M = n % M := by
      rw [← Nat.add_mod, Nat.add_sub_of_le hjn]
    rw [Nat.mod_eq_of_lt hsmall, hnmod] at hsum
    omega
  have hb : Nat.log q n < max (Nat.log q n + 1) (α + 1) :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hval := padicValNat_choose (p := q) (n := n) (k := j) hjn hb
  have hpos : 1 ≤ padicValNat q (n.choose j) := by
    rw [hval]
    apply Finset.card_pos.mpr
    refine ⟨α, ?_⟩
    simp only [mem_filter, mem_Ico]
    exact ⟨⟨hα, lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)⟩, hcarry⟩
  exact hnd (dvd_of_one_le_padicValNat hpos)

/-! ### The constrained part `cpart` -/

/-- `1` when `3` divides `x` exactly once, else `0`. -/
def e3 (x : ℕ) : ℕ := if x.factorization 3 = 1 then 1 else 0

/-- `x` with every factor 2 removed, and the factor 3 removed when `3 ∥ x`. -/
def cpart (x : ℕ) : ℕ := (x / 2 ^ x.factorization 2) / 3 ^ e3 x

lemma e3_le (x : ℕ) : e3 x ≤ 1 := by unfold e3; split_ifs <;> omega

lemma three_dvd_of_e3 {x : ℕ} (h : e3 x = 1) : 3 ∣ x := by
  unfold e3 at h
  split_ifs at h with h1
  · exact Nat.dvd_of_factorization_pos (by omega)

lemma not_nine_dvd_of_e3 {x : ℕ} (hx : x ≠ 0) (h : e3 x = 1) : ¬ 9 ∣ x := by
  unfold e3 at h
  split_ifs at h with h1
  intro h9
  have : 2 ≤ x.factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization hx).mp (by norm_num; exact h9)
  omega

lemma e3_eq_zero_of_not_dvd {x : ℕ} (h : ¬ 3 ∣ x) : e3 x = 0 := by
  unfold e3
  rw [Nat.factorization_eq_zero_of_not_dvd h]
  simp

lemma three_pow_e3_dvd (x : ℕ) : 3 ^ e3 x ∣ x / 2 ^ x.factorization 2 := by
  by_cases h : e3 x = 1
  · rw [h, pow_one]
    exact Nat.dvd_ordCompl_of_dvd_not_dvd (three_dvd_of_e3 h) (by norm_num)
  · have : e3 x = 0 := by have := e3_le x; omega
    rw [this, pow_zero]; exact one_dvd _

lemma cpart_mul (x : ℕ) : cpart x * 3 ^ e3 x = x / 2 ^ x.factorization 2 :=
  Nat.div_mul_cancel (three_pow_e3_dvd x)

lemma decomp (x : ℕ) : 2 ^ x.factorization 2 * 3 ^ e3 x * cpart x = x := by
  rw [mul_assoc, mul_comm (3 ^ e3 x), cpart_mul]
  exact Nat.ordProj_mul_ordCompl_eq_self x 2

lemma cpart_dvd (x : ℕ) : cpart x ∣ x :=
  ⟨2 ^ x.factorization 2 * 3 ^ e3 x, by rw [mul_comm]; exact (decomp x).symm⟩

lemma cpart_ne_zero {x : ℕ} (hx : x ≠ 0) : cpart x ≠ 0 := by
  intro h0
  have := decomp x
  rw [h0, mul_zero] at this
  exact hx this.symm

lemma cpart_odd {x : ℕ} (hx : x ≠ 0) : ¬ 2 ∣ cpart x := by
  intro h2
  have h : 2 ∣ x / 2 ^ x.factorization 2 := by
    rw [← cpart_mul]; exact Dvd.dvd.mul_right h2 _
  exact Nat.not_dvd_ordCompl Nat.prime_two hx h

/-- If `3` divides `cpart x` then `3 ∤∥ x`, i.e. `9 ∣ x`. -/
lemma nine_dvd_of_three_dvd_cpart {x : ℕ} (hx : x ≠ 0) (h3 : 3 ∣ cpart x) : 9 ∣ x := by
  have hx3 : 3 ∣ x := h3.trans (cpart_dvd x)
  have hpos : 0 < x.factorization 3 := Nat.prime_three.factorization_pos_of_dvd hx hx3
  by_cases h1 : x.factorization 3 = 1
  · exfalso
    have he : e3 x = 1 := by unfold e3; simp [h1]
    -- then cpart x * 3 divides x / 2^v2 x, so 9 ∣ x
    have h9 : 9 ∣ x := by
      have : 3 * 3 ∣ cpart x * 3 ^ e3 x := by rw [he, pow_one]; exact Nat.mul_dvd_mul_right h3 3
      rw [cpart_mul] at this
      exact (by norm_num : (9:ℕ) = 3 * 3) ▸ this.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd x 2))
    exact not_nine_dvd_of_e3 hx he h9
  · have : 2 ≤ x.factorization 3 := by omega
    have := (Nat.prime_three.pow_dvd_iff_le_factorization hx).mpr this
    simpa using this

lemma prime_dvd_cpart {q x : ℕ} (hq : q.Prime) (h5 : 5 ≤ q) (hqx : q ∣ x) : q ∣ cpart x := by
  rw [← decomp x] at hqx
  rcases (Nat.Prime.dvd_mul hq).mp hqx with h | h
  · exfalso
    rcases (Nat.Prime.dvd_mul hq).mp h with h' | h'
    · have := Nat.prime_two.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow h') ; omega
    · have := Nat.prime_three.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow h') ; omega
  · exact h

lemma cpart_eq_self {x : ℕ} (h2 : ¬ 2 ∣ x) (h3 : ¬ 3 ∣ x) : cpart x = x := by
  unfold cpart
  rw [e3_eq_zero_of_not_dvd h3, Nat.factorization_eq_zero_of_not_dvd h2]
  simp

/-! ### `q ∣ C(n,3)` -/

lemma choose_three_mul (n : ℕ) : n.choose 3 * 6 = n * (n - 1) * (n - 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 3
  simp [Nat.descFactorial_succ, Nat.factorial] at h
  linarith

lemma prime_dvd_choose_three {q n k : ℕ} (hq : q.Prime) (hk : k ≤ 2) (hkn : k ≤ n)
    (hx : q ∣ n - k) (h5 : 5 ≤ q ∨ (q = 3 ∧ 9 ∣ n - k)) : q ∣ n.choose 3 := by
  have hprod : n - k ∣ n * (n - 1) * (n - 2) := by
    interval_cases k
    · simp only [Nat.sub_zero]; exact ⟨(n - 1) * (n - 2), by ring⟩
    · exact ⟨n * (n - 2), by ring⟩
    · exact ⟨n * (n - 1), by ring⟩
  rcases h5 with h5 | ⟨rfl, h9⟩
  · have h6 : q ∣ n.choose 3 * 6 := by rw [choose_three_mul]; exact hx.trans hprod
    rcases (Nat.Prime.dvd_mul hq).mp h6 with h | h
    · exact h
    · have hq6 := Nat.le_of_dvd (by norm_num) h
      interval_cases q
      · norm_num at h
      · norm_num at hq
  · have h9' : 3 * 3 ∣ n.choose 3 * 2 * 3 := by
      have : 9 ∣ n.choose 3 * 6 := by rw [choose_three_mul]; exact h9.trans hprod
      simpa [mul_assoc] using this
    have := Nat.dvd_of_mul_dvd_mul_right (by norm_num) h9'
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp this with h | h
    · exact h
    · norm_num at h

/-! ### The low-digit divisibilities -/

lemma cpart_dvd_prod {n j k : ℕ} (hk : k ≤ 2) (hkj : k < j) (hjn : j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    cpart (n - k) ∣ ∏ r ∈ range (k + 1), (j - r) := by
  have hx : n - k ≠ 0 := by omega
  have hP : ∏ r ∈ range (k + 1), (j - r) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun r hr => by simp only [mem_range] at hr; omega)
  rw [← Nat.factorization_le_iff_dvd (cpart_ne_zero hx) hP]
  intro q
  by_cases hq : q.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
  set α := (cpart (n - k)).factorization q with hαdef
  rcases Nat.eq_zero_or_pos α with h0 | hα
  · rw [h0]; exact Nat.zero_le _
  have hqc : q ∣ cpart (n - k) := Nat.dvd_of_factorization_pos (by omega)
  have hq2 : q ≠ 2 := by rintro rfl; exact cpart_odd hx hqc
  have hqα : q ^ α ∣ n - k := (Nat.ordProj_dvd (cpart (n - k)) q).trans (cpart_dvd _)
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hcase : 5 ≤ q ∨ (q = 3 ∧ 9 ∣ n - k) := by
    by_cases h3 : q = 3
    · right; subst h3; exact ⟨rfl, nine_dvd_of_three_dvd_cpart hx hqc⟩
    · left
      have h4 : q ≠ 4 := by rintro rfl; exact absurd hq (by norm_num)
      omega
  have hqC : q ∣ n.choose 3 :=
    prime_dvd_choose_three hq hk (by omega) (hqc.trans (cpart_dvd _)) hcase
  have hnd : ¬ q ∣ n.choose j := fun h => hq2 (hg q hq (Nat.dvd_gcd hqC h))
  have hkα : k < q ^ α := by
    have : q ≤ q ^ α := Nat.le_self_pow (by omega) q
    omega
  have hd := digit_lemma hq (by omega) hkα hqα hjn hnd
  have hdvdP : q ^ α ∣ ∏ r ∈ range (k + 1), (j - r) := by
    have hmem : j % q ^ α ∈ range (k + 1) := Finset.mem_range.mpr (by omega)
    exact (Nat.dvd_sub_mod j).trans (Finset.dvd_prod_of_mem _ hmem)
  exact (hq.pow_dvd_iff_le_factorization hP).mp hdvdP

/-! ### Small helpers -/

lemma fact2_eq_zero {x : ℕ} (h : ¬ 2 ∣ x) : x.factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd h

lemma fact2_eq_one {x : ℕ} (hx : x ≠ 0) (h2 : 2 ∣ x) (h4 : ¬ 4 ∣ x) : x.factorization 2 = 1 := by
  have h1 : 1 ≤ x.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (k := 1) hx).mp (by simpa using h2)
  have h2' : ¬ 2 ≤ x.factorization 2 := fun h =>
    h4 (by simpa using (Nat.prime_two.pow_dvd_iff_le_factorization (k := 2) hx).mpr h)
  omega

/-- For odd `x`: `3^(e3 x) * cpart x = x`. -/
lemma decomp_odd {x : ℕ} (h : ¬ 2 ∣ x) : 3 ^ e3 x * cpart x = x := by
  have := decomp x
  rwa [fact2_eq_zero h, pow_zero, one_mul] at this

/-- For `x ≡ 2 mod 4`: `2 * 3^(e3 x) * cpart x = x`. -/
lemma decomp_two {x : ℕ} (hx : x ≠ 0) (h2 : 2 ∣ x) (h4 : ¬ 4 ∣ x) :
    2 * 3 ^ e3 x * cpart x = x := by
  have := decomp x
  rwa [fact2_eq_one hx h2 h4, pow_one] at this

lemma e3_cases (x : ℕ) : e3 x = 0 ∨ e3 x = 1 := by have := e3_le x; omega

/-! ### Lemma 1: `4 ∣ n` -/

/-- `j = n/2` is impossible. -/
lemma not_half {n j : ℕ} (hj : 3 < j) (hn : n = 2 * j) (L1 : cpart (n - 1) ∣ j * (j - 1)) : False := by
  have hodd : ¬ 2 ∣ n - 1 := by omega
  have hc1 : cpart (n - 1) ∣ (2 * j - 1) * (2 * j - 1) := by
    have : n - 1 = 2 * j - 1 := by omega
    rw [← this]; exact Dvd.dvd.mul_right (cpart_dvd _) _
  have hid : (2 * j - 1) * (2 * j - 1) = 4 * (j * (j - 1)) + 1 := by
    have h1 : 1 ≤ j := by omega
    have h2 : 1 ≤ 2 * j := by omega
    zify [h1, h2]; ring
  rw [hid] at hc1
  have h1 : cpart (n - 1) ∣ 1 := (Nat.dvd_add_right (Dvd.dvd.mul_left L1 4)).mp hc1
  have hc : cpart (n - 1) = 1 := Nat.eq_one_of_dvd_one h1
  have hd := decomp_odd hodd
  rw [hc, mul_one] at hd
  rcases e3_cases (n - 1) with h | h <;> rw [h] at hd <;> norm_num at hd <;> omega

/-- `(a*j - b) ∣ j(j-1)` (or `j(j-1)(j-2)`) with the identities below forces `j` small. -/
lemma lemma1 {n j : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n) (L0 : cpart n ∣ j)
    (L1 : cpart (n - 1) ∣ j * (j - 1)) (L2 : cpart (n - 2) ∣ j * (j - 1) * (j - 2)) : 4 ∣ n := by
  by_contra h4
  have hn0 : n ≠ 0 := by omega
  have hc0 : cpart n ≤ j := Nat.le_of_dvd (by omega) L0
  obtain ⟨u, hu⟩ := L0
  by_cases h2 : 2 ∣ n
  · -- n ≡ 2 mod 4
    have hd := decomp_two hn0 h2 h4
    have hu1 : 1 ≤ u := by
      rcases Nat.eq_zero_or_pos u with h | h
      · rw [h, mul_zero] at hu; omega
      · exact h
    rcases e3_cases n with he | he <;> rw [he] at hd <;> norm_num at hd
    · -- n = 2c, j = c u, 2j ≤ n forces u = 1, so n = 2j
      have : u ≤ 1 := by nlinarith
      have hu' : u = 1 := by omega
      subst hu'
      exact not_half hj (by omega) L1
    · -- n = 6c, j = c u with u ∈ {1, 2, 3}
      have : u ≤ 3 := by nlinarith
      interval_cases u
      · -- n = 6j
        have hn : n = 6 * j := by omega
        have hc : cpart (n - 1) = 6 * j - 1 := by
          rw [hn, cpart_eq_self (by omega) (by omega)]
        rw [hc] at L1
        have hid : (6 * j - 1) * (6 * j - 5) = 36 * (j * (j - 1)) + 5 := by
          have h1 : 1 ≤ j := by omega
          have h5 : 5 ≤ 6 * j := by omega
          zify [h1, h5, (by omega : 1 ≤ 6 * j)]; ring
        have h5 : 6 * j - 1 ∣ 5 :=
          (Nat.dvd_add_right (Dvd.dvd.mul_left L1 36)).mp (hid ▸ Dvd.intro _ rfl)
        have := Nat.le_of_dvd (by norm_num) h5; omega
      · -- n = 3j
        have hn : n = 3 * j := by omega
        have hc : cpart (n - 1) = 3 * j - 1 := by
          rw [hn, cpart_eq_self (by omega) (by omega)]
        rw [hc] at L1
        have hid : (3 * j - 1) * (3 * j - 2) = 9 * (j * (j - 1)) + 2 := by
          have h1 : 1 ≤ j := by omega
          zify [h1, (by omega : 2 ≤ 3 * j), (by omega : 1 ≤ 3 * j)]; ring
        have h5 : 3 * j - 1 ∣ 2 :=
          (Nat.dvd_add_right (Dvd.dvd.mul_left L1 9)).mp (hid ▸ Dvd.intro _ rfl)
        have := Nat.le_of_dvd (by norm_num) h5; omega
      · exact not_half hj (by omega) L1
  · -- n odd
    have hd := decomp_odd h2
    rcases e3_cases n with he | he <;> rw [he] at hd <;> norm_num at hd
    · -- cpart n = n > j
      omega
    · -- n = 3c, c ∣ j, 2j ≤ 3c, so j = c and n = 3j
      have hu1 : u = 1 := by
        rcases Nat.lt_or_ge u 2 with h | h
        · rcases Nat.eq_zero_or_pos u with h' | h'
          · rw [h', mul_zero] at hu; omega
          · omega
        · nlinarith
      subst hu1
      have hn : n = 3 * j := by omega
      have hc : cpart (n - 2) = 3 * j - 2 := by
        rw [hn, cpart_eq_self (by omega) (by omega)]
      rw [hc] at L2
      have hid : (3 * j - 2) * (9 * j ^ 2 - 21 * j + 4) + 8 = 27 * (j * (j - 1) * (j - 2)) := by
        have h1 : 1 ≤ j := by omega
        have h2 : 2 ≤ j := by omega
        have h21 : 21 * j ≤ 9 * j ^ 2 := by nlinarith
        zify [h1, h2, h21, (by omega : 2 ≤ 3 * j)]; ring
      have h8 : 3 * j - 2 ∣ 8 :=
        (Nat.dvd_add_right (Dvd.intro _ rfl)).mp (hid ▸ Dvd.dvd.mul_left L2 27)
      have := Nat.le_of_dvd (by norm_num) h8; omega

/-! ### Main theorem -/

theorem i3_bound {n j : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    (n - 2) * (n - 1) ^ 2 < 18 * j ^ 2 * (j - 1) ^ 2 := by
  have hjn' : j ≤ n := by omega
  have L0 : cpart n ∣ j := by
    have := cpart_dvd_prod (k := 0) (by norm_num) (by omega) hjn' hg
    simpa using this
  have L1 : cpart (n - 1) ∣ j * (j - 1) := by
    have := cpart_dvd_prod (k := 1) (by norm_num) (by omega) hjn' hg
    simpa [Finset.prod_range_succ] using this
  have L2 : cpart (n - 2) ∣ j * (j - 1) * (j - 2) := by
    have := cpart_dvd_prod (k := 2) (by norm_num) (by omega) hjn' hg
    simpa [Finset.prod_range_succ, mul_assoc] using this
  have h4 : 4 ∣ n := lemma1 hj hjn L0 L1 L2
  -- structure of n - 1 and n - 2
  have hodd1 : ¬ 2 ∣ n - 1 := by omega
  have hd1 := decomp_odd hodd1
  have hd2 := decomp_two (x := n - 2) (by omega) (by omega) (by omega)
  set c1 := cpart (n - 1)
  set c2 := cpart (n - 2)
  set t := 3 ^ e3 (n - 1) with ht
  set s := 2 * 3 ^ e3 (n - 2) with hs
  have hst : s * t ^ 2 ≤ 18 := by
    rcases e3_cases (n - 1) with h1 | h1
    · rcases e3_cases (n - 2) with h2 | h2 <;> simp [hs, ht, h1, h2]
    · have h3 : 3 ∣ n - 1 := three_dvd_of_e3 h1
      have h2 : e3 (n - 2) = 0 := e3_eq_zero_of_not_dvd (by omega)
      simp [hs, ht, h1, h2]
  have htpos : 0 < t := by positivity
  have hc1pos : 0 < c1 := Nat.pos_of_ne_zero (cpart_ne_zero (by omega))
  have hc2pos : 0 < c2 := Nat.pos_of_ne_zero (cpart_ne_zero (by omega))
  obtain ⟨K, hK⟩ := L1
  -- hK : j * (j - 1) = c1 * K ; hd1 : t * c1 = n - 1 ; hd2 : s * c2 = n - 2
  have hKpos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · rw [h, mul_zero] at hK
      have : 0 < j * (j - 1) := Nat.mul_pos (by omega) (by omega)
      omega
    · exact h
  -- integer versions
  have hj1 : 1 ≤ j := by omega
  have hj2 : 2 ≤ j := by omega
  have hn2 : 2 ≤ n := by omega
  have hKeqN : (n - 1) * K = t * (j * (j - 1)) := by rw [← hd1, hK]; ring
  have hn1 : 1 ≤ n := by omega
  have hc1dvd : c1 ∣ j * (j - 1) := ⟨K, hK⟩
  -- integer forms
  have hKZ : ((n : ℤ) - 1) * K = t * (j * ((j : ℤ) - 1)) := by
    have := congrArg (Nat.cast (R := ℤ)) hKeqN
    push_cast [Nat.cast_sub hn1, Nat.cast_sub hj1] at this
    linarith
  have hDZ : (n : ℤ) - 2 = s * c2 := by
    have := congrArg (Nat.cast (R := ℤ)) hd2
    push_cast [Nat.cast_sub hn2] at this
    linarith
  have hL2Z : (c2 : ℤ) ∣ (j : ℤ) * ((j : ℤ) - 1) * ((j : ℤ) - 2) := by
    have := Int.natCast_dvd_natCast.mpr L2
    push_cast [Nat.cast_sub hj1, Nat.cast_sub hj2] at this
    exact this
  have hdivZ : (c2 : ℤ) ∣ (K : ℤ) * ((K : ℤ) - 2 * t) := by
    have hid : (K : ℤ) * ((K : ℤ) - 2 * t) =
        (t : ℤ) ^ 2 * ((j : ℤ) + 1) * ((j : ℤ) * ((j : ℤ) - 1) * ((j : ℤ) - 2)) +
        ((n : ℤ) - 2) * (((n : ℤ) - 2) * (K : ℤ) ^ 2 - 2 * K * (t * (j * ((j : ℤ) - 1))) +
          2 * t * K) := by
      linear_combination
        (-((n : ℤ) - 2) * K + K + t * (j * ((j : ℤ) - 1)) - 2 * t) * hKZ
    rw [hid]
    apply dvd_add
    · exact Dvd.dvd.mul_left hL2Z _
    · exact Dvd.dvd.mul_right ⟨(s : ℤ), by rw [hDZ]; ring⟩ _
  have hstZ : (s : ℤ) * (t : ℤ) ^ 2 ≤ 18 := by exact_mod_cast hst
  have hspos : 0 < s := by positivity
  rcases lt_trichotomy K (2 * t) with hlt | heq | hgt
  · -- K < 2t: then n ≤ 20, and the four cases fail
    have hlt' : (K : ℤ) < 2 * t := by exact_mod_cast hlt
    have hKpos' : (0 : ℤ) < K := by exact_mod_cast hKpos
    have hle : (c2 : ℤ) ≤ (K : ℤ) * (2 * t - K) := by
      have hd' : (c2 : ℤ) ∣ (K : ℤ) * (2 * t - K) := by
        have : (K : ℤ) * (2 * t - K) = -((K : ℤ) * ((K : ℤ) - 2 * t)) := by ring
        rw [this]; exact (dvd_neg).mpr hdivZ
      exact Int.le_of_dvd (by nlinarith) hd'
    have hsmall : (c2 : ℤ) ≤ (t : ℤ) ^ 2 := by nlinarith [sq_nonneg ((t : ℤ) - K)]
    have hsmallN : c2 ≤ t ^ 2 := by exact_mod_cast hsmall
    have hn20 : n - 2 ≤ 18 := by
      rw [← hd2]; exact le_trans (Nat.mul_le_mul_left _ hsmallN) hst
    have key1 : ∀ q, q.Prime → 5 ≤ q → q ∣ n - 1 → q ∣ j * (j - 1) :=
      fun q hq h5 hd => (prime_dvd_cpart hq h5 hd).trans hc1dvd
    have key2 : ∀ q, q.Prime → 5 ≤ q → q ∣ n - 2 → q ∣ j * (j - 1) * (j - 2) :=
      fun q hq h5 hd => (prime_dvd_cpart hq h5 hd).trans L2
    have hcases : n = 8 ∨ n = 12 ∨ n = 16 ∨ n = 20 := by omega
    rcases hcases with hn | hn | hn | hn
    · have h7 := key1 7 (by norm_num) (by norm_num) (by rw [hn])
      have : j ≤ 4 := by omega
      interval_cases j; omega
    · have h11 := key1 11 (by norm_num) (by norm_num) (by rw [hn])
      have : j ≤ 6 := by omega
      interval_cases j <;> omega
    · have h5 := key1 5 (by norm_num) (by norm_num) (by rw [hn]; norm_num)
      have h7 := key2 7 (by norm_num) (by norm_num) (by rw [hn]; norm_num)
      have : j ≤ 8 := by omega
      interval_cases j <;> omega
    · have h19 := key1 19 (by norm_num) (by norm_num) (by rw [hn])
      have : j ≤ 10 := by omega
      interval_cases j <;> omega
  · -- K = 2t: j(j-1) = 2(n-1); then (j+1) ∣ 4s, and the finitely many cases fail
    have hj12 : j * (j - 1) = 2 * (n - 1) := by
      have h1 : t * (j * (j - 1)) = t * (2 * (n - 1)) := by rw [← hKeqN, heq]; ring
      exact Nat.eq_of_mul_eq_mul_left htpos h1
    have hfac : (j - 2) * (j + 1) = 2 * s * c2 := by
      have a := congrArg (Nat.cast (R := ℤ)) hj12
      push_cast [Nat.cast_sub hj1, Nat.cast_sub hn1] at a
      zify [hj2]
      linear_combination a + 2 * hDZ
    have hdvd1 : (j - 2) * (j + 1) ∣ (j - 2) * (2 * s * (j * (j - 1))) := by
      have := Nat.mul_dvd_mul_left (2 * s) L2
      rw [← hfac] at this
      have e : 2 * s * (j * (j - 1) * (j - 2)) = (j - 2) * (2 * s * (j * (j - 1))) := by ring
      rwa [e] at this
    have hdvd2 : j + 1 ∣ 2 * s * (j * (j - 1)) :=
      Nat.dvd_of_mul_dvd_mul_left (by omega) hdvd1
    have e2 : 2 * s * (j * (j - 1)) = (j + 1) * (2 * s * (j - 2)) + 4 * s := by
      zify [hj1, hj2]; ring
    rw [e2] at hdvd2
    have h4s : j + 1 ∣ 4 * s := (Nat.dvd_add_right (Dvd.intro _ rfl)).mp hdvd2
    rcases e3_cases (n - 2) with he | he
    · have hs2 : s = 2 := by simp [hs, he]
      rw [hs2] at h4s
      have := Nat.le_of_dvd (by norm_num) h4s
      have hj7 : j ≤ 7 := by omega
      interval_cases j <;> omega
    · have hs6 : s = 6 := by simp [hs, he]
      rw [hs6] at h4s
      have h9 : ¬ 9 ∣ n - 2 := not_nine_dvd_of_e3 (by omega) he
      have := Nat.le_of_dvd (by norm_num) h4s
      have hj23 : j ≤ 23 := by omega
      interval_cases j <;> omega
  · -- K > 2t: the main inequality
    have hgt' : (2 * t : ℤ) < K := by exact_mod_cast hgt
    have hpos : 0 < (K : ℤ) * ((K : ℤ) - 2 * t) := by
      apply mul_pos (by exact_mod_cast hKpos); linarith
    have hle : (c2 : ℤ) ≤ (K : ℤ) * ((K : ℤ) - 2 * t) := Int.le_of_dvd hpos hdivZ
    have htZ : (0 : ℤ) < t := by exact_mod_cast htpos
    have hlt : (c2 : ℤ) < (K : ℤ) ^ 2 := by nlinarith
    have hsZ : (0 : ℤ) < s := by exact_mod_cast hspos
    have hN1 : (0 : ℤ) < (n : ℤ) - 1 := by
      have : (8 : ℤ) ≤ n := by exact_mod_cast (show 8 ≤ n by omega)
      linarith
    zify [hn2, hn1, hj1]
    calc ((n : ℤ) - 2) * ((n : ℤ) - 1) ^ 2 = s * c2 * ((n : ℤ) - 1) ^ 2 := by rw [hDZ]
      _ < s * (K : ℤ) ^ 2 * ((n : ℤ) - 1) ^ 2 := by
          apply mul_lt_mul_of_pos_right _ (by positivity)
          exact mul_lt_mul_of_pos_left hlt hsZ
      _ = s * (t * (j * ((j : ℤ) - 1))) ^ 2 := by rw [← hKZ]; ring
      _ = (s * (t : ℤ) ^ 2) * ((j : ℤ) ^ 2 * ((j : ℤ) - 1) ^ 2) := by ring
      _ ≤ 18 * ((j : ℤ) ^ 2 * ((j : ℤ) - 1) ^ 2) := by
          apply mul_le_mul_of_nonneg_right hstZ; positivity
      _ = 18 * (j : ℤ) ^ 2 * ((j : ℤ) - 1) ^ 2 := by ring

end Erdos699I3
