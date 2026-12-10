/-
Copyright 2026 Paul Lee. Licensed under the Apache License, Version 2.0.
-/
module

public import Erdos699.Exclusion

/-!
# Erdős #699, the cases i ≥ 4: reduction to a finite candidate check

Fix bounds `N` and `J` with `J^7 ≤ N^5`, so a counterexample with `j ≤ J` and `n > N` has
`n > j^(7/5)`. Write `S` for the primes below `i`, `s = #S`, and `G(n, i) = ∏_{p ∈ S} p^{a_p}`
(`capProd`), where `a_p = max_{k < i} v_p(n - k)` (`maxVal`).

* `pow_lt_capProd_pow`: such a counterexample has `n^(2i) < G^7`.
* `reduction`: for every set `R ⊆ S` of primes, each `p^{a_p}` with `p ∈ R` satisfies
  `1 ≤ a_p`, `p^{a_p} ≤ n` and `n mod p^{a_p} < i`, and `n^(2i) < (∏_{p ∈ R} p^{a_p})^7 · n^(7(s - #R))`.
  Also `n ≤ J²`. These are exactly the conditions the candidate enumeration (c/enum.c) lists.
* `false_of_seven_mul_card_le`: if `7s ≤ 2i` there is no such counterexample at all.
* `seven_mul_card_primesBelow_le`: `7s ≤ 2i` for every `i ≥ 63`, by a mod-210 sieve, the
  count `φ(210) = 48` per period and a finite check for `63 ≤ i < 273`.
* `of_le_J`: Erdős #699 holds for every `i ≥ 4` and `j ≤ J`, given two computations as
  hypotheses: the direct search for `n ≤ N`, and the candidate check for the finitely many `i`
  with `7s > 2i` (all of them below 63). Nothing else is assumed.
-/

@[expose] public section

namespace Erdos699

open Finset

/-- The exponent `a_p` is attained: `p^{a_p}` divides some `n - k` with `k < i`. -/
theorem exists_pow_maxVal_dvd {p n i : ℕ} (hi : 1 ≤ i) :
    ∃ k < i, p ^ maxVal p n i ∣ n - k := by
  obtain ⟨k, hk, hkeq⟩ := exists_mem_eq_sup (range i) ⟨0, mem_range.2 hi⟩
    (fun k => (n - k).factorization p)
  refine ⟨k, mem_range.1 hk, ?_⟩
  have h : maxVal p n i = (n - k).factorization p := hkeq
  rw [h]
  exact Nat.ordProj_dvd (n - k) p

/-- Each prime-power factor of `G(n, i)` is at most `n`. -/
theorem pow_maxVal_le {p n i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) : p ^ maxVal p n i ≤ n := by
  obtain ⟨k, hk, hd⟩ := exists_pow_maxVal_dvd (p := p) (n := n) hi
  have : 0 < n - k := by omega
  exact (Nat.le_of_dvd this hd).trans (Nat.sub_le n k)

/-- `n mod p^{a_p} < i`: the residue is the `k < i` with `p^{a_p} ∣ n - k`. -/
theorem mod_pow_maxVal_lt {p n i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    n % p ^ maxVal p n i < i := by
  obtain ⟨k, hk, hd⟩ := exists_pow_maxVal_dvd (p := p) (n := n) hi
  have h := (Nat.modEq_iff_dvd' (show k ≤ n by omega)).2 hd
  have h' : n % p ^ maxVal p n i = k % p ^ maxVal p n i := h.symm
  rw [h']
  exact lt_of_le_of_lt (Nat.mod_le _ _) hk

/-- Every prime `p < i` divides one of `n, n - 1, …, n - i + 1`, so `a_p ≥ 1`. -/
theorem one_le_maxVal {p n i : ℕ} (hp : p.Prime) (hpi : p < i) (hin : i ≤ n) :
    1 ≤ maxVal p n i := by
  have hm : n % p < p := Nat.mod_lt _ hp.pos
  have hd : p ∣ n - n % p := Nat.dvd_sub_mod n
  have hne : n - n % p ≠ 0 := by omega
  have h1 : 1 ≤ (n - n % p).factorization p := (hp.dvd_iff_one_le_factorization hne).1 hd
  exact h1.trans (le_sup (f := fun k => (n - k).factorization p) (mem_range.2 (by omega)))

/-- `G(n, i)` is the product over the primes below `i`. -/
theorem capProd_eq (n i : ℕ) : capProd n i = ∏ p ∈ Nat.primesBelow i, p ^ maxVal p n i := rfl

/-- A counterexample with `j ≤ J`, `J^7 ≤ N^5` and `N < n` has `n^(2i) < G(n, i)^7`. -/
theorem pow_lt_capProd_pow {n i j J N : ℕ} (hij : i < j) (hjn : j ≤ n / 2)
    (hcon : ∀ p : ℕ, p.Prime → i ≤ p → ¬ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (hi : 1 ≤ i) (hjJ : j ≤ J) (hJN : J ^ 7 ≤ N ^ 5) (hN : N < n) :
    n ^ (2 * i) < capProd n i ^ 7 := by
  have hjn' : j ≤ n := le_trans hjn (Nat.div_le_self n 2)
  have hin : i ≤ n := by omega
  have hB : 0 < j.choose i := Nat.choose_pos hij.le
  have h1 : n.choose i ≤ Nat.gcd (n.choose i) (n.choose j) * j.choose i :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (Nat.choose_pos hin)) hB)
      (choose_dvd_gcd_mul hij.le)
  have h2 := gcd_le_capProd hin hcon
  have h3 := choose_mul_pow_le (i := i) hjn'
  set G := capProd n i with hG
  have h4 : j.choose i * n ^ i ≤ j.choose i * (G * j ^ i) :=
    calc j.choose i * n ^ i ≤ n.choose i * j ^ i := h3
      _ ≤ (Nat.gcd (n.choose i) (n.choose j) * j.choose i) * j ^ i :=
          Nat.mul_le_mul_right _ h1
      _ ≤ (G * j.choose i) * j ^ i := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)
      _ = j.choose i * (G * j ^ i) := by ring
  have h5 : n ^ i ≤ G * j ^ i := Nat.le_of_mul_le_mul_left h4 hB
  have hnpos : 0 < n := by omega
  have hGpos : 0 < G := by
    rcases Nat.eq_zero_or_pos G with h | h
    · rw [h, zero_mul] at h5
      have := Nat.pow_pos (n := i) hnpos
      omega
    · exact h
  have hj7 : j ^ 7 < n ^ 5 :=
    calc j ^ 7 ≤ J ^ 7 := Nat.pow_le_pow_left hjJ 7
      _ ≤ N ^ 5 := hJN
      _ < n ^ 5 := Nat.pow_lt_pow_left hN (by norm_num)
  have h6 : n ^ (5 * i) * n ^ (2 * i) < n ^ (5 * i) * G ^ 7 :=
    calc n ^ (5 * i) * n ^ (2 * i) = (n ^ i) ^ 7 := by ring
      _ ≤ (G * j ^ i) ^ 7 := Nat.pow_le_pow_left h5 7
      _ = G ^ 7 * (j ^ 7) ^ i := by ring
      _ < G ^ 7 * (n ^ 5) ^ i :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hj7 (by omega)) (Nat.pow_pos hGpos)
      _ = n ^ (5 * i) * G ^ 7 := by ring
  exact Nat.lt_of_mul_lt_mul_left h6

/-- **Reduction.** A counterexample with `j ≤ J`, `J^7 ≤ N^5` and `N < n` has `n ≤ J²`, and for
every set `R` of primes below `i`, the prime powers `p^{a_p}` (`p ∈ R`) satisfy `1 ≤ a_p`,
`p^{a_p} ≤ n`, `n mod p^{a_p} < i`, and
`n^(2i) < (∏_{p ∈ R} p^{a_p})^7 · n^(7(s - #R))`, where `s` is the number of primes below `i`. -/
theorem reduction {n i j J N : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjn : j ≤ n / 2)
    (hcon : ∀ p : ℕ, p.Prime → i ≤ p → ¬ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (hjJ : j ≤ J) (hJN : J ^ 7 ≤ N ^ 5) (hN : N < n) :
    n ≤ J ^ 2 ∧ ∀ R ⊆ Nat.primesBelow i,
      (∀ p ∈ R, 1 ≤ maxVal p n i ∧ p ^ maxVal p n i ≤ n ∧ n % p ^ maxVal p n i < i) ∧
      n ^ (2 * i) <
        (∏ p ∈ R, p ^ maxVal p n i) ^ 7 * n ^ (7 * ((Nat.primesBelow i).card - R.card)) := by
  have hjn' : j ≤ n := le_trans hjn (Nat.div_le_self n 2)
  have hin : i ≤ n := by omega
  refine ⟨(le_sq_of_counterexample hi hij hjn hcon).trans (Nat.pow_le_pow_left hjJ 2),
    fun R hR => ⟨fun p hp => ?_, ?_⟩⟩
  · have hpS := hR hp
    exact ⟨one_le_maxVal (Nat.prime_of_mem_primesBelow hpS) (Nat.lt_of_mem_primesBelow hpS) hin,
      pow_maxVal_le hi hin, mod_pow_maxVal_lt hi hin⟩
  · have hmain := pow_lt_capProd_pow hij hjn hcon hi hjJ hJN hN
    set S := Nat.primesBelow i
    set M := ∏ p ∈ R, p ^ maxVal p n i
    have hsplit : capProd n i = (∏ p ∈ S \ R, p ^ maxVal p n i) * M :=
      (prod_sdiff hR).symm
    have hrest : (∏ p ∈ S \ R, p ^ maxVal p n i) ≤ n ^ (S \ R).card :=
      prod_le_pow_card _ _ _ (fun p _ => pow_maxVal_le hi hin)
    have hcard : (S \ R).card + R.card = S.card := card_sdiff_add_card_eq_card hR
    have hsr : (S \ R).card = S.card - R.card := by omega
    calc n ^ (2 * i) < capProd n i ^ 7 := hmain
      _ ≤ (n ^ (S \ R).card * M) ^ 7 := by
          rw [hsplit]
          exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hrest) 7
      _ = M ^ 7 * n ^ (7 * (S.card - R.card)) := by rw [hsr]; ring

/-- If `7s ≤ 2i` there is no counterexample with `j ≤ J` and `n > N`. -/
theorem false_of_seven_mul_card_le {n i j J N : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjn : j ≤ n / 2)
    (hcon : ∀ p : ℕ, p.Prime → i ≤ p → ¬ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (hjJ : j ≤ J) (hJN : J ^ 7 ≤ N ^ 5) (hN : N < n)
    (hs : 7 * (Nat.primesBelow i).card ≤ 2 * i) : False := by
  have hjn' : j ≤ n := le_trans hjn (Nat.div_le_self n 2)
  have hin : i ≤ n := by omega
  have hmain := pow_lt_capProd_pow hij hjn hcon hi hjJ hJN hN
  have hG : capProd n i ≤ n ^ (Nat.primesBelow i).card :=
    prod_le_pow_card _ _ _ (fun p _ => pow_maxVal_le hi hin)
  have h1 : capProd n i ^ 7 ≤ n ^ (2 * i) :=
    calc capProd n i ^ 7 ≤ (n ^ (Nat.primesBelow i).card) ^ 7 := Nat.pow_le_pow_left hG 7
      _ = n ^ (7 * (Nat.primesBelow i).card) := by ring
      _ ≤ n ^ (2 * i) := Nat.pow_le_pow_right (by omega) hs
  omega

/-! ### `7 π(i - 1) ≤ 2i` for `i ≥ 63` -/

/-- Numbers in `[11, i)` coprime to `210 = 2·3·5·7`. -/
def cop (i : ℕ) : ℕ := ((Ico 11 i).filter (fun x => Nat.Coprime 210 x)).card

/-- The primes below `i` are 2, 3, 5, 7 and numbers in `[11, i)` coprime to 210. -/
theorem card_primesBelow_le_cop (i : ℕ) : (Nat.primesBelow i).card ≤ 4 + cop i := by
  have hsub : Nat.primesBelow i ⊆
      ({2, 3, 5, 7} : Finset ℕ) ∪ (Ico 11 i).filter (fun x => Nat.Coprime 210 x) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primesBelow hp
    have hpi := Nat.lt_of_mem_primesBelow hp
    rw [mem_union, mem_filter, mem_Ico]
    by_cases h : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7
    · left
      simp only [mem_insert, mem_singleton]
      exact h
    · right
      have h11 : 11 ≤ p := by
        by_contra h'
        have := hpp.two_le
        interval_cases p <;> first | omega | norm_num at hpp
      refine ⟨⟨h11, hpi⟩, ?_⟩
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hpp]
      intro hd
      have e : (210 : ℕ) = 2 * 3 * 5 * 7 := by norm_num
      rw [e] at hd
      have hq : ∀ q : ℕ, q.Prime → p ∣ q → p = q := fun q hq hpq =>
        (Nat.prime_dvd_prime_iff_eq hpp hq).1 hpq
      rcases (Nat.Prime.dvd_mul hpp).1 hd with hd | hd
      · rcases (Nat.Prime.dvd_mul hpp).1 hd with hd | hd
        · rcases (Nat.Prime.dvd_mul hpp).1 hd with hd | hd
          · have := hq 2 Nat.prime_two hd; omega
          · have := hq 3 Nat.prime_three hd; omega
        · have := hq 5 Nat.prime_five hd; omega
      · have := hq 7 (by norm_num) hd; omega
  calc (Nat.primesBelow i).card
      ≤ (({2, 3, 5, 7} : Finset ℕ) ∪ (Ico 11 i).filter (fun x => Nat.Coprime 210 x)).card :=
        card_le_card hsub
    _ ≤ ({2, 3, 5, 7} : Finset ℕ).card + cop i := card_union_le _ _
    _ = 4 + cop i := by rfl

/-- One period of 210 adds `φ(210) = 48` numbers coprime to 210. -/
theorem cop_add_210 {i : ℕ} (hi : 11 ≤ i) : cop (i + 210) = cop i + 48 := by
  have htot : Nat.totient 210 = 48 := by decide
  have h48 := Nat.filter_coprime_Ico_eq_totient 210 i
  rw [htot] at h48
  unfold cop
  rw [← Ico_union_Ico_eq_Ico hi (show i ≤ i + 210 by omega), filter_union,
    card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive 11 i (i + 210)))]
  omega

/-- Finite check: `7 (4 + cop i) ≤ 2i` for `63 ≤ i < 273`. -/
theorem cop_check : ∀ i ∈ Ico 63 273, 7 * (4 + cop i) ≤ 2 * i := by
  decide +kernel

/-- `7 π(i - 1) ≤ 2i` for every `i ≥ 63`, i.e. `e(i) = i / (i - π(i - 1)) ≤ 7/5`. -/
theorem seven_mul_card_primesBelow_le {i : ℕ} (hi : 63 ≤ i) :
    7 * (Nat.primesBelow i).card ≤ 2 * i := by
  have key : 7 * (4 + cop i) ≤ 2 * i := by
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      by_cases h : i < 273
      · exact cop_check i (mem_Ico.2 ⟨hi, h⟩)
      · have h1 := ih (i - 210) (by omega) (by omega)
        have h2 := cop_add_210 (i := i - 210) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at h2
        omega
  have := card_primesBelow_le_cop i
  omega

/-! ### Assembly -/

/-- **Erdős #699 for `i ≥ 4` and `j ≤ J`**, given `J^7 ≤ N^5` and two computations:

* `hsearch`: the direct search, no counterexample with `n ≤ N`;
* `hcand`: for each `i ≥ 4` with `7s > 2i` (all such `i` are below 63), some size `r ≤ s` such
  that every `n` in `(N, J²]` meeting the conditions of `reduction` for some `r`-element set of
  primes below `i` passes the exclusion test of `exclusion` with bound `J`. -/
theorem of_le_J {N J : ℕ} (hJN : J ^ 7 ≤ N ^ 5)
    (hsearch : ∀ n i j : ℕ, 4 ≤ i → i < j → j ≤ n / 2 → n ≤ N →
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (hcand : ∀ i : ℕ, 4 ≤ i → 2 * i < 7 * (Nat.primesBelow i).card →
      ∃ r ≤ (Nat.primesBelow i).card, ∀ n : ℕ, N < n → n ≤ J ^ 2 →
        ∀ R ⊆ Nat.primesBelow i, R.card = r →
          (∀ p ∈ R, 1 ≤ maxVal p n i ∧ p ^ maxVal p n i ≤ n ∧ n % p ^ maxVal p n i < i) →
          n ^ (2 * i) <
            (∏ p ∈ R, p ^ maxVal p n i) ^ 7 * n ^ (7 * ((Nat.primesBelow i).card - r)) →
          capProd n i * J.choose i < n.choose i ∨
            ∃ k < i, ∃ p : ℕ, p.Prime ∧ p ∣ n - k ∧ J < p) :
    ∀ n i j : ℕ, 4 ≤ i → i < j → j ≤ n / 2 → j ≤ J →
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  intro n i j hi4 hij hjn hjJ
  by_cases hnN : n ≤ N
  · exact hsearch n i j hi4 hij hjn hnN
  push Not at hnN
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  have hi : 1 ≤ i := by omega
  by_cases hs : 7 * (Nat.primesBelow i).card ≤ 2 * i
  · exact false_of_seven_mul_card_le hi hij hjn hcon hjJ hJN hnN hs
  push Not at hs
  obtain ⟨r, hrs, hr⟩ := hcand i hi4 hs
  obtain ⟨R, hRS, hRc⟩ := exists_subset_card_eq hrs
  obtain ⟨hsq, hred⟩ := reduction hi hij hjn hcon hjJ hJN hnN
  obtain ⟨hprops, hineq⟩ := hred R hRS
  rw [hRc] at hineq
  have hex := hr n hnN hsq R hRS hRc hprops hineq
  obtain ⟨p, hp, hip, hdvd⟩ := exclusion hi hex j hij hjn hjJ
  exact hcon p hp hip hdvd

end Erdos699
