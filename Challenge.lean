/-
Copyright 2025 The Formal Conjectures Authors.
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

Adaptation notice: the statement below is `Erdos699.erdos_699` from
google-deepmind/formal-conjectures, `FormalConjectures/ErdosProblems/699.lean`
(commit `f153efa8fdc078131e214547781d631e2d257daf`), specialised to i = 3, with a conclusion
bounding n in terms of j.
-/
module

public import Mathlib

/-!
# Erdős Problem 699, the case i = 3: n < 2 + 2.621 j^(4/3)

Erdős Problem 699 (<https://www.erdosproblems.com/699>; Erdős and Szekeres, *Some number
theoretic problems on binomial coefficients*, Austral. Math. Soc. Gaz. 5 (1978), 97–99) asks
whether for every `1 ≤ i < j ≤ n / 2` there is a prime `p ≥ i` dividing
`gcd(C(n, i), C(n, j))`. The problem is open.

`erdos_699.variants.three_bound` bounds every counterexample with `i = 3`:
`(n - 2) (n - 1)^2 < 18 j^2 (j - 1)^2`. The general bound `n ≤ j²` (`of_sq_lt`) gives
exponent 2; this gives exponent 4/3 for `i = 3`.
-/

@[expose] public section

namespace Erdos699

/--
For $i = 3$: if $3 < j \le n / 2$ and no prime $p \ge 3$ divides
$\gcd\big(\binom{n}{3}, \binom{n}{j}\big)$, then $(n - 2)(n - 1)^2 < 18 j^2 (j - 1)^2$.
So every $i = 3$ counterexample to Erdős Problem 699 has $n < 2 + 18^{1/3} j^{4/3}$.
-/
theorem erdos_699.variants.three_bound :
    ∀ n j : ℕ,
      3 < j →
      j ≤ n / 2 →
      (¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (Nat.choose n 3) (Nat.choose n j)) →
      (n - 2) * (n - 1) ^ 2 < 18 * j ^ 2 * (j - 1) ^ 2 := by
  sorry

end Erdos699
