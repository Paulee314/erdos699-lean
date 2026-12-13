/-
Copyright 2026 Paul Lee. Licensed under the Apache License, Version 2.0.
-/
module

public import Solution
public import Erdos699.Exclusion
public import Erdos699.I3
public import Erdos699.I4

/-! Prints the axioms used by the compared theorem and the main supporting results.
Expected output for each: `propext`, `Classical.choice`, `Quot.sound`. -/

#print axioms Erdos699.erdos_699.variants.three_bound
#print axioms Erdos699.le_sq_of_counterexample
#print axioms Erdos699.exclusion
#print axioms Erdos699I3.i3_bound
#print axioms Erdos699.reduction
#print axioms Erdos699.seven_mul_card_primesBelow_le
#print axioms Erdos699.of_le_J
