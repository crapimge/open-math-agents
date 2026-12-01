import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R3_H2_R1_H2_R2
import Mathlib

/-!
Step H1 of the reduction
Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H2.R3.H2.R1.H2.R2.

The statement is the natural-floor criterion for a nonnegative real upper bound:
for 0 <= x, the inequality (n : R) <= x holds exactly when the natural floor of x
is at least n. That is Mathlib's Nat.le_floor_iff, read in the other direction.
-/
-- Credit: @crapimge

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R3_H2_R1_H2_R2.H1 := by
  intro n x hx
  exact (Nat.le_floor_iff hx).symm
