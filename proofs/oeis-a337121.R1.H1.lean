import OMAReductions.R_oeis_a337121_R1

/-!
# Step H1 of reduction R1 for `oeis-a337121`

For `4 <= n <= 100` the count `a n` of admissible pairs is positive.

Proof: for each `n` in the range we exhibit one explicit pair `(p1, p2)`, chosen with the smallest
difference available so that `M (p1 - p2)` stays cheap to evaluate. The definition of `a` is unfolded
and `pr n` is replaced by its numeral first, then the pair is substituted, and finally
`M (p1 - p2)` is evaluated and the remaining conditions are arithmetic. The pairs come from a direct
search over the same definition.
-/

open OMA.S_oeis_a337121

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem OMA.solution : OMA.R_oeis_a337121_R1.H1 := by
  intro n h4 h100
  interval_cases n
  · have hpr : pr 4 = 7 := by decide
    have hM : M (5 - 3) = 1 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(5, 3), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 5 = 11 := by decide
    have hM : M (7 - 5) = 1 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(7, 5), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 6 = 13 := by decide
    have hM : M (11 - 5) = 3 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(11, 5), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 7 = 17 := by decide
    have hM : M (11 - 7) = 1 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(11, 7), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 8 = 19 := by decide
    have hM : M (17 - 7) = 5 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(17, 7), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 9 = 23 := by decide
    have hM : M (13 - 11) = 1 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(13, 11), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 10 = 29 := by decide
    have hM : M (17 - 13) = 1 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(17, 13), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 11 = 31 := by decide
    have hM : M (23 - 13) = 5 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(23, 13), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 12 = 37 := by decide
    have hM : M (23 - 17) = 3 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(23, 17), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 13 = 41 := by decide
    have hM : M (23 - 19) = 1 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(23, 19), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 14 = 43 := by decide
    have hM : M (29 - 19) = 5 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(29, 19), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 15 = 47 := by decide
    have hM : M (31 - 19) = 3 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(31, 19), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 16 = 53 := by decide
    have hM : M (31 - 23) = 1 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(31, 23), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 17 = 59 := by decide
    have hM : M (31 - 29) = 1 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(31, 29), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 18 = 61 := by decide
    have hM : M (41 - 23) = 3 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(41, 23), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 19 = 67 := by decide
    have hM : M (41 - 31) = 5 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(41, 31), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 20 = 71 := by decide
    have hM : M (43 - 31) = 3 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(43, 31), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 21 = 73 := by decide
    have hM : M (47 - 29) = 3 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(47, 29), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 22 = 79 := by decide
    have hM : M (47 - 37) = 5 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(47, 37), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 23 = 83 := by decide
    have hM : M (43 - 41) = 1 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(43, 41), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 24 = 89 := by decide
    have hM : M (47 - 43) = 1 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(47, 43), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 25 = 97 := by decide
    have hM : M (53 - 47) = 3 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(53, 47), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 26 = 101 := by decide
    have hM : M (61 - 47) = 7 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(61, 47), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 27 = 103 := by decide
    have hM : M (59 - 47) = 3 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(59, 47), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 28 = 107 := by decide
    have hM : M (67 - 43) = 3 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(67, 43), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 29 = 109 := by decide
    have hM : M (59 - 53) = 3 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(59, 53), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 30 = 113 := by decide
    have hM : M (61 - 53) = 1 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(61, 53), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 31 = 127 := by decide
    have hM : M (71 - 61) = 5 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(71, 61), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 32 = 131 := by decide
    have hM : M (73 - 61) = 3 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(73, 61), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 33 = 137 := by decide
    have hM : M (71 - 67) = 1 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(71, 67), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 34 = 139 := by decide
    have hM : M (83 - 59) = 3 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(83, 59), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 35 = 149 := by decide
    have hM : M (79 - 73) = 3 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(79, 73), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 36 = 151 := by decide
    have hM : M (83 - 73) = 5 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(83, 73), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 37 = 157 := by decide
    have hM : M (89 - 71) = 3 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(89, 71), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 38 = 163 := by decide
    have hM : M (89 - 79) = 5 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(89, 79), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 39 = 167 := by decide
    have hM : M (97 - 73) = 3 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(97, 73), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 40 = 173 := by decide
    have hM : M (97 - 83) = 7 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(97, 83), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 41 = 179 := by decide
    have hM : M (103 - 79) = 3 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(103, 79), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 42 = 181 := by decide
    have hM : M (101 - 83) = 3 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(101, 83), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 43 = 191 := by decide
    have hM : M (113 - 83) = 5 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(113, 83), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 44 = 193 := by decide
    have hM : M (107 - 89) = 3 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(107, 89), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 45 = 197 := by decide
    have hM : M (101 - 97) = 1 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(101, 97), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 46 = 199 := by decide
    have hM : M (107 - 97) = 5 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(107, 97), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 47 = 211 := by decide
    have hM : M (113 - 103) = 5 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(113, 103), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 48 = 223 := by decide
    have hM : M (137 - 103) = 17 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(137, 103), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 49 = 227 := by decide
    have hM : M (127 - 103) = 3 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(127, 103), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 50 = 229 := by decide
    have hM : M (127 - 107) = 5 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(127, 107), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 51 = 233 := by decide
    have hM : M (127 - 113) = 7 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(127, 113), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 52 = 239 := by decide
    have hM : M (139 - 113) = 13 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(139, 113), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 53 = 241 := by decide
    have hM : M (131 - 113) = 3 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(131, 113), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 54 = 251 := by decide
    have hM : M (151 - 103) = 3 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(151, 103), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 55 = 257 := by decide
    have hM : M (131 - 127) = 1 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(131, 127), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 56 = 263 := by decide
    have hM : M (139 - 127) = 3 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(139, 127), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 57 = 269 := by decide
    have hM : M (139 - 131) = 1 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(139, 131), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 58 = 271 := by decide
    have hM : M (163 - 113) = 5 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(163, 113), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 59 = 277 := by decide
    have hM : M (149 - 131) = 3 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(149, 131), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 60 = 281 := by decide
    have hM : M (151 - 137) = 7 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(151, 137), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 61 = 283 := by decide
    have hM : M (149 - 139) = 5 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(149, 139), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 62 = 293 := by decide
    have hM : M (157 - 139) = 3 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(157, 139), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 63 = 307 := by decide
    have hM : M (173 - 137) = 3 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(173, 137), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 64 = 311 := by decide
    have hM : M (163 - 151) = 3 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(163, 151), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 65 = 313 := by decide
    have hM : M (167 - 149) = 3 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(167, 149), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 66 = 317 := by decide
    have hM : M (163 - 157) = 3 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(163, 157), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 67 = 331 := by decide
    have hM : M (173 - 163) = 5 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(173, 163), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 68 = 337 := by decide
    have hM : M (173 - 167) = 3 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(173, 167), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 69 = 347 := by decide
    have hM : M (193 - 167) = 13 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(193, 167), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 70 = 349 := by decide
    have hM : M (179 - 173) = 3 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(179, 173), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 71 = 353 := by decide
    have hM : M (181 - 173) = 1 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(181, 173), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 72 = 359 := by decide
    have hM : M (181 - 179) = 1 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(181, 179), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 73 = 367 := by decide
    have hM : M (191 - 181) = 5 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(191, 181), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 74 = 373 := by decide
    have hM : M (197 - 179) = 3 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(197, 179), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 75 = 379 := by decide
    have hM : M (239 - 151) = 11 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(239, 151), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 76 = 383 := by decide
    have hM : M (193 - 191) = 1 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(193, 191), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 77 = 389 := by decide
    have hM : M (197 - 193) = 1 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(197, 193), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 78 = 397 := by decide
    have hM : M (211 - 191) = 5 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(211, 191), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 79 = 401 := by decide
    have hM : M (211 - 197) = 7 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(211, 197), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 80 = 409 := by decide
    have hM : M (239 - 193) = 23 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(239, 193), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 81 = 419 := by decide
    have hM : M (223 - 199) = 3 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(223, 199), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 82 = 421 := by decide
    have hM : M (233 - 193) = 5 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(233, 193), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 83 = 431 := by decide
    have hM : M (223 - 211) = 3 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(223, 211), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 84 = 433 := by decide
    have hM : M (233 - 211) = 11 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(233, 211), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 85 = 439 := by decide
    have hM : M (281 - 199) = 41 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(281, 199), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 86 = 443 := by decide
    have hM : M (239 - 211) = 7 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(239, 211), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 87 = 449 := by decide
    have hM : M (227 - 223) = 1 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(227, 223), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 88 = 457 := by decide
    have hM : M (233 - 227) = 3 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(233, 227), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 89 = 461 := by decide
    have hM : M (233 - 229) = 1 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(233, 229), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 90 = 463 := by decide
    have hM : M (239 - 229) = 5 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(239, 229), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 91 = 467 := by decide
    have hM : M (241 - 229) = 3 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(241, 229), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 92 = 479 := by decide
    have hM : M (241 - 239) = 1 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(241, 239), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 93 = 487 := by decide
    have hM : M (251 - 241) = 5 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(251, 241), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 94 = 491 := by decide
    have hM : M (263 - 233) = 5 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(263, 233), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 95 = 499 := by decide
    have hM : M (263 - 239) = 3 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(263, 239), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 96 = 503 := by decide
    have hM : M (269 - 241) = 7 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(269, 241), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 97 = 509 := by decide
    have hM : M (271 - 239) = 1 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(271, 239), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 98 = 521 := by decide
    have hM : M (271 - 257) = 7 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(271, 257), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 99 = 523 := by decide
    have hM : M (269 - 257) = 3 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(269, 257), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
  · have hpr : pr 100 = 541 := by decide
    have hM : M (281 - 263) = 3 := by
      rw [M, Nat.primeFactors_eq_to_filter_divisors_prime]
      decide
    unfold OMA.S_oeis_a337121.a
    rw [hpr]
    refine Finset.card_pos.mpr ⟨(281, 263), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩
    · rw [hM]
      norm_num
