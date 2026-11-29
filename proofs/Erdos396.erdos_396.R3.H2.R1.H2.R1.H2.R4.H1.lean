import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R4.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R4
-- Credit: @coolab342
-- Legendre floor difference, summed: write n = p^j q + r with r < p^j; then the summand is (2r)/p^j,
-- which is 1 exactly when p^j <= 2r and 0 otherwise, so the sum is the count of those j.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4.H1 := by
  intro n p hp
  have hp0 : 0 < p := hp.pos
  have key : ∀ j : ℕ, (2 * n) / p ^ j - 2 * (n / p ^ j) = if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0 := by
    intro j
    have hq : 0 < p ^ j := pow_pos hp0 j
    have hr : n % p ^ j < p ^ j := Nat.mod_lt n hq
    have e : 2 * n = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) := by
      have h := Nat.mod_add_div n (p ^ j)
      calc 2 * n = 2 * (n % p ^ j + p ^ j * (n / p ^ j)) := by rw [h]
        _ = _ := by ring
    rw [e, Nat.add_mul_div_left _ _ hq, Nat.add_sub_cancel]
    split_ifs with hc
    · exact Nat.div_eq_of_lt_le (by omega) (by omega)
    · exact Nat.div_eq_of_lt (by omega)
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun j _ => (key j).symm
