import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R3

-- Step Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R1.H2.R3.H2: hypothesis H2 of
-- reduction Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R1.H2.R3.
-- For p >= 3 the logarithm dominates 1, so a density bound x / p <= 1 / (log p)^3
-- upgrades to x <= p / (log p)^2.

namespace OMA.A4StepConvLogR7R1

lemma log_three_gt_one : (1 : ℝ) < Real.log 3 := by
  have := Real.log_three_gt_d9
  linarith

lemma conv (N : ℕ) (x : ℝ) (hN : 3 ≤ N)
    (hx : x / (N : ℝ) ≤ 1 / Real.log (N : ℝ) ^ (3 : ℝ)) :
    x ≤ (N : ℝ) / Real.log (N : ℝ) ^ (1 + (1 : ℝ)) := by
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog1 : (1 : ℝ) < Real.log (N : ℝ) :=
    lt_of_lt_of_le log_three_gt_one (Real.log_le_log (by norm_num) hN3)
  have hlog0 : (0 : ℝ) < Real.log (N : ℝ) := by linarith
  have hL3 : Real.log (N : ℝ) ^ (3 : ℝ) = Real.log (N : ℝ) ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hL2 : Real.log (N : ℝ) ^ (1 + (1 : ℝ)) = Real.log (N : ℝ) ^ 2 := by
    rw [show (1 + (1 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hL3] at hx
  rw [hL2]
  have hx1 : x ≤ (N : ℝ) / Real.log (N : ℝ) ^ 3 := by
    rw [div_le_iff₀ hN0] at hx
    calc x ≤ 1 / Real.log (N : ℝ) ^ 3 * (N : ℝ) := hx
      _ = (N : ℝ) / Real.log (N : ℝ) ^ 3 := by field_simp
  have hstep : (N : ℝ) / Real.log (N : ℝ) ^ 3 ≤ (N : ℝ) / Real.log (N : ℝ) ^ 2 := by
    apply div_le_div_of_nonneg_left (le_of_lt hN0) (pow_pos hlog0 2)
    exact pow_le_pow_right₀ (le_of_lt hlog1) (by norm_num)
  exact hx1.trans hstep

end OMA.A4StepConvLogR7R1

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R3.H2 :=
  fun N x hN hx => OMA.A4StepConvLogR7R1.conv N x hN hx
