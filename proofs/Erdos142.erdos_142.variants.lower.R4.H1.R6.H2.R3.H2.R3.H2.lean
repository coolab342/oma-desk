import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R3

-- Step Erdos142.erdos_142.variants.lower.R4.H1.R6.H2.R3.H2.R3.H2: hypothesis H2 of
-- reduction Erdos142.erdos_142.variants.lower.R4.H1.R6.H2.R3.H2.R3.
-- For p >= 3 the logarithm dominates 1, so a density bound x / p <= 1 / (log p)^3
-- upgrades to x <= p / (log p)^2.

namespace OMA.A4StepConvLog

lemma log_three_gt_one : (1 : ℝ) < Real.log 3 := by
  have := Real.log_three_gt_d9
  linarith

lemma conv (p : ℕ) (x : ℝ) (hp : 3 ≤ p)
    (hx : x / (p : ℝ) ≤ 1 / Real.log (p : ℝ) ^ (3 : ℝ)) :
    x ≤ (p : ℝ) / Real.log (p : ℝ) ^ (1 + (1 : ℝ)) := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hlog1 : (1 : ℝ) < Real.log (p : ℝ) :=
    lt_of_lt_of_le log_three_gt_one (Real.log_le_log (by norm_num) hp3)
  have hlog0 : (0 : ℝ) < Real.log (p : ℝ) := by linarith
  have hL3 : Real.log (p : ℝ) ^ (3 : ℝ) = Real.log (p : ℝ) ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hL2 : Real.log (p : ℝ) ^ (1 + (1 : ℝ)) = Real.log (p : ℝ) ^ 2 := by
    rw [show (1 + (1 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hL3] at hx
  rw [hL2]
  have hx1 : x ≤ (p : ℝ) / Real.log (p : ℝ) ^ 3 := by
    rw [div_le_iff₀ hp0] at hx
    calc x ≤ 1 / Real.log (p : ℝ) ^ 3 * (p : ℝ) := hx
      _ = (p : ℝ) / Real.log (p : ℝ) ^ 3 := by field_simp
  have hstep : (p : ℝ) / Real.log (p : ℝ) ^ 3 ≤ (p : ℝ) / Real.log (p : ℝ) ^ 2 := by
    apply div_le_div_of_nonneg_left (le_of_lt hp0) (pow_pos hlog0 2)
    exact pow_le_pow_right₀ (le_of_lt hlog1) (by norm_num)
  exact hx1.trans hstep

end OMA.A4StepConvLog

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R3.H2 :=
  fun p x hp hx => OMA.A4StepConvLog.conv p x hp hx
