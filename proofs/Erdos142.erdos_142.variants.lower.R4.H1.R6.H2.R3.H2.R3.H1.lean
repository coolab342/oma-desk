import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R3

-- Step Erdos142.erdos_142.variants.lower.R4.H1.R6.H2.R3.H2.R3.H1: hypothesis H1 of
-- reduction Erdos142.erdos_142.variants.lower.R4.H1.R6.H2.R3.H2.R3.
-- A stretched exponential in log log p decays faster than every fixed power of log p:
-- choose K = 4 / c, then (log log p)^A >= K * log log p once log log p >= K^(1/(A-1)).

namespace OMA.A4StepExpDom

open Filter

lemma exp_bound (c A t : ℝ) (hc : 0 < c) (ht : 1 ≤ t)
    (h : 4 / c ≤ t ^ (A - 1)) :
    Real.exp (-c * t ^ A) ≤ Real.exp (-4 * t) := by
  apply Real.exp_le_exp.mpr
  have ht0 : (0 : ℝ) < t := by linarith
  have hpow : t ^ A = t ^ (A - 1) * t := by
    have h1 : A = (A - 1) + 1 := by ring
    conv_lhs => rw [h1]
    rw [Real.rpow_add ht0, Real.rpow_one]
  rw [hpow]
  have h4c : 4 / c * t ≤ t ^ (A - 1) * t :=
    mul_le_mul_of_nonneg_right h (le_of_lt ht0)
  have hmul : c * (4 / c * t) = 4 * t := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left h4c (le_of_lt hc)]

lemma exp_neg_four_mul (t : ℝ) :
    Real.exp (-4 * t) = (Real.exp t) ^ (-4 : ℝ) := by
  rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg (le_of_lt (Real.exp_pos t)), Real.rpow_natCast]
  have h : Real.exp (4 * t) = (Real.exp t) ^ 4 := Real.exp_nat_mul t 4
  rw [show (-(((4 : ℕ) : ℝ))) * t = -(4 * t) by ring, Real.exp_neg, h]

lemma final_step (C L : ℝ) (hC : 0 < C) (hL : C ≤ L) :
    C * L ^ (-4 : ℝ) ≤ 1 / L ^ (3 : ℝ) := by
  have hL0 : (0 : ℝ) < L := by linarith
  have h4 : L ^ (-4 : ℝ) = (L ^ 4)⁻¹ := by
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hL0),
      Real.rpow_natCast]
  have h3 : L ^ (3 : ℝ) = L ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h4, h3]
  field_simp
  nlinarith

lemma dom (C c A : ℝ) (hC : 0 < C) (hc : 0 < c) (hA : 1 < A) :
    ∀ᶠ p : ℕ in atTop,
      C * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) ≤
        1 / Real.log (p : ℝ) ^ (3 : ℝ) := by
  have hT : Tendsto (fun p : ℕ => Real.log (Real.log (p : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hpow : Tendsto (fun p : ℕ => Real.log (Real.log (p : ℝ)) ^ (A - 1)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < A - 1)).comp hT
  have hlog : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hT.eventually_ge_atTop (max 1 C), hpow.eventually_ge_atTop (4 / c),
      hlog.eventually_ge_atTop 1] with p ht hk hl
  have ht1 : (1 : ℝ) ≤ Real.log (Real.log (p : ℝ)) := le_trans (le_max_left _ _) ht
  have htC : C ≤ Real.log (Real.log (p : ℝ)) := le_trans (le_max_right _ _) ht
  have hlog0 : (0 : ℝ) < Real.log (p : ℝ) := by linarith
  have hCLe : C ≤ Real.log (p : ℝ) :=
    le_trans htC (Real.log_le_self (le_of_lt hlog0))
  calc C * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A)
      ≤ C * Real.exp (-4 * Real.log (Real.log (p : ℝ))) :=
        mul_le_mul_of_nonneg_left (exp_bound c A _ hc ht1 hk) (le_of_lt hC)
    _ = C * (Real.log (p : ℝ)) ^ (-4 : ℝ) := by
        rw [exp_neg_four_mul, Real.exp_log hlog0]
    _ ≤ 1 / Real.log (p : ℝ) ^ (3 : ℝ) := final_step C (Real.log (p : ℝ)) hC hCLe

end OMA.A4StepExpDom

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R3.H1 :=
  fun C c A hC hc hA => OMA.A4StepExpDom.dom C c A hC hc hA
