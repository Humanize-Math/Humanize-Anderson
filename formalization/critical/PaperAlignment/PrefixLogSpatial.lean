import PaperAlignment.PrefixQuadratic

/-! Enlarge the spatial scale by a logarithm. This retains the small
pointwise bound with only a polynomial in the logarithm in the weighted norm. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean.LogBound
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance logSpatialFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance logSpatialProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 980000



variable {n l α : ℕ} {κ K H q x B : ℝ} {C : Ends (Fin n) → ℂ}
local notation "w" => Real.exp x

variable {N D : ℝ}

def scale (N : ℝ) := 1 + Real.log N

theorem scale_one (h : 1 ≤ N) : 1 ≤ scale N :=
  le_add_of_nonneg_right (Real.log_nonneg h)

theorem stretch (h : SpatialCost κ J) (hd : 1 ≤ D) :
    SpatialCost (κ/D) (J*D^5) := by
  have hk := h.positive
  have hj := h.bound
  have hp := zero_lt_one.trans_le hd
  have he (r : ℝ) : radial (κ/D) r = radial κ (D*r) := by
    funext z
    unfold radial
    simp only [div_eq_mul_inv,mul_inv]
    ring_nf
  refine ⟨by positivity,by positivity,?_,?_⟩
  · intro r hr
    rw [he]
    refine (h.integral _ (mul_pos hp hr)).trans ?_
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd (by decide)) hj) (by positivity)
  · intro r hr
    rw [he]
    exact (h.first _ (mul_pos hp hr)).trans_eq (by ring)

theorem split_exp (hn : 1 ≤ N) {u : ℝ} (hu : 4 < u) :
    Real.exp (-(2*scale N*u)) * Real.exp u ≤ (N⁻¹)^4 := by
  have h := zero_lt_one.trans_le hn
  have he : (N⁻¹)^4 = Real.exp ((4:ℕ)*(-Real.log N)) := by
    rw [Real.exp_nat_mul,Real.exp_neg,Real.exp_log h]
  rw [← Real.exp_add,he,Real.exp_le_exp]
  unfold scale
  push_cast
  nlinarith [Real.log_nonneg hn]

theorem localized (h : Spread κ w K C) (hn : 1 ≤ N) (hk : 0 ≤ K) (hb : 0 ≤ B)
    (hB : ∀ z, ‖C z‖ ≤ B/w^(6*n)) :
    Spread (κ/(2*scale N)) w (B*Real.exp 4 + K*(N⁻¹)^4) C := by
  have hd := zero_lt_one.trans_le (scale_one hn)
  intro z i j
  let u := κ/(2*scale N)*(dist (z i) (z j)/w)
  change ‖C z‖ ≤ _ * Real.exp (-u)
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),add_div]
  rcases le_or_gt u 4 with hu|hu
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact (mul_le_mul (hB z) (Real.exp_le_exp.mpr hu) (by positivity)
      (by positivity)).trans_eq (by ring)
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    have he : κ*(dist (z i) (z j)/w) = 2*scale N*u := by
      unfold u
      rw [← mul_assoc,mul_div_cancel₀ _ (by positivity)]
    have hh := h z i j
    rw [he] at hh
    refine (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (split_exp hn hu) (by positivity : 0 ≤ K/w^(6*n))).trans_eq
      (by ring)

end Critical.Shield.Alarm.Mass.Force.Mean.LogBound
