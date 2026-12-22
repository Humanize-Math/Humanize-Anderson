import Critical.AlarmEndEntries

/-! Continuity of the second moment in L¹, with a uniform centred
fourth moment. This comparison uses both fields on the same noise. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance meterMomentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {κ K x J B H E : ℝ}


open ProbabilityTheory

private theorem truncate_square (s t : ℝ) (hH : 0 ≤ H) :
    H^2*(s^2-t^2) ≤ 2*H^3*|s-t|+s^4 := by
  by_cases hu : H^2 ≤ s^2
  · have hh := mul_le_mul_of_nonneg_right hu (sq_nonneg s)
    linarith only [hh,mul_nonneg (sq_nonneg H) (sq_nonneg t),
      show 0 ≤ 2*H^3*|s-t| by positivity]
  have hs : |s| ≤ H := le_of_sq_le_sq (by rw [sq_abs]; exact (not_le.mp hu).le) hH
  have hh : s^2-t^2 ≤ 2*H*|s-t| := by
    have hh : s*(s-t) ≤ H*|s-t| := (le_abs_self (s*(s-t))).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hs (abs_nonneg _))
    linarith only [hh,sq_nonneg (s-t)]
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg H),show 0 ≤ s^4 by positivity]

def centered (μ : Measure Z) (X : Z → ℝ) (z : Z) := X z - ∫ w, X w ∂μ

structure FourthBound (μ : Measure Z) (X : Z → ℝ) (B : ℝ) : Prop where
  integrable : Integrable X μ
  second : Integrable (fun z => centered μ X z ^ 2) μ
  fourth : Integrable (fun z => centered μ X z ^ 4) μ
  bound : (∫ z, centered μ X z ^ 4 ∂μ) ≤ B

variable {X Y : Z → ℝ}

private theorem square_fee (h : FourthBound μ X B) (g : FourthBound μ Y B)
    (hH : 0 ≤ H) (hd : (∫ z, |X z-Y z| ∂μ) ≤ E) :
    H^2*(ProbabilityTheory.variance X μ-ProbabilityTheory.variance Y μ) ≤ 2*H^3*(E+E)+B := by
  have hi := h.integrable.sub' g.integrable
  have hm : |(∫ z, X z ∂μ)-(∫ z, Y z ∂μ)| ≤ E := by
    rw [← integral_sub h.integrable g.integrable,← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans hd
  have he (z) : |centered μ X z - centered μ Y z| ≤ |X z-Y z|+E := by
    rw [centered,centered,sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add le_rfl hm)
  have hc : Integrable (fun z => 2*H^3*(|X z-Y z|+E)) μ :=
    (hi.abs.add (integrable_const E)).const_mul (2*H^3)
  have hs := integral_mono ((h.second.sub' g.second).const_mul (H^2)) (hc.add h.fourth)
    (fun z => (truncate_square _ _ hH).trans
      (add_le_add (mul_le_mul_of_nonneg_left (he z) (by positivity)) le_rfl))
  simp only [Pi.add_apply] at hs
  rw [integral_const_mul,integral_sub h.second g.second,integral_add hc h.fourth,
    integral_const_mul,integral_add hi.abs (integrable_const E),integral_const,
    measureReal_univ_eq_one,one_smul] at hs
  rw [variance_eq_integral h.integrable.aestronglyMeasurable.aemeasurable,
    variance_eq_integral g.integrable.aestronglyMeasurable.aemeasurable]
  exact hs.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hd le_rfl)
    (by positivity)) h.bound)

theorem FourthBound.compare (h : FourthBound μ X B) (g : FourthBound μ Y B)
    (hH : 0 ≤ H) (hd : (∫ z, |X z-Y z| ∂μ) ≤ E) :
    H^2*|ProbabilityTheory.variance X μ-ProbabilityTheory.variance Y μ| ≤ 2*H^3*(E+E)+B := by
  rw [← abs_of_nonneg (sq_nonneg H),← abs_mul,abs_le]
  exact ⟨by linarith only [square_fee g h hH (by simpa only [abs_sub_comm] using hd : (∫ z, |Y z-X z| ∂μ) ≤ E)],
    square_fee h g hH hd⟩

end Critical.Shield.Alarm.Mass.Force
