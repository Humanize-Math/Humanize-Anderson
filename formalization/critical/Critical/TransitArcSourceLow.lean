import Critical.TransitArcSourceProject

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open LinearFlow.Meter

theorem Low.zero : Low 0 := by
  simp [Low,squareSum,periodicFrequency,gridPoint]

theorem Low.symbol {k : I} (h : Low k) (J : Coordinates.Kinetic) :
    ‖(metricSymbol J k : ℂ)‖ ≤ 512*‖J‖ := by
  let G : KineticMatrix := Matrix.of fun i j => J (Trajectory.Body.index i j)
  have he : ∀ i j, |G i j - (0:KineticMatrix) i j| ≤ ‖J‖ := by
    intro i j
    simpa only [G,Matrix.of_apply,Matrix.zero_apply,sub_zero,Real.norm_eq_abs] using
      norm_le_pi_norm J (Trajectory.Body.index i j)
  have hv := matrixForm_change (norm_nonneg J) he (periodicFrequency 1 k)
  rw [show matrixForm 0 (periodicFrequency 1 k) = 0 by simp [matrixForm],sub_zero] at hv
  rw [Complex.norm_real,Real.norm_eq_abs]
  refine hv.trans ?_
  linarith only [mul_le_mul_of_nonneg_left (show squareSum _ ≤ 128 from h) (norm_nonneg J)]

theorem coeff_bound (a : RealAxis.HeatSymbol) (t : ℝ) (k : I) :
    ‖coeff a t k‖ ≤ 2*radiusTime t := by
  rw [coeff,Complex.norm_real,Real.norm_of_nonneg (multiplier_pos _ _ _).le,multiplier]
  exact mul_le_of_le_one_right (mul_nonneg zero_le_two (pos t).le)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (pos t).le) (a.pos _).le))

theorem Low.decay {k : I} (h : Low k) (a : RealAxis.HeatSymbol) (t : ℝ) :
    |freeHeatSymbol (radiusTime t) (a.ω k) - 1| ≤ 300*radiusTime t := by
  have hh : frequency k ≤ 128 := h
  have hx : a.ω k ≤ 300 := by linarith only [hh,a.upper k]
  have hd : freeHeatSymbol (radiusTime t) (a.ω k) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pos t).le) (a.pos _).le)
  rw [abs_of_nonpos (sub_nonpos.mpr hd)]
  unfold freeHeatSymbol
  linarith only [Real.add_one_le_exp (-radiusTime t*a.ω k),
    mul_le_mul_of_nonneg_left hx (pos t).le]

theorem Low.coeff_move {k : I} (h : Low k) (a : RealAxis.HeatSymbol) (t : ℝ) :
    ‖coeff a t k - coeff a t 0‖ ≤ 1200*radiusTime t*radiusTime t := by
  rw [coeff,coeff,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    multiplier,multiplier,← mul_sub,abs_mul,abs_of_pos (mul_pos zero_lt_two (pos _))]
  have hh : |freeHeatSymbol (radiusTime t) (a.ω k) -
      freeHeatSymbol (radiusTime t) (a.ω 0)| ≤ 600*radiusTime t := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (h.decay a t),abs_le.mp (Low.zero.decay a t)]
  exact (mul_le_mul_of_nonneg_left hh (mul_nonneg zero_le_two (pos t).le)).trans_eq (by ring)

end Critical.Tangent.Cubic.Feed
