import Critical.MeterScalarMoment
import Critical.AlarmEndTape
import Critical.AlarmScaleIntegral

/-! No asymptotic expansion is needed to pass the variance across a
change of grid. Off-diagonal decay in orders two and four suffices. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance meterSpreadMomentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {κ K x J B H E : ℝ}


omit [IsProbabilityMeasure μ] in
private theorem scalar_cost {n : ℕ} (h : Spread κ (Real.exp x) K
    (tensor (I:=Fin n) μ V x)) (hκ : 0 < κ) (hK : 0 ≤ K) (hn : 2 ≤ n) (hn' : n ≤ 4)
    (hx : x ≤ 0) (hj : SpatialCost (κ/64/16) J) :
    ‖∫ z, tensor (I:=Fin n) μ V x z‖ ≤ K*(1+J)^7 := by
  have hh := h.integrate hκ hK hn' (by omega) hj
  have he : (Real.exp x)^(2*n) ≤ (Real.exp x)^4 :=
    pow_le_pow_of_le_one (Real.exp_pos _).le (Real.exp_le_one_iff.mpr hx) (by omega)
  refine (norm_integral_le_integral_norm _).trans (le_trans ?_ hh)
  rw [le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left he (integral_nonneg fun _ => norm_nonneg _)

theorem Inputs.fourth_bound (h : Inputs V D a x) (hκ : 0 < κ) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hx : x ≤ 0) (hj : SpatialCost (κ/64/16) J)
    (h₂ : Spread κ (Real.exp x) B (tensor (I:=Fin 2) μ V x))
    (h₄ : Spread κ (Real.exp x) K (tensor (I:=Fin 4) μ V x)) :
    FourthBound μ (Kernel.constant V) (K*(1+J)^7+3*(B*(1+J)^7)^2) := by
  have hv : ‖((ProbabilityTheory.variance (Kernel.constant V) μ:ℝ):ℂ)‖ ≤ B*(1+J)^7 := by
    change ‖(PairHeat.charge μ V:ℂ)‖ ≤ _
    rw [← PairHeat.pair_mass μ h]
    exact scalar_cost h₂ hκ hB le_rfl (by decide) hx hj
  obtain ⟨C,hC⟩ := h.field.center_bound μ
  have hi (n : ℕ) : Integrable (fun z => centeredMode μ V z ^ n) μ := by
    refine (integrable_const (|C|^n)).mono' ((h.field.center_meas μ).pow_const n).aestronglyMeasurable
      (.of_forall fun z => ?_)
    rw [norm_pow,Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((hC z).trans (le_abs_self C)) n
  have hi' : Integrable (centeredMode μ V) μ := by simpa only [pow_one] using hi 1
  refine ⟨?_,hi 2,hi 4,?_⟩
  · have hr := hi'.add (integrable_const (∫ z, Kernel.constant V z ∂μ))
    exact hr.congr (.of_forall fun z => sub_add_cancel _ _)
  let Y := ∫ z, (centeredMode μ V z)^4 ∂μ
  refine (show Y ≤ ‖(Y:ℂ)‖ by rw [Complex.norm_real,Real.norm_eq_abs]; exact le_abs_self _).trans ?_
  unfold Y
  rw [scalar_four h μ]
  refine (norm_add_le _ _).trans (add_le_add (scalar_cost h₄ hκ hK (by decide) le_rfl hx hj) ?_)
  rw [norm_mul,norm_pow,Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv _) (by norm_num)

end Critical.Shield.Alarm.Mass.Force
