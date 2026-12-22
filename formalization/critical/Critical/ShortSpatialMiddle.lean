import Critical.ShortSpatialSensor

/-! An actual pointwise kernel estimate suffices on the chosen square.
The Schur majorant is uniform over all measurable cutoffs. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open PAM4D FixedMass MeasureTheory Modes Readout Shield.Alarm Filter HeatVectors
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {w : ℝ} (hw : 0 < w) (z : Record.Box)

def comparison (w : ℝ) (p : Ends) := decay w 16 p.1 p.2 / (32*w^4)

include hw in
theorem comparison_meas : Measurable (comparison w) := by
  have hh : Continuous (comparison w) := by
    unfold comparison decay
    exact (continuous_const.div ((continuous_const.add
      ((continuous_snd.dist continuous_fst).div_const w)).pow 16)
        (fun _ => by positivity)).div_const _
  exact hh.measurable

theorem comparison_comm (x u : UnitTorus) : comparison w (x,u) = comparison w (u,x) := by
  simp only [comparison,decay,dist_comm x u]

include hw in
theorem comparison_row (u : UnitTorus) :
    Integrable (fun x => comparison w (u,x)) (volume : Measure UnitTorus) ∧
      (∫ x, comparison w (u,x)) ≤ 1 := by
  refine ⟨(decay_int hw 16 u).div_const _,?_⟩
  simp only [comparison,integral_div]
  exact (div_le_one (by positivity : 0 < 32*w^4)).mpr (decay_mass hw le_rfl _)

def Pointwise (V : UnitTorusOperator) (U : Set UnitTorus) (N K : ℝ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, ‖smoothKernel hw z V (x,y)‖ ≤ K*N^(-2/5:ℝ) * comparison w (x,y)

def pointwise_middle (V : UnitTorusOperator) {U : Set UnitTorus} (hU : MeasurableSet U)
    {N K : ℝ} (h : Pointwise hw z V U N K) :
    Middle (cellProject U hU) (quarter w z * V * quarter w z) N K := by
  refine ⟨U,hU,U.indicator (fun _ => (1:ℂ)),measurable_const.indicator hU,?_,?_,?_,
    smoothKernel hw z V,(smooth_cont hw z V).measurable,?_,comparison w,comparison_meas hw,?_,
    fun u => (comparison_row hw u).1,?_,fun u => (comparison_row hw u).2,?_,h⟩
  · intro x
    by_cases hx : x ∈ U <;> simp [hx]
  · exact fun _ hx => Set.indicator_of_not_mem hx _
  · intro f
    filter_upwards [cellProject_ae U hU f] with x hx
    by_cases h : x ∈ U <;> simp [hx,h]
  · intro f _
    filter_upwards [smooth_apply hw z V f] with x hx
    exact fun _ => hx
  · exact fun p => div_nonneg (decay_pos hw 16 p.1 p.2).le (by positivity)
  · intro u
    simp_rw [fun x => comparison_comm (w := w) x u]
    exact (comparison_row hw u).1
  · intro u
    simp_rw [fun x => comparison_comm (w := w) x u]
    exact (comparison_row hw u).2

end Critical.ShortTest.ShortAt
