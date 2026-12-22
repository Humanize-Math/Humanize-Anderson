import PaperAlignment.CommonShiftMass

/-! Spatial localization for a pair of smoothed entries at any fixed width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonShiftConstantTorusUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus
variable {σ r γ A : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)

open Decay Decay.MatrixLine Trajectory.FirstContact.Contact
open Alarm.OffBall.Collar
variable {Ξ : Type} [MeasurableSpace Ξ]

open Stay.Source.EndpointKernel Cluster

local notation "Quad" => (UnitTorus × UnitTorus) × (UnitTorus × UnitTorus)
variable {L c w : ℝ} {K₀ : Tape j → Pair → ℂ}

open ProbabilityTheory

open Topology
variable {hσ : 0 < σ} {hu : σ ≤ 1} 

local instance commonShiftConstantTorusProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {μ : Measure Ξ} [IsProbabilityMeasure μ] {F H : Ξ → Pair → ℂ}
local notation "ν₄" => (Measure.prod ρ ρ)


open LinearFlow LinearFlow.Meter

theorem zero_symbol (G : KineticMatrix) : matrixSymbol G 0 = 1 := by
  simp [matrixSymbol,matrixForm,periodicFrequency,gridPoint]

theorem measure_zero (p : Reference y) (hx : ‖kinetic x‖ ≤ 1/8)
    (ha : y.a.ω = matrixSymbol (G x)) :
    p.measureAt p.G 0 = Alarm.Kernel.constant p.changed.field := by
  funext w
  have he := p.measured_diagonal hx ha 0 w
  change _ = TwoLoop.Physical.obs 0 (p.changed.field w)
  rw [he,Reference.measureAt,Reference.measureAt,Reference.coefficient,Reference.coefficient,
    zero_symbol,zero_symbol]

theorem constant_meas (y : Contact (Space Ω) β) :
    Measurable (Alarm.Kernel.constant y.field) :=
  Complex.continuous_re.measurable.comp
    ((innerSL ℂ (torusOperatorMode 1 (0:Grid 4))).measurable.comp
      (y.field_meas (torusOperatorMode 1 (0:Grid 4))))

theorem measure_lp (P : ProbabilityMeasure Ω) (p : Reference y) (hx : ‖kinetic x‖ ≤ 1/8)
    (ha : y.a.ω = matrixSymbol (G x)) : MemLp (p.measureAt p.G 0) 2 (supply P) := by
  let a := Reference.coefficient y.S p.G 0
  have hm : Measurable (p.measureAt p.G 0) := (measure_zero p hx ha).symm ▸ constant_meas p.changed
  refine MemLp.of_bound hm.aestronglyMeasurable (a^2*(y.S/(β/2))+|a|) (.of_forall fun w => ?_)
  let e := torusOperatorMode 1 (0:Grid 4)
  have he : |Meter.entry e (p.R w)| ≤ y.S/(β/2) := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    refine (mul_le_mul_of_nonneg_left (((p.R w).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (p.bound w) (norm_nonneg _))) (norm_nonneg _)).trans_eq ?_
    unfold e
    rw [(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one,one_mul]
  change ‖a^2 * Meter.entry e (p.R w)-a‖ ≤ _
  rw [Real.norm_eq_abs]
  refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

end Comparison
end Critical.Shield.Reset
