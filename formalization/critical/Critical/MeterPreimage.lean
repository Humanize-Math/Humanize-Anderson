import Critical.MeterFactor
import FixedMass.PhysicalHeatCumulantMass

/-! The inverse measured at the identity matrix can be tested using
the inverse for the actual matrix, with a preimage of bounded norm. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

namespace Shot
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ) (z : Z)


def input :=
  e₀ + (boost a.a a.positive - boost Screen.iso a.positive) (a.fixedG z e₀)

theorem input_bound (ha : Screen.Near a.a δ) (hd : δ ≤ 1) : ‖input a z‖ ≤ 1+8/δ := by
  have he : ‖e₀‖ = 1 := (torusOperatorMode_orthonormal 1).norm_eq_one _
  have hx : ‖boost a.a a.positive - boost Screen.iso a.positive‖ ≤ 2/a.S + 2/a.S :=
    (norm_sub_le _ _).trans (add_le_add (boost_norm _ _) (boost_norm _ _))
  have hg : ‖a.fixedG z e₀‖ ≤ a.S/(δ/2) := by
    refine ((a.fixedG z).le_opNorm _).trans ?_
    rw [he,mul_one]
    exact (a.fixed_spec ha hd z).2
  refine (norm_add_le _ _).trans (add_le_add he.le
    ((ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul hx hg (norm_nonneg _) (add_nonneg
        (div_nonneg (by norm_num) a.positive.le) (div_nonneg (by norm_num) a.positive.le))).trans_eq ?_)))
  have hs := a.positive
  have hp := a.pos
  field_simp
  ring

theorem input_eq (ha : Screen.Near a.a δ) (hd : δ ≤ 1) :
    a.G z (torusFourierHeat _ (warm_pos a.positive).le (input a z)) = a.fixedG z e₀ := by
  let f : UnitTorusDomain := ⟨a.fixedG z e₀,(a.fixed_spec ha hd z).1.inDomain _⟩
  have h₀ : a.fixedOp z f = e₀ := (a.fixed_spec ha hd z).1.apply_inverse _
  have h₁ : (f:UnitTorusL2) = a.fixedG z e₀ := rfl
  suffices hh : torusFourierHeat _ (warm_pos a.positive).le (input a z) = a.T z f by
    rw [hh,(a.inverse z).inverse_apply]
  rw [input,map_add,torusFourierHeat_apply_unit_zeroMode (warm_pos a.positive),
    ContinuousLinearMap.sub_apply,map_sub,heat_boost,heat_boost,a.corr_eq,a.corr_eq,← h₁,← h₀,
    Contact.fixedOp,Contact.T,RealAxis.HeatSymbol.screened_apply,RealAxis.HeatSymbol.screened_apply]
  abel

end Shot
end Gauge
end Critical.Shield.Method.Vary
