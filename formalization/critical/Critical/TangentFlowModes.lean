import Critical.TangentFlowDiagonal


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowModesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open Shield.Alarm.Mass (green heat connector deriv_green heat_repr multiplier_sum)
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "e" => torusOperatorMode 1

theorem connector_series (a : RealAxis.HeatSymbol) (t : ℝ) (v : H) :
    HasSum (fun l => (coeff a t l * ⟪e l,v⟫_ℂ) • e l) (connector a t v) := by
  apply ((torusOperatorFourierBasis 1).hasSum_repr _).congr_fun
  intro l
  rw [connector,ContinuousLinearMap.smul_apply,← Complex.coe_smul,map_smul,
    lp.coeFn_smul,Pi.smul_apply,heat_repr a (pos t),smul_eq_mul,← mul_assoc,
    ← Complex.ofReal_mul,HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply]
  rfl

theorem right_series (T : Op) (u v : H) :
    HasSum (fun l => coeff a t l * (⟪u,T (e l)⟫_ℂ * ⟪e l,v⟫_ℂ)) ⟪u,T (connector a t v)⟫_ℂ := by
  apply (((connector_series a t v).mapL T).mapL (innerSL ℂ u)).congr_fun
  intro l
  symm
  change ⟪u,T ((coeff a t l * ⟪e l,v⟫_ℂ) • e l)⟫_ℂ = _
  rw [map_smul,inner_smul_right]
  ring

theorem left_series (T : Op) (u v : H) :
    HasSum (fun l => coeff a t l * (⟪v,e l⟫_ℂ * ⟪T (e l),u⟫_ℂ)) ⟪T (connector a t v),u⟫_ℂ := by
  have hh := (right_series (a:=a) (t:=t) T u v).mapL Complex.conjCLE.toContinuousLinearMap
  change HasSum _ (conj ⟪u,T (connector a t v)⟫_ℂ) at hh
  rw [inner_conj_symm] at hh
  apply hh.congr_fun
  intro l
  symm
  change conj (coeff a t l * (⟪u,T (e l)⟫_ℂ * ⟪e l,v⟫_ℂ)) = _
  rw [map_mul,map_mul,coeff,Complex.conj_ofReal,inner_conj_symm,inner_conj_symm,mul_comm
    ⟪T (e l),u⟫_ℂ]


end Critical.Tangent.Cubic
