import Critical.MeterPreimage

/-! Composition of the physical matrix derivative with the resolvent
is bounded in the underlying L² norm. This produces the operator
whose doubly smoothed kernel measures the terminal variation. -/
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


def lift : UnitTorusL2 →ₗ[ℂ] UnitTorusDomain :=
  (a.G z).toLinearMap.codRestrict _ (a.inverse z).inDomain

theorem lift_eq (f : UnitTorusL2) : (lift a z f:UnitTorusL2) = a.G z f := rfl

theorem green_symm (f g : UnitTorusL2) : ⟪a.G z f,g⟫_ℂ = ⟪f,a.G z g⟫_ℂ := by
  have he : ⟪(lift a z f:UnitTorusL2),a.T z (lift a z g)⟫_ℂ =
      ⟪a.T z (lift a z f),(lift a z g:UnitTorusL2)⟫_ℂ := by
    rw [Contact.T,RealAxis.HeatSymbol.screened_apply,RealAxis.HeatSymbol.screened_apply,
      inner_add_left,inner_add_right,a.b.symmetric,a.a.sym_L]
  rw [show a.T z (lift a z g) = g from (a.inverse z).apply_inverse g,
    show a.T z (lift a z f) = f from (a.inverse z).apply_inverse f] at he
  exact he

private theorem graph_bound (v : State) (f : UnitTorusL2) :
    ‖kineticJet v (lift a z f)‖ ≤
      (4*‖kinetic v‖ * (2*(1+(‖a.b.V z‖+‖a.a.L a.s‖)*‖a.G z‖))) * ‖f‖ := by
  let u := lift a z f
  let L := a.a.L a.s
  have hh : ‖torusFreeGenerator 1 u‖ ≤ 2*‖a.b.ref.D u‖ := by
    have hu := norm_sub_norm_le (torusFreeGenerator 1 u) (a.b.ref.D u)
    rw [norm_sub_rev] at hu
    linarith only [hu,a.b.ref.near u]
  have he : a.b.ref.D u = f - (a.b.V z (a.G z f) + L (a.G z f)) := by
    have he : a.T z u = f := (a.inverse z).apply_inverse f
    rw [Contact.T,RealAxis.HeatSymbol.screened_apply,Sample.apply,add_assoc] at he
    exact eq_sub_of_add_eq he
  have hq : ‖a.b.ref.D u‖ ≤ ‖f‖+(‖a.b.V z‖+‖L‖)*(‖a.G z‖*‖f‖) := by
    rw [he]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      (((a.b.V z).le_opNorm _).trans (mul_le_mul_of_nonneg_left ((a.G z).le_opNorm _)
        (norm_nonneg _))) ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          ((a.G z).le_opNorm _) (norm_nonneg _))))
  refine (kineticJet_bound v u).trans ((mul_le_mul_of_nonneg_left
    (hh.trans (mul_le_mul_of_nonneg_left hq (by norm_num))) (by positivity)).trans_eq ?_)
  unfold L
  ring

def insertion (v : State) : UnitTorusOperator :=
  ((kineticJet v).comp (lift a z)).mkContinuous _ (graph_bound a z v)

def sandwich (v : State) (D : UnitTorusOperator) : UnitTorusOperator :=
  ((-(a.base^2)⁻¹ : ℝ):ℂ) • (a.G z * (insertion a z v + D * a.G z))

theorem sandwich_pairing (v : State) (D : UnitTorusOperator) (f : UnitTorusL2) :
    (⟪sandwich a z v D f,f⟫_ℂ).re =
      -(⟪kineticJet v (lift a z f) + D (a.G z f),a.G z f⟫_ℂ).re/a.base^2 := by
  rw [sandwich,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,inner_smul_left,
    Complex.conj_ofReal,green_symm,Complex.re_ofReal_mul]
  change -(a.base^2)⁻¹ * (⟪kineticJet v (lift a z f) + D (a.G z f),a.G z f⟫_ℂ).re = _
  ring

end Shot
end Gauge
end Critical.Shield.Method.Vary
