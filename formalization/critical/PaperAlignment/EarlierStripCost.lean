import PaperAlignment.EarlierStripReport

/-! A fixed short input ratio is compatible with every desired exponential error exponent. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierStripCostUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 5600000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)


open Shot
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)

variable {δ : ℝ}
theorem strip_short_report (hδ : 0 < δ) {u : ℝ} (hu : 0 < u) (hv : u ≤ 1) (hs : δ ≤ 1)
    (T : UnitTorusOperator) (x : PT) :
    ‖Reading.shortReport hu hδ T x‖ ≤ shortProbeConstant δ * (u*‖T‖) := by
  let c := exists_physicalHeatVector_norm_le_inverse.choose
  have hC : 0 ≤ c := exists_physicalHeatVector_norm_le_inverse.choose_spec.1
  have hp := mul_pos hδ hu
  have hh' : δ*u ≤ 1 := mul_le_one₀ hs hu.le hv
  have hh := exists_physicalHeatVector_norm_le_inverse.choose_spec.2 hp hh'
  rw [Reading.shortReport,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ u^3),
    physicalHeatSmoothedKernel]
  refine (mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (mul_le_mul
    (hh x.1) ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hh x.2)
      (norm_nonneg _))) (norm_nonneg _) (mul_nonneg hC (by positivity)))) (by positivity : 0 ≤ u^3)).trans_eq ?_
  unfold shortProbeConstant
  field_simp
  ring

def stripOmit (g : TrueRule q) (A : ℝ) (n : ℕ) (δ : ℝ) :=
  Real.exp (-(g.κ/3*A^2))*(stripUnit g A n*(radialCost
    (show 0 < g.κ/4 from div_pos g.hκ (by norm_num)))^2)*shortProbeConstant δ

theorem strip_omit_nn (g : TrueRule q) (hA : 0 ≤ A) (n : ℕ) (δ : ℝ) :
    0 ≤ stripOmit g A n δ := by
  have hh := strip_unit_nn g hA n
  unfold stripOmit shortProbeConstant
  positivity

theorem strip_omit_cost (g : TrueRule q) (n : ℕ) (δ h K : ℝ) :
    ∀ᶠ A in atTop, stripOmit g A n δ * Real.exp ((h+41)*A) ≤ Real.exp (-K*A) := by
  let U := (stripPulse g.hκ*g.L)^2 *
    (radialCost (show 0 < g.κ/4 from div_pos g.hκ (by norm_num)))^2 * shortProbeConstant δ
  let f := n*7+6
  have hκ := g.hκ
  filter_upwards [eventually_ge_atTop U,eventually_ge_atTop (0:ℝ),
    eventually_ge_atTop (3*(1+(f:ℝ)+h+41+K)/g.κ)] with A hc ha ht
  have he : A ≤ Real.exp A := by linarith only [Real.add_one_le_exp A]
  have hw : U*A^f ≤ Real.exp A * Real.exp A^f :=
    mul_le_mul (hc.trans he) (pow_le_pow_left₀ ha he _) (pow_nonneg ha f) (Real.exp_pos _).le
  have hh : stripOmit g A n δ = (U*A^f)*Real.exp (-(g.κ/3*A^2)) := by
    unfold U f stripOmit stripUnit
    ring
  rw [hh]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hκ).mp ht) ha]


end Board
end Gauge
end Critical.Shield.Method.Vary
end