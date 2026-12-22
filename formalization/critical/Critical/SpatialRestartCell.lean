import Critical.SpatialRestartBudget

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartCellFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


open scoped ENNReal
open Tangent Tangent.Match
open Trajectory (direction)
open Lifts (MatrixData)
variable {a : ℝ} {X : Tangent.Match.Velocity MatrixData} {U : (ℕ → Ω) → UnitTorusOperator}



local notation "Op" => UnitTorusOperator
local notation "Y₂" => UnitTorus × UnitTorus

private theorem cellContinuous (T : Op) :
    Continuous (fun v => (p.cubeEntry h T v).re) :=
  Complex.continuous_re.comp (continuous_const.mul
    (continuous_physicalHeatSmoothedKernel (warm_pos (a₀).positive) T))

private theorem cellIntegrable (T : Op) (E : Set Y₂) :
    IntegrableOn (fun v => (p.cubeEntry h T v).re) E volume := by
  exact ((p.cellContinuous h T).integrable_of_hasCompactSupport
    (μ:=volume) (HasCompactSupport.of_compactSpace _)).integrableOn

/-- The actual cube integral is linear over the reals, including for
complex operators. -/
def cellQuantity (r ℓ : ℝ) (x : UnitTorus) : Op →ₗ[ℝ] ℝ where
  toFun T := p.cubeIntegral h r ℓ T x
  map_add' T U := by
    unfold cubeIntegral
    rw [←mul_add,← integral_add (p.cellIntegrable h T _) (p.cellIntegrable h U _)]
    simp only [cubeEntry,physicalHeatSmoothedKernel,ContinuousLinearMap.add_apply,
      inner_add_right,mul_add,Complex.add_re]
  map_smul' c T := by
    unfold cubeIntegral
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [mul_left_comm c]
    congr 1
    rw [← integral_const_mul c]
    apply setIntegral_congr_fun
    · exact (measurableSet_lt (measurable_fst.dist (measurable_const (a:=x)))
        (measurable_const (a:=r/2))).inter
        (measurableSet_le (measurable_fst.dist measurable_snd) (measurable_const (a:=ℓ*r)))
    intro v _
    simp only [cubeEntry,physicalHeatSmoothedKernel,ContinuousLinearMap.smul_apply,
      ← Complex.coe_smul,inner_smul_right,mul_left_comm _ (c:ℂ),Complex.re_ofReal_mul]

def cellQuantityCLM {r : ℝ} (hr : 0 < r) (hu : (a₀).S ≤ 1) (ℓ : ℝ) (x : UnitTorus) :
    Op →L[ℝ] ℝ :=
  (p.cellQuantity h r ℓ x).mkContinuous (readingCost ℓ * (a₀).S)
    (fun T => p.cube_cost h hu hr ℓ T x)

def rowEffect (z : ℕ → Ω) : Op →L[ℝ] Op where
  toFun T := ((((a₀).base^2)⁻¹ : ℝ):ℂ) • ((a₀).G z * (T * (a₀).G z))
  map_add' T U := by rw [add_mul,mul_add,smul_add]
  map_smul' c T := by rw [RingHom.id_apply,smul_mul_assoc,mul_smul_comm,smul_comm]
  cont := by fun_prop

theorem rowEffect_apply (z : ℕ → Ω) (T : (ℕ → Ω) → Op) :
    p.rowEffect h z (T z) = p.noiseRow h T z := rfl

end Gauge.Shot
end Critical.Shield.Method.Vary
