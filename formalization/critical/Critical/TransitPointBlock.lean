import Critical.PivotForward
import Critical.TransitPointMix

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitPointBlockInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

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
variable {a : ℝ} {X : Velocity MatrixData} {U : (ℕ → Ω) → UnitTorusOperator}


/-- The extra contribution to the forward tangent of a noise motion expressed
in backward potential coordinates. The two inverses are physical ones. -/
def noiseRow (U : (ℕ → Ω) → UnitTorusOperator) (z : ℕ → Ω) :=
  ((((a₀).base^2)⁻¹ : ℝ):ℂ) • ((a₀).G z * (U z * (a₀).G z))

def blockRow (a : ℝ) (X : Velocity MatrixData) (U : (ℕ → Ω) → UnitTorusOperator)
    (z : ℕ → Ω) :=
  p.forwardMap h a z X + p.noiseRow h U z

theorem blockRow_eq (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hx : X.1 = 1) :
    let v := direction (reverseVelocity a w.2.1.2.1 X)
    ∀ᵐ z ∂ν, p.blockRow h a X U z = -p.terminal h v (p.shiftedJet h v U) z := by
  intro v
  filter_upwards [p.forwardMap_eq h hw X hx (a := a)] with z hz
  rw [blockRow,hz,noiseRow,terminal,terminal,sandwich,sandwich,shiftedJet,
    add_mul,← add_assoc,mul_add,smul_add,neg_add,Complex.ofReal_neg,neg_smul,neg_neg]
  simp only [v,neg_smul,neg_neg,mul_add,smul_add,neg_add]

/-- Normalization of the dimensionless tangent entry on the actual torus. -/
def blockEntry (a : ℝ) (X : Velocity MatrixData) (U : (ℕ → Ω) → UnitTorusOperator)
    (t : UnitTorus × UnitTorus) (z : ℕ → Ω) :=
  (((a₀).S^3:ℝ):ℂ) * physicalHeatSmoothedKernel (warm_pos (a₀).positive)
    (p.blockRow h a X U z) t

/-- The endpoint block envelope, with the exponent in the manuscript.
The extended nonnegative range prevents an infinite supremum from
silently becoming a zero price. -/
def blockNorm (a : ℝ) (X : Velocity MatrixData) (U : (ℕ → Ω) → UnitTorusOperator) : ℝ≥0∞ :=
  ⨆ t, eLpNorm (p.blockEntry h a X U t) 128 ν

theorem blockEntry_power (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hx : X.1 = 1) (t : UnitTorus × UnitTorus) :
    let v := direction (reverseVelocity a w.2.1.2.1 X)
    ∀ᵐ z ∂ν, ‖p.blockEntry h a X U t z‖^2 =
      power (a₀) (p.terminal h v (p.shiftedJet h v U) z) t := by
  intro v
  filter_upwards [p.blockRow_eq h hw hx (a := a) (U := U)] with z hz
  rw [blockEntry,hz,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (pow_nonneg (a₀).positive.le _),power,physicalHeatSmoothedKernel,
    ContinuousLinearMap.neg_apply,inner_neg_right,norm_neg,physicalHeatSmoothedKernel,mul_pow,← pow_mul]

theorem blockRow_meas (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hx : X.1 = 1) (hm : AEStronglyMeasurable U ν) :
    AEStronglyMeasurable (p.blockRow h a X U) ν :=
  (p.terminal_meas h hw (direction (reverseVelocity a w.2.1.2.1 X)) hm).neg.congr
    ((p.blockRow_eq h hw hx (a := a) (U := U)).mono fun _ hz => hz.symm)

theorem blockEntry_meas (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hx : X.1 = 1) (hm : AEStronglyMeasurable U ν) (t : UnitTorus × UnitTorus) :
    AEStronglyMeasurable (p.blockEntry h a X U t) ν := by
  have hc : Continuous (fun T : UnitTorusOperator => (((a₀).S^3:ℝ):ℂ) *
      physicalHeatSmoothedKernel (warm_pos (a₀).positive) T t) := by
    unfold physicalHeatSmoothedKernel
    fun_prop
  exact hc.comp_aestronglyMeasurable (p.blockRow_meas h hw hx hm)

end Gauge.Shot
end Critical.Shield.Method.Vary
