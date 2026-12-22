import PaperAlignment.AnchorMotion
import PaperAlignment.PowerCrudeFreeCovariant

/-! Identification of twice the genuine covariance, including centering of
both variables. The short Green factor cancels at the constant mode. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance anchCovFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000
set_option synthInstance.maxHeartbeats 120000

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

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}



open scoped ENNReal
open Tangent.Anchored Shot
local notation "Op" => UnitTorusOperator
variable {k : ℕ}
set_option Elab.async false

open TwoLoop.Physical

theorem anchor_zero_wave (hj : j ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV) (z : ℕ → Ω) :
    Anchored.wave (d.site hj) (d.invVariation hj hk X) 0 z = obs 0 (d.current hj hk X z) := by
  let a := d.site hj
  have he : matrixSymbol (h₀).data.G 0 = 1 := by
    simp [matrixSymbol,matrixForm,periodicFrequency,gridPoint]
  have h₀' : shortAt a 0 = a.base := by
    unfold shortAt
    change cutoffGreenSymbol a.S (matrixSymbol (h₀).data.G 0) = _
    rw [he]
    rfl
  change Anchored.wave a _ _ _ = _
  rw [wave_eq,h₀']
  change a.base⁻¹ ^ 2 *
    (⟪e₀,(((a.base^2:ℝ):ℂ) • d.current hj hk X z) e₀⟫_ℂ).re = _
  rw [ContinuousLinearMap.smul_apply,inner_smul_right,Complex.re_ofReal_mul,← mul_assoc,
    inv_pow,inv_mul_cancel₀ (sq_pos_of_pos a.base_pos).ne',one_mul]
  rfl

theorem anchor_covariance (hj : j ≤ endIndex) (X : TangentV) :
    d.anchorCov hj hj X = d.sourceCovariance hj X := by
  let a := d.site hj
  let p := s.scheduled d.fit d.small hj
  let V := Tangent.Match.constantMode a
  let Y z := obs 0 (d.current hj hj X z)
  let m₀ := ∫ z, V z ∂ν₀
  let m₁ := ∫ z, Y z ∂ν₀
  obtain ⟨hm,C,hC⟩ := Tangent.Match.constant_bound a
    (div_nonneg q.setup.bound s.startTime_pos.le) (fun z => (h₀).bounded p.bound (restore W z))
  have hi : Integrable V ν₀ := (integrable_const C).mono' hm.aestronglyMeasurable (.of_forall hC)
  have hc : Integrable (fun z => V z - m₀) ν₀ := hi.sub (integrable_const m₀)
  have hz : (∫ z, (V z - m₀) ∂ν₀) = 0 := by
    rw [integral_sub hi (integrable_const _),integral_const]
    simp [m₀]
  unfold anchorCov Anchored.covariance Anchored.fourierMean
  simp only [d.anchor_zero_wave]
  change 2*(∫ z, (V z - m₀) * (Y z - m₁) ∂ν₀) =
    2*(∫ z, Y z * (V z - m₀) ∂ν₀)
  apply congrArg ((2:ℝ)*·)
  apply mean_of_centered_change
  · have eq : (fun z => (V z - m₀) * (Y z - m₁)) - (fun z => Y z * (V z - m₀)) =
        fun z => -m₁ * (V z - m₀) := by funext z; rw [Pi.sub_apply]; ring
    rw [eq]
    exact hc.const_mul _
  · simp only [Pi.sub_apply,show ∀ x y : ℝ, x * (y - m₁) - y * x = -m₁ * x by intros;ring]
    rw [integral_const_mul,hz,mul_zero]

end Board
end Gauge
end Critical.Shield.Method.Vary
end
