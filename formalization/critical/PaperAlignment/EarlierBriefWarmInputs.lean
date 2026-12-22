import PaperAlignment.EarlierStripWarmMass
import PaperAlignment.EarlierBriefReport
import PaperAlignment.EarlierFocusedPayments

/-! Deterministic integral maps acting on the actual short heat boundary rows in the insertion recursion. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierBriefWarmInputsUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {δ r E : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/32)


def briefWarmEntry (d : Board s w N θ M) (hi : i ≤ endIndex) (X : TangentV)
    (u : PT) (z : ℕ → Ω) :=
  let τ := s.scheduled d.fit d.small hi
  d.shortRowEntry hδ hi X τ.bound τ.arc u z

include hd in
theorem brief_warm_fund {hi : i ≤ endIndex} {X : TangentV} {z : ℕ → Ω} {x : UnitTorus}
    (g : EarlierDrift) (hr : 0 < r) (hu : r ≤ 1)
    (hw : (d.site hi).S ≤ r^2) :
    let b := d.site hi
    let T := d.current hi hi X z
    let V := Real.exp (2*g.κ)
    let W := stripWarmKernel g.hκ b.S r g.L V A (A^3) (x,x)
    d.focusFund hi X x z r g ≤
      (∫ u, W u * ‖d.briefWarmEntry hδ hi X u z‖ ∂ν₂) +
      Real.exp A * (pulseLoss (r^2) b.S (g.L*A^2) A g.γ*(b.S*‖T‖)) := by
  intro b T V W
  have ha := s.pos
  have hσ : 0 < scaling w A (r₀) X := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hA : 1 ≤ A := by linarith only [s.large]
  have hb : b.S ≤ 1 := hw.trans (pow_le_one₀ hr.le hu)
  have ht : Real.sqrt (b.S/2) ≤ A^3*r := (Real.sqrt_le_iff.mpr
    ⟨hr.le,(half_le_self b.positive.le).trans hw⟩).trans
      (le_mul_of_one_le_left hr.le (one_le_pow₀ hA))
  have h : ∀ u, d.briefWarmEntry hδ hi X u z = Reading.shortReport b.positive hδ T u :=
    d.strip_row hi X z hδ
  simp_rw [h]
  exact add_le_add (strip_warm_paid g.hκ b.positive hb hr
    (by positivity : 0 < A^3) ht hδ hd T hσ (Real.exp_pos _).le (x,x) g.L A) le_rfl

include hd in
theorem brief_warm_correction {hi : i ≤ endIndex} {X : TangentV} {z z' : ℕ → Ω} {x : UnitTorus}
    (g : EarlierDrift) (hr : 0 < r) (hu : r ≤ 1)
    (hw : (d.site hi).S ≤ r^2) (hE : 0 < E) (U : ℝ) :
    let b := d.site hi
    let V := Real.exp (2*g.κ*(U/480/r))/E
    let W := stripWarmKernel g.hκ b.S r g.L V A 1 (x,x)
    d.focusCorrection hi X x z z' r U E g ≤
      ∫ u, W u * ‖d.briefWarmEntry hδ hi X u z - d.briefWarmEntry hδ hi X u z'‖ ∂ν₂ := by
  intro b V W
  let T := d.current hi hi X z - d.current hi hi X z'
  have hσ : 0 < scaling w A (r₀) X := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hb : b.S ≤ 1 := hw.trans (pow_le_one₀ hr.le hu)
  have ht : Real.sqrt (b.S/2) ≤ 1*r := by
    rw [one_mul]
    exact Real.sqrt_le_iff.mpr ⟨hr.le,(half_le_self b.positive.le).trans hw⟩
  have h (u : PT) : d.briefWarmEntry hδ hi X u z - d.briefWarmEntry hδ hi X u z' =
      Reading.shortReport b.positive hδ T u := by
    unfold briefWarmEntry
    rw [d.strip_row,d.strip_row]
    unfold Reading.shortReport physicalHeatSmoothedKernel T
    rw [ContinuousLinearMap.sub_apply,inner_sub_right,mul_sub]
  simp_rw [h]
  refine le_trans (le_of_eq ?_) (strip_warm_paid g.hκ b.positive hb hr zero_lt_one
    ht hδ hd T hσ (by unfold V;positivity : 0 ≤ V) (x,x) g.L A)
  unfold focusCorrection focusRms V T b
  dsimp only
  rw [one_mul]
  ring


#print axioms briefWarmEntry
#print axioms brief_warm_fund
#print axioms brief_warm_correction
end Board
end Gauge
end Critical.Shield.Method.Vary
end