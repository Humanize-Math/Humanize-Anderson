import Critical.AnnulusFreeRowIdentity
import Critical.AnnulusConstantIntegral
import Critical.PivotPhysicalRows

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularWhirlUniformFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000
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



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)




open Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance annularWhirlUniformSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularWhirlUniformBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical



omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem _root_.Critical.Shield.Method.Vary.Gauge.Room.same_uniform (h : s.Room w)
    (n l : ℕ) (hl : l ≤ s.grid.k) (z : ℕ → Ω) :
    h.uniformRate n l z = h.uniformRate l l z := by
  have hi (k : ℕ) : coord (n+1) k (Shot.constantDirection n) =
      coord (l+1) k (Shot.constantDirection l) := by
    cases k with
    | zero => rw [Room.constant_zero, Room.constant_zero]
    | succ k => rw [Room.constant_silent, Room.constant_silent]
  have he : h.combined (coord (n+1)) l (Shot.constantDirection n) =
      h.combined (coord (l+1)) l (Shot.constantDirection l) := by
    funext i
    simp only [Room.combined,ContinuousLinearMap.pi_apply,ContinuousLinearMap.comp_apply,hi]
  simp only [Room.uniformRate,Room.jointRate,dif_pos hl,Inputs.rate,
    ContinuousLinearMap.comp_apply,he]
  rfl

open LinearFlow LinearFlow.Meter TwoLoop.Physical

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem negative_mode (hj : j ≤ endIndex) (z : ℕ → Ω) (T : UnitTorusOperator) :
    -(s.scheduled d.fit d.small hj).modeFunctional h₀ 0 z T =
      obs 0 (rowArm (d.site hj) z T) := by
  let p := s.scheduled d.fit d.small hj
  let a := d.site hj
  let k := refSum (radiusTime (Real.log (rad j))) (kinetic w.2.1) (0:Grid 4)
  have he : k^2 = (a.base^2)⁻¹ := by
    have hu := (p.price_eq_factor h₀ 0).trans (p.factorAt_zero h₀)
    change k^2 * a.base^2 = 1 at hu
    exact eq_inv_of_mul_eq_one_left hu
  rw [Shot.mode_superpose]
  change -(k^2 * (⟪e₀,(-(a.G z*T*a.G z)) e₀⟫_ℂ).re) =
    (⟪e₀,(((a.base^2)⁻¹:ℝ):ℂ) • (a.G z*(T*a.G z)) e₀⟫_ℂ).re
  rw [he,mul_assoc,ContinuousLinearMap.neg_apply,inner_neg_right,Complex.neg_re,mul_neg,
    neg_neg,inner_smul_right,Complex.re_ofReal_mul]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem uniform_action (hj : j ≤ endIndex) (z : ℕ → Ω) :
    d.rowFunctional hj z (Shot.constantDirection (endLevel)) =
      (s.scheduled d.fit d.small hj).tested (h₀) ((h₀).uniformRate
        (level s N θ j) (level s N θ j)) z := by
  let p := s.scheduled d.fit d.small hj
  let U := (h₀).uniformRate (level s N θ j) (level s N θ j)
  have hx : d.freeRowRate (level s N θ j) z (Shot.constantDirection (endLevel)) = U z :=
    (h₀).same_uniform (endLevel) _ p.bound z
  rw [rowFunctional,ContinuousLinearMap.neg_apply,ContinuousLinearMap.comp_apply,hx,
    d.negative_mode hj]
  change (⟪e₀,p.noiseRow (h₀) U z e₀⟫_ℂ).re = _
  rw [← inner_conj_symm,Complex.conj_re]
  exact p.noise_entry (h₀) U z

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem uniform_integral (hj : j < endIndex) (hd : d.Calibrated hj.le) :
    Integrable (fun z => d.rowFunctional hj.le z (Shot.constantDirection (endLevel))) ν₀ ∧
    d.rowDen hj = ∫ z, d.rowFunctional hj.le z (Shot.constantDirection (endLevel)) ∂ν₀ := by
  simp_rw [d.uniform_action hj.le]
  let p := s.scheduled d.fit d.small hj.le
  have hu : (d.site hj.le).S ≤ 1 :=
    (p.scan_time h₀).le.trans p.shot_unit
  exact ⟨p.uniform_integrable (h₀) hu,hd.1.trans (p.calibration_eq (h₀))⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
