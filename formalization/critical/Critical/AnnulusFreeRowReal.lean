import Critical.AnnulusFreeSiteReal
import Critical.AnnulusFreeCurrent
import Critical.AnnulusFreeQuadMeasure

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularWhirlRowRealFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

open FreeSum
local notation "π₀" => coord (endLevel+1)

theorem row_real (hj : j < endIndex) (hr : Regime C N θ) (X : TangentV) :
    ∀ᵐ z ∂(ν₀).restrict ((h₀).safe (level s N θ (j+1))),
      ∀ V : D₀, PreservesReal (d.rowRoot hj.le X z + d.rowTest hj.le z V) := by
  let p := s.scheduled d.fit d.small hj.le
  let a := d.site hj.le
  let i := level s N θ j
  let v := forward (r₀) w.2.1.2.1 X
  have hi : i ≤ s.grid.k := p.bound
  refine ae_mono (Measure.restrict_mono (Shot.later_safe (h₀)
    (d.level_le hj (Nat.le_succ j) hr)) le_rfl) ?_
  filter_upwards [ae_restrict_of_ae ((h₀).joint_real (π₀) hi),
    ae_restrict_mem ((h₀).safe_meas hi),(h₀).tangentJet_eq d.room hi v] with z hz hs ht
  intro V
  have hjoint := hz ((h₀).safe_good hs)
  have hG : PreservesReal (a.G z) := (h₀).real_inverse p.bound p.arc z
  have hU : PreservesReal (d.U hj.le X i z) := by
    intro f
    let x := (d.motion hj.le X).perturb.average volume z
    let c := Shot.factor A (r₀) w.2.1.2.1 X
    change unitTorusL2Conjugation ((c • ((h₀).jointRate (π₀) i z x)) f) =
      (c • ((h₀).jointRate (π₀) i z x)) (unitTorusL2Conjugation f)
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,map_smul,hjoint x]
  have hD : PreservesReal (d.force hj.le hj.le X z) := by
    change PreservesReal ((h₀).tangentJet i z v - d.U hj.le X i z)
    rw [ht]
    intro f
    simp only [ContinuousLinearMap.sub_apply,map_sub,hU _,(h₀).jet_real v s.surface i z f]
  have hcur : PreservesReal (d.current hj.le hj.le X z) := by
    rw [d.current_eq]
    exact Shot.sandwich_real _ _ _ hG hD
  have hroot : PreservesReal (d.rowRoot hj.le X z) := by
    intro f
    simp only [rowRoot,ContinuousLinearMap.sub_apply,map_sub,hcur _,diagonal_real _ _]
  apply hroot.add
  intro f
  change unitTorusL2Conjugation ((((a.base^2)⁻¹:ℝ):ℂ) • (a.G z ((h₀).jointRate (π₀) i z V (a.G z f)))) =
    (((a.base^2)⁻¹:ℝ):ℂ) • (a.G z ((h₀).jointRate (π₀) i z V (a.G z (unitTorusL2Conjugation f))))
  rw [unitTorusL2Conjugation_smul,Complex.conj_ofReal,hG,hjoint V,hG]

end Board
end Gauge
end Critical.Shield.Method.Vary
