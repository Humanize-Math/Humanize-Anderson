import Critical.AnnulusFreeCollect

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFreeInactiveTapeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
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

local instance annulusFreeInactiveTapeSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFreeInactiveTapeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


open Metric

open Even FreeSum

local notation "ℓ₀" => M*Real.log N




theorem idle_twin (hj : j < endIndex) (X : TangentV) (t : UnitTorus) (i : C₁)
    (hx : forward (r₀) w.2.1.2.1 X = 0)
    {r : ℝ} (hr : 0 ≤ r) : d.SavedPair hj X t i r := by
  have ht : Capped ν₀ 256 (fun z => (h₀).tangentJet (level s N θ j) z
      (forward (r₀) w.2.1.2.1 X)) 0 := by
    simpa only [hx,map_zero] using (Bound.zero (μ:=ν₀) (p:=256) (H:=Op)).capped
  have h : Capped ν₀ 256 (d.current hj.le hj.le X) 0 := by
    simpa only [hx,norm_zero,mul_zero,add_zero] using d.current_256 hj.le hj.le X ht
      (d.idle_charge hx hj.le _ (s.scheduled d.fit d.small hj.le).bound)
  obtain ⟨Y,hY,he⟩ := h
  have he₀ := hY.upper
  rw [ENNReal.ofReal_zero,nonpos_iff_eq_zero] at he₀
  have hZ := (eLpNorm_eq_zero_iff hY.measured (by norm_num : (256:ℝ≥0∞) ≠ 0)).mp (by
    simpa only [Nat.cast_ofNat] using he₀)
  have he' : d.current hj.le hj.le X =ᵐ[ν₀] 0 := by
    filter_upwards [he,hZ] with z h₁ h₂
    exact norm_le_zero_iff.mp (h₁.trans_eq h₂)
  let e := d.localRead_le hj t i
  refine ((Bound.zero (p:=128) (H:=ℝ)).capped.mono hr).major ?_
  filter_upwards [ae_restrict_of_ae ((Twin.first (ν₀) e).quasiMeasurePreserving.ae he'),
    ae_restrict_of_ae ((Twin.second (ν₀) e).quasiMeasurePreserving.ae he')] with z h₁ h₂
  rw [h₁,h₂]
  simp

end Board
end Gauge
end Critical.Shield.Method.Vary
