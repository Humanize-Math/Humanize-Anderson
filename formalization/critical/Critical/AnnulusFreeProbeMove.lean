import Critical.AnnulusEvenCell
import Critical.AnnulusEvenScan
import Critical.AnnulusProjectScan
import Critical.AnnulusFreeMaterial
import Critical.AnnulusFreeTileIntegral

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularCycleCalmFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annularCycleCalmSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularCycleCalmBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem probe_move (hj : j ≤ endIndex) (r ℓ : ℝ)
    {T U : Op} (ht : ∀ f, U (torusTranslationIsometry x f) = torusTranslationIsometry x (T f))
    (y : UnitTorus) :
    (s.scheduled d.fit d.small hj).cubeIntegral (h₀) r ℓ U (y+x) =
    (s.scheduled d.fit d.small hj).cubeIntegral (h₀) r ℓ T y := by
  let p := s.scheduled d.fit d.small hj
  let F (V : Op) := fun u => (p.cubeEntry (h₀) V u).re
  change (r^8)⁻¹ * tiles r ℓ (F U) (y+x) = (r^8)⁻¹ * tiles r ℓ (F T) y
  rw [moved_cell,moved_cell]
  apply congrArg ((r^8)⁻¹ * ·)
  apply integral_congr_ae
  filter_upwards with u
  have he (v : UnitTorus) : v + (y+x) = x + (v+y) := by abel
  simp only [F,Shot.cubeEntry,physicalHeatSmoothedKernel,Prod.fst_add,Prod.snd_add,he,
    ← physicalHeatVector_translate,ht,LinearIsometryEquiv.inner_map_map]

def ShiftClosed : Prop := ∀ᵐ z ∂π.law, z.1 ∈ d.good ↔ z.2 ∈ d.good

variable {d π}

theorem Travels.shift_reading (hm : MovingProbes m) (hc : (h₀).FrozenMatch)
    {hj : j < endIndex} (h : d.Travels π hj.le X) :
    ∀ᵐ z ∂π.law, ∀ y : UnitTorus, d.reading hj X (y+x) z.2 = d.reading hj X y z.1 := by
  have hv := h.current hm hc
  have ha := Room.moved_average π hv
  filter_upwards [hv] with z hz
  intro y
  let U (b : ℕ → Ω) := d.current hj.le hj.le X b - (∫ z, d.current hj.le hj.le X z ∂ν₀)
  exact d.probe_move hj.le (rad j) (M*Real.log N) (T:=U z.1) (U:=U z.2) (fun f => by
    simp only [U,ContinuousLinearMap.sub_apply,map_sub,hz,ha]) y

theorem Travels.shift_scan (hm : MovingProbes m) (hc : (h₀).FrozenMatch)
    (hs : d.ShiftClosed π) {hj : j < endIndex} (h : d.Travels π hj.le X) :
    ∀ᵐ z ∂π.law, ∀ y : UnitTorus, (d.walk X (j+1) j).read (y+x) z.2 =
      (d.walk X (j+1) j).read y z.1 := by
  have hv := d.row_formula (k:=j+1) hj X (Nat.lt_succ_self j)
  filter_upwards [h.shift_reading hm hc,hs,π.left.quasiMeasurePreserving.ae hv,
    π.right.quasiMeasurePreserving.ae hv] with z hz hs' h₁ h₂
  intro y
  rw [h₂,h₁]
  by_cases hu : z.1 ∈ d.good
  · rw [indicator_of_mem hu,indicator_of_mem (hs'.mp hu)]
    rw [hz]
  rw [indicator_of_not_mem (mt hs'.mpr hu),indicator_of_not_mem hu]

end Board
end Gauge
end Critical.Shield.Method.Vary
