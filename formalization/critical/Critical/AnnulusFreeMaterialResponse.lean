import Critical.AnnulusFreeMaterialBill
import Critical.AnnulusFreeMotionShift
import Critical.AnnulusChannelTest

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularCycleRateResponseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annularCycleRateResponseSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularCycleRateResponseBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


def Preserved (d : Board s w N θ M) : Prop :=
  ∀ (x : UnitTorus) (π : Coupling W (shiftNoise x)), d.ShiftClosed π

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem marginals {f g : (ℕ → Ω) → ℝ} (hf : Measurable f) (hg : Measurable g)
    (he : ∀ᵐ z ∂π.law, f z.1 = g z.2) : (ν₀).map g = (ν₀).map f := by
  calc
    _ = π.law.map (g ∘ Prod.snd) := by rw [← Measure.map_map hg π.right.measurable,π.right.map_eq]
    _ = π.law.map (f ∘ Prod.fst) := Measure.map_congr (he.mono fun _ hz => hz.symm)
    _ = _ := by rw [← Measure.map_map hf π.left.measurable,π.left.map_eq]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem moved_tiles {n : ℕ} [NeZero n] (t : UnitTorus) (i k : FreeSum.Cell n) :
    tile t (i+k) = tile t k + unitScreeningGridCentre n i := by
  rw [tile,tile,grid_add]
  abel

def paidResponse [NeZero (ord)] (hm : MovingProbes m) (hc : (h₀).FrozenMatch)
    (hs : d.Preserved) (hj : j < endIndex) (X : TangentV) (t : UnitTorus)
    {H₁ : Set (ℕ → Ω)} (hM : MeasurableSet H₁) (hh : ∀ᵐ z ∂ν₀, z ∈ H₁)
    (R : ℝ) {c : ℝ} (hp : 0 ≤ c) : Response (ν₀) (ord) (D₀) where
  D := d.cellScreen hj t H₁ R c
  basis := d.rowBasis hj t
  Y i z := Shot.factor A (r₀) w.2.1.2.1 X * d.rowValue hj X t i z
  primitive i z := Shot.factor A (r₀) w.2.1.2.1 X • d.rowGradient hj X t i z
  constant_int i k := d.screen_test hj t hM R hp k (Y:=fun _ => d.rowBasis hj t i)
    stronglyMeasurable_const (integrable_const _)
  primitive_int i k := d.screen_test hj t hM R hp k
    ((d.primitive_strong hj X t i).const_smul (Shot.factor A (r₀) w.2.1.2.1 X)) (d.projected_mem hj X t i)
  direct_law i k := by
    let x := unitScreeningGridCentre (ord) i
    obtain ⟨π⟩ := isometric_coupling W (shiftNoise x)
    have hx : tile t i = tile t (0:C₁) + x := by simpa only [add_zero] using moved_tiles t i 0
    refine marginals π (beam_link (Y:=fun _ => d.rowBasis hj t 0)
        (d.screen_meas hj t hM R c k) stronglyMeasurable_const)
      (beam_link (Y:=fun _ => d.rowBasis hj t i)
        (d.screen_meas hj t hM R c (i+k)) stronglyMeasurable_const) ?_
    filter_upwards [d.screen_moves π hm hj hh R c (moved_tiles t i k)] with z hz
    rw [hz,d.shifted_basis hj hx]
  pair_law i k := by
    let x := unitScreeningGridCentre (ord) i
    obtain ⟨π⟩ := isometric_coupling W (shiftNoise x)
    have hx : tile t i = tile t (0:C₁) + x := by simpa only [add_zero] using moved_tiles t i 0
    let a := Shot.factor A (r₀) w.2.1.2.1 X
    refine marginals π (beam_link (d.screen_meas hj t hM R c k)
      ((d.primitive_strong hj X t 0).const_smul a))
      (beam_link (d.screen_meas hj t hM R c (i+k))
        ((d.primitive_strong hj X t i).const_smul a)) ?_
    filter_upwards [d.screen_moves π hm hj hh R c (moved_tiles t i k),
      (d.travels π hm hc (hs x π) hj.le X).shift_primitive (hj:=hj) hm hc (hs x π) hx] with z hz hu
    rw [hz,map_smul,hu]


end Board
end Gauge
end Critical.Shield.Method.Vary
