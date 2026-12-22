import Critical.AnnulusFreeTapeMove

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularCycleSpinFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annularCycleSpinSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularCycleSpinBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


variable {d π}

theorem Travels.shift_primitive (hm : MovingProbes m) (hc : (h₀).FrozenMatch)
    (hs : d.ShiftClosed π) {hj : j < endIndex} (h : d.Travels π hj.le X)
    {t u : UnitTorus} {i k : C₁} (hx : tile u k = tile t i + x) :
    ∀ᵐ z ∂π.law, shiftBundle (endLevel+1) x (d.rowGradient hj X t i z.1) =
      d.rowGradient hj X u k z.2 := by
  let S := (d.pairs (k:=j+1) hj).stencil (endLevel)
  let a := (d.motion (k:=j+1) hj X).measures
  let V := a.realize W S
  let p := d.rowTag hj i
  let q := d.rowTag hj k
  have hf : Measurable (a.F W S p t) :=
    (a.measured_F W S p).comp (measurable_const.prodMk measurable_id)
  have hg : Measurable (a.F W S q u) :=
    (a.measured_F W S q).comp (measurable_const.prodMk measurable_id)
  have he : ∀ᵐ z ∂π.law, a.F W S p t (Raw.localField W ((h₀).channels (endLevel))
      (S.region p t) z.1) = a.F W S q u (Raw.localField W ((h₀).channels (endLevel))
      (S.region q u) z.2) := by
    filter_upwards [h.shift_values (hj:=hj) hm hc hs hx,
      π.left.quasiMeasurePreserving.ae (V.local_test p t),
      π.right.quasiMeasurePreserving.ae (V.local_test q u)] with z hz h₁ h₂
    exact h₁.symm.trans (hz.trans h₂)
  filter_upwards [π.primitive_shift (d.aligned_tube hj hx) hf hg
      (a.price W S p t).1 (a.price W S q u).1 he,π.left.quasiMeasurePreserving.ae (V.identity p t),
    π.right.quasiMeasurePreserving.ae (V.identity q u)] with z hz h₁ h₂
  exact (congrArg (shiftBundle (endLevel+1) x) h₁).trans (hz.trans h₂.symm)

theorem Travels.shift_twist (hm : MovingProbes m) (hc : (h₀).FrozenMatch)
    (hs : d.ShiftClosed π) {hj : j < endIndex} (h : d.Travels π hj.le X)
    (t : UnitTorus) :
    ∀ᵐ z ∂π.law, shiftBundle (endLevel+1) x (d.twist hj X z.1 t) =
      d.twist hj X z.2 (t+x) := by
  letI := d.slice_pos hj
  have hi (i : C₁) : tile (t+x) i = tile t i + x := by unfold tile; abel
  filter_upwards [ae_all_iff.mpr (fun i => h.shift_values (hj:=hj) hm hc hs (hi i)),
    ae_all_iff.mpr (fun i => h.shift_primitive (hj:=hj) hm hc hs (hi i)),
    ae_all_iff.mpr (fun i => d.shifted_noise π hj (hi i))] with z hz h₁ h₂
  have hu (i : C₁) := d.shifted_basis hj (hi i)
  simp only [twist,whirl,map_smul,map_sum,map_sub,hz,h₁,h₂,hu]

end Board
end Gauge
end Critical.Shield.Method.Vary
