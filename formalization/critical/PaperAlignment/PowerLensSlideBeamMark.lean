import PaperAlignment.PowerLensSlideBeamLocal
import PaperAlignment.PowerSigmaCumulant

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slideBeamMarkFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3900000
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

local instance slideBeamMarkSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slideBeamMarkBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


open Metric
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)

set_option Elab.async false
open Shot Even
variable {dP : ℝ}

open Room FlatBoard Shot.MotionData
open private slot_move from PaperAlignment.PowerSigmaCumulant
variable [HeatRatio]
variable {ι : Type} [Fintype ι]

attribute [local instance] Room.dual

def bareBeam (hj : j ≤ endIndex) (X : TangentV) (p : PT) (z : ℕ → Ω) :=
  let a := d.site hj
  let e := s.scheduled d.fit d.small hj
  a.inversePoint (((a.base^2:ℝ):ℂ) • e.forwardMap (h₀) (r₀) z X) p

theorem beam_move (hj : j ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV) (p : PT) (z : ℕ → Ω) :
    let a := d.site hj
    let V := (d.motion hk X).response (level s N θ j)
    let c := Shot.factor A (r₀) w.2.1.2.1 X
    d.beamInput hj hk X p z = d.bareBeam hj X p z - (c:ℂ)*markedJumpRatio a z (V z) p := by
  intro a V c
  let e := s.scheduled d.fit d.small hj
  let F := e.forwardMap (h₀) (r₀) z X
  have he : (((a.base^2:ℝ):ℂ) • d.current hj hk X z) =
      (((a.base^2:ℝ):ℂ) • F) + (c:ℂ) • (a.G z * (V z * a.G z)) := by
    change (((a.base^2:ℝ):ℂ) • (F + (((a.base^2)⁻¹:ℝ):ℂ) • (a.G z * ((c • V z) * a.G z)))) = _
    rw [smul_add,smul_smul,←Complex.ofReal_mul,mul_inv_cancel₀ (sq_pos_of_pos a.base_pos).ne',
      Complex.ofReal_one,one_smul,smul_mul_assoc,mul_smul_comm]
    exact congrArg ((((a.base^2:ℝ):ℂ) • F) + ·) (IsScalarTower.algebraMap_smul ℂ c _).symm
  change a.inversePoint (((a.base^2:ℝ):ℂ) • d.current hj hk X z) p =
    a.inversePoint (((a.base^2:ℝ):ℂ) • F) p - (c:ℂ)*markedJumpRatio a z (V z) p
  rw [he,Contact.inversePoint,Contact.inversePoint,marked_jump_eqRatio]
  simp only [ContinuousLinearMap.add_apply,inner_add_right,ContinuousLinearMap.smul_apply,inner_smul_right,
    ContinuousLinearMap.mul_apply]
  rw [←Shot.green_symm]
  ring

theorem beam_link (hj : j ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV)
    (hb : d.RowBudget) (J : ι → PT) (T : ι → (ℕ → Ω) → ℂ)
    (hT : ∀ i, Integrable (T i) ν₀) (c : ℂ) :
    let a := d.site hj
    let U := (d.motion hk X).response (level s N θ j)
    let F i := ratioSlot a (J i) (T i)
    let V i := ratioSlot a (J i) (fun z => T i z - c*markedJumpRatio a z (U z) (J i))
    (∀ i, Integrable (V i).tangent ν₀ ∧ Cubic.avg ν₀ (F i).tangent = Cubic.avg ν₀ (V i).tangent) ∧
    Cubic.markedCumulant ν₀ F = Cubic.markedCumulant ν₀ V := by
  intro a U F V
  let p := s.scheduled d.fit d.small hj
  have he : level s N θ j ≤ endLevel := s.grid.first_le ((d.radius_upper hj).trans (by
    rw [show -A/100 = -Critical.Budget.a*A by unfold Critical.Budget.a; ring]
    exact (s.endShot d.fit d.small).arc.2))
  obtain ⟨e⟩ := (d.motion hk X).swirls (d.fit.positive.le.trans d.fit.low)
  have hr : p.Transport (h₀) U := ((e.earlier he).transports p hb).1
  obtain ⟨u,hu⟩ := hr
  let S := Compensated (P:=P) U a.G c
  have he : Cubic.PreservesSlots ν₀ S :=
    ⟨fun h => h.value,fun h => h.1,fun h => h.correct hu,fun h k => h.merge k⟩
  have ha : ∀ i, S (F i) (V i) := fun i => slot_move a (J i) (T i) (hT i) U c
  exact ⟨fun i => ⟨(he.correct (ha i)).1.2,(he.correct (ha i)).2⟩,he.marked ha⟩

theorem beam_cumulants (hj : j < endIndex) (X : TangentV)
    (hb : d.RowBudget) (J : ι → PT) (hT : ∀ i, Integrable (d.beamInput hj.le hj.le X (J i)) ν₀) :
    let a := d.site hj.le
    let F i := ratioSlot a (J i) (d.beamInput hj.le hj.le X (J i))
    let V i := ratioSlot a (J i) (d.beamInput hj.le hj X (J i))
    (∀ i, Cubic.avg ν₀ (F i).tangent = Cubic.avg ν₀ (V i).tangent) ∧
    Cubic.markedCumulant ν₀ F = Cubic.markedCumulant ν₀ V := by
  intro a F V
  let c := ((Shot.factor A (r₀) w.2.1.2.1 X):ℂ)
  have h₁ := d.beam_link hj.le hj.le X hb J _ hT (-c)
  let R i := ratioSlot a (J i) (fun z => d.beamInput hj.le hj.le X (J i) z -
      (-c)*markedJumpRatio a z ((d.motion hj.le X).response (level s N θ j) z) (J i))
  let G i := ratioSlot a (J i) (d.bareBeam hj.le X (J i))
  change (∀ i, Integrable (R i).tangent ν₀ ∧ Cubic.avg ν₀ (F i).tangent =
    Cubic.avg ν₀ (R i).tangent) ∧ Cubic.markedCumulant ν₀ F = Cubic.markedCumulant ν₀ R at h₁
  have hr (i : ι) : (fun z => d.beamInput hj.le hj.le X (J i) z -
      (-c)*markedJumpRatio a z ((d.motion hj.le X).response (level s N θ j) z) (J i)) =
      d.bareBeam hj.le X (J i) := by
    funext z
    rw [d.beam_move]
    dsimp only [c,a]
    ring
  have hRG : R = G := funext fun i => congrArg (ratioSlot a (J i)) (hr i)
  rw [hRG] at h₁
  have h₂ := d.beam_link hj.le hj X hb J (fun i => d.bareBeam hj.le X (J i)) (fun i => (h₁.1 i).1) c
  let Z i := ratioSlot a (J i) (fun z => d.bareBeam hj.le X (J i) z -
      c*markedJumpRatio a z ((d.motion hj X).response (level s N θ j) z) (J i))
  change (∀ i, Integrable (Z i).tangent ν₀ ∧ Cubic.avg ν₀ (G i).tangent =
    Cubic.avg ν₀ (Z i).tangent) ∧ Cubic.markedCumulant ν₀ G = Cubic.markedCumulant ν₀ Z at h₂
  have hs (i : ι) : (fun z => d.bareBeam hj.le X (J i) z -
      c*markedJumpRatio a z ((d.motion hj X).response (level s N θ j) z) (J i)) =
      d.beamInput hj.le hj X (J i) := funext fun z => (d.beam_move hj.le hj X (J i) z).symm
  have hZV : Z = V := funext fun i => congrArg (ratioSlot a (J i)) (hs i)
  rw [hZV] at h₂
  exact ⟨fun i => (h₁.1 i).2.trans (h₂.1 i).2,h₁.2.trans h₂.2⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end
