import PaperAlignment.PowerLensSlideBeamBall
import PaperAlignment.PowerRealResmooth

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slideBeamLocalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slideBeamLocalSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slideBeamLocalBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


open Metric
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)

set_option Elab.async false
open Shot Even
variable {dP : ℝ}

variable {σ p : ℝ} (hσ : 0 < σ)

/-- Unit-cell estimates for the actual increment of the accumulated direction.
The same input and output order is used before and after averaging over offsets. -/
def BeamEstimate (d : Board s w N θ M) (hj : j < endIndex) (X : TangentV) (p L : ℝ) :=
  ∀ ⦃r : ℝ⦄ (S : Seed.Cover r) (i : Fin S.n), r ≤ rad j →
  let V := realPowerConstant (p-4) M * (1+Real.log N)^10 * (L/(w.2.1.2.1*N^θ))
  (∀ t, MemLp (fun z => Room.crudeCell S i (d.stepDirection hj X z t)) (ENNReal.ofReal p) ν₀ ∧
    eLpNorm (fun z => Room.crudeCell S i (d.stepDirection hj X z t)) (ENNReal.ofReal p) ν₀ ≤ ENNReal.ofReal V) ∧
    MemLp (fun z => Room.crudeCell S i (∫ t, d.stepDirection hj X z t)) (ENNReal.ofReal p) ν₀ ∧
    eLpNorm (fun z => Room.crudeCell S i (∫ t, d.stepDirection hj X z t)) (ENNReal.ofReal p) ν₀ ≤
      ENNReal.ofReal V

theorem beam_plain
    (hj : j < endIndex) (hp : 4 ≤ p)
    (hD : 0 ≤ L) (hsig : ∀ x : PT, eLpNorm (d.sourceEntry hj X x) (ENNReal.ofReal p) ν₀ ≤ ENNReal.ofReal L)
    (hl : 1 ≤ Real.log N) (hc : Clearance N θ (c₁) (ord) (L₁))
    (hg : 0 < w.2.1.2.1) (hd : d.Calibrated hj.le) :
    d.BeamEstimate hj X p L := by
  have he : RealOrder.order (p-4) = ENNReal.ofReal p := by
    rw [RealOrder.order,RealOrder.order_eq,abs_of_nonneg (sub_nonneg.mpr hp),sub_add_cancel]
  have ht := (d.site hj.le).positive
  have hu : ∀ x : PT, eLpNorm (d.sourceEntry hj X x) (RealOrder.order (p-4)) ν₀ ≤ ENNReal.ofReal L := by
    intro x
    rw [he]
    exact hsig x
  intro r S i hr V
  have hb := d.beam_integral hj hD hu hl hc hg (d.rowDen_estimate hj hd) (S.center i)
  have ha := cell_real_bound_of_beam S i hr hb.2
  rw [←he]
  refine ⟨?_,ha.mem,ha.upper⟩
  intro t
  have ht := cell_real_bound_of_beam S i hr (hb.1 t)
  exact ⟨ht.mem,ht.upper⟩

theorem beam_estimate (hσ' : σ < 1/16)
    (hj : j < endIndex) (hp : 4 ≤ p)
    (hD : 0 ≤ L) (hsig : ∀ x : PT, eLpNorm (d.shortEntry hσ hj X x) (ENNReal.ofReal p) ν₀ ≤ ENNReal.ofReal L)
    (hl : 1 ≤ Real.log N) (hc : Clearance N θ (c₁) (ord) (L₁))
    (hg : 0 < w.2.1.2.1) (hd : d.Calibrated hj.le) :
    d.BeamEstimate hj X p L := by
  have ht := (d.site hj.le).positive
  refine d.beam_plain hj hp hD ?_ hl hc hg hd
  intro x
  exact Even.real_resmooth (d.current_global_meas hj.le hj.le X) (mul_pos hσ ht)
    (by positivity : 0 < (d.site hj.le).S/16) (sub_pos.mp (Probe.range_gap ht hσ')) hD hp
    (((d.site hj.le).S^3:ℝ):ℂ) hsig x

section
variable [HeatRatio]

def beamInput (d : Board s w N θ M) (hj : j ≤ endIndex) (hk : k ≤ endIndex)
    (X : TangentV) (x : PT) (z : ℕ → Ω) :=
  let a := d.site hj
  a.inversePoint (((a.base^2:ℝ):ℂ) • d.current hj hk X z) x

theorem beam_input_eq (hj : j ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV) (x : PT) (z : ℕ → Ω) :
    let a := d.site hj
    d.beamInput hj hk X x z = a.inversePoint
      (-(a.G z * (Shot.insertion a z (forward (r₀) w.2.1.2.1 X).2.1 + d.force hj hk X z * a.G z))) x := by
  intro a
  unfold beamInput
  dsimp only
  rw [d.current_eq hj hk X z]
  rw [Shot.sandwich,smul_smul,←Complex.ofReal_mul,mul_neg,
    mul_inv_cancel₀ (sq_pos_of_pos (d.site hj).base_pos).ne',Complex.ofReal_neg,Complex.ofReal_one,
    neg_smul,one_smul]

theorem beam_inverse
    (hj : j < endIndex) (hp : 4 ≤ p)
    (hD : 0 ≤ L) (hsig : ∀ x : PT, eLpNorm (d.beamInput hj.le hj.le X x) (ENNReal.ofReal p) ν₀ ≤ ENNReal.ofReal L)
    (hl : 1 ≤ Real.log N) (hc : Clearance N θ (c₁) (ord) (L₁))
    (hg : 0 < w.2.1.2.1) (hd : d.Calibrated hj.le) :
    d.BeamEstimate hj X p (4*L) := by
  refine d.beam_plain (L:=4*L) hj hp (by positivity) ?_ hl hc hg hd
  let e := s.scheduled d.fit d.small hj.le
  exact (d.site hj.le).report_of_inversePoint ((h₀).observation_time e.bound e.arc)
    (h₀).cube rfl (d.current_global_meas hj.le hj.le X) hD hp hsig

end

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem beam_ready (ht : 0 < θ) (M : ℝ) :
    ∀ᶠ N in atTop, ∀ {A : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M)
    {j : ℕ} (hj : j < Tangent.Radii.count N A θ),
    1 ≤ Real.log N ∧ Clearance N θ (256*(1+|M|)) (Tangent.Radii.order N A θ j) (annulus N θ) := by
  have hc : 0 < (256*(1+|M|)) := by positivity
  filter_upwards [annular_powers ht hc,FreeSum.eventual_clearance ht hc] with N ha he
  intro A w s d j hj
  exact ⟨by linarith only [ha.1],he ha.2.2.2.2.1 (d.slice_order hj)⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end
