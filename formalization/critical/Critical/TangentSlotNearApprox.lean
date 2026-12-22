import Critical.TangentSlotNearChange
import Critical.TangentSlotNearEvent
import Critical.TangentSlotNearChoice
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearApproxFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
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


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance slotNearApproxSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotNearApproxBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)




open Shot

def liveError (A c H D γ T ε s r : ℝ) :=
  crossFee A c D γ s*H + (T/r)^2*Real.exp (-(ε*A^2))*(4*Real.exp (c*A)*H)

theorem live_approx (hd : DecisionJets W φ m B) (hs : d.DecisionSignals)
    (hi : i ≤ endIndex) (hk : k ≤ endIndex)
    (hv : d.Scalable X H c)
    (hr : ReadySwitch s) (hβ : 1/β ≤ Real.exp A)
    (hil : indices i ≤ l)
    (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l) (p : Ends)
    (hxy : dist p.1 p.2 ≤ A^3*Real.exp t/2) (hu : Real.exp t ≤ 1)
    {D T γ ε L κ : ℝ} (hD : 0 ≤ D) (hg : 0 < γ) (hL : 0 ≤ L) (hκ : 0 < κ)
    (hp : ∀ z x, InBall ((h₀).contact hl ht) z x A T ε)
    (hf : ∀ x z, LocalLeg (warm_pos (d.site hi).positive)
      (cooled ((h₀).contact hl ht) (d.site hi) x z) x (Real.exp t) κ (L/(d.site hi).S^2))
    (hpatch : ∀ {x z}, Rest (h₀) (indices i) l x (A^2*Real.exp t) z →
      let a := (h₀).contact hl ht
      let b := d.site hi
      ‖returned a b z (markedSource a x) - cooled a b x z‖ ≤
        D*A/b.S^2*Real.exp (-(γ*A^2))) :
    let a := (h₀).contact hl ht
    let b := d.site hi
    let Q := d.calm (indices i) l p.1 t
    Capped ((ν₀).restrict Q) 128 (fun z => d.testedMark X hk hl ht p z -
      d.traceEntry hi hk X (cooled a b p.1) (cooled a b p.2) z)
      (liveError A c H (D+L) γ T ε b.S a.S) := by
  intro a b Q
  let f := fun x z => returned a b z (markedSource a x)
  have hQ : MeasurableSet Q := d.calm_measured _ hl _ _
  have hm : (ν₀).restrict Q ≤ ν₀ := Measure.restrict_le_self
  have hh (x : UnitTorus) (hx : dist x p.1 ≤ A^3*Real.exp t/2) :
      ∀ᵐ z ∂(ν₀).restrict Q, ‖cooled a b x z‖ ≤ (D+L)*A/b.S^2 ∧
        ‖f x z - cooled a b x z‖ ≤ (D+L)*A/b.S^2*Real.exp (-(γ*A^2)) := by
    filter_upwards [ae_restrict_mem hQ] with z hz
    have ha := s.pos
    have hh := hpatch (d.calm_shift hx hz)
    constructor
    · exact ((hf x z).bound (Real.exp_pos _) hu hκ.le).trans (div_le_div_of_nonneg_right
        ((le_add_of_nonneg_left hD).trans (le_mul_of_one_le_right (add_nonneg hD hL)
          (by linarith only [s.large]))) (sq_nonneg _))
    exact hh.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL) ha.le) (sq_nonneg _))
      (Real.exp_pos _).le)
  have hp₁ := hh p.1 (by rw [dist_self];have := s.pos;positivity)
  have hp₂ := hh p.2 (by rw [dist_comm]; exact hxy)
  have hc := hv.live_dist hi hk hr hβ hg hm (F:=f p.1) (G:=f p.2)
    (F':=cooled a b p.1) (G':=cooled a b p.2) hp₁ hp₂
  have ht' := d.live_change hd hs hi hk hv hil hl ht p hp hm
    ((ae_restrict_mem hQ).mono fun _ hz => ⟨hz.1,d.calm_shift
      ((dist_comm _ _).le.trans hxy) hz⟩)
  refine (hc.sub ht' (by decide)).major ?_
  filter_upwards [ae_restrict_mem hQ] with z hz
  rw [d.live_regroup hi hk X hl ht p hz.1]
  exact le_of_eq (congrArg norm (sub_right_comm _ _ _))

end Board
end Gauge
end Critical.Shield.Method.Vary
