import Critical.TangentSlotPulseActive
import Critical.TangentSlotNearPrice
import Critical.TangentSlotNearMark
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearEstimateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotNearEstimateSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotNearEstimateBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

open Shot
local notation "PT" => UnitTorus × UnitTorus
local notation "Dᵣ" => UnitTorusDomain
local notation "ℓ₀" => level s N θ k
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => Real.sqrt (s.grid.t (ℓ₀+1))
local notation "window₀" => A^4*(t₀)
local notation "size₀" => A^3*(rad k)


variable {γ t : ℝ} {D : ℕ}


variable {c' χ price : ℝ}


theorem live_estimate (hs : d.DecisionSignals) (hjets : DecisionJets W φ m B)
    (hsafe : d.SafeCost) (hcert : d.Certified) (hw : w ∈ Plate β J A) (hr : d.Retention)
    (h : Regime C N θ) (hk : k ≤ endIndex) (hi : i ≤ k)
    (hl : indices i < s.grid.k)
    (hφ : 2*φ.radius ≤ A) (hm : m.d.φ.radius ≤ A)
    (hdep : m.dependency ≤ A) (ha : 12 ≤ A) (hM : |M| ≤ A) (hn : (k:ℝ) ≤ A)
    (hA : Price A (4*(o+2)+3) 16)
    (p : PT) (hγ : 0 < γ) (hL : 0 < L)
    (hp : ∀ z x, WarmLeg (d.site (hi.trans hk)) z x A L γ)
    (hV : d.Scalable X H c)
    (hX : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hx : forward (r₀) w.2.1.2.1 X ≠ 0)
    (hd : ∀ a, i ≤ a → a < k → (load₀).D a X ≤ A^o*H)
    (hU : ∀ z, ‖(h₀).jointRate (π₀) (indices i) z‖ ≤ Real.exp (c'*A))
    (hv : d.FrozenHigh X 256 (σ₀) price) (hprice : 0 ≤ price)
    (hc : c*A ≤ γ*A^2) (hc' : c'*A ≤ γ*A^2)
    {E : Set (ℕ → Ω)} (hE : MeasurableSet E)
    (he : (ν₀).real E ≤ Real.exp (-256*(2*(price+16)*A)))
    {Z : ℝ} (hZ₀ : 0 ≤ Z)
    (hz : ∀ᵐ z ∂(ν₀).restrict ((h₀).safe (indices i)), z ∉ E →
      let a := d.site (hi.trans hk)
      ‖d.pulseLine a (indices i) z p‖ ≤ Z/a.S^3) :
    Capped ((ν₀).restrict ((h₀).safe (indices i))) 128
      (fun z => Reading.report (d.site (hi.trans hk)).positive
        (d.current (hi.trans hk) hk X z) p)
      (d.charge (hi.trans hk) X + (Z+11*L^2)*A^(pausePower o)*H) := by
  let a := d.site (hi.trans hk)
  have hY := d.charged_hits hr hsafe hk hw hn hcert hM hA hX hx hd p.2
  have ht := (s.scheduled d.fit d.small (hi.trans hk)).arc
  have htime : a.S = (rad i)^2 := by
    change RealAxis.HeatSymbol.time (-Real.log (rad i)) = _
    rw [RealAxis.HeatSymbol.time,neg_neg,Real.exp_log (d.fit.pos (hi.trans hk))]
  have hg := d.pulse_radii (r:=o) h hk hi hw hn hl.le hφ hm hdep ha
    (S:=a.S) (s.grid.onArc hl.le ht).before
    (htime.trans_le (le_mul_of_one_le_left (sq_nonneg _)
      (one_le_pow₀ (by linarith only [ha]))))
  have h₁ : 1 ≤ (⌊A⌋₊:ℝ) := by exact_mod_cast (Nat.one_le_floor_iff A).mpr (by linarith : 1 ≤ A)
  have hH := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hX) (Real.exp_pos _)
  exact d.live_budget (hi.trans hk) hk X p (d.pulse_limited hs hjets hk X hi hl ht h₁ p hg
    hγ hL hp hY hV hU hE he hZ₀ hz hv hprice ((balancing_norm s.pos.le hx).trans hX) hc hc' hH)


end Board
end Gauge
end Critical.Shield.Method.Vary
