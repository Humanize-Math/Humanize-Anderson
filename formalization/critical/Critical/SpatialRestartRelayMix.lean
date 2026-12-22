import Critical.SpatialRestartReadFinish
import Critical.TangentSlotNearMix
import Critical.TangentSlotReturn
import Critical.SpatialRestartRelayTrace
import Critical.SpatialRestartRelayApprox
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance relayMixFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {i l : ℕ} {c : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} [IsProbabilityMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance relayMixSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance relayMixBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)



local notation "size" => 15*(M*Real.log N)*rad j

open Shot

def reportDelta (hk : k ≤ endIndex) (hj : j ≤ endIndex) (X : TangentV) (p : Ends) (z : Z₀ × Z₀) :=
  Reading.report (d.site hk).positive (d.current hk hj X z.1) p -
  Reading.report (d.site hk).positive (d.current hk hj X z.2) p

theorem relay_mix (hd : DecisionJets W φ m B) (hs : d.DecisionSignals)
    (hi : i ≤ endIndex) (hk : k ≤ endIndex) (hj : j ≤ endIndex)
    (hv : d.Scalable X H c)
    (hr : ReadySwitch s) (hβ : 1/β ≤ Real.exp A)
    (hil : indices i ≤ indices k) (p : Ends)
    {Q : Set Z₀} (hQ : MeasurableSet Q)
    (hsafe : Q ⊆ (h₀).safe (indices k))
    (hrest : ∀ z ∈ Q, ∀ x ∈ ({p.1,p.2}:Set UnitTorus),
       Rest (h₀) (indices i) (indices k) x (A^2*rad k) z)
    (h₁ : MeasurePreserving Prod.fst μ ν₀)
    (h₂ : MeasurePreserving Prod.snd μ ν₀)
    (he : ∀ᵐ z ∂μ.restrict (Q ×ˢ Q), ∀ x ∈ ({p.1,p.2}:Set UnitTorus),
      ∀ v : UnitTorusDomain, Screen.Supported v (testing (R/5) x) →
        s.potentialAt (indices k) w z.1 (v:H₀) = s.potentialAt (indices k) w z.2 (v:H₀))
    (hR : 0 ≤ R) (a : PulseLensCharges q)
    (hp : Alarm.Thermal.Slender (rtime k)) (hb : 4*(d.site hi).S ≤ (d.site hk).S)
    {Y : ℝ} (hrow : HeatRows ((ν₀).restrict Q) (d.current hi hj X) (d.site hi).positive Y)
    (hc : ∀ u : Ends, dist u.1 p.1 + dist u.2 p.2 < R/1000 →
      Capped (μ.restrict (Q ×ˢ Q)) 128 (d.reportDelta hi hj X u)
        (quietRate a.κ R (rad k)*Y)) :
    Capped (μ.restrict (Q ×ˢ Q)) 128 (d.reportDelta hk hj X p)
      (2*relayPrice a A c H (d.site hi).S (rad k) Y R) := by
  let b := d.site hi
  let a' := d.site hk
  let f := chilled a' b
  let g := d.traceEntry hi hj X (f p.1) (f p.2)
  have ht := d.fit.pos hk
  have ht₀ : a'.S = (rad k)^2 := by
    change Real.exp (- -Real.log (rad k))^2 = _
    rw [neg_neg,Real.exp_log ht]
  have hu : rad k ≤ 1 := (Real.exp_log ht).symm.trans_le hp.1
  have hb' : b.S ≤ a'.S := by unfold b a'; linarith only [hb,(d.site hi).positive]
  have τi := s.scheduled d.fit d.small hi
  have τk := s.scheduled d.fit d.small hk
  have hl := a.legs (h₀) τi.bound τk.bound τi.arc τk.arc hp hb
  simp only [Real.exp_log ht] at hl
  obtain ⟨hl₁,hl₂⟩ := hl
  have ht' := d.relay_approx hd hs hi hk hj hv hr hβ hil p hQ hsafe hrest hu a.hD a.hγ
    a.hL a.hκ (a.shell (h₀) τk.bound τk.arc hp) hl₁ (fun {_ _} hz => by
      exact a.patch (h₀) hil τk.bound τi.arc τk.arc hp (by rw [Real.exp_log ht]; exact hz) hb')
  have tr (x : UnitTorus) (hx : x ∈ ({p.1,p.2}:Set UnitTorus)) :
      ∀ᵐ z ∂μ.restrict (Q ×ˢ Q), LocalLeg
        (warm_pos b.positive) (f x z.1 - f x z.2) x (rad k) a.κ
          (a.L/b.S^2 * quietRate a.κ R (rad k)) := by
    filter_upwards [he] with z hz
    exact hl₂ (x:=x) (y:=x) hR (by rw [dist_self]; positivity) (hz x hx)
  have hL := d.relay_trace hi hj h₁ h₂ hQ hrow hc a.hκ ht hu a.hL
    (F:=f p.1) (G:=f p.2) (hl₁ p.1) (hl₁ p.2) (tr _ (by simp)) (tr _ (by simp))
  have hh : Capped (μ.restrict (Q ×ˢ Q)) 128
      (fun z => ((a'.S^3:ℝ):ℂ)*g z.1 - ((a'.S^3:ℝ):ℂ)*g z.2)
      (2*((rad k)^2)^3 * legCost a.hκ a.L (rad k) b.S Y R) := by
    rw [mul_assoc, mul_left_comm, ←ht₀]
    refine hL.weighted (pow_nonneg a'.positive.le 3) (.of_forall fun z => ?_)
    dsimp only [g]
    rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg a'.positive.le 3)]
  rw [mul_assoc] at hh
  refine relay_add (F:=fun z => Reading.report a'.positive (d.current hk hj X z) p)
    (G:=fun z => ((a'.S^3:ℝ):ℂ)*g z) h₁ h₂ hQ ht' hh

end Board
end Gauge
end Critical.Shield.Method.Vary
