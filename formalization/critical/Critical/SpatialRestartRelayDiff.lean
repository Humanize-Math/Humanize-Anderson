import Critical.SpatialRestartReadFinish
import Critical.TangentSlotNearMix
import Critical.TangentSlotReturn
import Critical.TangentSlotPulseLens
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance relayDiffFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance relayDiffSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance relayDiffBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)



local notation "size" => 15*(M*Real.log N)*rad j

open Shot

set_option maxHeartbeats 80000 in
theorem relay_change (hd : DecisionJets W φ m B) (hs : d.DecisionSignals)
    {ν : Measure (ℕ → Ω)} (hi : i ≤ endIndex) (hk : k ≤ endIndex)
    (hv : d.Scalable X H c)
    (hil : indices i ≤ l)
    (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l) (p : Ends)
    {T γ : ℝ}
    (hp : ∀ z x, WarmLeg ((h₀).contact hl ht) z x A T γ)
    (hν : ν ≤ ν₀)
    (hr : ∀ᵐ z ∂ν, z ∈ (h₀).safe l ∧
      Rest (h₀) (indices i) l p.2 (A^2*Real.exp t) z) :
    let a := (h₀).contact hl ht
    Capped ν 128 (pulseChange a (d.force hi hk X) (d.supplied X hk l) p)
      ((T/a.S)^2*Real.exp (-(γ*A^2))*(4*Real.exp (c*A)*H)) := by
  intro a
  obtain ⟨Y,hY,hy⟩ := (hv.supplied128 hk hl).sub (d.live_force hv hi hk) (by decide)
  have hc : 0 ≤ (T/a.S)^2*Real.exp (-(γ*A^2)) := by positivity
  have hb : 4*Real.exp (c*A)*H = 2*(Real.exp (c*A)*H) + 2*(Real.exp (c*A)*H) := by ring
  rw [hb]
  refine ((hY.capped.mono_measure hν).weighted hc ?_)
  filter_upwards [hr,ae_mono hν hy,ae_mono hν
      (d.near_quiet hd hs hil hl hk X p.2 (A^2*Real.exp t))] with z hz hyz hf
  let D := d.supplied X hk l z - d.force hi hk X z
  obtain ⟨v,hv',he⟩ := (hp z p.2).2
  have ha : ((h₀).contact hl ht).S = (Real.exp t)^2 := by
    change Real.exp (- -t)^2 = _
    rw [neg_neg]
  rw [ha,Real.sqrt_sq (Real.exp_pos _).le] at hv'
  have he₁ : D (v:H₀) = 0 := by
    unfold D
    rw [ContinuousLinearMap.sub_apply,←d.live_supplied,(hf hz.1 hz.2 v hv').2,sub_self]
  have hD : ‖D‖ ≤ ‖Y z‖ :=
    hyz.trans (by rw [Real.norm_eq_abs]; exact le_abs_self _)
  have he₂ := D.le_opNorm (a.G z (normalPulse a p.2)-(v:H₀))
  rw [map_sub,he₁,sub_zero] at he₂
  unfold pulseChange
  have h₁ := (hp z p.1).1
  refine (norm_inner_le_norm (𝕜 := ℂ) _ _).trans ((mul_le_mul h₁
    (he₂.trans (mul_le_mul hD he (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _)
      ((norm_nonneg _).trans h₁)).trans_eq ?_)
  unfold a
  ring

end Board
end Gauge
end Critical.Shield.Method.Vary
