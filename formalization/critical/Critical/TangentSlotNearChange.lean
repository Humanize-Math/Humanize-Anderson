import Critical.TangentSlotNearDist
import Critical.TangentSlotNearShell
import Critical.TangentSlotNearPatch
import Critical.TangentThermalRetained
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearChangeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotNearChangeSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotNearChangeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)




open Shot

theorem live_regroup (hi : i ≤ endIndex) (hk : k ≤ endIndex)
    (X : TangentV) (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l) (p : Ends)
    {z : Z₀} (hz : z ∈ (h₀).safe l) :
    let a := (h₀).contact hl ht
    let b := d.site hi
    let f := fun x z => returned a b z (markedSource a x)
    d.testedMark X hk hl ht p z =
      d.traceEntry hi hk X (f p.1) (f p.2) z -
      changeJet a (d.force hi hk X) (d.supplied X hk l) p z := by
  intro a b f
  let v := forward (r₀) w.2.1.2.1 X
  have he := Shot.restart a b z (a.principal.trans b.principal.symm) v.2.1
    (d.supplied X hk l z) (d.force hi hk X z) (markedSource a p.1) (markedSource a p.2)
  rw [Shot.entry,←d.current_eq hi hk X z] at he
  simp only [testedMark,keptMark,indicator_of_mem hz]
  exact he

omit [IsFiniteMeasure μ] in
theorem live_change (hd : DecisionJets W φ m B) (hs : d.DecisionSignals)
    (hi : i ≤ endIndex) (hk : k ≤ endIndex)
    (hv : d.Scalable X H c)
    (hil : indices i ≤ l)
    (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l) (p : Ends)
    {T γ : ℝ}
    (hp : ∀ z x, InBall ((h₀).contact hl ht) z x A T γ)
    (hμ : μ ≤ ν₀)
    (hr : ∀ᵐ z ∂μ, z ∈ (h₀).safe l ∧
      Rest (h₀) (indices i) l p.2 (A^2*Real.exp t) z) :
    let a := (h₀).contact hl ht
    Capped μ 128 (changeJet a (d.force hi hk X) (d.supplied X hk l) p)
      ((T/a.S)^2*Real.exp (-(γ*A^2))*(4*Real.exp (c*A)*H)) := by
  intro a
  obtain ⟨Y,hY,hy⟩ := (hv.supplied128 hk hl).sub (d.live_force hv hi hk) (by decide)
  have hc : 0 ≤ (T/a.S)^2*Real.exp (-(γ*A^2)) := by positivity
  have hb : 4*Real.exp (c*A)*H = 2*(Real.exp (c*A)*H) + 2*(Real.exp (c*A)*H) := by ring
  rw [hb]
  refine ((hY.capped.mono_measure hμ).weighted hc ?_)
  filter_upwards [hr,ae_mono hμ hy,ae_mono hμ
      (d.near_quiet hd hs hil hl hk X p.2 (A^2*Real.exp t))] with z hz hyz hf
  let D := d.supplied X hk l z - d.force hi hk X z
  obtain ⟨v,hv',he⟩ := (hp z p.2).2
  rw [show -((h₀).contact hl ht).s = t from neg_neg _] at hv'
  have he₁ : D (v:H₀) = 0 := by
    unfold D
    rw [ContinuousLinearMap.sub_apply,←d.live_supplied,(hf hz.1 hz.2 v hv').2,sub_self]
  have hD : ‖D‖ ≤ ‖Y z‖ :=
    hyz.trans (by rw [Real.norm_eq_abs]; exact le_abs_self _)
  have he₂ := D.le_opNorm (a.G z (markedSource a p.2)-(v:H₀))
  rw [map_sub,he₁,sub_zero] at he₂
  unfold changeJet
  have h₁ := (hp z p.1).1
  refine (norm_inner_le_norm (𝕜 := ℂ) _ _).trans ((mul_le_mul h₁
    (he₂.trans (mul_le_mul hD he (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _)
      ((norm_nonneg _).trans h₁)).trans_eq ?_)
  unfold a
  ring

end Board
end Gauge
end Critical.Shield.Method.Vary
