import Critical.SpatialRestartReadFinish
import Critical.TangentSlotNearMix
import Critical.TangentSlotReturn
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance relayTraceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance relayTraceSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance relayTraceBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)



local notation "size" => 15*(M*Real.log N)*rad j

open Shot

theorem relay_trace (hi : i ≤ endIndex) (hk : k ≤ endIndex)
    {r κ Y T : ℝ} {Q : Set Z₀}
    (h₁ : MeasurePreserving Prod.fst μ ν₀)
    (h₂ : MeasurePreserving Prod.snd μ ν₀)
    (hb : MeasurableSet Q)
    (hrow : HeatRows ((ν₀).restrict Q) (d.current hi hk X) (d.site hi).positive Y)
    {x y : UnitTorus}
    (hc : ∀ u : Ends, dist u.1 x + dist u.2 y < R/1000 →
      Capped (μ.restrict (Q ×ˢ Q)) 128 (fun z =>
        Reading.report (d.site hi).positive (d.current hi hk X z.1) u -
          Reading.report (d.site hi).positive (d.current hi hk X z.2) u)
        (quietRate κ R r*Y))
    (hκ : 0 < κ) (hr : 0 < r) (hu : r ≤ 1) (hT : 0 ≤ T)
    {F G : Z₀ → H₀} 
    (hF : ∀ z, LocalLeg (warm_pos (d.site hi).positive) (F z) x r κ (T/(d.site hi).S^2))
    (hG : ∀ z, LocalLeg (warm_pos (d.site hi).positive) (G z) y r κ (T/(d.site hi).S^2))
    (hF' : ∀ᵐ z ∂μ.restrict (Q ×ˢ Q), LocalLeg
      (warm_pos (d.site hi).positive) (F z.1 - F z.2) x r κ (T/(d.site hi).S^2 * quietRate κ R r))
    (hG' : ∀ᵐ z ∂μ.restrict (Q ×ˢ Q), LocalLeg
      (warm_pos (d.site hi).positive) (G z.1 - G z.2) y r κ (T/(d.site hi).S^2 * quietRate κ R r)) :
    Capped (μ.restrict (Q ×ˢ Q)) 128
      (fun z => d.traceEntry hi hk X F G z.1 - d.traceEntry hi hk X F G z.2)
      (2*legCost hκ T r (d.site hi).S Y R) := by
  let b := d.site hi
  have hp := b.positive
  have h₁' := hrow.lift (T:=Q ×ˢ Q) h₁ hb (fun _ hz => hz.1)
  have h₂' := hrow.lift (T:=Q ×ˢ Q) h₂ hb (fun _ hz => hz.2)
  have hq := h₁'.transferred (F:=fun z => F z.1) (G:=fun z => G z.1)
    (F':=fun z => F z.2) (G':=fun z => G z.2) h₂' (fun u hz => by
      have hB : quietRate κ R r*Y ≤ quietRate κ R r*(Y+Y) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hrow.nonneg)
        (quietRate_pos κ R r).le
      refine ((hc u hz).mono hB).major (.of_forall fun z => ?_)
      simp only [Reading.report,physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,
        inner_sub_right,mul_sub,le_refl]) hκ hr hu (div_nonneg hT (sq_nonneg _))
    (.of_forall fun z => hF z.1) (.of_forall fun z => hG z.2) hF' hG'
  have he : b.base^2 ≤ b.S^2 := by
    apply pow_le_pow_left₀ b.base_pos.le
    rw [b.base_eq]
    linarith only [Real.add_one_le_exp (-b.S)]
  simp only [← mul_sub] at hq
  unfold traceEntry
  simp only [← mul_sub]
  exact (scale_result hp he hq).mono (legCost_two hp hr hκ T Y R).le


omit [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ] in
theorem relay_add (h₁ : MeasurePreserving Prod.fst μ ν₀)
    (h₂ : MeasurePreserving Prod.snd μ ν₀) {Q : Set Z₀}
    (hs : MeasurableSet Q) {F G : Z₀ → ℂ}
    (hh : Capped ((ν₀).restrict Q) 128 (fun z => F z - G z) A)
    (hl : Capped (μ.restrict (Q ×ˢ Q)) 128 (fun z => G z.1 - G z.2) (2*B)) :
    Capped (μ.restrict (Q ×ˢ Q)) 128 (fun z => F z.1 - F z.2) (2*(A+B)) := by
  rw [mul_add]
  refine ((cap_on_twins h₁ h₂ hs hh).add hl (by decide)).major ?_
  exact .of_forall fun z => le_of_eq (congrArg norm (by abel))

end Board
end Gauge
end Critical.Shield.Method.Vary
